# Copyright (C) 2026 Beneficial AI Foundation
# License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
"""
The rules that ACL2's proofs used, saved in `acl2-runes.txt` (D57).

`extract_book.py` certifies each book with `:write-event-data t`. ACL2 then writes, next to
each book, a file `BOOK@event-data.lsp` with one entry per proved event. An entry lists
the *runes* of the proof: the names of the rules that ACL2 reports using, such as
`(:REWRITE CAR-CONS)` or `(:DEFINITION EVENS)`. It also lists the *hint events*: the
theorems that a hint such as `:use` gave to the proof, which are not runes.

Starting from the theorems in `book.txt`, this module finds the *reported dependency
closure*: the theorems of the books that these proofs used, then the theorems that their
proofs used, and so on. Then it asks ACL2, for each event in the closure, for its formula
and its event data, and for each rune or hint event, for its formula, whether it comes
with ACL2 itself, and the event that introduced it. The questions and ACL2's answers are
saved in `acl2-runes.txt`, as ACL2 printed them, from the empty package `EMPTYPK`, so that
every symbol is printed with its package.

`check_saved` reads the saved file again without ACL2: it computes the closure from the
saved answers, and checks that the file asks exactly the questions that this closure
needs, in order. So a file that leaves out an event or a rune does not pass.
"""

from pathlib import Path
import re

# The entries of the event data that are kept. The others are left out: `TIME` changes
# from run to run, and `EVENT` repeats the source form, which the script cannot read.
KEPT = ["RULES", "HINT-EVENTS", "SPLITTER-RULES", "WARNINGS", "ABORT-CAUSES",
        "PROVER-STEPS-COUNTED", "FORM"]

WORLD = "(ACL2::W ACL2::STATE)"


def acl2():
    """The module `extract_book`, imported here because it imports this one."""
    import extract_book
    return extract_book


# ---------------------------------- ACL2's sessions ----------------------------------

def preparations(paths, staged):
    """
    Commands that read the event data of each book, in the ACL2 package where it was
    written, and that load the books in order, recording the number of the last event
    of each one. These commands and their output are not saved.
    """
    keys = " ".join(f"(quote {key})" for key in KEPT)
    commands = [
        "(defun kept-event-data (alist keys) (declare (xargs :mode :program))"
        " (if (endp keys) nil (let ((entry (assoc-eq (car keys) alist)))"
        " (if entry (cons entry (kept-event-data alist (cdr keys)))"
        " (kept-event-data alist (cdr keys))))))",
        "(defun events-with-kept-data (objs) (declare (xargs :mode :program))"
        " (if (atom objs) nil (cons (cons (car (car objs))"
        f" (kept-event-data (cdr (car objs)) (list {keys})))"
        " (events-with-kept-data (cdr objs)))))",
        "(assign saved-event-data nil)",
        '(assign book-ends (list (cons "" (max-absolute-event-number (w state)))))',
    ]
    for path in paths:
        data = f"{path}@event-data.lsp"
        if (staged / data).is_file():
            commands.append(
                f'(er-let* ((objs (read-file "{data}" state))) (pprogn (f-put-global '
                f'(quote saved-event-data) (acons "{path}" (events-with-kept-data objs) '
                '(@ saved-event-data)) state) (value :ok)))')
        commands.append(f'(include-book "{path}" :dir :system)')
        commands.append(f'(assign book-ends (append (@ book-ends) (list (cons "{path}" '
                        '(max-absolute-event-number (w state))))))')
    return commands + ['(defpkg "EMPTYPK" nil)', '(in-package "EMPTYPK")']


def ask(paths, staged, book, theorems):
    """
    Ask ACL2 about the closure of the theorems, in two sessions, and return the text to
    save. The first session reads all the event data, to find the closure; the second asks
    only what the closure needs, and is the one that is saved.
    """
    E = acl2()
    first = ["(ACL2::@ ACL2::SAVED-EVENT-DATA)"]
    output = E.run_acl2(preparations(paths, staged) + first, staged, staged)
    data = E.parse(E.answers_in(output, 1)[0])
    live, books_of = {}, {}
    for entry in data:
        if not isinstance(entry, list) or len(entry) < 1 or not entry[0].startswith('"'):
            E.stop(f"cannot read the event data that ACL2 gave back: {entry}")
        path = entry[0].strip('"')
        for position, event in enumerate(entry[1:]):
            live[path, event[0]] = (paths.index(path), position, event)
            if event_kind(event) == "ACL2::DEFTHM":
                books_of.setdefault(event[0], []).append(path)

    def origin_of(name):
        # In this first pass, a name is a theorem of a book if a book proved it.
        books = books_of.get(name, [])
        if len(books) > 1:
            E.stop(f"{name} is proved in more than one book: {books}")
        return books[0] if books else None

    questions = questions_for(paths, book, theorems, origin_of,
                              lambda event: live.get(event, (0, 0, None))[2],
                              lambda event: live[event][:2])
    output = E.run_acl2(preparations(paths, staged) + questions, staged, staged)
    answers = E.answers_in(output, len(questions))
    saved = (f"; The rules that ACL2's proofs used, for the book {book}.\n"
             "; Saved by scripts/extract_book.py; the answers are as ACL2 printed them.\n"
             "; ACL2 certified each book with :write-event-data t; see scripts/runes.py.\n\n")
    saved += "".join(f"{E.PROMPT}{question}\n{answer}"
                     for question, answer in zip(questions, answers))
    check_saved(saved, paths, book, theorems)
    return saved


# --------------------------------- The questions ---------------------------------

def event_question(path, name):
    return (f"(ACL2::ASSOC-EQ '{name} (ACL2::CDR (ACL2::ASSOC-EQUAL \"{path}\" "
            "(ACL2::@ ACL2::SAVED-EVENT-DATA))))")


def formula_question(name):
    return f"(ACL2::FORMULA '{name} COMMON-LISP::NIL {WORLD})"


def origin_question(name):
    return (f"(ACL2::LIST (ACL2::GETPROPC '{name} 'ACL2::PREDEFINED COMMON-LISP::NIL {WORLD}) "
            f"(ACL2::GETPROPC '{name} 'ACL2::ABSOLUTE-EVENT-NUMBER COMMON-LISP::NIL {WORLD}) "
            f"(COMMON-LISP::CAR (ACL2::GET-EVENT '{name} {WORLD})))")


def dependency_formula_question(dependency):
    """The formula behind a rune or a hint event."""
    kind, name = dependency[0], dependency[1]
    if kind == ":USE":
        return formula_question(name)
    if kind == ":INDUCTION":
        # The induction scheme of a function is justified by its measure: these are the
        # facts that its termination theorem states.
        return f"(ACL2::TERMINATION-THEOREM '{name} {WORLD})"
    return f"(ACL2::COROLLARY '{show(dependency)} {WORLD})"


def show(expression):
    """An expression read by `parse`, as ACL2 text."""
    if isinstance(expression, tuple):
        return "'" + show(expression[1])
    if isinstance(expression, list):
        return "(" + " ".join(show(part) for part in expression) + ")"
    return expression


def event_kind(event_data):
    """The kind of an event, such as `ACL2::DEFTHM`, from its entry `FORM`."""
    for entry in event_data[1:]:
        if entry[0] == "ACL2::FORM":
            return entry[1]
    return None


def is_fake(dependency):
    return dependency[0].startswith(":FAKE-RUNE-")


def dependencies_of(event_data):
    """The runes and the hint events of an event, from its kept event data."""
    E = acl2()
    found = []
    for entry in event_data[1:]:
        if entry[0] == "ACL2::RULES":
            found += [list(rune) for rune in entry[1:]]
        elif entry[0] == "ACL2::HINT-EVENTS":
            for hint in entry[1:]:
                if isinstance(hint, list) and len(hint) == 2 and hint[0] == ":USE":
                    found.append(hint)
                else:
                    E.stop(f"a hint event that the script does not know: {hint}")
    for rune in found:
        if not (isinstance(rune, list) and len(rune) == 2 and rune[0].startswith(":")
                and isinstance(rune[1], str)):
            E.stop(f"a rune that the script does not know: {rune}")
    return found


def questions_for(paths, book, theorems, origin_of, data_of, order_of):
    """
    The questions, in order: the event numbers of the books; then, for each event of the
    closure in event order, its event data, its formula and its origin; then, for each of
    their dependencies, its origin and its formula.

    `origin_of(name)` gives the book that proved the theorem `name`, or None;
    `data_of((book, name))` the event data of a theorem, and `order_of((book, name))` a key
    that sorts the events in ACL2's order. In the live run, they come from a first session;
    in `check_saved`, from the saved answers.
    """
    E = acl2()
    questions = ["(ACL2::@ ACL2::BOOK-ENDS)"]
    closure, pending, dependencies = [], [(book, name) for name in theorems], []
    seen = set(pending)
    while pending:
        path, name = pending.pop(0)
        closure.append((path, name))
        data = data_of((path, name))
        if not isinstance(data, list) or data[0] != name:
            E.stop(f"ACL2 has no event data for {name} in {path}")
        for dependency in dependencies_of(data):
            if dependency not in dependencies:
                dependencies.append(dependency)
            if is_fake(dependency) or dependency[0] == ":EXECUTABLE-COUNTERPART":
                continue
            source = origin_of(dependency[1])
            if source is not None and (source, dependency[1]) not in seen:
                seen.add((source, dependency[1]))
                pending.append((source, dependency[1]))
    closure.sort(key=order_of)
    for path, name in closure:
        questions += [event_question(path, name), formula_question(name), origin_question(name)]
    for dependency in sorted(dependencies, key=show):
        if not is_fake(dependency):
            questions += [origin_question(dependency[1]), dependency_formula_question(dependency)]
    return questions


# ------------------------------- Reading the saved file -------------------------------

def read_saved(saved):
    """The questions and the answers of `acl2-runes.txt`, the answers as expressions."""
    E = acl2()
    header, *parts = saved.split(E.PROMPT)
    pairs = [part.split("\n", 1) for part in parts]
    if any(len(pair) != 2 for pair in pairs):
        E.stop("acl2-runes.txt: a question has no answer")
    return header, [(question, E.parse(answer)) for question, answer in pairs]


def origins(pairs, paths):
    """`origin_of(name)` from the saved answers: the book of a theorem, or None."""
    E = acl2()
    answers = dict(pairs)
    ends = answers.get("(ACL2::@ ACL2::BOOK-ENDS)")
    books = [] if ends is None else [(entry[0].strip('"'), int(entry[2])) for entry in ends]
    if [path for path, _ in books[1:]] != list(paths):
        E.stop("acl2-runes.txt: the books are not those that the book loads, in order")

    def origin_of(name):
        answer = answers.get(origin_question(name))
        if answer is None:
            return None
        predefined, number, event = answer
        if predefined != "COMMON-LISP::NIL" or number == "COMMON-LISP::NIL":
            return None
        if event != "ACL2::DEFTHM":
            return None
        for (_, start), (path, end) in zip(books, books[1:]):
            if start < int(number) <= end:
                return path
        E.stop(f"acl2-runes.txt: cannot tell which book introduced {name}")
    return origin_of


def check_saved(saved, paths, book, theorems):
    """
    Check, without ACL2, that `acl2-runes.txt` asks exactly the questions that the closure
    of the theorems needs, computed from its own answers, and return its pairs.
    """
    E = acl2()
    header, pairs = read_saved(saved)
    if f"for the book {book}.\n" not in header:
        E.stop("acl2-runes.txt is about another book; run the script without --from-saved")
    answers = dict(pairs)
    origin_of = origins(pairs, paths)

    def number_of(event):
        answer = answers.get(origin_question(event[1]))
        if not isinstance(answer, list) or not answer[1].isdigit():
            E.stop(f"acl2-runes.txt: no event number for {event[1]}")
        return int(answer[1])

    expected = questions_for(paths, book, theorems, origin_of,
                             lambda event: answers.get(event_question(*event)), number_of)
    if [question for question, _ in pairs] != expected:
        E.stop("acl2-runes.txt does not ask exactly the questions that its closure needs; "
               "run the script without --from-saved")
    for question, answer in pairs:
        if question.startswith("(ACL2::FORMULA '") and answer == "COMMON-LISP::NIL":
            E.stop(f"acl2-runes.txt: ACL2 knows no formula for {question}; "
                   "a local event is not supported yet")
    return pairs


def event_key(question):
    """The (book, name) of an event-data question."""
    name = re.match(r"\(ACL2::ASSOC-EQ '(\S+) ", question).group(1)
    path = re.search(r'ASSOC-EQUAL "([^"]+)"', question).group(1)
    return path, name
