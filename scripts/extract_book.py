#!/usr/bin/env python3
# Copyright (C) 2026 Beneficial AI Foundation
# License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
"""
Extract theorems and definitions from an ACL2 book, as Lean formulas.

    python3 scripts/extract_book.py ACL2Books/ListsLight/MakeListAc
    python3 scripts/extract_book.py --from-saved ACL2Books/ListsLight/MakeListAc

The folder has a file `book.txt`, which says what to extract. The script:

1. finds the books that the book loads, directly or not, from their `include-book` forms;
   copies them and the book into a temporary folder of books, with the same layout;
   checks that ACL2 does not know the theorems before it loads the book;
   and lets ACL2 certify every copy there, the books that are loaded first;
2. asks ACL2 for the theorems and definitions, and saves the answers,
   as ACL2 prints them, in `acl2-output.txt`;
3. asks ACL2 for the rules that the proofs of the theorems used, and of the theorems
   that these proofs used, and so on, and saves the answers in `acl2-runes.txt`
   (see `scripts/runes.py`);
4. writes `Formulas.lean` from `book.txt` and `acl2-output.txt`.

With `--from-saved`, it does not run ACL2: it checks that `acl2-runes.txt` agrees with
itself and with `acl2-output.txt`, and does step 4.

The books are read from the folder that comes with the Homebrew installation of ACL2.
No certificate from that folder is used: ACL2 runs with the temporary folder
as its folder of system books, and the script checks that ACL2 reports this folder.
If the book loads other books, step 1 also checks that certifying the book fails
when the certificate of one of them is missing.

The script never guesses: it stops when it meets something it does not know.
It reads our table of built-in functions and Kestrel's abbreviations from their Lean files,
so Kestrel's package has to be in `.lake/` (`lake build` puts it there).
"""

import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

import runes

ROOT = Path(__file__).resolve().parent.parent
TABLE = ROOT / "ACL2Model/Evaluation.lean"
ABBREVIATIONS = ROOT / ".lake/packages/acl2/ACL2LogicalSemantics/Logic/Abbreviations.lean"

# We ask from an empty package, so that ACL2 prints the package of every symbol.
PROMPT = "EMPTYPK !>"
VERSION_QUESTION = "(ACL2::@ ACL2::ACL2-VERSION)"
WORLD = "COMMON-LISP::NIL (ACL2::W ACL2::STATE)"

# Their home package is COMMON-LISP in ACL2 8.7, but ACL2 in Kestrel's formalization (D55).
MOVED_SYMBOLS = {"ABS", "CODE-CHAR", "COERCE", "EXPT", "SIGNUM"}

# The Lean functions that build a symbol, for the two packages we know.
SYMBOL_BUILDERS = {"COMMON-LISP": "lispSym", "ACL2": "acl2Sym"}

WIDTH = 100


def stop(message):
    sys.exit(f"extract_book.py: {message}")


# ---------------------------------- What to extract ----------------------------------

def read_book_file(folder):
    """The book, the theorems and the definitions listed in `book.txt`."""
    found = {"book": [], "theorem": [], "definition": []}
    for line in (folder / "book.txt").read_text().splitlines():
        words = line.split("#")[0].split()
        if not words:
            continue
        if words[:1] == ["theorem"] and words[2:] == ["derived"]:
            words = words[:2]
        if len(words) != 2 or words[0] not in found:
            stop(f"book.txt: cannot understand the line: {line}")
        if words[1] in found[words[0]]:
            stop(f"book.txt: {words[1]} is listed twice")
        found[words[0]].append(words[1])
    if len(found["book"]) != 1 or not found["theorem"]:
        stop("book.txt: there must be one book, and at least one theorem")
    for name in found["theorem"] + found["definition"]:
        split_symbol(name)
    return found["book"][0], found["theorem"], found["definition"]


def derived_theorems(folder):
    """The theorems that `book.txt` marks `derived`: Lean checks their derivation (D58)."""
    return [line.split()[1] for line in (folder / "book.txt").read_text().splitlines()
            if line.split("#")[0].split()[::2] == ["theorem", "derived"]]


def questions_for(theorems, definitions):
    """The questions for ACL2, in order: the version, the theorems, the definitions."""
    questions = [VERSION_QUESTION]
    questions += [f"(ACL2::FORMULA '{name} {WORLD})" for name in theorems]
    for name in definitions:
        questions += [f"(ACL2::GETPROPC '{name} 'ACL2::SYMBOL-CLASS {WORLD})",
                      f"(ACL2::GETPROPC '{name} 'ACL2::FORMALS {WORLD})",
                      f"(ACL2::BODY '{name} {WORLD})"]
    return questions


# ------------------------------------ Running ACL2 ------------------------------------

def installation():
    """
    ACL2's executable and its folder of books.
    The command `acl2` is a wrapper that always sets the folder of system books
    to the installed one, so we call the executable that it calls.
    """
    if shutil.which("acl2") is None:
        stop("acl2 is not installed")
    folder = Path(shutil.which("acl2")).resolve().parent.parent / "libexec"
    executable, books = folder / "saved_acl2", folder / "books"
    if not executable.is_file() or not books.is_dir():
        stop(f"cannot find saved_acl2 and the books in {folder}")
    return executable, books


def system_question(books):
    """
    A command after which ACL2 prints `SYSTEM-BOOKS-OK` if its folder of system books
    is `books`, and `SYSTEM-BOOKS-WRONG` otherwise. ACL2 compares the folders itself,
    because it wraps a long path over several lines when it prints it.
    """
    # ACL2 gives the folder with symlinks resolved, and with a final slash.
    expected = str(Path(books).resolve()) + "/"
    if '"' in expected or "\\" in expected:
        stop(f"cannot give the folder {expected} to ACL2")
    return ('(cw (if (equal (project-dir-lookup :system (project-dir-alist (w state)) nil) '
            f'"{expected}") "SYSTEM-BOOKS-OK~%" "SYSTEM-BOOKS-WRONG~%"))')


def run_acl2(commands, folder, books):
    """
    Give the commands to ACL2, one per line, with `books` as its folder of system books,
    and return all that it prints. Stop if ACL2 reports another folder of system books.
    """
    executable = installation()[0]
    # With ACL2_WRITE_EVENT_DATA, certify-book also writes the rules of each proof in
    # BOOK@event-data.lsp. This records the proofs and does not change them.
    environment = dict(os.environ, ACL2_CUSTOMIZATION="NONE", ACL2_SYSTEM_BOOKS=str(books),
                       ACL2_WRITE_EVENT_DATA="t")
    result = subprocess.run([executable],
                            input="\n".join([system_question(books)] + commands) + "\n",
                            cwd=folder, env=environment, capture_output=True, text=True)
    output = result.stdout + result.stderr
    if not re.search("^ACL2 !>SYSTEM-BOOKS-OK$", output, re.MULTILINE):
        stop(f"ACL2 does not use {books} as its folder of system books:\n{output}")
    return output


def answers_in(output, count):
    """What ACL2 printed after each of the `count` questions asked from the empty package."""
    # Before the first prompt come the preparations; after the last one, "Bye.".
    answers = output.split(PROMPT)[1:-1]
    if len(answers) != count:
        stop(f"expected {count} answers from ACL2, not {len(answers)}:\n{output}")
    return answers


def check_new(book, theorems, books):
    """
    Stop if ACL2 knows one of the theorems without the book: then it is not from the book.
    The definitions are not checked, since they may come from ACL2 itself.
    """
    questions = questions_for(theorems, [])[1:]
    output = run_acl2(['(defpkg "EMPTYPK" nil)', '(in-package "EMPTYPK")'] + questions,
                      books, books)
    for name, answer in zip(theorems, answers_in(output, len(questions))):
        # ACL2 answers NIL for a name that it does not know.
        if answer.strip() != "COMMON-LISP::NIL":
            stop(f"{name} is not from the book {book}: ACL2 already knows it without the book")


def without_comments(text):
    """
    The text with its comments replaced by spaces, and where its strings are.
    It knows ACL2's comments `; …` and `#| … |#`, strings, and characters such as `#\\;`.
    """
    code, strings, i = list(text), [], 0
    while i < len(text):
        if text.startswith("#\\", i):
            i += 3
        elif text[i] == '"':
            end = i + 1
            while end < len(text) and text[end] != '"':
                end += 2 if text[end] == "\\" else 1
            strings.append((i, end))
            i = end + 1
        elif text[i] == ";" or text.startswith("#|", i):
            if text[i] == ";":
                end = text.find("\n", i) if "\n" in text[i:] else len(text)
            else:
                end, depth = i + 2, 1
                while depth and end < len(text):
                    depth += text.startswith("#|", end) - text.startswith("|#", end)
                    end += 2 if text[end:end + 2] in ("#|", "|#") else 1
            code[i:end] = " " * (end - i)
            i = end
        else:
            i += 1
    return "".join(code), strings


INCLUDE_BOOK = re.compile(r'\(\s*include-book\s+"([^"\\]+)"\s*(?::dir\s+(:system)\s*)?\)', re.I)


def loaded_books(path, books):
    """The books that the book `path` loads with `include-book`, as paths in `books`."""
    code, strings = without_comments((books / f"{path}.lisp").read_text())
    found = []
    for start in (match.start() for match in re.finditer(r"\(\s*include-book\b", code, re.I)):
        if any(begin < start < end for begin, end in strings):
            continue
        form = INCLUDE_BOOK.match(code, start)
        if form is None:
            line = code[start:].split("\n")[0]
            stop(f"{path}: cannot read this include-book form (only a name, and "
                 f"optionally :dir :system, are known): {line}")
        name, system = form.groups()
        if name.startswith("/") or name.endswith(".lisp"):
            stop(f"{path}: cannot resolve the included book {name}")
        loaded = os.path.normpath(name if system else str(Path(path).parent / name))
        if loaded.startswith(".."):
            stop(f"{path}: the included book {name} is outside the folder of books")
        found.append(loaded)
    return found


def dependencies(book, books):
    """The books that `book` loads, directly or not, each after the books that it loads."""
    order, visiting = [], []

    def visit(path):
        if path in visiting:
            stop(f"the books load each other in a cycle: {' -> '.join(visiting + [path])}")
        if path in order:
            return
        source = books / f"{path}.lisp"
        # Symlinks are followed, so that no file outside the folder is read or copied.
        if books.resolve() not in source.resolve().parents:
            stop(f"the book {path} is not inside the folder of books {books}")
        if not source.is_file():
            stop(f"there is no book {source}")
        # The build system reads such files before certifying; certify-book does not.
        for extra in (source.with_suffix(".acl2"), source.parent / "cert.acl2"):
            if extra.exists():
                stop(f"{extra} exists, and this script does not know how to use it")
        visiting.append(path)
        for loaded in loaded_books(path, books):
            visit(loaded)
        visiting.pop()
        order.append(path)

    visit(book)
    return order


def certify(path, staged):
    """Let ACL2 certify the copy of the book `path` in the folder `staged`; return the log."""
    copy = staged / f"{path}.lisp"
    # ACL2 exits normally even when a proof fails; it writes the certificate only on success.
    log = run_acl2([f'(certify-book "{copy.stem}")'], copy.parent, staged)
    return log, copy.with_suffix(".cert").is_file()


def check_missing_certificate(book, loaded, staged):
    """
    The negative test: without the certificate of `loaded`, a book that the book loads,
    ACL2 must refuse to certify the book. Then put the certificate back.
    """
    certificate = staged / f"{loaded}.cert"
    aside = certificate.with_name(certificate.name + ".aside")
    certificate.rename(aside)
    log, certified = certify(book, staged)
    if certified:
        stop(f"ACL2 certified {book} without the certificate of {loaded}:\n{log}")
    # ACL2 may wrap the path over several lines, so compare without white space.
    if re.sub(r"\s", "", str(staged / loaded)) not in re.sub(r"\s", "", log):
        stop(f"ACL2 did not certify {book}, but its log does not name {loaded}:\n{log}")
    aside.rename(certificate)
    print(f"Negative test passed: without the certificate of {loaded}, ACL2 refused the book")


def checksum_of(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()


def ask_acl2(book, theorems, questions):
    """
    Certify copies of the book and of the books that it loads,
    ask the questions, and return the text to save.
    """
    books = installation()[1]
    paths = dependencies(book, books)
    started = time.monotonic()
    with tempfile.TemporaryDirectory() as temporary:
        staged = Path(temporary).resolve() / "books"
        for path in paths:
            (staged / path).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(books / f"{path}.lisp", staged / f"{path}.lisp")
        check_new(book, theorems, staged)
        for path in paths:
            if path == book and len(paths) > 1:
                check_missing_certificate(book, loaded_books(book, books)[0], staged)
            log, certified = certify(path, staged)
            if not certified:
                stop(f"ACL2 did not certify {path}:\n{log}")
        made = sorted(str(cert.relative_to(staged).with_suffix(""))
                      for cert in staged.rglob("*.cert"))
        if made != sorted(paths):
            stop(f"the certificates in the temporary folder are not those of the books: {made}")
        saved_runes = runes.ask(paths, staged, book, theorems)
        copy = staged / f"{book}.lisp"
        output = run_acl2([f'(include-book "{copy.stem}")', '(defpkg "EMPTYPK" nil)',
                           '(in-package "EMPTYPK")'] + questions, copy.parent, staged)
        checksums = {path: checksum_of(staged / f"{path}.lisp") for path in paths}
    print(f"Certified {len(paths)} book(s) in {time.monotonic() - started:.0f} seconds")
    answers = answers_in(output, len(questions))
    saved = (f"; ACL2's answers about the book {book}.\n"
             "; Saved by scripts/extract_book.py; the answers are as ACL2 printed them.\n"
             f"; SHA-256 of {Path(book).name}.lisp: {checksums[book]}\n")
    if len(paths) > 1:
        saved += (f"; The book loads {len(paths) - 1} other books. ACL2 certified copies of them "
                  "and of the book,\n; in this order, with no other certificate; "
                  "the SHA-256 of each source file:\n")
        saved += "".join(f";   {path}.lisp: {checksums[path]}\n" for path in paths)
    saved += "\n"
    for question, answer in zip(questions, answers):
        saved += f"{PROMPT}{question}\n{answer}"
    return saved, saved_runes


def certified_books(saved, book):
    """The books that `acl2-output.txt` says were certified, in order."""
    listed = re.findall(r"^;   (\S+)\.lisp: [0-9a-f]{64}$", saved, re.MULTILINE)
    return listed or [book]


def read_answers(saved, book, questions):
    """The checksum, and the answers as expressions, from the text of `acl2-output.txt`."""
    header, *parts = saved.split(PROMPT)
    pairs = [part.split("\n", 1) for part in parts]
    if f"about the book {book}.\n" not in header or [pair[0] for pair in pairs] != questions:
        stop("acl2-output.txt does not match book.txt; run the script without --from-saved")
    checksum = re.search(r"^; SHA-256 of \S+: ([0-9a-f]{64})$", header, re.MULTILINE)
    if checksum is None:
        stop("acl2-output.txt: there is no SHA-256 of the book")
    return checksum.group(1), [parse(pair[1]) for pair in pairs]


# ---------------------------------- Reading ACL2 text ----------------------------------

TOKEN = re.compile(r"""\s*([()']|"[^"\\]*"|[^\s()'"`,;|#\\]+)""")


def parse(text):
    """One ACL2 expression: a list is a Python list, `'X` is ("quote", X), the rest are strings."""
    tokens, position = [], 0
    text = text.rstrip()
    while position < len(text):
        match = TOKEN.match(text, position)
        if match is None:
            stop(f"cannot read ACL2's answer: {text}")
        tokens.append(match.group(1))
        position = match.end()

    def expression():
        if not tokens:
            stop(f"ACL2's answer is incomplete: {text}")
        token = tokens.pop(0)
        if token == "'":
            return ("quote", expression())
        if token == ")":
            stop(f"unexpected parenthesis in ACL2's answer: {text}")
        if token != "(":
            return token
        items = []
        while tokens and tokens[0] != ")":
            items.append(expression())
        if not tokens:
            stop(f"ACL2's answer is incomplete: {text}")
        tokens.pop(0)
        return items

    result = expression()
    if tokens:
        stop(f"ACL2's answer has more than one expression: {text}")
    return result


def split_symbol(text):
    """The package and the name of a symbol."""
    package, separator, name = text.partition("::") if isinstance(text, str) else ("", "", "")
    if not separator or not name or package not in SYMBOL_BUILDERS:
        stop(f"expected a symbol of the package COMMON-LISP or ACL2, not: {text}")
    if name in MOVED_SYMBOLS:
        stop(f"{text} has a different home package in ACL2 8.7 and in Kestrel's formalization")
    return package, name


# -------------------------------------- Writing Lean --------------------------------------

def read_builtins():
    """Kestrel's abbreviation `call…` for each (package, name, arity) in `Builtin.table`."""
    packages = {builder: package for package, builder in SYMBOL_BUILDERS.items()}
    table = TABLE.read_text().split("def Builtin.table ")[1].split("\n\n")[0]
    entries = re.findall(r'\((\w+) "([^"]+)",\s*(\d+),', table)
    calls = re.findall(r'^def (call\w+) \(([\w ]+) : Term\) : Term :=\n'
                       r'  \.call \((\w+) "([^"]+)"\) \[([\w, ]+)\]$',
                       ABBREVIATIONS.read_text(), re.MULTILINE)
    # Use an abbreviation only if it passes its arguments on unchanged.
    lean_names = {(builder, name, len(formals.split())): lean_name
                  for lean_name, formals, builder, name, arguments in calls
                  if formals.split() == arguments.split(", ")}
    builtins = {}
    for builder, name, arity in entries:
        if (builder, name, int(arity)) not in lean_names:
            stop(f"Kestrel's formalization has no abbreviation for calls of {name}")
        builtins[packages[builder], name, int(arity)] = lean_names[builder, name, int(arity)]
    if not builtins:
        stop(f"no built-in functions found in {TABLE}")
    return builtins


def lean_name(symbol):
    """The name of an ACL2 theorem or function in Lean: `MAKE-LIST-AC` becomes `makeListAc`."""
    name = split_symbol(symbol)[1]
    if not re.fullmatch(r"[A-Z][A-Z0-9]*(-[A-Z0-9]+)*", name):
        stop(f"do not know how to write the name {symbol} in Lean")
    first, *others = name.lower().split("-")
    return first + "".join(word.capitalize() for word in others)


def call_name(symbol):
    name = lean_name(symbol)
    return "call" + name[0].upper() + name[1:]


def variable(symbol):
    package, name = split_symbol(symbol)
    if package == "COMMON-LISP" and name in ("T", "NIL"):
        stop(f"{symbol} is not a variable (ACL2 also answers NIL for a name it does not know)")
    if package == "ACL2":
        return ["varName", f'"{name}"']
    return [".var", ["lispSym", f'"{name}"']]


def to_lean(term, functions, variables=None):
    """
    The Lean form of an ACL2 term, as nested lists of words.
    `functions` gives the Lean name of each function, by package, name and arity.
    If `variables` is given, the term may use no others.
    """
    if isinstance(term, str):
        if variables is not None and term not in variables:
            stop(f"{term} is not one of the formals")
        return variable(term)
    if isinstance(term, tuple):
        value = term[1]
        constants = {"0": "constZero", "1": "constOne",
                     "COMMON-LISP::T": "symT", "COMMON-LISP::NIL": "constNil"}
        if isinstance(value, str) and value in constants:
            return constants[value]
        if isinstance(value, str) and re.fullmatch(r"-?[1-9][0-9]*", value):
            return ["Term.int", f"({value})" if value.startswith("-") else value]
        stop(f"cannot translate the quoted value {value}: not an integer, T or NIL")
    if not term or not isinstance(term[0], str):
        stop(f"cannot translate {term}: not a call of a named function")
    package, name = split_symbol(term[0])
    arguments = term[1:]
    if (package, name, len(arguments)) not in functions:
        stop(f"{term[0]} with {len(arguments)} argument(s) is neither built in "
             "nor in the book's list of definitions")
    return ([functions[package, name, len(arguments)]]
            + [to_lean(argument, functions, variables) for argument in arguments])


def show(expression, indent, nested=False):
    """Nested lists of words as Lean text, with one argument per line if it is too long."""
    if isinstance(expression, str):
        return expression
    opening, closing = ("(", ")") if nested else ("", "")
    line = opening + " ".join(show(part, 0, True) for part in expression) + closing
    # Leave room for closing parentheses.
    if "\n" not in line and indent + len(line) <= WIDTH - 10:
        return line
    start = indent + len(opening) + len(expression[0]) + 1
    arguments = [show(part, start, True) for part in expression[1:]]
    return opening + expression[0] + " " + ("\n" + " " * start).join(arguments) + closing


RULE = "-" * 80


def write_lean(namespace, book, theorems, definitions, checksum, answers, derived=()):
    """The text of `Formulas.lean`."""
    functions = read_builtins()
    version, *answers = answers
    formulas, answers = answers[:len(theorems)], answers[len(theorems):]
    details = [answers[3 * i:3 * i + 3] for i in range(len(definitions))]

    calls = []
    for symbol, (mode, formals, _) in zip(definitions, details):
        if mode not in (":COMMON-LISP-COMPLIANT", ":IDEAL"):
            stop(f"{symbol} is not a function in logic mode (its class is {mode})")
        if formals == "COMMON-LISP::NIL":
            stop(f"{symbol} has no formals, which this script does not support")
        package, name = split_symbol(symbol)
        arity = len(formals)
        if any(key[:2] == (package, name) for key in functions):
            stop(f"{symbol} is built into the model, so it must not be in book.txt")
        functions[package, name, arity] = call_name(symbol)
        names = [f"t{i + 1}" for i in range(arity)] if arity > 1 else ["t"]
        calls.append(f"/-- A call of `{name}`. -/\n"
                     f"def {call_name(symbol)} ({' '.join(names)} : Term) : Term :=\n"
                     f"  .call ({SYMBOL_BUILDERS[package]} \"{name}\") [{', '.join(names)}]\n")

    equations = []
    for symbol, (_, formals, body) in zip(definitions, details):
        call = to_lean([symbol] + formals, functions)
        equation = [".eq", call, to_lean(body, functions, formals)]
        equations.append(f"/-- The definition of `{split_symbol(symbol)[1]}`. -/\n"
                         f"def {lean_name(symbol)}Def : Formula :=\n  {show(equation, 2)}\n")
    names = ", ".join(lean_name(symbol) + "Def" for symbol in definitions)

    claims = []
    for symbol, formula in zip(theorems, formulas):
        name, shown = lean_name(symbol), split_symbol(symbol)[1]
        claim = f"""/--
**Trusted, not proved in Lean.**
What we trust is exactly this: in Kestrel's proof system,
the formula of `{shown}` is provable from the definitions in `Φ`
(and from the built-in axioms, which the proof system always has).
The evidence is that ACL2 certified the book; Lean does not check it.
-/
axiom isTheorem_{name} : IsTheorem Φ {name}Formula
"""
        if symbol in derived:
            claim = f"""-- Derived, not assumed (D58): `isTheorem_{name}` is a theorem, proved in
-- `Derivations/{name[0].upper() + name[1:]}.lean` from ACL2's trace of its proof.
"""
        claims.append(f"""/-- The theorem `{shown}`, as a term. -/
def {name} : Term :=
  {show(to_lean(formula, functions), 2)}

/-- The theorem `{shown}`, as a formula: the term is not `NIL`. -/
def {name}Formula : Formula :=
  .neq {name} constNil

{claim}""")

    sections = "\n".join
    return f"""/-
Copyright (C) 2026 Beneficial AI Foundation
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
-/

{RULE}

import ACL2LogicalSemantics.Logic

{RULE}

/-!
# Formulas of the Book `{book}`

GENERATED by `scripts/extract_book.py` from `book.txt` and `acl2-output.txt`,
in this folder. Do not edit it: change `book.txt`, and run the script again.

- The answers come from {version.strip('"')}.
- The SHA-256 of the book's source file is
  `{checksum}`.
-/

{RULE}

namespace {namespace}

open ACL2.Logic

{RULE}

/-!
## Calls of the Functions That Are Not Built In
-/

{sections(calls)}
{RULE}

/-!
## The Definitions
-/

{sections(equations)}
/-- The context `Φ`: the definitions that the theorems may use. -/
def Φ : Finset Formula :=
  {{{names}}}

{RULE}

/-!
## The Theorems
-/

{sections(claims)}
{RULE}

end {namespace}
"""


def main():
    parser = argparse.ArgumentParser(description="Extract an ACL2 book as Lean formulas.")
    parser.add_argument("folder", type=Path, help="the folder of the book, with its book.txt")
    parser.add_argument("--from-saved", action="store_true",
                        help="do not run ACL2: check acl2-runes.txt, and write Formulas.lean "
                             "from the saved acl2-output.txt")
    options = parser.parse_args()
    folder = options.folder.resolve()
    if ROOT / "ACL2Books" not in folder.parents:
        stop("the folder must be inside ACL2Books/")
    book, theorems, definitions = read_book_file(folder)
    questions = questions_for(theorems, definitions)
    output_file, runes_file = folder / "acl2-output.txt", folder / "acl2-runes.txt"
    if options.from_saved:
        saved, saved_runes = output_file.read_text(), runes_file.read_text()
        runes.check_saved(saved_runes, certified_books(saved, book), book, theorems)
    else:
        saved, saved_runes = ask_acl2(book, theorems, questions)
    checksum, answers = read_answers(saved, book, questions)
    namespace = ".".join(("ACL2.Books",) + folder.relative_to(ROOT / "ACL2Books").parts)
    lean = write_lean(namespace, book, theorems, definitions, checksum, answers,
                      derived_theorems(folder))
    # Write only now, so that nothing changes if something went wrong above.
    if not options.from_saved:
        output_file.write_text(saved)
        runes_file.write_text(saved_runes)
    (folder / "Formulas.lean").write_text(lean)
    print(f"Wrote {folder.relative_to(ROOT)}/Formulas.lean")


if __name__ == "__main__":
    main()
