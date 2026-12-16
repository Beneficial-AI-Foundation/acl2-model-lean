#!/usr/bin/env python3
# Copyright (C) 2026 Beneficial AI Foundation
# License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
"""
Extract theorems and definitions from an ACL2 book, as Lean formulas.

    python3 scripts/extract_book.py ACL2Books/ListsLight/MakeListAc
    python3 scripts/extract_book.py --from-saved ACL2Books/ListsLight/MakeListAc

The folder has a file `book.txt`, which says what to extract. The script:

1. checks that ACL2 does not know the theorems before it loads the book,
   copies the book to a temporary folder, and lets ACL2 certify it there;
2. asks ACL2 for the theorems and definitions, and saves the answers,
   as ACL2 prints them, in `acl2-output.txt`;
3. writes `Formulas.lean` from `book.txt` and `acl2-output.txt`.

With `--from-saved`, it only does step 3, which does not need ACL2.

Step 1 copies one file, so it is enough only for a book that needs no other books.
ACL2's folder of books is `$ACL2_SYSTEM_BOOKS` if it is set,
and otherwise the one that comes with the Homebrew installation.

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

def run_acl2(commands, folder):
    """Give the commands to ACL2, one per line, and return all that it prints."""
    environment = dict(os.environ, ACL2_CUSTOMIZATION="NONE")
    result = subprocess.run(["acl2"], input="\n".join(commands) + "\n", cwd=folder,
                            env=environment, capture_output=True, text=True)
    return result.stdout + result.stderr


def books_folder():
    if "ACL2_SYSTEM_BOOKS" in os.environ:
        return Path(os.environ["ACL2_SYSTEM_BOOKS"])
    return Path(shutil.which("acl2")).resolve().parent.parent / "libexec/books"


def answers_in(output, count):
    """What ACL2 printed after each of the `count` questions asked from the empty package."""
    # Before the first prompt come the preparations; after the last one, "Bye.".
    answers = output.split(PROMPT)[1:-1]
    if len(answers) != count:
        stop(f"expected {count} answers from ACL2, not {len(answers)}:\n{output}")
    return answers


def check_new(book, theorems, folder):
    """
    Stop if ACL2 knows one of the theorems without the book: then it is not from the book.
    The definitions are not checked, since they may come from ACL2 itself.
    """
    questions = questions_for(theorems, [])[1:]
    output = run_acl2(['(defpkg "EMPTYPK" nil)', '(in-package "EMPTYPK")'] + questions, folder)
    for name, answer in zip(theorems, answers_in(output, len(questions))):
        # ACL2 answers NIL for a name that it does not know.
        if answer.strip() != "COMMON-LISP::NIL":
            stop(f"{name} is not from the book {book}: ACL2 already knows it without the book")


def ask_acl2(book, theorems, questions):
    """Certify a copy of the book, ask the questions, and return the text to save."""
    if shutil.which("acl2") is None:
        stop("acl2 is not installed")
    source = books_folder() / f"{book}.lisp"
    if not source.is_file():
        stop(f"there is no book {source}")
    name = source.stem
    with tempfile.TemporaryDirectory() as temporary:
        copy = Path(temporary) / source.name
        shutil.copyfile(source, copy)
        check_new(book, theorems, temporary)
        checksum = hashlib.sha256(copy.read_bytes()).hexdigest()
        # ACL2 exits normally even when a proof fails; it writes the certificate only on success.
        log = run_acl2([f'(certify-book "{name}")'], temporary)
        if not copy.with_suffix(".cert").is_file():
            stop(f"ACL2 did not certify the book:\n{log}")
        output = run_acl2([f'(include-book "{name}")', '(defpkg "EMPTYPK" nil)',
                           '(in-package "EMPTYPK")'] + questions, temporary)
    answers = answers_in(output, len(questions))
    saved = (f"; ACL2's answers about the book {book}.\n"
             "; Saved by scripts/extract_book.py; the answers are as ACL2 printed them.\n"
             f"; SHA-256 of {source.name}: {checksum}\n\n")
    for question, answer in zip(questions, answers):
        saved += f"{PROMPT}{question}\n{answer}"
    return saved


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


def write_lean(namespace, book, theorems, definitions, checksum, answers):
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
        claims.append(f"""/-- The theorem `{shown}`, as a term. -/
def {name} : Term :=
  {show(to_lean(formula, functions), 2)}

/-- The theorem `{shown}`, as a formula: the term is not `NIL`. -/
def {name}Formula : Formula :=
  .neq {name} constNil

/--
**Trusted, not proved in Lean.**
What we trust is exactly this: in Kestrel's proof system,
the formula of `{shown}` is provable from the definitions in `Φ`
(and from the built-in axioms, which the proof system always has).
The evidence is that ACL2 certified the book; Lean does not check it.
-/
axiom isTheorem_{name} : IsTheorem Φ {name}Formula
""")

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
                        help="only write Formulas.lean, from the saved acl2-output.txt")
    options = parser.parse_args()
    folder = options.folder.resolve()
    if ROOT / "ACL2Books" not in folder.parents:
        stop("the folder must be inside ACL2Books/")
    book, theorems, definitions = read_book_file(folder)
    questions = questions_for(theorems, definitions)
    output_file = folder / "acl2-output.txt"
    saved = output_file.read_text() if options.from_saved else ask_acl2(book, theorems, questions)
    checksum, answers = read_answers(saved, book, questions)
    namespace = ".".join(("ACL2.Books",) + folder.relative_to(ROOT / "ACL2Books").parts)
    lean = write_lean(namespace, book, theorems, definitions, checksum, answers)
    # Write only now, so that nothing changes if something went wrong above.
    if not options.from_saved:
        output_file.write_text(saved)
    (folder / "Formulas.lean").write_text(lean)
    print(f"Wrote {folder.relative_to(ROOT)}/Formulas.lean")


if __name__ == "__main__":
    main()
