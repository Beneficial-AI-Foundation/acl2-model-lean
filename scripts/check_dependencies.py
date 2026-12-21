#!/usr/bin/env python3
# Copyright (C) 2026 Beneficial AI Foundation
# License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
"""
Sort what each of ACL2's proofs used into three classes, and say which theorems have no
reported opaque dependencies (D57). Report only: it changes no Lean file.

    python3 scripts/check_dependencies.py ACL2Books/ListsLight/EvensAndOdds ...

For each book folder, it reads `acl2-runes.txt` (written by `extract_book.py`) and the
book's `Formulas.lean`, and writes `dependencies.txt`. It does not run ACL2, but it runs
Lean once, so `lake build` must have built the books.

Each rune or hint event of each proof in the closure falls into one class:

1. **exact match:** its formula, translated as `extract_book.py` translates formulas, is
   equal as a Lean value to a built-in axiom of Kestrel's, to a formula of the book's `Φ`,
   or to an imported theorem. A theorem of a loaded book that is not imported yet is a
   *helper*: it will be an exact match once it is imported, by the same rule.
2. **named ACL2 fact:** a fact with a formula that ACL2 gives, which is none of the above:
   a theorem or axiom of ACL2's own source, a type prescription, the measure facts behind
   an induction, or a definition whose formula differs from `Φ` and from Kestrel's.
3. **opaque step:** something ACL2 does not name: its reasoning about types (the "fake"
   runes), linear arithmetic, evaluation on constants, and tau.

A theorem has *no reported opaque dependencies* when its proof has no step of class 3,
and the same holds for every theorem of the closure that the proof used. This is only
about what ACL2 reports. Every proof also uses reasoning that ACL2 never reports, such as
propositional simplification: it is not counted here, and `docs/IMPORTS.md` says so.
"""

import re
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import extract_book as E  # noqa: E402
import runes  # noqa: E402

ROOT = E.ROOT
AXIOMS = ROOT / ".lake/packages/acl2/ACL2LogicalSemantics/Logic/Axioms.lean"


def stop(message):
    sys.exit(f"check_dependencies.py: {message}")


# --------------------------------- Translation ---------------------------------

class Symbols:
    """The symbols of all the formulas, each defined once in the Lean file."""

    def __init__(self):
        self.names = {}

    def lean(self, symbol):
        package, _, name = symbol.partition("::")
        if package not in E.SYMBOL_BUILDERS or not name or not name.isascii() or '"' in name:
            raise Untranslatable(f"the symbol {symbol}")
        if symbol not in self.names:
            self.names[symbol] = f"s{len(self.names)}"
        return self.names[symbol]

    def definitions(self):
        return "".join(f'def {lean} : Symbol := {E.SYMBOL_BUILDERS[symbol.split("::")[0]]} '
                       f'"{symbol.split("::")[1]}"\n' for symbol, lean in self.names.items())


class Untranslatable(Exception):
    pass


def term(expression, symbols):
    """
    A Lean term for an ACL2 term. Calls are written with `.call`, not with Kestrel's
    abbreviations; the comparison is of values, so this makes no difference. Variables and
    quoted constants are translated as `extract_book.to_lean` translates them.
    """
    if isinstance(expression, str):
        if expression in ("COMMON-LISP::T", "COMMON-LISP::NIL"):
            raise Untranslatable(f"the variable {expression}")
        return f"(.var {symbols.lean(expression)})"
    if isinstance(expression, tuple):
        value = expression[1]
        constants = {"0": "constZero", "1": "constOne",
                     "COMMON-LISP::T": "symT", "COMMON-LISP::NIL": "constNil"}
        if isinstance(value, str) and value in constants:
            return constants[value]
        if isinstance(value, str) and re.fullmatch(r"-?[1-9][0-9]*", value):
            return f"(Term.int ({value}))"
        raise Untranslatable(f"the quoted value {runes.show(value)}")
    if not expression or not isinstance(expression[0], str):
        raise Untranslatable(f"{runes.show(expression)}")
    arguments = ", ".join(term(argument, symbols) for argument in expression[1:])
    return f"(.call {symbols.lean(expression[0])} [{arguments}])"


def formula(expression, as_definition, symbols):
    """
    The formula that an ACL2 formula stands for. A definition `(EQUAL (F X) BODY)` is the
    equation `.eq`, as in the `Φ` that `extract_book.py` writes; any other formula `P`
    stands for `P ≠ NIL`, as a theorem and a built-in term axiom of Kestrel's do.
    """
    if (as_definition and isinstance(expression, list) and len(expression) == 3
            and expression[0] == "COMMON-LISP::EQUAL"):
        return f"(.eq {term(expression[1], symbols)} {term(expression[2], symbols)})"
    return f"(.neq {term(expression, symbols)} constNil)"


# ------------------------------------ Books ------------------------------------

class Book:
    def __init__(self, folder):
        self.folder = folder.resolve()
        self.book, self.theorems, _ = E.read_book_file(self.folder)
        saved = (self.folder / "acl2-output.txt").read_text()
        text = (self.folder / "acl2-runes.txt").read_text()
        pairs = runes.check_saved(text, E.certified_books(saved, self.book),
                                  self.book, self.theorems)
        self.answers = dict(pairs)
        self.namespace = ".".join(("ACL2.Books",) + self.folder.relative_to(
            ROOT / "ACL2Books").parts)
        self.module = ".".join(("ACL2Books",) + self.folder.relative_to(
            ROOT / "ACL2Books").parts + ("Formulas",))
        lean = (self.folder / "Formulas.lean").read_text()
        phi = re.search(r"^def Φ : Finset Formula :=\n\s*\{([^}]*)\}", lean, re.MULTILINE)
        if phi is None:
            stop(f"no Φ in {self.folder}/Formulas.lean")
        self.phi = [f"{self.namespace}.{name.strip()}" for name in phi.group(1).split(",")]
        self.imported = {theorem: f"{self.namespace}.{E.lean_name(theorem)}Formula"
                         for theorem in self.theorems}
        # The closure, in event order, from the questions of the saved file.
        self.events = [runes.event_key(question) for question, _ in pairs
                       if question.startswith("(ACL2::ASSOC-EQ '")]
        self.closure = {name: path for path, name in self.events}

    def data(self, event):
        return self.answers[runes.event_question(*event)]

    def origin(self, name):
        return self.answers.get(runes.origin_question(name))

    def dependency_formula(self, dependency):
        return self.answers.get(runes.dependency_formula_question(dependency))


def kestrel_axioms():
    """The names of Kestrel's built-in axioms, from the two sets in `Axioms.lean`."""
    text = AXIOMS.read_text()
    found = {}
    for kind, name in (("Formula", "formulaAxioms"), ("Term", "termAxioms")):
        body = re.search(rf"^def {name} : Finset {kind} :=\n\s*\{{([^}}]*)\}}", text,
                         re.MULTILINE)
        if body is None:
            stop(f"cannot find {name} in {AXIOMS}")
        found[kind] = [axiom.strip() for axiom in body.group(1).split(",")]
    return found


# ------------------------------------ Lean ------------------------------------

def compare_in_lean(books, candidates):
    """
    For each candidate (identifier, Lean formula, book), the names of the Kestrel axioms,
    `Φ` formulas of that book and imported theorems whose formula is the same value.
    """
    axioms = kestrel_axioms()
    imports = "".join(f"import {book.module}\n" for book in books)
    known = [(f"Kestrel's {name}", name) for name in axioms["Formula"]]
    known += [(f"Kestrel's {name}", f"(.neq {name} constNil)") for name in axioms["Term"]]
    for book in books:
        known += [(f"imported {acl2}", lean) for acl2, lean in book.imported.items()]
    phis = {book.namespace: book.phi for book in books}
    lines = [imports, "open ACL2.Logic\n", candidates.symbols.definitions()]
    lines.append("def known : List (String × Formula) := [\n  "
                 + ",\n  ".join(f'("{label}", {lean})' for label, lean in known) + "]\n")
    for index, (namespace, names) in enumerate(phis.items()):
        lines.append(f"def phi{index} : List (String × Formula) := [\n  "
                     + ",\n  ".join(f'("Φ {name.split(".")[-1]}", {name})' for name in names)
                     + "]\n")
    entries = []
    for identifier, lean, book in candidates.items:
        phi = list(phis).index(book.namespace)
        entries.append(f'("{identifier}", phi{phi}, {lean})')
    lines.append("def candidates : List (String × List (String × Formula) × Formula) := [\n  "
                 + ",\n  ".join(entries) + "]\n")
    lines.append("""
#eval do
  for (identifier, phi, φ) in candidates do
    let same := ((known ++ phi).filter (fun (entry : String × Formula) => entry.2 == φ)).map
      (fun (entry : String × Formula) => entry.1)
    IO.println s!"MATCH {identifier} {"|".intercalate same}"
""")
    with tempfile.TemporaryDirectory() as temporary:
        source = Path(temporary) / "Compare.lean"
        source.write_text("\n".join(lines))
        result = subprocess.run(["lake", "env", "lean", str(source)], cwd=ROOT,
                                capture_output=True, text=True)
    if result.returncode != 0:
        stop(f"Lean could not compare the formulas:\n{result.stdout}{result.stderr}")
    matches = {}
    for line in result.stdout.splitlines():
        found = re.fullmatch(r"MATCH (\S+) ?(.*)", line)
        if found:
            matches[found.group(1)] = [m for m in found.group(2).split("|") if m]
    if len(matches) != len(candidates.items):
        stop("Lean did not answer for every formula")
    return matches


class Candidates:
    def __init__(self):
        self.symbols = Symbols()
        self.items = []

    def add(self, expression, as_definition, book):
        """An identifier for the formula, or the reason it cannot be translated."""
        try:
            lean = formula(expression, as_definition, self.symbols)
        except Untranslatable as reason:
            return None, f"its formula cannot be translated yet: {reason}"
        identifier = f"c{len(self.items)}"
        self.items.append((identifier, lean, book))
        return identifier, None


# -------------------------------- Classification --------------------------------

def classify(books):
    candidates = Candidates()
    plans = []
    for book in books:
        for event in book.events:
            name = event[1]
            identifier, reason = candidates.add(book.answers[runes.formula_question(name)],
                                                False, book)
            plans.append(("event", book, event, identifier, reason))
            for dependency in runes.dependencies_of(book.data(event)):
                if runes.is_fake(dependency) or dependency[0] == ":EXECUTABLE-COUNTERPART":
                    plans.append(("dependency", book, event, dependency, None, None))
                    continue
                expression = book.dependency_formula(dependency)
                if expression in (None, "COMMON-LISP::NIL"):
                    plans.append(("dependency", book, event, dependency, None,
                                  "ACL2 gives no formula for it"))
                    continue
                identifier, reason = candidates.add(
                    expression, dependency[0] == ":DEFINITION", book)
                plans.append(("dependency", book, event, dependency, identifier, reason))
    matches = compare_in_lean(books, candidates)
    results = {}
    for plan in plans:
        if plan[0] == "event":
            _, book, event, identifier, reason = plan
            entry = results.setdefault((book.folder, event), {"deps": []})
            if event[1] in book.imported:
                expected = f"imported {event[1]}"
                if identifier is None or expected not in matches[identifier]:
                    stop(f"the translation of {event[1]} differs from its formula in "
                         f"{book.folder}/Formulas.lean")
            continue
        _, book, event, dependency, identifier, reason = plan
        found = matches.get(identifier, []) if identifier else []
        results[(book.folder, event)]["deps"].append(
            (dependency,) + sort_dependency(book, event, dependency, found, reason))
    return results


def sort_dependency(book, event, dependency, found, reason):
    """The class of a dependency, a short label, and the theorem of the closure it uses."""
    kind, name = dependency
    if runes.is_fake(dependency):
        label = {":FAKE-RUNE-FOR-TYPE-SET": "ACL2's reasoning about types",
                 ":FAKE-RUNE-FOR-LINEAR": "linear arithmetic",
                 ":FAKE-RUNE-FOR-LINEAR-EQUALITIES": "linear arithmetic"}.get(kind, kind)
        return 3, label, None
    if kind == ":EXECUTABLE-COUNTERPART":
        if name == "ACL2::TAU-SYSTEM":
            return 3, "tau", None
        return 3, "evaluation on constants", None
    origin = book.origin(name) or ["?", "?", "?"]
    predefined, _, introduced = origin
    used = name if name in book.closure and introduced == "ACL2::DEFTHM" and \
        predefined == "COMMON-LISP::NIL" else None
    kestrel = [match for match in found if match.startswith("Kestrel's")]
    own = [match for match in found if match.startswith("Φ")]
    imported = [match for match in found if match.startswith("imported")]
    if kestrel:
        return 1, kestrel[0], used
    if own:
        return 1, own[0], used
    if imported:
        return 1, imported[0], used
    if used is not None:
        return 1, f"helper from {book.closure[name]}, to import", used
    note = f"; {reason}" if reason else ""
    if predefined != "COMMON-LISP::T" and introduced == "ACL2::DEFAXIOM":
        return 3, "an axiom of a book" + note, None
    if kind == ":INDUCTION":
        return 2, "induction measure facts" + note, None
    if kind == ":TYPE-PRESCRIPTION" and introduced != "ACL2::DEFTHM":
        return 2, "type prescription" + note, None
    if kind == ":DEFINITION":
        return 2, "definition, differs from Φ and Kestrel's" + note, None
    if predefined == "COMMON-LISP::T":
        what = "axiom" if introduced == "ACL2::DEFAXIOM" else "theorem"
        return 2, f"ACL2 source {what}, no exact Kestrel match" + note, None
    return 3, f"not recognized (origin {origin})" + note, None


# ---------------------------------- The report ----------------------------------

def no_opaque(results, key, book_of, memo):
    """Whether an event has no reported opaque dependencies; the class-3 steps it has."""
    if key in memo:
        return memo[key]
    blocking = []
    for dependency, level, label, used in results[key]["deps"]:
        if level == 3:
            blocking.append(f"{label} {runes.show(dependency)}")
    through = []
    for dependency, level, label, used in results[key]["deps"]:
        if used is not None:
            helper = (key[0], (book_of[key[0]].closure[used], used))
            if not no_opaque(results, helper, book_of, memo)[0]:
                through.append(used)
    memo[key] = (not blocking and not through, blocking, through)
    return memo[key]


def short(name):
    return name.split("::")[1]


def write_report(book, results, book_of, memo):
    lines = [f"# Dependencies of the proofs of {book.book}",
             "",
             "GENERATED by `scripts/check_dependencies.py` from `acl2-runes.txt` and",
             "`Formulas.lean`. Do not edit it. The classes are explained in that script, and",
             "in D57 of `docs/DECISIONS.md`.",
             "",
             "Class 1: exact match (helper: a theorem of a loaded book, not imported yet).",
             "Class 2: named ACL2 fact. Class 3: opaque step.",
             "A theorem has no reported opaque dependencies when neither its proof nor the",
             "proof of a helper it used has a step of class 3. This is only about what ACL2",
             "reports: reasoning it never reports, such as propositional simplification, is",
             "not counted.",
             ""]
    rows, totals = [], {}
    for event in book.events:
        key = (book.folder, event)
        deps = results[key]["deps"]
        counts = [sum(1 for d in deps if d[1] == 1 and "helper" not in d[2]),
                  sum(1 for d in deps if d[1] == 1 and "helper" in d[2]),
                  sum(1 for d in deps if d[1] == 2), sum(1 for d in deps if d[1] == 3)]
        path = no_opaque(results, key, book_of, memo)[0]
        role = "imported" if event[1] in book.imported else f"helper, {event[0]}"
        rows.append((short(event[1]), role, counts, path))
        group = "imported" if event[1] in book.imported else "helpers"
        total = totals.setdefault(group, [0, 0, 0, 0, 0, 0])
        for index, count in enumerate(counts):
            total[index] += count
        total[4] += 1
        total[5] += path
    lines += ["## Counts", "",
              "| Theorems | How many | Class 1 | Helpers | Class 2 | Class 3 "
              "| No reported opaque dependencies |",
              "| --- | --- | --- | --- | --- | --- | --- |"]
    for group in ("imported", "helpers"):
        if group in totals:
            total = totals[group]
            lines.append(f"| {group} | {total[4]} | {total[0]} | {total[1]} | {total[2]} "
                         f"| {total[3]} | {total[5]} |")
    lines += ["", "Each class counts the runes and hint events of the proofs.", "",
              "## Per theorem", "",
              "| Theorem | Role | Class 1 | Helpers | Class 2 | Class 3 "
              "| No reported opaque dependencies |",
              "| --- | --- | --- | --- | --- | --- | --- |"]
    for name, role, counts, path in rows:
        lines.append(f"| `{name}` | {role} | " + " | ".join(map(str, counts))
                     + f" | {'yes' if path else 'no'} |")
    lines += ["", "## Each dependency", ""]
    for event in book.events:
        key = (book.folder, event)
        path, blocking, through = no_opaque(results, key, book_of, memo)
        lines.append(f"### `{short(event[1])}`")
        lines.append("")
        if path:
            lines.append("No reported opaque dependencies.")
        else:
            reasons = []
            if blocking:
                reasons.append(f"{len(blocking)} step(s) of class 3 in its own proof")
            if through:
                reasons.append("helpers with reported opaque dependencies: "
                               + ", ".join(f"`{short(name)}`" for name in through))
            lines.append("Reported opaque dependencies: " + "; ".join(reasons) + ".")
        lines.append("")
        for dependency, level, label, used in results[key]["deps"]:
            lines.append(f"- {level} `{runes.show(dependency)}`: {label}")
        lines.append("")
    (book.folder / "dependencies.txt").write_text("\n".join(lines))


def main():
    folders = [Path(argument) for argument in sys.argv[1:]]
    if not folders:
        stop("give the folders of the books")
    books = [Book(folder) for folder in folders]
    results = classify(books)
    book_of = {book.folder: book for book in books}
    memo = {}
    for book in books:
        write_report(book, results, book_of, memo)
        print(f"Wrote {book.folder.relative_to(ROOT)}/dependencies.txt")


if __name__ == "__main__":
    main()
