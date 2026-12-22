#!/usr/bin/env python3
# Copyright (C) 2026 Beneficial AI Foundation
# License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
"""
Rebuild, from ACL2's trace of a proof, a derivation in Kestrel's proof system (D58).

    python3 scripts/derive_proof.py ACL2Books/ListsLight/EvensAndOdds

For each theorem that the folder's `book.txt` marks `derived`, it reads:

- `acl2-trace-<theorem>.sexp`: the transformations of ACL2's proof, as
  `scripts/trace_proof.lisp` wrote them;
- `acl2-runes.txt`: the formula of each rule, as ACL2 states it;
- `dependencies.txt`: which rules are built-in axioms of Kestrel's;

and writes `Derivations/<Theorem>.lean`. It does not run ACL2 or Lean.

The script only proposes; Lean checks. It replays each rewrite of the proof, innermost
first, as ACL2's trace reports it, and for each step writes one `have`: the rule, the
substitution and the premises. Lean's kernel checks every `have` with Kestrel's own rules,
through the lemmas of `ACL2Model/Derivation.lean`.

What the proof used that is not a built-in axiom of Kestrel's (a definition, a rule, an
evaluation on constants) becomes a premise, in a context of its own: its formula is the one
ACL2 states. `Theorems.lean` proves each premise true in the model.

The script never guesses: it stops on any step of a shape it does not handle (see
`Unsupported` below, and `docs/IMPORTS.md`).
"""

import re
import sys
import textwrap
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_dependencies  # noqa: E402
import extract_book as E  # noqa: E402
import runes  # noqa: E402

ROOT = E.ROOT
WIDTH = E.WIDTH
NIL, T = ("quote", "COMMON-LISP::NIL"), ("quote", "COMMON-LISP::T")
IF, NOT, EQUAL = "COMMON-LISP::IF", "COMMON-LISP::NOT", "COMMON-LISP::EQUAL"
IMPLIES = "ACL2::IMPLIES"
RULE = E.RULE


def stop(message):
    sys.exit(f"derive_proof.py: {message}")


class Unsupported(Exception):
    """A step of a shape that the script does not handle yet."""


# ------------------------------------ Reading ------------------------------------

def unquote(x):
    """(QUOTE v) as the importer's ("quote", v)."""
    if isinstance(x, list):
        if len(x) == 2 and x[0] == "COMMON-LISP::QUOTE":
            return ("quote", x[1])
        return [unquote(y) for y in x]
    return x


def read_trace(path):
    """The trace: one expression per line, with symbols written PKG:NAME or PKG::NAME."""
    records = []
    for line in path.read_text().splitlines():
        line = re.sub(r"(?<![:\w])([A-Z][A-Z0-9-]*):(?!:)", r"\1::", line)
        records.append(unquote(E.parse(line)))
    return records


def tree(records):
    """BEGIN/END records as nested nodes; the other records are events of the nodes."""
    root = {"fn": "ROOT", "children": [], "events": []}
    stack = [root]
    for r in records:
        if r[0] == ":BEGIN":
            node = {"fn": r[1], "begin": r[2:], "children": [], "events": []}
            stack[-1]["children"].append(node)
            stack.append(node)
        elif r[0] == ":END":
            node = stack.pop()
            if node["fn"] != r[1]:
                stop(f"the trace is unbalanced at {show(r)}")
            node["end"] = r[2:]
        else:
            for node in stack[1:]:
                node["events"].append(r)
    if len(stack) != 1:
        stop("the trace ends inside a call")
    return root


def rule_formulas(path):
    """The formula of each rune and theorem, from the answers in `acl2-runes.txt`."""
    formulas = {}
    for question, answer in runes.read_saved(path.read_text())[1]:
        found = re.match(r"\(ACL2::COROLLARY '(\(.*\)) \(ACL2::W ACL2::STATE\)\)$", question)
        if found:
            formulas[runes.show(E.parse(found.group(1)))] = answer
        found = re.match(r"\(ACL2::FORMULA '(\S+) .*\)$", question)
        if found:
            formulas["FORMULA " + found.group(1)] = answer
    return formulas


def kestrel_rules(path, theorem):
    """The runes of a proof that `dependencies.txt` matches to a Kestrel axiom, by name."""
    text = path.read_text()
    section = text.split(f"### `{E.split_symbol(theorem)[1]}`\n", 1)
    if len(section) != 2:
        stop(f"{path.name} has no section for {theorem}")
    found = {}
    for rune, axiom in re.findall(r"^- 1 `(.*)`: Kestrel's (\w+)$",
                                  section[1].split("\n### ")[0], re.MULTILINE):
        found[rune] = axiom
    return found


def lean_calls(folder):
    """The Lean function of each call that the book's `Formulas.lean` defines."""
    found = {}
    text = (folder / "Formulas.lean").read_text()
    for name, formals, builder, symbol in re.findall(
            r'^def (call\w+) \(([\w ]+) : Term\) : Term :=\n  \.call \((\w+) "([^"]+)"\)',
            text, re.MULTILINE):
        package = {v: k for k, v in E.SYMBOL_BUILDERS.items()}[builder]
        found[package, symbol, len(formals.split())] = name
    return found


def show(x):
    """An expression as ACL2 text, without package prefixes."""
    if isinstance(x, tuple):
        return "'" + show(x[1])
    if isinstance(x, list):
        return "(" + " ".join(show(y) for y in x) + ")"
    return x.replace("COMMON-LISP::", "").replace("ACL2::", "")


def keyword(values, key):
    return values[values.index(key) + 1]


def aslist(x):
    """ACL2 prints the empty list as NIL."""
    return [] if x == "COMMON-LISP::NIL" else x


def evaluations(node):
    """The evaluations on constants below a node, as equations (f 'a …) = 'v."""
    found = []
    for e in node["events"]:
        if e[0] == ":EVAL" and e[4] == "COMMON-LISP::NIL":
            found.append(("rune (:EXECUTABLE-COUNTERPART " + show(e[1]) + ")",
                          [e[1]] + [("quote", a) for a in aslist(e[2])], ("quote", e[6])))
        if e[0] == ":SILENT-EVAL":
            found.append(("no rune: ACL2 recorded none", [e[1]] + e[2], e[4]))
    return found


def rules_of(node, formulas):
    """The rules that ACL2 cited for one transformation: (rune, hyps, lhs, rhs, is_def)."""
    rules = []
    for rune in aslist(keyword(node["end"], ":RUNES")):
        if rune[0] in (":EXECUTABLE-COUNTERPART", ":TYPE-PRESCRIPTION"):
            continue
        text = runes.show(rune)
        if text not in formulas:
            raise Unsupported(f"no saved formula for {text}")
        f = formulas[text]
        hyps, body = ([f[1]], f[2]) if f[0] == IMPLIES else ([], f)
        if body[0] != EQUAL:
            raise Unsupported(f"{text} is not an equation")
        rules.append((text, hyps, body[1], body[2], rune[0] == ":DEFINITION"))
    return rules


def type_facts(node, formulas):
    """
    The type prescriptions that ACL2 cited, as (rune, p, value): the formula is `p`
    (value True: `p` is not NIL) or `(NOT p)` (value False: `p` is NIL). Others are left
    out: a proof that needs one does not go through, and the script stops.
    """
    facts = []
    for rune in aslist(keyword(node["end"], ":RUNES")):
        if rune[0] != ":TYPE-PRESCRIPTION":
            continue
        text = runes.show(rune)
        if text not in formulas:
            raise Unsupported(f"no saved formula for {text}")
        f = formulas[text]
        if not isinstance(f, list) or f[0] in (IF, IMPLIES):
            continue
        facts.append((text, f[1], False) if f[0] == NOT else (text, f, True))
    return facts


def facts_of(node, formulas):
    """What ACL2 cited for one transformation: (rules, evaluations, type facts)."""
    return rules_of(node, formulas), evaluations(node), type_facts(node, formulas)


# ------------------------------------ Terms ------------------------------------

def match(pattern, term, sigma):
    if isinstance(pattern, str):
        if pattern in sigma:
            return sigma if sigma[pattern] == term else None
        return {**sigma, pattern: term}
    if isinstance(pattern, tuple):
        return sigma if pattern == term else None
    if not isinstance(term, list) or len(term) != len(pattern) or term[0] != pattern[0]:
        return None
    for p, t in zip(pattern[1:], term[1:]):
        sigma = match(p, t, sigma)
        if sigma is None:
            return None
    return sigma


def subst(term, sigma):
    if isinstance(term, str):
        return sigma.get(term, term)
    if isinstance(term, tuple):
        return term
    return [term[0]] + [subst(t, sigma) for t in term[1:]]


def is_constant(t):
    return isinstance(t, tuple)


def decided(test, assum):
    """True or False if the branch hypotheses decide the test, else None."""
    for term, value in assum:
        if term == test:
            return value
    return None


def calls(t):
    if isinstance(t, list):
        yield t
        for a in t[1:]:
            yield from calls(a)


def tests(t):
    if isinstance(t, list):
        if t[0] == IF:
            yield t[1]
        for a in t[1:]:
            yield from tests(a)


def literal_assumptions(literals):
    """While ACL2 rewrites one literal of a clause, the others are assumed false."""
    return [(lit[1], True) if isinstance(lit, list) and lit[0] == NOT else (lit, False)
            for lit in literals]


# ------------------------------------ Lean text ------------------------------------

def lean_text(expression, indent, nested=False):
    """
    Nested lists of words as Lean text. What does not fit on the line is split: the
    function on its own line, and each argument on a line of its own, two spaces further.
    """
    if isinstance(expression, str):
        return expression
    opening, closing = ("(", ")") if nested else ("", "")
    line = opening + " ".join(lean_text(part, 0, True) for part in expression) + closing
    if "\n" not in line and indent + len(line) <= WIDTH - 8:
        return line
    inner = indent + 2 + len(opening)
    return (opening + expression[0] + "".join(
        "\n" + " " * inner + lean_text(part, inner, True) for part in expression[1:])
        + closing)


def docstring(text, indent=0):
    """A docstring, on one line if it fits."""
    if indent + len(text) + 8 <= WIDTH:
        return f"/-- {text} -/"
    return "/--\n" + "\n".join(textwrap.wrap(text, WIDTH - indent)) + "\n-/"


class Derivation:
    """The Lean text of one derivation: its premises, instances and steps."""

    def __init__(self, functions):
        self.functions = functions
        self.premises = []        # (name, docstring, formula as words)
        self.premise_of = {}      # rune or evaluation -> name
        self.instances = []       # Lean text of the substitutions and instances
        self.instance_of = {}     # (kind, rune, sigma) -> name

    def lean(self, t):
        return E.to_lean(t, self.functions)

    def premise(self, key, name, doc, formula):
        if key not in self.premise_of:
            self.premise_of[key] = name
            self.premises.append((name, doc, formula))
        return self.premise_of[key]

    def instance(self, key, doc, sigma, statement, source, unfold):
        """A theorem for one instance of a rule: Lean computes the substitution."""
        if key in self.instance_of:
            return self.instance_of[key]
        n = len(self.instances) + 1
        name, subst_name = f"instance{n}", f"σ{n}"
        pairs = [f'(acl2Sym "{E.split_symbol(v)[1]}", '
                 + lean_text(self.lean(t), 2 + len(f'(acl2Sym "{E.split_symbol(v)[1]}", ') + 5)
                 + ")" for v, t in sigma.items()]
        body = ",\n       ".join(pairs)
        statement = ["IsTheorem", "ΦAudit", statement]
        self.instances.append(
            f"{docstring(doc)}\ndef {subst_name} : Subst :=\n  sub [{body}]\n\n"
            f"theorem {name} :\n    {lean_text(statement, 4)} :=\n"
            f"  of_instance {subst_name}\n    {lean_text(source, 4, True)}\n"
            f"{tactic(unfold)}\n")
        self.instance_of[key] = name
        return name


def tactic(unfold):
    """The proof that the formula's instance is the statement, wrapped to the width."""
    line = f"    (by {unfold}; instance_simp)"
    if len(line) <= WIDTH:
        return line
    head, names = unfold.split("[", 1)
    body = textwrap.wrap(head + "[" + names, WIDTH - 6, subsequent_indent="  ",
                         break_on_hyphens=False)
    return "    (by\n" + "\n".join("      " + b for b in body) + "\n      instance_simp)"


class Writer:
    """The `have` lines of one Lean theorem, all in one context."""

    def __init__(self, ctx):
        self.ctx, self.lines, self.n = ctx, [], 0

    def have(self, statement, proof, comment=None):
        self.n += 1
        name = f"h{self.n}"
        if comment:
            self.lines += textwrap.wrap(comment, WIDTH, initial_indent="  -- ",
                                        subsequent_indent="  -- ")
        head = f"  have {name} : "
        self.lines.append(head + lean_text(["IsTheorem", "ΦAudit", [".or", self.ctx, statement]],
                                        len(head)) + " :=")
        self.lines.append("    " + lean_text(proof, 4))
        return name


class Dry:
    """A writer that writes nothing: to find a normal form without a proof."""

    ctx = "C"

    def have(self, statement, proof, comment=None):
        return "h"


class Prover:
    """Rewrites a term as ACL2's trace reports it, with a Lean proof of each step."""

    def __init__(self, d, w, facts, assum_proofs):
        self.d, self.w, self.assum_proofs = d, w, assum_proofs
        self.rules, self.evals, self.types = facts

    # The proofs, all of the form `ctx ∨ a = b` (`None` when a and b are the same).

    def eq(self, a, b, proof, comment=None):
        return self.w.have([".eq", self.d.lean(a), self.d.lean(b)], proof, comment)

    def trans(self, a, b, c, p1, p2):
        if p1 is None or p2 is None:
            return p2 if p1 is None else p1
        return self.eq(a, c, ["ctx_trans", p1, p2])

    def refl(self, a):
        return ["ctx_refl", self.w.ctx, self.d.lean(a)]

    def nonnil(self, test):
        if is_constant(test):
            if test != T:
                raise Unsupported(f"the constant {show(test)} as a true test")
            return ["lift", self.w.ctx, "tIsNotNil"]
        return self.hypothesis(test, True)

    def isnil(self, test):
        if test == NIL:
            return self.refl(NIL)
        return self.hypothesis(test, False)

    def typed(self, test):
        """(value, rune, σ) if a type prescription decides the test, else None."""
        for rune, p, value in self.types:
            sigma = match(p, test, {})
            if sigma is not None:
                return value, rune, sigma
        return None

    def hypothesis(self, test, value):
        """The proof of a branch hypothesis or a type fact (none in a dry run)."""
        if isinstance(self.w, Dry):
            return "h"
        if (repr(test), value) in self.assum_proofs:
            return self.assum_proofs[(repr(test), value)]
        _, rune, sigma = self.typed(test)
        d = self.d
        formula = subst(d.formulas[rune], sigma)
        name = d.instance(*self.premise_instance(rune, sigma, False))
        proof = ["lift", self.w.ctx, name]
        if value:
            return self.w.have([".not", [".eq", d.lean(test), "constNil"]], proof,
                               f"{rune}: {show(formula)}")
        return self.w.have([".eq", d.lean(test), "constNil"], ["ctx_nilOfNot", proof],
                           f"{rune}: {show(formula)}, so the test is NIL")

    def norm(self, t, assum, expand=()):
        """(normal form, proof of t = normal form, or None if t is unchanged)."""
        if isinstance(t, str) or is_constant(t):
            return t, None
        if t[0] == IF:
            return self.norm_if(t, assum, expand)
        results = [self.norm(a, assum, expand) for a in t[1:]]
        term = [t[0]] + [r for r, _ in results]
        pc = None
        if any(p is not None for _, p in results):
            if len(results) > 3:
                raise Unsupported(f"congruence for {len(results)} arguments")
            args = [p if p is not None else self.refl(a)
                    for a, (_, p) in zip(t[1:], results)]
            pc = self.eq(t, term, [f"ctx_congr{len(results)}", "_"] + args,
                         f"equal arguments give equal calls of {show(t[0])}")
        step = self.root(term, assum, expand)
        if step is None:
            return term, pc
        rhs, pstep = step
        p = self.trans(t, term, rhs, pc, pstep)
        r, pr = self.norm(rhs, assum, expand)
        return r, self.trans(t, rhs, r, p, pr)

    def norm_if(self, t, assum, expand):
        test, pt = self.norm(t[1], assum, expand)
        value = (test != NIL) if is_constant(test) else decided(test, assum)
        if value is None and self.typed(test) is not None:
            value = self.typed(test)[0]
        if value is None:
            left, pl = self.norm(t[2], assum + [(test, True)], expand)
            right, pr = self.norm(t[3], assum + [(test, False)], expand)
            if left == right or pl is not None or pr is not None:
                raise Unsupported(f"rewriting under the branches of {show(t)}")
            if pt is None:
                return t, None
            return [IF, test, left, right], self.eq(
                t, [IF, test, left, right], ["ctx_congr3", "_", pt, self.refl(left),
                                             self.refl(right)], "the test of the IF")
        reduced = [IF, test, t[2], t[3]]
        p0 = None if pt is None else self.eq(
            t, reduced, ["ctx_congr3", "_", pt, self.refl(t[2]), self.refl(t[3])],
            "the test of the IF")
        branch = t[2] if value else t[3]
        if value:
            p1 = self.eq(reduced, branch, ["ctx_ifNotNil", self.d.lean(t[2]),
                                           self.d.lean(t[3]), self.nonnil(test)],
                         f"axiomIfDefNotNil: the test {show(test)} is not NIL")
        else:
            p1 = self.eq(reduced, branch, ["ctx_ifNil", self.d.lean(t[2]), self.d.lean(t[3]),
                                           self.isnil(test)],
                         f"axiomIfDefNil: the test {show(test)} is NIL")
        r, pr = self.norm(branch, assum, expand)
        return r, self.trans(t, branch, r, self.trans(t, reduced, branch, p0, p1), pr)

    def root(self, term, assum, expand):
        """One rewrite at the root of the term: (rhs, proof of term = rhs), or None."""
        for source, lhs, rhs in self.evals:
            if lhs == term and isinstance(self.w, Dry):
                return rhs, "h"
            if lhs == term:
                n = len([k for k in self.d.premise_of if k[0] == "eval"]) + 1
                name = self.d.premise(
                    ("eval", repr(lhs), repr(rhs)), f"evaluation{n}",
                    f"An evaluation on constants: `{show(lhs)} = {show(rhs)}` ({source}).",
                    [".neq", ["callEqual", self.d.lean(lhs), self.d.lean(rhs)], "constNil"])
                return rhs, self.eq(term, rhs, ["ctx_ofTerm", ["lift", self.w.ctx,
                                                               f"premise_{name}"]],
                                    f"the evaluation {show(lhs)} = {show(rhs)}")
        if term[0] == EQUAL and term[1] == term[2]:
            return T, self.eq(term, T, ["ctx_equalSame", self.w.ctx, self.d.lean(term[1])],
                              "axiomEqualDefT: EQUAL on equal arguments")
        if term[0] == NOT:
            rhs = [IF, term[1], NIL, T]
            return rhs, self.eq(term, rhs, ["lift", self.w.ctx,
                                            ["inst_notDef", self.d.lean(term[1])]],
                                "axiomNotDef")
        for rune, hyps, lhs, rhs, is_def in self.rules:
            if is_def and term not in expand:
                continue
            sigma = match(lhs, term, {})
            if sigma is None:
                continue
            dry = Prover(self.d, Dry(), (self.rules, self.evals, self.types), {})
            if all(dry.norm(subst(h, sigma), assum)[0] == T for h in hyps):
                return subst(rhs, sigma), self.rule(rune, sigma, hyps, is_def, assum, expand)
        return None

    def premise_instance(self, rune, sigma, is_def):
        """The arguments of `Derivation.instance` for a rule that becomes a premise."""
        d = self.d
        formula = d.formulas[rune]
        doc = (f"`{rune}`, with "
               + ", ".join(f"`{show(v)} := {show(t)}`" for v, t in sigma.items()) + ".")
        key = (rune, repr(sorted(sigma.items())))
        inst = subst(formula, sigma)
        premise = d.premise(rune, premise_name(rune), f"The formula of `{rune}`, as ACL2 "
                            "states it.", ([".eq", d.lean(formula[1]), d.lean(formula[2])]
                                           if is_def else
                                           [".neq", d.lean(formula), "constNil"]))
        statement = ([".eq", d.lean(inst[1]), d.lean(inst[2])] if is_def
                     else [".not", [".eq", d.lean(inst), "constNil"]])
        return key, doc, sigma, statement, f"premise_{premise}", unfold([premise], statement)

    def rule(self, rune, sigma, hyps, is_def, assum, expand):
        """A proof of an instance `lhs σ = rhs σ` of a rule that ACL2 cited."""
        d = self.d
        if isinstance(self.w, Dry):
            return "h"
        formula = d.formulas[rune]
        doc = (f"`{rune}`, with "
               + ", ".join(f"`{show(v)} := {show(t)}`" for v, t in sigma.items()) + ".")
        key = (rune, repr(sorted(sigma.items())))
        inst = subst(formula, sigma)
        if rune in d.kestrel:
            axiom = d.kestrel[rune]
            if axiom in d.formula_axioms:
                statement = [".eq", d.lean(inst[1]), d.lean(inst[2])]
                name = d.instance(key, doc, sigma, statement,
                                  [".fromBuiltinFormulaAxiom", axiom, "(by member_simp)"],
                                  unfold([axiom], statement))
                return self.eq(inst[1], inst[2], ["lift", self.w.ctx, name],
                               f"{rune}, Kestrel's {axiom}")
            statement = [".not", [".eq", d.lean(inst), "constNil"]]
            name = d.instance(key, doc, sigma, statement,
                              [".fromBuiltinTermAxiom", axiom, "(by member_simp)"],
                              unfold([axiom], statement))
            return self.eq(inst[1], inst[2], ["ctx_ofTerm", ["lift", self.w.ctx, name]],
                           f"{rune}, Kestrel's {axiom}")
        name = d.instance(*self.premise_instance(rune, sigma, is_def))
        if is_def:
            return self.eq(inst[1], inst[2], ["lift", self.w.ctx, name],
                           f"{rune}: the definition, instantiated")
        if not hyps:
            return self.eq(inst[1], inst[2], ["ctx_ofTerm", ["lift", self.w.ctx, name]],
                           f"{rune}, instantiated")
        if len(hyps) != 1:
            raise Unsupported(f"the hypotheses of {rune}")
        h = subst(hyps[0], sigma)
        hn, ph = self.norm(h, assum, expand)
        if hn != T or ph is None:
            raise Unsupported(f"the hypothesis {show(h)} of {rune}")
        pe = self.w.have([".not", [".eq", d.lean(inst[2]), "constNil"]],
                         ["ctx_impliesHyp", ["lift", self.w.ctx, name], ph],
                         f"{rune}: its hypothesis {show(h)} is 'T")
        return self.eq(inst[2][1], inst[2][2], ["ctx_ofTerm", pe], f"{rune}, instantiated")


def unfold(definitions, statement):
    """
    The tactic that unfolds the rule's formula and the `call…` functions of the instance,
    before `instance_simp` compares the two.
    """
    used = sorted(set(re.findall(r"\bcall[A-Z]\w*", lean_text(statement, 0))))
    return f"simp only [{', '.join(definitions + used)}]"


def premise_name(rune):
    """`(:DEFINITION ACL2::EVENS)` becomes `definitionEvens`."""
    kind, symbol = rune.strip("()").split()
    words = kind[1:].lower().split("-") + E.split_symbol(symbol)[1].lower().split("-")
    return words[0] + "".join(w.capitalize() for w in words[1:])


def prove_equal(d, w, a, b, assum, facts, assum_proofs):
    """A proof of a = b: both rewrite to the same term, opening at most one definition."""
    defined = {rule[2][0] for rule in facts[0] if rule[4]}
    candidates = [c for c in list(calls(a)) + list(calls(b)) if c[0] in defined]
    for expand in [()] + [(c,) for c in candidates]:
        dry = Prover(d, Dry(), facts, {})
        try:
            if dry.norm(a, assum, expand)[0] != dry.norm(b, assum, expand)[0]:
                continue
        except (Unsupported, RecursionError):
            continue  # this choice of definition to open fails or never ends; try the next
        p = Prover(d, w, facts, assum_proofs)
        n, pa = p.norm(a, assum, expand)
        _, pb = p.norm(b, assum, expand)
        back = None if pb is None else p.eq(n, b, ["ctx_symm", pb])
        return p.trans(a, n, b, pa, back)
    raise Unsupported(f"{show(a)} = {show(b)}: the trace's rules do not rewrite one to the "
                      "other")


# ------------------------------------ The proof ------------------------------------

def derive(d, root, formulas, theorem):
    """
    The steps of a proof of this shape: ACL2 rewrites the goal's one literal, then either
    this gives `'T`, or it splits the result on one test and closes each clause of the
    split. Each part is one Lean theorem. Returns the parts, and the names of those that
    close the proof: one, which holds in any context, or one for each branch.
    """
    nodes = root["children"]
    goal = nodes[0]["begin"][0]
    if goal != [formulas["FORMULA " + theorem]]:
        raise Unsupported("the goal is not the theorem's one-literal clause")
    g = goal[0]
    simp = next((n for n in nodes if n["fn"] == "ACL2::SIMPLIFY-CLAUSE"
                 and n["begin"][0] == goal), None)
    if simp is None:
        raise Unsupported("the goal is not simplified")
    atms = [c for c in simp["children"] if c["fn"] == "ACL2::REWRITE-ATM"]
    splits = [c for c in simp["children"] if c["fn"] == "ACL2::CLAUSIFY"]
    if len(atms) != 1 or len(splits) != 1:
        raise Unsupported("the goal's simplification is not one rewrite and one split")
    g2 = atms[0]["end"][0]
    if g2 == g:
        raise Unsupported("the simplification leaves the goal unchanged: the proof goes on "
                          "by another process, such as induction")
    parts = []

    # The rewrite of the goal, in any context.
    w = Writer("C")
    p = prove_equal(d, w, g, g2, [], facts_of(atms[0], formulas), {})
    parts.append(theorem_text(
        "step_rewrite (C : Formula)", ["IsTheorem", "ΦAudit",
                                       [".or", "C", [".eq", d.lean(g), d.lean(g2)]]],
        w, p, f"ACL2 rewrites the goal to `{show(g2)}`. This holds in any context."))

    # No split: the rewrite gave 'T.
    clauses = aslist(splits[0]["end"][0])
    if g2 == T and not clauses:
        w = Writer("C")
        last = w.have([".not", [".eq", d.lean(g), "constNil"]],
                      ["ctx_neNil", ["step_rewrite", "C"], ["lift", "C", "tIsNotNil"]],
                      "the goal is 'T, and 'T is not NIL")
        parts.append(theorem_text(
            "goal (C : Formula)", ["IsTheorem", "ΦAudit",
                                   [".or", "C", [".not", [".eq", d.lean(g), "constNil"]]]],
            w, last, "The goal holds in any context."))
        return parts, ["goal"]

    # The split, and how each of its clauses is closed.
    split_facts = ([], evaluations(splits[0]), [])
    dry = Prover(d, Dry(), split_facts, {})
    found = {repr(x): x for x in tests(dry.norm(g2, [])[0])}
    if len(found) != 1:
        raise Unsupported("a split on more than one test")
    c = next(iter(found.values()))
    branches = []
    for value in (True, False):
        assum = [(c, value)]
        ctx = [".eq", d.lean(c), "constNil"]
        if not value:
            ctx = [".not", ctx]
        w = Writer(ctx)
        proofs = {(repr(c), value): ["hyp_notNil" if value else "hyp_nil", d.lean(c)]}
        reduced = dry.norm(g2, assum)[0]
        chosen = [(cl, lit) for cl in clauses for i, lit in enumerate(cl)
                  if all(decided(a, assum) == v
                         for a, v in literal_assumptions(cl[:i] + cl[i + 1:]))
                  and dry.norm(lit, assum)[0] == reduced]
        if not chosen:
            raise Unsupported(f"no clause of the split for the branch {show(c)} {value}")
        clause, lit = chosen[0]
        p_split = prove_equal(d, w, g2, lit, assum, split_facts, proofs)
        facts, how = closing_facts(nodes, clause, lit, formulas)
        p_close = prove_equal(d, w, lit, T, assum, facts, proofs)
        pr = Prover(d, w, facts, proofs)
        p_all = pr.trans(g, g2, lit, ["step_rewrite", ctx], p_split)
        p_all = pr.trans(g, lit, T, p_all, p_close)
        last = w.have([".not", [".eq", d.lean(g), "constNil"]],
                      ["ctx_neNil", p_all, ["lift", ctx, "tIsNotNil"]],
                      "the goal is 'T, and 'T is not NIL")
        name = f"branch_{'notNil' if value else 'nil'}"
        branches.append(name)
        parts.append(theorem_text(
            name, ["IsTheorem", "ΦAudit", [".or", ctx, [".not", [".eq", d.lean(g),
                                                                 "constNil"]]]],
            w, last, f"The branch where `{show(c)}` is {'not ' if value else ''}NIL: "
                     f"the clause `{show(clause)}`. {how}"))
    return parts, branches


def closing_facts(nodes, clause, lit, formulas):
    """The facts that ACL2 used to close a clause, and how it closed it."""
    for n in nodes:
        if n["begin"][0] != clause or n["end"][0] == "ACL2::MISS":
            continue
        if n["fn"] == "ACL2::PREPROCESS-CLAUSE" and aslist(n["end"][1]) == []:
            top = n["children"][-1]
            return (facts_of(top, formulas),
                    "ACL2 closed it by preprocessing: the clause, written as one `IF` term, "
                    "became `'T`. Here its literal is rewritten under the branch's "
                    "hypothesis, with the same rules.")
        if n["fn"] == "ACL2::SIMPLIFY-CLAUSE":
            for child in n["children"]:
                if child["fn"] == "ACL2::REWRITE-ATM" and child["end"][0] == T:
                    if child["begin"][0] != lit:
                        raise Unsupported("the literal rewritten to 'T is not the branch's")
                    return (facts_of(child, formulas),
                            "ACL2 rewrote its literal to `'T`.")
    raise Unsupported(f"the clause {show(clause)} is never closed")


def theorem_text(head, statement, w, proof, doc):
    lines = textwrap.wrap(doc, WIDTH - 4)
    return ("/--\n" + "\n".join(lines) + "\n-/\n" + f"theorem {head} :\n    "
            + lean_text(statement, 4) + " :=\n" + "\n".join(w.lines) + "\n  "
            + lean_text(proof, 2) + "\n")


# ------------------------------------ The file ------------------------------------

def lean_file(folder, theorem, trace_name, d, parts, closing):
    book_ns = ".".join(("ACL2.Books",) + folder.relative_to(ROOT / "ACL2Books").parts)
    name = E.lean_name(theorem)
    sub_ns = name[0].upper() + name[1:]
    shown = E.split_symbol(theorem)[1]
    premises = []
    for p, doc, formula in d.premises:
        premises.append(f"{docstring(doc)}\ndef {p} : Formula :=\n  {lean_text(formula, 2)}\n")
    members = ", ".join(p for p, _, _ in d.premises)
    memberships = []
    for i, (p, _, _) in enumerate(d.premises):
        last = i == len(d.premises) - 1
        proof = (["Finset.mem_singleton_self", "_"] if last
                 else ["Finset.mem_insert_self", "_", "_"])
        for _ in range(i):
            proof = ["Finset.mem_insert_of_mem", proof]
        memberships.append(f"theorem premise_{p} : IsTheorem ΦAudit {p} :=\n"
                           f"  {lean_text(['.fromAxiom', '_', proof], 2)}\n")
    module = ".".join(("ACL2Books",) + folder.relative_to(ROOT / "ACL2Books").parts)
    close_text = (f"ACL2.Model.Derivation.of_anyContext {sub_ns}.{closing[0]}"
                  if len(closing) == 1 else
                  f"ACL2.Model.Derivation.split {sub_ns}.{closing[0]} {sub_ns}.{closing[1]}")
    intro = "\n\n".join(textwrap.fill(paragraph, WIDTH) for paragraph in (
        f"GENERATED by `scripts/derive_proof.py` from `{trace_name}`, `acl2-runes.txt` and "
        "`dependencies.txt`, in the book's folder. Do not edit it: run the script again.",
        f"A proof of `{shown}` in Kestrel's proof system, rebuilt from ACL2's trace of its "
        "proof (D58). Lean checks it, so the theorem needs no axiom. The steps:"))
    return f"""/-
Copyright (C) 2026 Beneficial AI Foundation
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
-/

{RULE}

import ACL2Model.Derivation
import {module}.Formulas

{RULE}

/-!
# Derivation of `{shown}`

{intro}

1. The premises: what ACL2's proof used that is not a built-in axiom of Kestrel's, with
   the formulas ACL2 states. They form the context `ΦAudit`, which is not the book's `Φ`.
   `Theorems.lean` proves each of them true in the model.
2. The instances of the rules that the proof used.
3. The proof itself, in the order of ACL2's: the rewrite of the goal, then, if ACL2 split
   the result, one theorem for each branch, each in the context that negates its
   hypothesis.
-/

{RULE}

namespace {book_ns}.{sub_ns}

open ACL2.Logic ACL2.Model.Derivation

{RULE}

/-!
## The Premises
-/

{chr(10).join(premises)}
/-- The premises of the derivation of `{shown}`. -/
def ΦAudit : Finset Formula :=
  {{{members}}}

{chr(10).join(memberships)}
{RULE}

/-!
## The Instances of the Rules
-/

{chr(10).join(d.instances)}
{RULE}

/-!
## The Proof
-/

{chr(10).join(parts)}
end {book_ns}.{sub_ns}

{RULE}

namespace {book_ns}

open ACL2.Logic

/-- `{shown}` is a theorem of `{sub_ns}.ΦAudit`: derived, not assumed. -/
theorem isTheorem_{name} : IsTheorem {sub_ns}.ΦAudit {name}Formula :=
  {close_text}

end {book_ns}
"""


def main():
    if len(sys.argv) != 2:
        stop("usage: derive_proof.py BOOK_FOLDER")
    folder = Path(sys.argv[1]).resolve()
    if ROOT / "ACL2Books" not in folder.parents:
        stop("the folder must be inside ACL2Books/")
    derived = E.derived_theorems(folder)
    if not derived:
        stop(f"{folder.name}/book.txt marks no theorem `derived`")
    formulas = rule_formulas(folder / "acl2-runes.txt")
    functions = dict(E.read_builtins())
    functions.update(lean_calls(folder))
    for theorem in derived:
        trace_name = f"acl2-trace-{E.split_symbol(theorem)[1].lower()}.sexp"
        d = Derivation(functions)
        d.formulas = formulas
        d.kestrel = kestrel_rules(folder / "dependencies.txt", theorem)
        d.formula_axioms = check_dependencies.kestrel_axioms()["Formula"]
        try:
            parts, closing = derive(d, tree(read_trace(folder / trace_name)), formulas,
                                    theorem)
        except Unsupported as why:
            stop(f"{theorem}: cannot rebuild the derivation: {why}")
        name = E.lean_name(theorem)
        out = folder / "Derivations" / f"{name[0].upper() + name[1:]}.lean"
        out.parent.mkdir(exist_ok=True)
        out.write_text(lean_file(folder, theorem, trace_name, d, parts, closing))
        print(f"Wrote {out.relative_to(ROOT)}")


if __name__ == "__main__":
    main()
