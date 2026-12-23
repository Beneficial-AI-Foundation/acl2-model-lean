# Connecting Our Model with ACL2Lean's Model

Status: Parts 1 to 3 are done, and Part 4 except for one function. Part 5 is optional.

[`ACL2LEAN.md`](ACL2LEAN.md) explains another result: our model is an instance of
ACL2Lean's *general* semantics. This document is about ACL2Lean's *own* model, the one
built from its ACL2 interpreter.

## Results

Lean checks all of these:

- **Built-in functions.** The 34 that the interpreter also has built in agree with ours.
- **Functions from books.** `make-list-ac` and ten other functions that the books use
  agree with what the interpreter computes from ACL2's definitions, and so do four that
  the interpreter has built in, such as `ZP`.
- **Theorems.** 17 of the 20 theorems we brought from ACL2 are true for the interpreter:
  for all well-formed values of our model, translated into ACL2Lean's, it runs ACL2's
  statement and gives a value other than `NIL`.

The results about functions use only Lean's standard axioms. A theorem uses the axioms of
the theorem it comes from: two of the 17 need no axiom of ours
([`IMPORTS.md`](IMPORTS.md)).

## Goal

Show that a function computed by ACL2Lean's interpreter and our Lean function
for it give the same result.

For `make-list-ac`, in words:

> Take three ACL2 values. Translate them into ACL2Lean's values, and let its
> interpreter run ACL2's definition of `make-list-ac`. The result is the
> translation of what our Lean function `makeListAc` returns.

## Why

- **Shallow and deep embedding.** In ACL2Lean's interpreter, a function from a
  book is data: a term that the interpreter runs (deep embedding). In our model
  it is an ordinary Lean function (shallow embedding), which is easier to use in
  Lean. The connection shows that the two agree.
- **A second check of our functions.** We write them by hand. Lean already checks
  that each one satisfies ACL2's definition. The connection also checks it
  against an independent interpreter.
- **Later, perhaps, theorems without our axiom.** ACL2Lean replays ACL2's proofs,
  so its theorems do not trust ACL2. With the connection, such a theorem could be
  carried over to our functions (Part 5).

## The two models

| | ACL2Lean | Ours |
| --- | --- | --- |
| Values | `SExpr` | `Value` |
| Built-in functions | `callBuiltin` | `Builtin.table` |
| Functions from books | terms run by `evalOpt`, with a step limit | Lean functions |
| `NIL`, `T` | `SExpr.nil`; the symbol `T` in package `ACL2` | symbols in `COMMON-LISP` |
| Keywords | a separate kind of value | symbols in `KEYWORD` |
| The symbol `CAR` | written with package `ACL2` | `COMMON-LISP::CAR`, its home package |

## The translation

`Value.toSExpr : Value → SExpr`, from our values to theirs.

**Why this direction.** ACL2Lean's type has a few values with no counterpart in
ours. For example, `COMMON-LISP::CAR` and `ACL2::CAR` are two different values
there, and one symbol in ACL2. In our model, `WellFormed` already leaves only one
of them. So every well-formed value of ours has a translation, but not every value
of theirs comes from one of ours.

It is also the direction that Part 5 needs: a theorem about all of their
values gives one about all of our well-formed values.

## Steps

### Part 1: the translation

- ✅ Make ACL2Lean's interpreter available in the project (D59).
- ✅ Define the translation, `Value.toSExpr`.
- ✅ Prove that different well-formed values have different translations
  (`Value.toSExpr_injective`).
  Without this, `EQUAL` could not agree.

The symbols were the hard part, because of the packages. Numbers, strings,
characters and pairs are direct. The file
[`Translation.lean`](../ACL2Model/ACL2Lean/Translation.lean) starts with a table of
how the two projects write each kind of symbol.

### Part 2: the built-in functions

Our table has 57 built-in functions. ACL2Lean's interpreter covers them like this:

| Functions | Number | Result |
| --- | --- | --- |
| Built into the interpreter, e.g. `CAR`, `BINARY-+` | 34 | ✅ they agree |
| `IF`, a special form there | 1 | ✅ they agree |
| Defined functions, e.g. `MEMBER-EQUAL`, `O<` | 16 | ✅ the three that we need; the others later |
| Not in the interpreter: 5 on symbols and packages, and `BAD-ATOM<=` | 6 | nothing to compare |

`EQUAL`, `BOOLEANP` and `COERCE` agree on well-formed values only. The proofs are in
[`Builtins.lean`](../ACL2Model/ACL2Lean/Builtins.lean).

### Part 3: one function from a book

- ✅ Give the interpreter ACL2's definition of `make-list-ac`. It is read from the formula
  that our script wrote (`worldOf`).
- ✅ Prove that, with enough steps, the interpreter returns the translation of
  `makeListAc n val ac` (`computes_makeListAc`).
- ✅ Check that only Lean's standard axioms are used (`Checks/Axioms.lean`).

The proof follows the recursion of `makeListAc` and is about 20 lines. The rules for
running a term are in [`Interpreter.lean`](../ACL2Model/ACL2Lean/Interpreter.lean).

### Part 4: the other functions, and the theorems

- ✅ `evens`, `odds`, `finalcdr`, `nthcdr`, `binary-append`, `intersection-equal`, `eq`,
  and Kestrel's `member-equal`, `character-listp` and `symbol-listp`
  ([`Functions.lean`](../ACL2Books/ACL2Lean/Functions.lean)).
- ✅ The general theorem: if the functions of a term agree, the term has the same value in
  both models (`runs_term`, in [`Terms.lean`](../ACL2Model/ACL2Lean/Terms.lean)).
- ✅ 17 of the 20 theorems ([`Theorems.lean`](../ACL2Books/ACL2Lean/Theorems.lean)).
- ☐ `no-duplicatesp-equal`, and the three theorems that use it. Two things are missing:
  - The interpreter has no definition of the function yet, and there is no proof that the
    two sides agree on it.
  - Adding Kestrel's definition is not enough. It writes the symbol `T` with calls of
    `INTERN-IN-PACKAGE-OF-SYMBOL` and `PKG-WITNESS`, and the interpreter has neither. The
    translation of terms would have to turn these calls into the symbol `T`.
- ☐ Write these proofs automatically. For now, each new function needs a short proof by
  hand.

### Part 5 (optional): carry a theorem over

- ☐ Take one theorem that ACL2Lean has replayed, about functions that we also
  have, and derive our version from it.

The result would need no axiom of ours, and we would not have to rebuild ACL2's
proof ourselves. We have not checked how much work it is to run ACL2Lean's replay
on Kestrel's books, so this part starts with that question.

## What we tried first

A quick experiment on 2026-12-23, outside the repository, with ACL2Lean at commit
`2d41c5e`:

- The five files of the interpreter compile with our Lean version, and load next
  to our model and our version of Kestrel's library, without a name clash.
- With a draft of `toSExpr`, Lean proved that `CONS` and `CAR` agree.
- The 34 built-in functions agree **on a sample of 15 values**. This is a test,
  not a proof.
- `make-list-ac` gives the same result in both **on 6 inputs**. Also a test.

The proofs above replace these tests.

## Decisions

- **How to get ACL2Lean's interpreter:** as a Lake dependency, fixed at one commit (D59).
- **Where the code goes:** the general part in `ACL2Model/ACL2Lean/`, the part about the
  books in `ACL2Books/ACL2Lean/` (D59).
- **Still open: when to talk to ACL2Lean's authors.** They may have plans for the
  symbols, which they list as an open problem (BUG-013), or for a connection of their own.
  If they change how symbols are written, only the symbol part of the translation changes.

## What this will not show

- That ACL2Lean's interpreter, or our model, matches the real ACL2 program. It shows
  only that they match each other.
- Anything about the translation of formulas by our script, which stays trusted.
- That the two models are the same: ACL2Lean's has extra values, and we compare only the
  functions listed above.
- That ACL2Lean's own proof of a theorem gives ours. We go from our model to the
  interpreter; the other way is Part 5.
