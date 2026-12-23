# The ACL2 Model and ACL2Lean

This note explains how our model of the ACL2 logic relates to ACL2Lean, and
what the files in `ACL2Model/ACL2Lean/` contain. Decision: D49 in `DECISIONS.md`.

## What ACL2Lean is

ACL2Lean (https://github.com/OathTech/ACL2Lean) is an independent Lean
project with its own model of ACL2. Its `Soundness` library relates that model
to Kestrel's formalization of the ACL2 logic, and for this it gives Kestrel's
syntax a semantics. Its general part, in `Soundness/Semantics.lean` and
`Soundness/Rules.lean`, works for any structure:

- a **structure** (`KStruct D`) gives a value in a type `D` to each of
  Kestrel's four constants, and a function on lists of values to each function
  symbol;
- a formula is **valid** in a structure when it holds under every valuation,
  that is, every choice of values for its variables;
- `soundness_of_models` proves that, in a structure satisfying a few
  conditions, every theorem of Kestrel's proof system is valid.

ACL2Lean also has its own model of ACL2 (`ourStruct`, built on its own values
and its `symFull` reading of symbols). We do not use or copy that part.

ACL2Lean was written against an older Kestrel revision (3a742f7), where the
relation `IsTheorem` was still called `Provable`. So "Provable" in ACL2Lean is
Kestrel's old name for `IsTheorem`.

## A small example

Take the formula `(CAR (CONS X Y)) = X`, in Kestrel's syntax
`.eq (callCar (callCons varX varY)) varX`. (Kestrel's built-in axiom
`axiomCarCons` is the term version, `(EQUAL (CAR (CONS X Y)) X)`, standing for
"this term is not `NIL`"; the formula version is simpler to read.)

- **In ACL2Lean's terms**, the formula is valid in a structure `S` when, for
  every valuation `ρ` (a value `ρ X` and a value `ρ Y` in `S`'s type, and values
  for all other variables),
  `S.fn CAR [S.fn CONS [ρ X, ρ Y]] = ρ X`.
- **In our terms**, the formula is true in the model (`TrueInModel env world`)
  when, for every assignment `a` of well-formed values to the variables,
  `Builtin.car (Builtin.cons (a X) (a Y)) = a X`.

In the structure `wellFormedKStruct`, the two say the same thing: `S.fn` is our
`applyFunction`, which calls `Builtin.car` and `Builtin.cons`, and the
valuations are exactly the assignments of well-formed values.

## Their notions and ours

| ACL2Lean (`ACL2.Soundness`) | Our model (`ACL2.Model`) |
| --- | --- |
| `KStruct D`: constants and functions on a carrier `D` | `evalConst` and `applyFunction env world` on `Value`, given a package environment `env` and a world of book functions |
| `Valuation D`: a value for each variable | `Assignment`: a value for each variable |
| `evalTerm S ρ t` | `evalTerm env world a t` (`toKStruct_evalTerm`, `wellFormedKStruct_evalTerm`) |
| `Holds S ρ φ` | `Holds env world a φ` (`toKStruct_holds`, `wellFormedKStruct_holds`) |
| `Valid S φ`: holds under every valuation | `TrueInModel env world φ`: holds under every assignment of well-formed values (`valid_wellFormedKStruct_iff`) |
| `TermValid S t`: `t` is never `NIL` | `TrueInModel env world (.neq t constNil)` |
| `PropCore S`: `IF`, `IMPLIES`, `NOT`, `T` behave propositionally | `Builtin.if`, `Value.isNonNil_implies`, `Value.isNonNil_not` (`propCore_wellFormedKStruct`) |
| `OrdLt S`: `O<` between two `O-P` values | `Builtin.oLessThan` on `OrdinalValue` (`Builtin.oLessThan_wellFounded`, `ordLt_wellFormedKStruct_wellFounded`) |
| `soundness_of_models` | `trueInModel_of_isTheorem` (`Soundness.lean`) |
| "Provable" | Kestrel's `IsTheorem` |

## What we copied

From ACL2Lean at commit `2d41c5e75619ee795a32860ef7bd0a9bb34e079c`, into
`ACL2Model/ACL2Lean/`:

- `LICENSE`: an exact copy (BSD 3-Clause, "The ACL2Lean Authors").
- `Semantics.lean`: a copy of `Soundness/Semantics.lean`. Only a header comment
  was added (source, commit, copyright, license, changes). Its docstring still
  says `Provable`, so that the file stays an exact copy.
- `Rules.lean`: a copy of `Soundness/Rules.lean`, with a header comment and
  these changes only:
  - the import `Soundness.Semantics` is now
    `ACL2Model.ACL2Lean.Semantics`;
  - `Provable` is now `IsTheorem`, in code and comments (renamed in Kestrel's
    commit `cd2f838`; we are synced to `130d6c3`);
  - in `provableFrom_of_provable`, the cases for Kestrel's rules use their
    current names: `assumption` is `fromAxiom`, `axiomFormula` is
    `fromBuiltinFormulaAxiom`, `axiomTerm` is `fromBuiltinTermAxiom`.

  The namespace `ACL2.Soundness`, the names (including ACL2Lean's own
  `ProvableFrom`) and the proofs are unchanged.

Our own file is `Instance.lean`, in the namespace `ACL2.Model`. All three Lean
files are imported by `ACL2Model.lean`, after the existing imports; no other file
of the model imports them.

## How to update the copy

1. Fetch `LICENSE`, `Soundness/Semantics.lean` and `Soundness/Rules.lean` at
   the new ACL2Lean commit.
2. Compare them with the same files at `2d41c5e`, to see what ACL2Lean changed.
3. Replace our copies with the new files, then reapply the changes listed in
   each header (fewer if ACL2Lean has caught up with Kestrel's names), and
   update the commit in the headers and in this note.
4. Build with `lake build`, and fix `Instance.lean` if ACL2Lean's definitions changed.
5. Run `#print axioms` on `valid_wellFormedKStruct_iff` and
   `trueInModel_of_isTheorem_via_kStruct`, and record the update in
   `DECISIONS.md`.

## What we prove (`ACL2Model/ACL2Lean/Instance.lean`)

- **Two instances of `KStruct`:**
  - `toKStruct env world`, on all values. ACL2Lean's evaluation and truth in
    it are ours.
  - `wellFormedKStruct hValid hWorld`, on well-formed values only, for a valid
    environment and a world that preserves well-formedness.
- **Main result**, `valid_wellFormedKStruct_iff`: a formula is valid in
  `wellFormedKStruct` exactly when it is true in our model.
- **The conditions of `soundness_of_models`** for `wellFormedKStruct`: the
  built-in axioms are valid, `PropCore` holds, and `OrdLt` is well-founded.
- **A cross-check of soundness**, `trueInModel_of_isTheorem_via_kStruct`: the
  same statement as our `trueInModel_of_isTheorem`, proved through
  `soundness_of_models`. What is checked twice is the soundness of the
  inference rules: here it comes from ACL2Lean's proof, independently of our
  `sound_…` lemmas (`Instance.lean` does not import `Soundness.lean`). The
  truth of the 129 built-in axioms and the well-foundedness of `O<` come from
  our own proofs in both cases, so those are not checked twice.

All these theorems depend only on Lean's standard axioms (`propext`,
`Classical.choice`, `Quot.sound`).

### Why the second structure uses only well-formed values

ACL2Lean's validity quantifies over every value of the carrier. With all
values as the carrier (`toKStruct`), a variable could take a symbol that is
not under its home package, such as `ACL2::CAR` (`CAR` is imported into `ACL2`
from `COMMON-LISP`, so the real symbol is `COMMON-LISP::CAR`). Some package
axioms fail on such a value. For example, with `X = ACL2::CAR` and
`Y = ACL2::FOO`, `axiomInternInPackageOfSymbolSymbolName` says that interning
`"CAR"` in the package of `Y` gives `X`, but our functions give
`COMMON-LISP::CAR` (D6, D32). So `toKStruct` does not satisfy the hypotheses of
`soundness_of_models`. Our model excludes such values with `WellFormed env`,
and `wellFormedKStruct` does the same by taking the well-formed values as its
carrier.

## What we do not claim

- That our model equals ACL2Lean's own ACL2 model (`ourStruct`, with its
  `symFull` reading of symbols). That is another instance of `KStruct`, and
  this instance does not compare the two. A separate result compares selected
  functions and translated theorem statements with ACL2Lean's interpreter, not with
  `ourStruct`: see [`ACL2LEAN-PLAN.md`](ACL2LEAN-PLAN.md).
- Anything about the rest of ACL2Lean: the instance uses only the two files
  above.
- A second, independent check of the built-in axioms or of the
  well-foundedness of `O<` (see the cross-check above).
