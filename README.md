# A Lean Model of ACL2's Logic

[![Build](https://github.com/Beneficial-AI-Foundation/acl2-model-lean/actions/workflows/build.yml/badge.svg?branch=master)](https://github.com/Beneficial-AI-Foundation/acl2-model-lean/actions/workflows/build.yml)

[ACL2](https://acl2.org) is a theorem prover with a large library of proved
theorems. This project gives the logic of ACL2 a meaning in
[Lean](https://lean-lang.org): it says what ACL2's values, functions and
formulas are in Lean, and proves that what is provable in the logic is true.

The long-term goal is to use theorems proved in ACL2 inside Lean, without
redoing their proofs, and with a precise account of what is trusted.

The logic itself is formalized by Kestrel Institute in
[acl2-in-lean](https://github.com/KestrelInstitute/acl2-in-lean), which
represents ACL2's terms, formulas, axioms and inference rules as data in Lean.
This project builds on it.

## What is proved

- **The built-in axioms are true in the model.** This covers all 129 built-in
  axioms of Kestrel's formalization.
- **The logic is sound.** If a formula is provable from a set of formulas that
  are true in the model, then it is true in the model. This holds under two
  conditions, on the packages and on the functions that are not built in; they
  are explained below.
- **The model is an instance of ACL2Lean's semantics.**
  [ACL2Lean](https://github.com/OathTech/ACL2Lean) is an independent project
  with a general notion of semantics for the same logic. Our notion of truth is
  an instance of it, and our soundness theorem also follows from theirs, which
  checks the inference rules a second time.

The proofs of the model have no `sorry`, and use only Lean's standard axioms
(`propext`, `Classical.choice` and `Quot.sound`).

Theorems from ACL2's books are imported in a separate library, `ACL2Books/`,
which has just started. Each one rests on one more axiom, which says that ACL2
proved it. The model does not use these axioms.

The soundness theorem, in `ACL2Model/Soundness.lean`:

```lean
theorem trueInModel_of_isTheorem (env : PackageEnv) (hValid : env.Valid)
    (world : Dictionary) (hWorld : DictionaryPreserves (WellFormed env) world)
    (Φ : Finset Formula) (hΦ : ∀ ψ ∈ Φ, TrueInModel env world ψ)
    (φ : Formula) (h : IsTheorem Φ φ) :
    TrueInModel env world φ
```

- `IsTheorem Φ φ` is Kestrel's definition of "`φ` is provable from `Φ`".
- `TrueInModel env world φ` is our definition of "`φ` is true in the model": it
  holds for all well-formed values of its variables.
- `env` describes the ACL2 packages, and has to be valid.
- `world` gives the meaning of the functions that are not built in. Applied to
  well-formed values, they have to give well-formed values.

## What to keep in mind

- **When theorems are imported, two things will be trusted:** that ACL2 proved
  the theorem, and that its translation into Kestrel's formulas is faithful.
  Lean cannot check either of them.
- **The model is sound, not complete.** Some formulas are true in the model but
  are not theorems of ACL2.

## Build

You need [Lean](https://lean-lang.org/install/) (the right version is
installed automatically). In a clone of this repository, run:

```bash
lake exe cache get
```

```bash
lake build
```

The first command downloads a compiled version of Mathlib. The second one
builds the model and the imported books, and checks all the proofs. Kestrel's formalization is
downloaded automatically, at the revision given in `lakefile.toml`.

After every push to `master`, GitHub runs this build, and then checks the axioms:
the model uses only Lean's standard ones, and the imported books only those and
the ones that say "ACL2 proved this", which are listed. To run the check of the
axioms yourself, after `lake build`:

```bash
lake env lean Checks/Axioms.lean
```

To use the model in a Lean file, import `ACL2Model`:

```lean
import ACL2Model

#check @ACL2.Model.trueInModel_of_isTheorem
```

If this is in a file `Example.lean` in the main folder, you can run it with
`lake env lean Example.lean`.

## Where to start reading

In `ACL2Model/`:

1. [`Value.lean`](ACL2Model/Value.lean): the type of all ACL2 values.
2. [`Builtin.lean`](ACL2Model/Builtin.lean): the built-in functions, such as
   `CAR` and `BINARY-+`, as Lean functions.
3. [`Evaluation.lean`](ACL2Model/Evaluation.lean) and
   [`Truth.lean`](ACL2Model/Truth.lean): the value of a term, and the truth of a
   formula.
4. [`Axioms.lean`](ACL2Model/Axioms.lean): the built-in axioms are true. Their
   proofs are in the folder [`Axioms/`](ACL2Model/Axioms/), one file per topic.
5. [`Soundness.lean`](ACL2Model/Soundness.lean): the soundness theorem.
6. [`ACL2Lean/Instance.lean`](ACL2Model/ACL2Lean/Instance.lean): the relation
   to ACL2Lean.

For the connection to Lean's own rational numbers, see
[`LeanTypes/Rational.lean`](ACL2Model/LeanTypes/Rational.lean). It ends with a
small example: from ACL2's axiom that addition is commutative, it derives the
same fact about Lean's rationals.

For an example with functions that are not built in, see
[`Examples/Pilot.lean`](ACL2Model/Examples/Pilot.lean): a recursive ACL2
function, `make-list-ac`, and its stopping test, `zp`.

In `docs/`:

- [`PLAN.md`](docs/PLAN.md): the goal, the steps and their status.
- [`DECISIONS.md`](docs/DECISIONS.md): the design decisions and their reasons.
- [`AXIOMS.md`](docs/AXIOMS.md): the built-in axioms, one by one.
- [`IMPORTS.md`](docs/IMPORTS.md): for each imported theorem, what we trust and why.
- [`PILOT.md`](docs/PILOT.md): a trial with a recursive function and its
  stopping test.
- [`ACL2LEAN.md`](docs/ACL2LEAN.md): the relation to ACL2Lean, in detail.

## Credits

- The formalization of the logic is Kestrel Institute's
  [acl2-in-lean](https://github.com/KestrelInstitute/acl2-in-lean).
- `ACL2Model/ACL2Lean/` contains two files from
  [ACL2Lean](https://github.com/OathTech/ACL2Lean), under its own
  license. Their headers say what was changed.
- The main reference is
  [A Precise Description of the ACL2 Logic](https://www.cs.utexas.edu/~moore/publications/km97a.pdf)
  by Matt Kaufmann and J Strother Moore.
- This work grew out of
  [acl2Ax](https://github.com/Beneficial-AI-Foundation/acl2Ax), an earlier BAIF
  project that brings ACL2 theorems into Lean as axioms.

## License

BSD 3-Clause, see [`LICENSE`](LICENSE). Who holds the copyright on which files
is listed in [`LICENSES.md`](LICENSES.md).
