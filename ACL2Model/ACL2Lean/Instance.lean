/-
Copyright (C) 2026 Beneficial AI Foundation
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
-/

--------------------------------------------------------------------------------

import ACL2Model.ACL2Lean.Rules
import ACL2Model.AllAxioms
import ACL2Model.OrdinalWF
import ACL2Model.WellFormedness

--------------------------------------------------------------------------------

/-!
# The Model as an Instance of ACL2Lean's General Semantics

Kestrel's formalization (`ACL2LogicalSemantics.Logic`) defines the syntax and
the proof system of the ACL2 logic [PDL], but no semantics.
This model (`ACL2Model`) gives it one.
ACL2Lean (https://github.com/OathTech/ACL2Lean) is an independent Lean project
with its own model of ACL2; its `Soundness` library relates that model to
Kestrel's formalization, and for this it gives Kestrel's syntax a general
semantics, copied here in `Semantics.lean` and `Rules.lean`
(see `docs/ACL2LEAN.md`).
This file shows that our model is an instance of that general semantics.

## ACL2Lean's notion of structure

A structure `S : KStruct D` over a type `D` of values (the carrier) gives:
- `S.const c : D`, a value for each of Kestrel's four constants;
- `S.fn f args : D`, a value for each function symbol `f`
  applied to any list of arguments (Kestrel's syntax has no arities).

A valuation gives each variable a value in `D`.
ACL2Lean defines, for every structure,
the value of a term (`Soundness.evalTerm`),
when a formula holds under a valuation (`Soundness.Holds`),
and when it is valid: when it holds under every valuation (`Soundness.Valid`).
Its theorem `soundness_of_models` says that, in a structure where
the built-in axioms are valid, `IF`, `IMPLIES`, `NOT` and `T` have their
propositional meaning (`PropCore`), and `O<` is well-founded on `O-P` values
(`OrdLt`), every theorem of a valid context is valid.

## The two instances

- `toKStruct env world : KStruct Value`: our constants (`evalConst`) and our
  functions (`applyFunction env world`, the built-ins first, then `world`,
  then `NIL`), on all values. ACL2Lean's evaluation and truth in it are ours
  (`toKStruct_evalTerm`, `toKStruct_holds`).
- `wellFormedKStruct hValid hWorld : KStruct {v : Value // WellFormed env v}`:
  the same constants and functions, on well-formed values only. They stay
  well-formed by `wellFormed_evalConst` and `preservesWellFormed`, which is why
  this structure needs a valid environment and a world that preserves
  well-formedness.

The main result, `valid_wellFormedKStruct_iff`, says that a formula is valid
in `wellFormedKStruct` exactly when it is true in our model (`TrueInModel`).

## Why the second instance uses only well-formed values

Validity quantifies over every valuation into the carrier,
and truth in our model over every assignment of well-formed values.
They agree only when the carrier is the well-formed values.
With all values as the carrier, a variable could take a symbol that is not
under its home package, such as `ACL2::CAR` (`CAR` is imported into `ACL2`
from `COMMON-LISP`). On that value, some built-in axioms about packages are
false, for example `axiomInternInPackageOfSymbolSymbolName` (D6, D32),
so `toKStruct` does not satisfy the hypotheses of `soundness_of_models`.

## The conditions and the cross-check

The last two sections prove the conditions of `soundness_of_models` for
`wellFormedKStruct`, and derive from it `trueInModel_of_isTheorem_via_kStruct`,
the statement of our soundness theorem `trueInModel_of_isTheorem`.
This checks the soundness of the inference rules a second time, by ACL2Lean's
proof, independently of our `sound_…` lemmas. The truth of the built-in axioms
and the well-foundedness of `O<` come from our own proofs in both cases.
-/

--------------------------------------------------------------------------------

namespace ACL2.Model

open ACL2.Logic
open ACL2.Soundness (KStruct Valuation PropCore OrdLt soundness_of_models)

--------------------------------------------------------------------------------

/-!
## The Model on All Values
-/

section AllValues

variable (env : PackageEnv) (world : Dictionary)

/-- Our model as an ACL2Lean structure on all values. -/
def toKStruct : KStruct Value where
  const := evalConst
  fn := applyFunction env world

mutual

/-- Evaluation in `toKStruct` is our evaluation. -/
theorem toKStruct_evalTerm (a : Assignment) : ∀ t : Term,
    Soundness.evalTerm (toKStruct env world) a t = Model.evalTerm env world a t
  | .var x => by simp
  | .const c => by simp [toKStruct]
  | .call f args => by
    rw [Soundness.evalTerm_call, Model.evalTerm_call, toKStruct_evalTerms a args]
    rfl

/-- `toKStruct_evalTerm` on a list of terms. -/
theorem toKStruct_evalTerms (a : Assignment) : ∀ ts : List Term,
    ts.map (Soundness.evalTerm (toKStruct env world) a) =
      ts.map (Model.evalTerm env world a)
  | [] => rfl
  | t :: ts => by simp [toKStruct_evalTerm a t, toKStruct_evalTerms a ts]

end

/-- A formula holds in `toKStruct` exactly when it holds in our model. -/
theorem toKStruct_holds (a : Assignment) (φ : Formula) :
    Soundness.Holds (toKStruct env world) a φ ↔ Model.Holds env world a φ := by
  induction φ with
  | eq l r => simp [toKStruct_evalTerm, Model.Holds]
  | not φ ih => simp [ih, Model.Holds]
  | or φ ψ ih1 ih2 => simp [ih1, ih2, Model.Holds]

end AllValues

--------------------------------------------------------------------------------

/-!
## The Model on Well-Formed Values
-/

section WellFormedValues

variable {env : PackageEnv} {world : Dictionary}

/--
Our model as an ACL2Lean structure on the well-formed values only.
The constants and the functions are those of `toKStruct`;
their results are well-formed by `wellFormed_evalConst` and `preservesWellFormed`.
-/
def wellFormedKStruct (hValid : env.Valid)
    (hWorld : DictionaryPreserves (WellFormed env) world) :
    KStruct {v : Value // WellFormed env v} where
  const c := ⟨evalConst c, wellFormed_evalConst env c⟩
  fn f args := ⟨applyFunction env world f (args.map Subtype.val),
    preservesWellFormed hValid hWorld f _ (by
      intro v hv
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hv
      exact w.2)⟩

variable (hValid : env.Valid) (hWorld : DictionaryPreserves (WellFormed env) world)

mutual

/--
Evaluation in `wellFormedKStruct` is our evaluation,
under the assignment of the underlying values.
-/
theorem wellFormedKStruct_evalTerm (ρ : Valuation {v : Value // WellFormed env v}) :
    ∀ t : Term,
      (Soundness.evalTerm (wellFormedKStruct hValid hWorld) ρ t).1 =
        Model.evalTerm env world (fun x => (ρ x).1) t
  | .var x => by simp
  | .const c => by simp [wellFormedKStruct]
  | .call f args => by
    rw [Soundness.evalTerm_call, Model.evalTerm_call, ← wellFormedKStruct_evalTerms ρ args]
    show applyFunction env world f (List.map Subtype.val (args.map _)) = _
    rw [List.map_map]
    rfl

/-- `wellFormedKStruct_evalTerm` on a list of terms. -/
theorem wellFormedKStruct_evalTerms (ρ : Valuation {v : Value // WellFormed env v}) :
    ∀ ts : List Term,
      ts.map (fun t => (Soundness.evalTerm (wellFormedKStruct hValid hWorld) ρ t).1) =
        ts.map (Model.evalTerm env world (fun x => (ρ x).1))
  | [] => rfl
  | t :: ts => by
    simp only [List.map_cons, wellFormedKStruct_evalTerm ρ t, wellFormedKStruct_evalTerms ρ ts]

end

/--
A formula holds in `wellFormedKStruct` exactly when it holds in our model,
under the assignment of the underlying values.
-/
theorem wellFormedKStruct_holds (ρ : Valuation {v : Value // WellFormed env v})
    (φ : Formula) :
    Soundness.Holds (wellFormedKStruct hValid hWorld) ρ φ ↔
      Model.Holds env world (fun x => (ρ x).1) φ := by
  induction φ with
  | eq l r => simp [Subtype.ext_iff, wellFormedKStruct_evalTerm, Model.Holds]
  | not φ ih => simp [ih, Model.Holds]
  | or φ ψ ih1 ih2 => simp [ih1, ih2, Model.Holds]

/--
The main result:
a formula is valid in `wellFormedKStruct` exactly when it is true in our model.
-/
theorem valid_wellFormedKStruct_iff (φ : Formula) :
    Soundness.Valid (wellFormedKStruct hValid hWorld) φ ↔ TrueInModel env world φ := by
  constructor
  · intro h a ha
    exact (wellFormedKStruct_holds hValid hWorld (fun x => ⟨a x, ha x⟩) φ).mp (h _)
  · intro h ρ
    exact (wellFormedKStruct_holds hValid hWorld ρ φ).mpr (h _ fun x => (ρ x).2)

end WellFormedValues

--------------------------------------------------------------------------------

/-!
## The Conditions of `soundness_of_models`
-/

section Conditions

variable {env : PackageEnv} {world : Dictionary}
variable (hValid : env.Valid) (hWorld : DictionaryPreserves (WellFormed env) world)

/-- A well-formed value differs from `NIL` in the structure when it counts as true. -/
theorem wellFormedKStruct_ne_nil (d : {v : Value // WellFormed env v}) :
    d ≠ (wellFormedKStruct hValid hWorld).const .nil ↔ d.1.IsNonNil := by
  simp [wellFormedKStruct, Subtype.ext_iff, evalConst, Value.IsNonNil]

/-- `IF`, `IMPLIES`, `NOT` and `T` have their propositional meaning. -/
theorem propCore_wellFormedKStruct : PropCore (wellFormedKStruct hValid hWorld) where
  if_nil c a b h := by
    subst h
    apply Subtype.ext
    show Builtin.«if» Value.nil a.1 b.1 = b.1
    simp [Builtin.«if»]
  if_non_nil c a b h := by
    have h := (wellFormedKStruct_ne_nil hValid hWorld c).mp h
    apply Subtype.ext
    show Builtin.«if» c.1 a.1 b.1 = _
    simp_all [Builtin.«if», Value.IsNonNil]
  implies_iff p q := by
    simp only [wellFormedKStruct_ne_nil]
    exact Value.isNonNil_implies p.1 q.1
  not_iff p := by
    have h := wellFormedKStruct_ne_nil hValid hWorld p
    rw [wellFormedKStruct_ne_nil]
    show (Builtin.not p.1).IsNonNil ↔ _
    rw [Value.isNonNil_not, ← h, not_not]
  t_non_nil ρ := by
    rw [wellFormedKStruct_ne_nil, wellFormedKStruct_evalTerm]
    simp

/--
The measure order of the induction rule is well-founded in the structure,
by the well-foundedness of `O<` on valid ordinals (`Builtin.oLessThan_wellFounded`).
-/
theorem ordLt_wellFormedKStruct_wellFounded :
    WellFounded (OrdLt (wellFormedKStruct hValid hWorld)) := by
  refine ⟨fun d => ?_⟩
  -- By well-founded induction on the valid ordinal under `d`.
  have key : ∀ o : OrdinalValue, ∀ d : {v : Value // WellFormed env v}, d.1 = o.1 →
      Acc (OrdLt (wellFormedKStruct hValid hWorld)) d := by
    intro o
    induction o using Builtin.oLessThan_wellFounded.induction with
    | _ o ih =>
      intro d hd
      refine ⟨_, fun e he => ?_⟩
      obtain ⟨h1, -, h3⟩ := he
      rw [wellFormedKStruct_ne_nil] at h1 h3
      exact ih ⟨e.1, h1⟩ (by rw [← hd]; exact h3) e rfl
  refine ⟨_, fun e he => ?_⟩
  exact key ⟨e.1, (wellFormedKStruct_ne_nil hValid hWorld _).mp he.1⟩ e rfl

/-- Every built-in formula axiom is valid in the structure. -/
theorem valid_wellFormedKStruct_formulaAxioms :
    ∀ φ ∈ formulaAxioms, Soundness.Valid (wellFormedKStruct hValid hWorld) φ := by
  intro φ h
  exact (valid_wellFormedKStruct_iff hValid hWorld φ).mpr
    (trueInModel_formulaAxioms env hValid world φ h)

/-- Every built-in term axiom is valid in the structure, as a term. -/
theorem termValid_wellFormedKStruct_termAxioms :
    ∀ t ∈ termAxioms, Soundness.TermValid (wellFormedKStruct hValid hWorld) t := by
  intro t h ρ
  have := (valid_wellFormedKStruct_iff hValid hWorld _).mpr
    (trueInModel_termAxioms env hValid world t h) ρ
  simpa using this

end Conditions

--------------------------------------------------------------------------------

/-!
## Soundness Through ACL2Lean
-/

/--
The soundness theorem of our model (`trueInModel_of_isTheorem`, same statement),
proved instead through ACL2Lean's `soundness_of_models`.

It is a cross-check of one part only.
The soundness of the inference rules comes from ACL2Lean's proof,
independently of our `sound_…` lemmas and of `trueInModel_of_isTheorem`,
which this file does not import.
The truth of the 129 built-in axioms (`trueInModel_formulaAxioms`,
`trueInModel_termAxioms`) and the well-foundedness of `O<`
(`Builtin.oLessThan_wellFounded`) come from our own proofs, as in
`trueInModel_of_isTheorem`, so they are not checked twice.
-/
theorem trueInModel_of_isTheorem_via_kStruct (env : PackageEnv) (hValid : env.Valid)
    (world : Dictionary) (hWorld : DictionaryPreserves (WellFormed env) world)
    (Φ : Finset Formula) (hΦ : ∀ ψ ∈ Φ, TrueInModel env world ψ)
    (φ : Formula) (h : IsTheorem Φ φ) :
    TrueInModel env world φ := by
  rw [← valid_wellFormedKStruct_iff hValid hWorld]
  exact soundness_of_models _
    (valid_wellFormedKStruct_formulaAxioms hValid hWorld)
    (termValid_wellFormedKStruct_termAxioms hValid hWorld)
    (propCore_wellFormedKStruct hValid hWorld)
    (ordLt_wellFormedKStruct_wellFounded hValid hWorld)
    (fun ψ hψ => (valid_wellFormedKStruct_iff hValid hWorld ψ).mpr (hΦ ψ hψ)) h

end ACL2.Model
