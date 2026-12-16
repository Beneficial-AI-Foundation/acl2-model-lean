/-
Copyright (C) 2026 Beneficial AI Foundation
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
-/

--------------------------------------------------------------------------------

import ACL2Model.AllAxioms
import ACL2Model.OrdinalWF

--------------------------------------------------------------------------------

/-!
# Soundness of the Inference Rules

For each inference rule of `ACL2.Logic.IsTheorem` [PDL:5],
we prove that its conclusion is true in the model whenever its premises are.
The induction rule [PDL:11] uses the well-foundedness of `O<` on valid ordinals
(`OrdinalWF.lean`, D43).

The lemmas are stated for a valid package environment `env`,
the well-formedness predicate `WellFormed env`,
and a world `world` that preserves well-formedness (D42).
Each lemma's docstring says which of these hypotheses its proof uses.
-/

--------------------------------------------------------------------------------

namespace ACL2.Model

open ACL2.Logic

--------------------------------------------------------------------------------

section Rules

variable (env : PackageEnv) (hValid : env.Valid) (world : Dictionary)
  (hWorld : DictionaryPreserves (WellFormed env) world)

include hValid hWorld

set_option linter.unusedSectionVars false

/-!
## Axioms
-/

/--
`fromAxiom`: a formula of `Φ` is true when every formula of `Φ` is.
Uses none of the hypotheses.
-/
theorem sound_fromAxiom (Φ : Finset Formula)
    (hΦ : ∀ ψ ∈ Φ, TrueInModel env world ψ)
    (φ : Formula) (hφ : φ ∈ Φ) :
    TrueInModel env world φ :=
  hΦ φ hφ

/--
`fromBuiltinFormulaAxiom`: every built-in formula axiom is true (M3).
Uses `Valid env`.
-/
theorem sound_fromBuiltinFormulaAxiom (φ : Formula) (hφ : φ ∈ formulaAxioms) :
    TrueInModel env world φ :=
  trueInModel_formulaAxioms env hValid world φ hφ

/--
`fromBuiltinTermAxiom`: every built-in term axiom `t` is true, as `t ≠ NIL` (M3).
Uses `Valid env`.
-/
theorem sound_fromBuiltinTermAxiom (t : Term) (ht : t ∈ termAxioms) :
    TrueInModel env world (.neq t constNil) :=
  trueInModel_termAxioms env hValid world t ht

/-!
## Propositional Rules

These hold one assignment at a time. Uses none of the hypotheses.
-/

/-- `propositional`: `¬φ ∨ φ`. -/
theorem sound_propositional (φ : Formula) :
    TrueInModel env world (.or (.not φ) φ) := by
  intro a _
  simp only [holds_or, holds_not]
  exact (Classical.em _).symm

/-- `expansion`: from `φ2`, derive `φ1 ∨ φ2`. -/
theorem sound_expansion (φ1 φ2 : Formula) (h : TrueInModel env world φ2) :
    TrueInModel env world (.or φ1 φ2) := by
  intro a ha
  exact Or.inr (h a ha)

/-- `contraction`: from `φ ∨ φ`, derive `φ`. -/
theorem sound_contraction (φ : Formula) (h : TrueInModel env world (.or φ φ)) :
    TrueInModel env world φ := by
  intro a ha
  exact (h a ha).elim id id

/-- `associativity`: from `φ1 ∨ (φ2 ∨ φ3)`, derive `(φ1 ∨ φ2) ∨ φ3`. -/
theorem sound_associativity (φ1 φ2 φ3 : Formula)
    (h : TrueInModel env world (.or φ1 (.or φ2 φ3))) :
    TrueInModel env world (.or (.or φ1 φ2) φ3) := by
  intro a ha
  simp only [holds_or] at h ⊢
  exact (or_assoc).mpr (h a ha)

/--
`cut`: from `φ1 ∨ φ2` and `¬φ1 ∨ φ3`, derive `φ2 ∨ φ3`.
Under one assignment, either `φ1` holds, and then the second premise gives `φ3`,
or it does not, and then the first premise gives `φ2`.
-/
theorem sound_cut (φ1 φ2 φ3 : Formula)
    (h1 : TrueInModel env world (.or φ1 φ2))
    (h2 : TrueInModel env world (.or (.not φ1) φ3)) :
    TrueInModel env world (.or φ2 φ3) := by
  intro a ha
  have h1a := h1 a ha
  have h2a := h2 a ha
  simp only [holds_or, holds_not] at h1a h2a ⊢
  by_cases hφ1 : Holds env world a φ1
  · exact Or.inr (h2a.resolve_left (not_not.mpr hφ1))
  · exact Or.inl (h1a.resolve_left hφ1)

/-!
## Instantiation
-/

/--
`instantiation`: from `φ`, derive `φ` with a substitution applied.
Uses `Valid env` and the world's preservation of well-formedness:
the substituted terms must evaluate to well-formed values.
-/
theorem sound_instantiation (φ : Formula) (σ : Subst)
    (h : TrueInModel env world φ) :
    TrueInModel env world (φ.subst σ) :=
  trueInModel_subst_wellFormed env world hValid hWorld φ σ h

/-!
## Equality for Functions
-/

/--
`equalityFunc`: if `X1 = Y1`, …, `Xn = Yn`, then `(f X1 … Xn) = (f Y1 … Yn)`,
for every symbol `f` and every arity `n`.
Both calls apply the same meaning of `f`
(a built-in function, a book function, or the `NIL` default)
to the same list of values, so they give the same result.
Uses none of the hypotheses.
-/
theorem sound_equalityFunc (f : Symbol) (n : Nat) :
    TrueInModel env world (axiomSchemaEqualityForFunctions f n) := by
  intro a _
  simp only [axiomSchemaEqualityForFunctions, holds_impList, holds_eq, evalTerm_call,
    List.map_map]
  intro h
  congr 1
  apply List.map_congr_left
  intro i hi
  have hEq := h (.eq (varNameNum "X" i) (varNameNum "Y" i)) (List.mem_map.mpr ⟨i, hi, rfl⟩)
  simpa using hEq

/-!
## Induction
-/

omit hValid hWorld in
/--
`(AND t₁ … tₙ)` counts as true exactly when every `tᵢ` does.
Uses none of the hypotheses.
-/
theorem isNonNil_evalTerm_and (a : Assignment) (ts : List Term) :
    (evalTerm env world a (Term.and ts)).IsNonNil ↔
      ∀ t ∈ ts, (evalTerm env world a t).IsNonNil := by
  induction ts with
  | nil => simp [Term.and]
  | cons t ts ih =>
    cases ts with
    | nil => simp [Term.and]
    | cons t' ts' =>
      show (evalTerm env world a (callIf t (Term.and (t' :: ts')) constNil)).IsNonNil ↔ _
      rw [evalTerm_callIf, Value.isNonNil_if, ih]
      simp [evalConst]

/--
`induction` [PDL:11]: if the base case, every induction step, the ordinal condition
and every measure condition are true, then `p` is true.

The proof is by well-founded induction on the value of the measure `m`,
which is a valid ordinal under every well-formed assignment (the ordinal condition),
ordered by `O<` (`Builtin.oLessThan_wellFounded`).
The induction hypothesis covers every well-formed assignment
whose value of `m` is `O<` below.
When some test `q` holds, each substituted assignment of its step is well-formed,
and its measure condition makes the value of `m` there `O<` below:
so the induction hypothesis gives each instance `p/σ` of the step.
Uses `Valid env` and the preservation of well-formedness by `world`,
to show that the substituted assignments are well-formed.
-/
theorem sound_induction (p : Term) (qs : List Term) (σss : List (List Subst)) (m : Term)
    (lenProof : qs.length = σss.length)
    (hBase : TrueInModel env world (inductionBase p qs))
    (hSteps : ∀ φ ∈ inductionSteps p qs σss lenProof,
      TrueInModel env world φ)
    (hOrdinal : TrueInModel env world (inductionOrdinal m))
    (hMeasures : ∀ φ ∈ inductionMeasures m qs σss lenProof,
      TrueInModel env world φ) :
    TrueInModel env world (.neq p constNil) := by
  -- The value of `m` is a valid ordinal under every well-formed assignment.
  have hOrd : ∀ a : Assignment, (∀ x, WellFormed env (a x)) →
      (Builtin.oP (evalTerm env world a m)).IsNonNil := by
    intro a ha
    have h := hOrdinal a ha
    rw [inductionOrdinal, holds_neq_constNil, evalTerm_callOP] at h
    exact h
  -- Well-founded induction on the value of `m`.
  have key : ∀ v : OrdinalValue, ∀ a : Assignment, (∀ x, WellFormed env (a x)) →
      evalTerm env world a m = v.1 → (evalTerm env world a p).IsNonNil := by
    intro v
    refine Builtin.oLessThan_wellFounded.induction (C := fun v : OrdinalValue =>
      ∀ a : Assignment, (∀ x, WellFormed env (a x)) →
        evalTerm env world a m = v.1 → (evalTerm env world a p).IsNonNil) v ?_
    intro v ih a ha hm
    by_cases hNone : ∀ q ∈ qs, ¬ (evalTerm env world a q).IsNonNil
    · -- Base case: no test holds.
      have h := hBase a ha
      simp only [inductionBase, holds_neq_constNil, evalTerm_callImplies,
        Value.isNonNil_implies] at h
      apply h
      rw [isNonNil_evalTerm_and]
      intro t ht
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ht
      simpa using hNone q hq
    · -- Step case: the `i`-th test holds.
      push Not at hNone
      obtain ⟨q, hq, hqTrue⟩ := hNone
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
      have hi' : i < σss.length := lenProof ▸ hi
      have hStep := hSteps (inductionStep p qs[i] σss[i]) (by
        simp only [inductionSteps]
        exact List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩)
      have h := hStep a ha
      simp only [inductionStep, holds_neq_constNil, evalTerm_callImplies,
        Value.isNonNil_implies] at h
      apply h
      rw [isNonNil_evalTerm_and]
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact hqTrue
      obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp ht
      -- The substituted assignment is well-formed.
      have ha' := substAssignment_wellFormed (WellFormed env) env world a σ
        (wellFormed_evalConst env) (preservesWellFormed hValid hWorld) ha
      -- Its value of `m` is `O<` below the value of `m` under `a`.
      have hMeasure := hMeasures (inductionMeasure m qs[i] σ) (by
        simp only [inductionMeasures, List.mem_flatten]
        exact ⟨_, List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩,
          List.mem_map_of_mem hσ⟩) a ha
      simp only [inductionMeasure, holds_neq_constNil, evalTerm_callImplies,
        Value.isNonNil_implies, evalTerm_callOLessThan, evalTerm_subst] at hMeasure
      rw [evalTerm_subst]
      exact ih ⟨_, hOrd _ ha'⟩ (by rw [← hm]; exact hMeasure hqTrue) _ ha' rfl
  intro a ha
  rw [holds_neq_constNil]
  exact key ⟨_, hOrd a ha⟩ a ha rfl

end Rules

--------------------------------------------------------------------------------

/-!
## Soundness (M5)
-/

/--
Soundness of ACL2's logic in the model (M5):
if `φ` is provable from `Φ`, and every formula of `Φ` is true in the model,
then `φ` is true in the model.

It holds for every valid package environment `env`,
with the well-formedness predicate `WellFormed env`,
and every world `world` that preserves well-formedness.
The proof follows the derivation of `φ`, one `sound_…` lemma per inference rule.
-/
theorem trueInModel_of_isTheorem (env : PackageEnv) (hValid : env.Valid)
    (world : Dictionary) (hWorld : DictionaryPreserves (WellFormed env) world)
    (Φ : Finset Formula) (hΦ : ∀ ψ ∈ Φ, TrueInModel env world ψ)
    (φ : Formula) (h : IsTheorem Φ φ) :
    TrueInModel env world φ := by
  induction h with
  | fromAxiom φ hφ =>
    exact sound_fromAxiom env hValid world hWorld Φ hΦ φ hφ
  | fromBuiltinFormulaAxiom φ hφ =>
    exact sound_fromBuiltinFormulaAxiom env hValid world hWorld φ hφ
  | fromBuiltinTermAxiom t ht =>
    exact sound_fromBuiltinTermAxiom env hValid world hWorld t ht
  | propositional φ =>
    exact sound_propositional env hValid world hWorld φ
  | expansion φ1 φ2 _ ih =>
    exact sound_expansion env hValid world hWorld φ1 φ2 ih
  | contraction φ _ ih =>
    exact sound_contraction env hValid world hWorld φ ih
  | associativity φ1 φ2 φ3 _ ih =>
    exact sound_associativity env hValid world hWorld φ1 φ2 φ3 ih
  | cut φ1 φ2 φ3 _ _ ih1 ih2 =>
    exact sound_cut env hValid world hWorld φ1 φ2 φ3 ih1 ih2
  | instantiation φ σ _ ih =>
    exact sound_instantiation env hValid world hWorld φ σ ih
  | equalityFunc f n =>
    exact sound_equalityFunc env hValid world hWorld f n
  | induction p qs σss m lenProof _ _ _ _ ihBase ihSteps ihOrdinal ihMeasures =>
    exact sound_induction env hValid world hWorld p qs σss m lenProof
      ihBase ihSteps ihOrdinal ihMeasures

end ACL2.Model
