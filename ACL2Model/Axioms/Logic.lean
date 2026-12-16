/-
Copyright (C) 2026 Beneficial AI Foundation
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
-/

--------------------------------------------------------------------------------

import ACL2Model.Truth
import ACL2Model.Quoted
import ACL2Model.WellFormedness

--------------------------------------------------------------------------------

/-!
# Built-in Axioms about Logic, Types and Pairs

We prove that the built-in axioms of sub-step 13
(equality, the logical functions `IF`, `NOT`, `IMPLIES`, `IFF`, `BOOLEANP`,
the Boolean-valued recognizers, the disjointness of the kinds of values,
and pairs) are true in the model, exactly as they are stated in `ACL2.Logic`.

As in `Symbols.lean`, they are stated for a valid package environment `env`,
the well-formedness predicate `WellFormed env`, and every world (D16, D31).
None of the proofs uses validity or well-formedness (D35).
The exception is `axiomCarCons`, proved in Step 1:
it is stated for every package environment, valid or not, as in `Numbers.lean` (D16).
-/

--------------------------------------------------------------------------------

namespace ACL2.Model

open ACL2.Logic

--------------------------------------------------------------------------------

/-!
## Lemmas
-/

/-- `BOOLEANP` of `T` or `NIL`, written as a Lean truth value, is `T`. -/
@[simp] theorem Builtin.booleanp_ofBool (b : Bool) :
    Builtin.booleanp (Value.ofBool b) = Value.t := by
  cases b <;> simp [Builtin.booleanp]

@[simp] theorem Builtin.booleanp_t : Builtin.booleanp Value.t = Value.t := by
  simp [Builtin.booleanp]

@[simp] theorem Builtin.booleanp_nil : Builtin.booleanp Value.nil = Value.t := by
  simp [Builtin.booleanp]

/-- `<` returns `T` or `NIL`. -/
@[simp] theorem Builtin.booleanp_lessThan (x y : Value) :
    Builtin.booleanp (Builtin.lessThan x y) = Value.t := by
  unfold Builtin.lessThan
  exact Builtin.booleanp_ofBool _

/-- The definitions of the functions of sub-step 13 and of the recognizers they use. -/
local macro "simp_logic" : tactic =>
  `(tactic| simp [Builtin.«if», Builtin.not, Builtin.implies, Builtin.iff,
                  Builtin.equal, Builtin.consp, Builtin.car, Builtin.cdr, Builtin.cons,
                  Builtin.acl2Numberp, Builtin.characterp, Builtin.stringp, Builtin.symbolp,
                  Builtin.integerp, Builtin.rationalp, Builtin.complexRationalp,
                  Term.and, evalConst])

--------------------------------------------------------------------------------

section Axioms

variable (env : PackageEnv) (_hValid : env.Valid) (world : Dictionary)

include _hValid

set_option linter.unusedSectionVars false

/-!
## Equality
-/

/-- `axiomReflexivity`: `X = X`. -/
theorem trueInModel_axiomReflexivity :
    TrueInModel env world axiomReflexivity := by
  intro a _
  simp [axiomReflexivity]

/-- `axiomEqualityForEqual`: `X1 = Y1 → X2 = Y2 → X1 = X2 → Y1 = Y2`. -/
theorem trueInModel_axiomEqualityForEqual :
    TrueInModel env world axiomEqualityForEqual := by
  intro a _
  simp only [axiomEqualityForEqual, holds_impList, holds_eq]
  intro h
  have h1 := h (.eq varX1 varY1) (by simp)
  have h2 := h (.eq varX2 varY2) (by simp)
  have h3 := h (.eq varX1 varX2) (by simp)
  simp only [holds_eq] at h1 h2 h3
  rw [← h1, ← h2, h3]

/-!
## `T`, `EQUAL`, `IF`, `NOT`, `IMPLIES`, `IFF`, `BOOLEANP`
-/

/-- `axiomTIsNotNil`: `T ≠ NIL`. -/
theorem trueInModel_axiomTIsNotNil :
    TrueInModel env world axiomTIsNotNil := by
  intro a _
  simp [axiomTIsNotNil, evalConst]

/-- `axiomEqualDefT`: `X = Y → (EQUAL X Y) = T`. -/
theorem trueInModel_axiomEqualDefT :
    TrueInModel env world axiomEqualDefT := by
  intro a _
  simp [axiomEqualDefT, Builtin.equal]

/-- `axiomEqualDefNil`: `X ≠ Y → (EQUAL X Y) = NIL`. -/
theorem trueInModel_axiomEqualDefNil :
    TrueInModel env world axiomEqualDefNil := by
  intro a _
  simp [axiomEqualDefNil, Builtin.equal, evalConst]

/-- `axiomIfDefNil`: `X = NIL → (IF X Y Z) = Z`. -/
theorem trueInModel_axiomIfDefNil :
    TrueInModel env world axiomIfDefNil := by
  intro a _
  simp +contextual [axiomIfDefNil, Builtin.«if», evalConst]

/-- `axiomIfDefNotNil`: `X ≠ NIL → (IF X Y Z) = Y`. -/
theorem trueInModel_axiomIfDefNotNil :
    TrueInModel env world axiomIfDefNotNil := by
  intro a _
  simp +contextual [axiomIfDefNotNil, Builtin.«if», evalConst]

/-- `axiomNotDef`: `(NOT P) = (IF P NIL T)`. -/
theorem trueInModel_axiomNotDef :
    TrueInModel env world axiomNotDef := by
  intro a _
  simp only [axiomNotDef, holds_eq, evalTerm_callNot, evalTerm_callIf, evalTerm_constNil,
    evalTerm_symT]
  generalize evalTerm env world a varP = p
  by_cases hp : p = Value.nil <;> simp [Builtin.not, Builtin.«if», hp]

/-- `axiomImpliesDef`: `(IMPLIES P Q) = (IF P (IF Q T NIL) T)`. -/
theorem trueInModel_axiomImpliesDef :
    TrueInModel env world axiomImpliesDef := by
  intro a _
  simp only [axiomImpliesDef, holds_eq, evalTerm_callImplies, evalTerm_callIf,
    evalTerm_constNil, evalTerm_symT]
  generalize evalTerm env world a varP = p
  generalize evalTerm env world a varQ = q
  by_cases hp : p = Value.nil <;> by_cases hq : q = Value.nil <;>
    simp [Builtin.implies, Builtin.«if», hp, hq]

/-- `axiomIffDef`: `(IFF P Q) = (AND (IMPLIES P Q) (IMPLIES Q P))`. -/
theorem trueInModel_axiomIffDef :
    TrueInModel env world axiomIffDef := by
  intro a _
  simp only [axiomIffDef, Term.and, holds_eq, evalTerm_callIff, evalTerm_callIf,
    evalTerm_callImplies, evalTerm_constNil]
  generalize evalTerm env world a varP = p
  generalize evalTerm env world a varQ = q
  by_cases hp : p = Value.nil <;> by_cases hq : q = Value.nil <;>
    simp [Builtin.iff, Builtin.implies, Builtin.«if», hp, hq]

/-- `axiomBooleanpDef`: `(BOOLEANP X) = (IF (EQUAL X T) T (EQUAL X NIL))`. -/
theorem trueInModel_axiomBooleanpDef :
    TrueInModel env world axiomBooleanpDef := by
  intro a _
  simp only [axiomBooleanpDef, holds_eq, evalTerm_callBooleanp, evalTerm_callIf,
    evalTerm_callEqual, evalTerm_constNil, evalTerm_symT]
  generalize evalTerm env world a varX = x
  by_cases ht : x = Value.t
  · simp [Builtin.booleanp, Builtin.«if», Builtin.equal, ht]
  · simp [Builtin.booleanp, Builtin.«if», Builtin.equal, ht]

/-!
## Types
-/

/-- `axiomBooleanpComplexRationalp`: `COMPLEX-RATIONALP` returns `T` or `NIL`. -/
theorem trueInModel_axiomBooleanpComplexRationalp :
    TrueInModel env world (.neq axiomBooleanpComplexRationalp constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomBooleanpComplexRationalp, evalTerm_callBooleanp, evalTerm_callComplexRationalp]
  generalize evalTerm env world a varX = x
  cases x <;> simp_logic

/-- `axiomBooleanpRationalp`: `RATIONALP` returns `T` or `NIL`. -/
theorem trueInModel_axiomBooleanpRationalp :
    TrueInModel env world (.neq axiomBooleanpRationalp constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomBooleanpRationalp, evalTerm_callBooleanp, evalTerm_callRationalp]
  generalize evalTerm env world a varX = x
  cases x <;> simp_logic

/-- `axiomBooleanpIntegerp`: `INTEGERP` returns `T` or `NIL`. -/
theorem trueInModel_axiomBooleanpIntegerp :
    TrueInModel env world (.neq axiomBooleanpIntegerp constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomBooleanpIntegerp, evalTerm_callBooleanp, evalTerm_callIntegerp]
  generalize evalTerm env world a varX = x
  cases x <;> simp_logic

/-- `axiomBooleanpEqual`: `EQUAL` returns `T` or `NIL`. -/
theorem trueInModel_axiomBooleanpEqual :
    TrueInModel env world (.neq axiomBooleanpEqual constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomBooleanpEqual, evalTerm_callBooleanp, evalTerm_callEqual]
  generalize evalTerm env world a varX = x
  generalize evalTerm env world a varY = y
  cases x <;> simp_logic

/-- `axiomBooleanpConsp`: `CONSP` returns `T` or `NIL`. -/
theorem trueInModel_axiomBooleanpConsp :
    TrueInModel env world (.neq axiomBooleanpConsp constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomBooleanpConsp, evalTerm_callBooleanp, evalTerm_callConsp]
  generalize evalTerm env world a varX = x
  cases x <;> simp_logic

/-- `axiomBooleanpSymbolp`: `SYMBOLP` returns `T` or `NIL`. -/
theorem trueInModel_axiomBooleanpSymbolp :
    TrueInModel env world (.neq axiomBooleanpSymbolp constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomBooleanpSymbolp, evalTerm_callBooleanp, evalTerm_callSymbolp]
  generalize evalTerm env world a varX = x
  cases x <;> simp_logic

/-- `axiomBooleanpStringp`: `STRINGP` returns `T` or `NIL`. -/
theorem trueInModel_axiomBooleanpStringp :
    TrueInModel env world (.neq axiomBooleanpStringp constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomBooleanpStringp, evalTerm_callBooleanp, evalTerm_callStringp]
  generalize evalTerm env world a varX = x
  cases x <;> simp_logic

/-- `axiomBooleanpCharacterp`: `CHARACTERP` returns `T` or `NIL`. -/
theorem trueInModel_axiomBooleanpCharacterp :
    TrueInModel env world (.neq axiomBooleanpCharacterp constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomBooleanpCharacterp, evalTerm_callBooleanp, evalTerm_callCharacterp]
  generalize evalTerm env world a varX = x
  cases x <;> simp_logic

/-- `axiomBooleanpLessThan`: `<` returns `T` or `NIL`. -/
theorem trueInModel_axiomBooleanpLessThan :
    TrueInModel env world (.neq axiomBooleanpLessThan constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomBooleanpLessThan, evalTerm_callBooleanp, evalTerm_callLessThan]
  generalize evalTerm env world a varX = x
  generalize evalTerm env world a varY = y
  cases x <;> simp_logic

/-- `axiomDisjointness`: the five kinds of values do not overlap. -/
theorem trueInModel_axiomDisjointness :
    TrueInModel env world (.neq axiomDisjointness constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomDisjointness, Term.and, evalTerm_callIf, evalTerm_constNil,
    evalTerm_callImplies, evalTerm_callNot, evalTerm_callAcl2Numberp, evalTerm_callCharacterp,
    evalTerm_callConsp, evalTerm_callStringp, evalTerm_callSymbolp]
  generalize evalTerm env world a varX = x
  cases x <;> simp_logic

/-!
## Pairs
-/

/-- `axiomConspCons`: `(CONSP (CONS X Y))`. -/
theorem trueInModel_axiomConspCons :
    TrueInModel env world (.neq axiomConspCons constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp [axiomConspCons, Builtin.consp, Builtin.cons]

/-- `axiomCarCdrElim`: `(IMPLIES (CONSP X) (EQUAL (CONS (CAR X) (CDR X)) X))`. -/
theorem trueInModel_axiomCarCdrElim :
    TrueInModel env world (.neq axiomCarCdrElim constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomCarCdrElim, evalTerm_callImplies, evalTerm_callConsp, evalTerm_callEqual,
    evalTerm_callCons, evalTerm_callCar, evalTerm_callCdr]
  generalize evalTerm env world a varX = x
  cases x <;> simp_logic

omit _hValid in
/--
`axiomCarCons` is true in the model.

The axiom is the term `(EQUAL (CAR (CONS X Y)) X)`,
which stands for the formula `(EQUAL (CAR (CONS X Y)) X) ≠ NIL`.
This holds because `(CAR (CONS X Y))` is `X`,
so `EQUAL` returns `T`.
-/
theorem trueInModel_axiomCarCons
    (env : PackageEnv) (world : Dictionary) :
    TrueInModel env world (.neq axiomCarCons constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomCarCons, evalTerm_callEqual, evalTerm_callCar, evalTerm_callCons]
  rw [Value.isNonNil_equal]
  rfl

/-- `axiomCdrCons`: `(EQUAL (CDR (CONS X Y)) Y)`. -/
theorem trueInModel_axiomCdrCons :
    TrueInModel env world (.neq axiomCdrCons constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp [axiomCdrCons, Builtin.cdr, Builtin.cons]

/-- `axiomCompletionOfCar`: `(EQUAL (CAR X) (IF (CONSP X) (CAR X) NIL))`. -/
theorem trueInModel_axiomCompletionOfCar :
    TrueInModel env world (.neq axiomCompletionOfCar constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomCompletionOfCar, evalTerm_callEqual, evalTerm_callCar, evalTerm_callIf,
    evalTerm_callConsp, evalTerm_constNil]
  generalize evalTerm env world a varX = x
  cases x <;> simp_logic

/-- `axiomCompletionOfCdr`: `(EQUAL (CDR X) (IF (CONSP X) (CDR X) NIL))`. -/
theorem trueInModel_axiomCompletionOfCdr :
    TrueInModel env world (.neq axiomCompletionOfCdr constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomCompletionOfCdr, evalTerm_callEqual, evalTerm_callCdr, evalTerm_callIf,
    evalTerm_callConsp, evalTerm_constNil]
  generalize evalTerm env world a varX = x
  cases x <;> simp_logic

end Axioms

end ACL2.Model
