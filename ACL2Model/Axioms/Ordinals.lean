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
# Built-in Axioms about Ordinals and Bad Atoms

We prove that the last built-in axioms, those of sub-step 15
(the definitions of the ordinal functions, and the axioms about bad atoms),
are true in the model, exactly as they are stated in `ACL2.Logic`.

As in the other axiom files of Step 2, they are stated for a valid package
environment `env`, the well-formedness predicate `WellFormed env`,
and every world (D16, D31).
None of the proofs uses validity or well-formedness (D40).
-/

--------------------------------------------------------------------------------

namespace ACL2.Model

open ACL2.Logic

--------------------------------------------------------------------------------

/-!
## Lemmas
-/

/-- `NIL ≠ T`, the converse of `Value.t_ne_nil`. -/
@[simp] theorem Value.nil_ne_t : Value.nil ≠ Value.t :=
  fun h => Value.t_ne_nil h.symm

/-- `O<` of a non-pair is `oLessThanFinite`. -/
theorem Builtin.oLessThan_of_not_cons {x : Value} (h : ∀ a d, x ≠ .cons a d) (y : Value) :
    Builtin.oLessThan x y = Builtin.oLessThanFinite x y := by
  cases x with
  | cons a d => exact absurd rfl (h a d)
  | _ => rfl

/-- `O<` of a pair and a non-pair is `NIL`. -/
theorem Builtin.oLessThan_cons_of_not_cons (xa xd : Value) {y : Value}
    (h : ∀ a d, y ≠ .cons a d) :
    Builtin.oLessThan (.cons xa xd) y = .nil := by
  cases y with
  | cons a d => exact absurd rfl (h a d)
  | _ => rfl

/--
`O<` of two pairs, one step unfolded, in the form of `axiomOLessThanDef`:
the recursive call is on the two first exponents, whatever they are.

When the `CAR` of `x` is not a pair, the definition calls `oLessThanFinite NIL …`;
the first exponent of `x` is then `NIL`, a non-pair,
so this is `O<` of the first exponents as well.
-/
theorem Builtin.oLessThan_cons_cons (xa xd ya yd : Value) :
    Builtin.oLessThan (.cons xa xd) (.cons ya yd) =
      if Builtin.oFirstExpt (.cons xa xd) ≠ Builtin.oFirstExpt (.cons ya yd) then
        Builtin.oLessThan (Builtin.oFirstExpt (.cons xa xd)) (Builtin.oFirstExpt (.cons ya yd))
      else if Builtin.oFirstCoeff (.cons xa xd) ≠ Builtin.oFirstCoeff (.cons ya yd) then
        Builtin.lessThan (Builtin.oFirstCoeff (.cons xa xd)) (Builtin.oFirstCoeff (.cons ya yd))
      else Builtin.oLessThan xd yd := by
  rw [Builtin.oLessThan.eq_def]
  simp only
  split
  · cases xa with
    | cons ex c => rfl
    | _ =>
      -- The first exponent of `x` is `NIL`, a non-pair.
      simp only [Builtin.oFirstExpt]
      rw [Builtin.oLessThan_of_not_cons (by simp [Value.nil])]
  · rfl

--------------------------------------------------------------------------------

/-- The definitions of the functions of sub-step 15 and the recognizers they use. -/
local macro "simp_ordinals" : tactic =>
  `(tactic| simp [Builtin.oFinp, Builtin.oFirstExpt, Builtin.oFirstCoeff, Builtin.oRst,
                  Builtin.badAtom, Builtin.badAtomLeq, Builtin.atom, Builtin.car, Builtin.cdr,
                  Builtin.consp, Builtin.acl2Numberp, Builtin.symbolp, Builtin.characterp,
                  Builtin.stringp, Builtin.«if», Builtin.not, Builtin.implies, Builtin.equal,
                  Term.and, Term.or, Term.caar, Term.cdar, evalConst])

--------------------------------------------------------------------------------

section Axioms

variable (env : PackageEnv) (_hValid : env.Valid) (world : Dictionary)

include _hValid

set_option linter.unusedSectionVars false

/-!
## Ordinals
-/

/-- `axiomOFinpDef`: `(O-FINP X) = (ATOM X)`. -/
theorem trueInModel_axiomOFinpDef :
    TrueInModel env world axiomOFinpDef := by
  intro a _
  simp only [axiomOFinpDef, holds_eq, evalTerm_callOFinp, evalTerm_callAtom]
  generalize evalTerm env world a varX = x
  cases x <;> rfl

/-- `axiomOFirstExptDef`: `(O-FIRST-EXPT X) = (IF (O-FINP X) 0 (CAAR X))`. -/
theorem trueInModel_axiomOFirstExptDef :
    TrueInModel env world axiomOFirstExptDef := by
  intro a _
  simp only [axiomOFirstExptDef, Term.caar, holds_eq, evalTerm_callOFirstExpt, evalTerm_callIf,
    evalTerm_callOFinp, evalTerm_callCar, evalTerm_constZero]
  generalize evalTerm env world a varX = x
  cases x with
  | cons xa xd => cases xa <;> simp_ordinals
  | _ => simp_ordinals

/-- `axiomOFirstCoeffDef`: `(O-FIRST-COEFF X) = (IF (O-FINP X) X (CDAR X))`. -/
theorem trueInModel_axiomOFirstCoeffDef :
    TrueInModel env world axiomOFirstCoeffDef := by
  intro a _
  simp only [axiomOFirstCoeffDef, Term.cdar, holds_eq, evalTerm_callOFirstCoeff, evalTerm_callIf,
    evalTerm_callOFinp, evalTerm_callCar, evalTerm_callCdr]
  generalize evalTerm env world a varX = x
  cases x with
  | cons xa xd => cases xa <;> simp_ordinals
  | _ => simp_ordinals

/-- `axiomORstDef`: `(O-RST X) = (CDR X)`. -/
theorem trueInModel_axiomORstDef :
    TrueInModel env world axiomORstDef := by
  intro a _
  simp only [axiomORstDef, holds_eq, evalTerm_callORst, evalTerm_callCdr]
  generalize evalTerm env world a varX = x
  cases x <;> rfl

/-- `axiomOLessThanDef`: the definition of `O<`. -/
theorem trueInModel_axiomOLessThanDef :
    TrueInModel env world axiomOLessThanDef := by
  intro a _
  simp only [axiomOLessThanDef, Term.or, holds_eq, evalTerm_callOLessThan, evalTerm_callIf,
    evalTerm_callOFinp, evalTerm_callNot, evalTerm_callLessThan, evalTerm_callEqual,
    evalTerm_callOFirstExpt, evalTerm_callOFirstCoeff, evalTerm_callORst, evalTerm_constNil]
  generalize evalTerm env world a varX = x
  generalize evalTerm env world a varY = y
  cases x with
  | cons xa xd =>
    cases y with
    | cons ya yd =>
      -- Two pairs: first exponents, then first coefficients, then rests.
      rw [Builtin.oLessThan_cons_cons]
      by_cases hE : Builtin.oFirstExpt (.cons xa xd) = Builtin.oFirstExpt (.cons ya yd) <;>
        by_cases hC : Builtin.oFirstCoeff (.cons xa xd) = Builtin.oFirstCoeff (.cons ya yd) <;>
        simp [Builtin.oFinp, Builtin.oRst, Builtin.«if», Builtin.not, Builtin.equal, hE, hC]
    | _ =>
      -- A pair is never below a non-pair.
      rw [Builtin.oLessThan_cons_of_not_cons _ _ (by simp)]
      simp [Builtin.oFinp, Builtin.«if»]
  | _ =>
    -- A non-pair: below every pair, and `<` against a non-pair.
    rw [Builtin.oLessThan_of_not_cons (by simp)]
    cases y <;> simp [Builtin.oLessThanFinite, Builtin.oFinp, Builtin.«if», Builtin.not]

/-- `axiomOPDef`: the definition of `O-P`. -/
theorem trueInModel_axiomOPDef :
    TrueInModel env world axiomOPDef := by
  intro a _
  simp only [axiomOPDef, Term.and, holds_eq, evalTerm_callOP, evalTerm_callIf,
    evalTerm_callOFinp, evalTerm_callNatp, evalTerm_callConsp, evalTerm_callCar,
    evalTerm_callNot, evalTerm_callEqual, evalTerm_constZero, evalTerm_callOFirstExpt,
    evalTerm_callPosp, evalTerm_callOFirstCoeff, evalTerm_callORst, evalTerm_callOLessThan,
    evalTerm_constNil]
  generalize evalTerm env world a varX = x
  cases x with
  | cons xa xd =>
    cases xa with
    | cons e c =>
      -- The `CAR` is a pair `(e . c)`: the five conditions, then the comparison.
      rw [Builtin.oP]
      by_cases h1 : Builtin.oP e = .nil <;> by_cases h2 : e = .number 0 0 <;>
        by_cases h3 : Builtin.posp c = .nil <;> by_cases h4 : Builtin.oP xd = .nil <;>
        simp [Builtin.oFinp, Builtin.oFirstExpt, Builtin.oFirstCoeff, Builtin.oRst,
          Builtin.consp, Builtin.car, Builtin.«if», Builtin.not, Builtin.equal,
          h1, h2, h3, h4, eq_comm]
    | _ => simp [Builtin.oP, Builtin.oFinp, Builtin.consp, Builtin.car, Builtin.«if»]
  | _ => simp [Builtin.oP, Builtin.oFinp, Builtin.«if»]

/-!
## Bad Atoms
-/

/-- `axiomBadAtomDef`: a bad atom is none of the five kinds of values. -/
theorem trueInModel_axiomBadAtomDef :
    TrueInModel env world axiomBadAtomDef := by
  intro a _
  simp only [axiomBadAtomDef, Term.or, holds_eq, evalTerm_callBadAtom, evalTerm_callNot,
    evalTerm_callIf, evalTerm_callConsp, evalTerm_callAcl2Numberp, evalTerm_callSymbolp,
    evalTerm_callCharacterp, evalTerm_callStringp]
  generalize evalTerm env world a varX = x
  cases x <;> simp_ordinals

/-- `axiomBooleanpBadAtomLeq`: `BAD-ATOM<=` returns `T` or `NIL`. -/
theorem trueInModel_axiomBooleanpBadAtomLeq :
    TrueInModel env world (.neq axiomBooleanpBadAtomLeq constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomBooleanpBadAtomLeq, Term.or, evalTerm_callIf, evalTerm_callEqual,
    evalTerm_callBadAtomLeq, evalTerm_symT, evalTerm_constNil]
  simp_ordinals

/-- `axiomBadAtomLeqAntisymmetric`: antisymmetry of `BAD-ATOM<=` on bad atoms. -/
theorem trueInModel_axiomBadAtomLeqAntisymmetric :
    TrueInModel env world (.neq axiomBadAtomLeqAntisymmetric constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomBadAtomLeqAntisymmetric, Term.and, evalTerm_callImplies, evalTerm_callIf,
    evalTerm_callBadAtom, evalTerm_callBadAtomLeq, evalTerm_callEqual, evalTerm_constNil]
  simp_ordinals

/-- `axiomBadAtomLeqTransitive`: transitivity of `BAD-ATOM<=` on bad atoms. -/
theorem trueInModel_axiomBadAtomLeqTransitive :
    TrueInModel env world (.neq axiomBadAtomLeqTransitive constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomBadAtomLeqTransitive, Term.and, evalTerm_callImplies, evalTerm_callIf,
    evalTerm_callBadAtom, evalTerm_callBadAtomLeq, evalTerm_constNil]
  simp_ordinals

/-- `axiomBadAtomLeqTotal`: totality of `BAD-ATOM<=` on bad atoms. -/
theorem trueInModel_axiomBadAtomLeqTotal :
    TrueInModel env world (.neq axiomBadAtomLeqTotal constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomBadAtomLeqTotal, Term.and, Term.or, evalTerm_callImplies, evalTerm_callIf,
    evalTerm_callBadAtom, evalTerm_callBadAtomLeq, evalTerm_constNil]
  simp_ordinals

end Axioms

end ACL2.Model
