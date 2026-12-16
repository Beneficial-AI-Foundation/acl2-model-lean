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
# Built-in Axioms about Lengths and Counts

We prove that the built-in axioms of sub-step 14
(the definitions of `POSP`, `LEN`, `LENGTH`, `INTEGER-ABS` and `ACL2-COUNT`,
and the type of `ACL2-COUNT`) are true in the model,
exactly as they are stated in `ACL2.Logic`.

As in `SymbolAxioms.lean` and `LogicAxioms.lean`, they are stated
for a valid package environment `env`, the well-formedness predicate
`WellFormed env`, and every world (D16, D31).
None of the proofs uses validity or well-formedness (D37).
-/

--------------------------------------------------------------------------------

namespace ACL2.Model

open ACL2.Logic

--------------------------------------------------------------------------------

/-!
## Lemmas about Rationals
-/

/-- A rational with denominator 1 is its numerator. -/
theorem Rat.eq_num_of_den_eq_one {q : Rat} (h : q.den = 1) : q = (q.num : Rat) :=
  Rat.ext (by simp) (by simp [h])

/-- The absolute value of an integer, as a natural number, read as a rational. -/
theorem Rat.natAbs_cast (n : Int) :
    ((n.natAbs : Nat) : Rat) = if (n : Rat) < 0 then -(n : Rat) else (n : Rat) := by
  by_cases h : n < 0
  · have h1 : (n : Rat) < 0 := by exact_mod_cast h
    have h2 : ((n.natAbs : Nat) : Int) = -n := by omega
    simp only [h1, ↓reduceIte]
    rw [← Rat.intCast_natCast, h2, Rat.intCast_neg]
  · have h1 : ¬ (n : Rat) < 0 := by exact_mod_cast h
    have h2 : ((n.natAbs : Nat) : Int) = n := by omega
    simp only [h1, ↓reduceIte]
    rw [← Rat.intCast_natCast, h2]

/-!
## Lemmas about the Functions
-/

/-- `BINARY-+` of two numbers adds their parts. -/
@[simp] theorem Builtin.binaryPlus_number (a b c d : Rat) :
    Builtin.binaryPlus (.number a b) (.number c d) = .number (a + c) (b + d) :=
  rfl

/-- `INTEGER-ABS` of an integer is its absolute value. -/
theorem Builtin.integerAbs_intCast (n : Int) :
    Builtin.integerAbs (.number (n : Rat) 0) = .number (n.natAbs : Nat) 0 := by
  simp [Builtin.integerAbs, Rat.natAbs_cast]

/-- A list of characters has as many elements as there are characters. -/
theorem Builtin.lenNat_listOfCharacters (codes : List UInt8) :
    Builtin.lenNat (Builtin.listOfCharacters codes) = codes.length := by
  induction codes with
  | nil => rfl
  | cons c cs ih => simp [Builtin.listOfCharacters, Builtin.lenNat, ih, Nat.add_comm]

--------------------------------------------------------------------------------

section Axioms

variable (env : PackageEnv) (_hValid : env.Valid) (world : Dictionary)

include _hValid

set_option linter.unusedSectionVars false

/-- `axiomPospDef`: `(POSP X) = (AND (INTEGERP X) (< 0 X))`. -/
theorem trueInModel_axiomPospDef :
    TrueInModel env world axiomPospDef := by
  intro a _
  simp only [axiomPospDef, Term.and, holds_eq, evalTerm_callPosp, evalTerm_callIf,
    evalTerm_callIntegerp, evalTerm_callLessThan, evalTerm_constZero, evalTerm_constNil]
  generalize evalTerm env world a varX = x
  cases x with
  | number re im =>
    by_cases hIm : im = 0 <;> by_cases hDen : re.den = 1 <;>
      simp [Builtin.posp, Builtin.integerp, Builtin.«if», Builtin.lessThan,
        Builtin.numberParts, hIm, hDen]
  | _ => simp [Builtin.posp, Builtin.integerp, Builtin.«if»]

/-- `axiomLenDef`: `(LEN X) = (IF (CONSP X) (+ 1 (LEN (CDR X))) 0)`. -/
theorem trueInModel_axiomLenDef :
    TrueInModel env world axiomLenDef := by
  intro a _
  simp only [axiomLenDef, Term.add, holds_eq, evalTerm_callLen, evalTerm_callIf,
    evalTerm_callConsp, evalTerm_callBinaryPlus, evalTerm_callCdr, evalTerm_constOne,
    evalTerm_constZero]
  generalize evalTerm env world a varX = x
  cases x with
  | cons h rest =>
    simp [Builtin.len, Builtin.lenNat, Builtin.consp, Builtin.cdr, Builtin.«if», Rat.add_zero]
  | _ => simp [Builtin.len, Builtin.lenNat, Builtin.consp, Builtin.«if»]

/-- `axiomLengthDef`: `(LENGTH X) = (IF (STRINGP X) (LEN (COERCE X 'LIST)) (LEN X))`. -/
theorem trueInModel_axiomLengthDef :
    TrueInModel env world axiomLengthDef := by
  intro a _
  simp only [axiomLengthDef, holds_eq, evalTerm_callLength, evalTerm_callIf,
    evalTerm_callStringp, evalTerm_callLen, evalTerm_callCoerce, evalTerm_symList]
  generalize evalTerm env world a varX = x
  cases x with
  | string codes =>
    simp [Builtin.length, Builtin.stringp, Builtin.«if», Builtin.coerce, Builtin.len,
      Builtin.lenNat_listOfCharacters]
  | _ => simp [Builtin.length, Builtin.stringp, Builtin.«if»]

/-- `axiomIntegerAbsDef`: `(INTEGER-ABS X) = (IF (INTEGERP X) (IF (< X 0) (- X) X) 0)`. -/
theorem trueInModel_axiomIntegerAbsDef :
    TrueInModel env world axiomIntegerAbsDef := by
  intro a _
  simp only [axiomIntegerAbsDef, Term.neg, holds_eq, evalTerm_callIntegerAbs, evalTerm_callIf,
    evalTerm_callIntegerp, evalTerm_callLessThan, evalTerm_callUnaryMinus, evalTerm_constZero]
  generalize evalTerm env world a varX = x
  cases x with
  | number re im =>
    by_cases hIm : im = 0 <;> by_cases hDen : re.den = 1 <;> by_cases hNeg : re < 0 <;>
      simp [Builtin.integerAbs, Builtin.integerp, Builtin.«if», Builtin.lessThan,
        Builtin.unaryMinus, Builtin.numberParts, hIm, hDen, hNeg]
  | _ => simp [Builtin.integerAbs, Builtin.integerp, Builtin.«if»]

/--
`axiomAcl2CountDef`: the definition of `ACL2-COUNT`,
with the cases of pairs, integers, other rationals, complex numbers, strings,
and everything else.
-/
theorem trueInModel_axiomAcl2CountDef :
    TrueInModel env world axiomAcl2CountDef := by
  intro a _
  simp only [axiomAcl2CountDef, Term.add, holds_eq, evalTerm_callAcl2Count, evalTerm_callIf,
    evalTerm_callConsp, evalTerm_callBinaryPlus, evalTerm_callCar, evalTerm_callCdr,
    evalTerm_callRationalp, evalTerm_callIntegerp, evalTerm_callIntegerAbs,
    evalTerm_callNumerator, evalTerm_callDenominator, evalTerm_callComplexRationalp,
    evalTerm_callRealpart, evalTerm_callImagpart, evalTerm_callStringp, evalTerm_callLength,
    evalTerm_constOne, evalTerm_constZero]
  generalize evalTerm env world a varX = x
  cases x with
  | cons h rest =>
    -- A pair: 1 + count of the CAR + count of the CDR.
    simp only [Builtin.acl2Count, Builtin.acl2CountNat, Builtin.consp, Builtin.car,
      Builtin.cdr, Builtin.«if», Builtin.binaryPlus_number]
    simp only [Value.t_ne_nil, ite_false, Value.number.injEq]
    push_cast
    exact ⟨by grind, by grind⟩
  | number re im =>
    by_cases hIm : im = 0
    · subst hIm
      by_cases hDen : re.den = 1
      · -- An integer: its absolute value. `re` is its own numerator.
        simp [Builtin.acl2Count, Builtin.acl2CountNat, Builtin.rationalCount, Builtin.consp,
          Builtin.rationalp, Builtin.integerp, Builtin.«if», hDen]
        conv_rhs => rw [Rat.eq_num_of_den_eq_one hDen, Builtin.integerAbs_intCast]
      · -- A rational that is not an integer: |numerator| + denominator.
        simp [Builtin.acl2Count, Builtin.acl2CountNat, Builtin.rationalCount, Builtin.consp,
          Builtin.rationalp, Builtin.integerp, Builtin.«if», hDen, Builtin.numerator,
          Builtin.denominator, Builtin.integerAbs_intCast, Rat.add_zero]
    · -- A complex number: 1 + count of the real part + count of the imaginary part,
      -- where the real and imaginary parts are rationals.
      simp [Builtin.acl2Count, Builtin.acl2CountNat, Builtin.rationalCount, Builtin.consp,
        Builtin.rationalp, Builtin.complexRationalp, Builtin.realpart, Builtin.imagpart,
        Builtin.numberParts, Builtin.«if», hIm, Rat.add_zero, Rat.add_assoc]
  | string codes =>
    simp [Builtin.acl2Count, Builtin.acl2CountNat, Builtin.consp, Builtin.rationalp,
      Builtin.complexRationalp, Builtin.stringp, Builtin.length, Builtin.«if»]
  | character c =>
    simp [Builtin.acl2Count, Builtin.acl2CountNat, Builtin.consp, Builtin.rationalp,
      Builtin.complexRationalp, Builtin.stringp, Builtin.«if»]
  | symbol sym =>
    simp [Builtin.acl2Count, Builtin.acl2CountNat, Builtin.consp, Builtin.rationalp,
      Builtin.complexRationalp, Builtin.stringp, Builtin.«if»]

/-- `axiomAcl2CountType`: `(AND (INTEGERP (ACL2-COUNT X)) (<= 0 (ACL2-COUNT X)))`. -/
theorem trueInModel_axiomAcl2CountType :
    TrueInModel env world (.neq axiomAcl2CountType constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomAcl2CountType, Term.and, Term.leq, evalTerm_callIf, evalTerm_callIntegerp,
    evalTerm_callNot, evalTerm_callLessThan, evalTerm_callAcl2Count, evalTerm_constZero,
    evalTerm_constNil]
  generalize evalTerm env world a varX = x
  simp [Builtin.acl2Count, Builtin.integerp, Builtin.lessThan, Builtin.numberParts,
    Builtin.«if», Builtin.not, Value.IsNonNil]
  -- A count is a natural number, so it is not negative.
  rw [Rat.not_lt]
  exact_mod_cast Nat.zero_le _

end Axioms

end ACL2.Model
