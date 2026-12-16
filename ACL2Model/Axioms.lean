/-
Copyright (C) 2026 Beneficial AI Foundation
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
-/

--------------------------------------------------------------------------------

import ACL2Model.Truth
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

--------------------------------------------------------------------------------

/-!
# Truth of the Built-in Axioms in the Model

We prove that built-in axioms of the logic (see `ACL2.Logic.formulaAxioms`
and `ACL2.Logic.termAxioms`) are true in the model,
exactly as they are stated in `ACL2.Logic`.

An axiom expressed as a formula `φ` must satisfy `TrueInModel _ _ φ`.
An axiom expressed as a term `t` stands for the formula `t ≠ NIL` [PDL:9.1],
as in the `fromBuiltinTermAxiom` rule of `ACL2.Logic.IsTheorem`,
so it must satisfy `TrueInModel _ _ (.neq t constNil)`.

The axioms proved in this file
(listed in `docs/AXIOMS.md`)
hold in every package environment
and for every dictionary of non-built-in functions;
their proofs never use the well-formedness of the assignment (D46).
This is not expected of all axioms:
those about symbols and packages, in particular,
need a valid environment and the predicate `WellFormed env`,
which excludes non-canonical symbols such as `ACL2::CAR` (D16, D27).
-/

--------------------------------------------------------------------------------

namespace ACL2.Model

open ACL2.Logic

--------------------------------------------------------------------------------

/--
`axiomNatpDef` is true in the model.

The axiom is
`(NATP X) = (IF (INTEGERP X) (NOT (< X 0)) NIL)`,
after expanding the `AND` and `<=` abbreviations.
For a non-integer `X`, both sides are `NIL`;
for an integer `X`, both sides say `0 ≤ X`.
-/
theorem trueInModel_axiomNatpDef
    (env : PackageEnv) (world : Dictionary) :
    TrueInModel env world axiomNatpDef := by
  intro a _
  simp only [axiomNatpDef, Term.and, Term.leq, holds_eq,
             evalTerm_callNatp, evalTerm_callIf, evalTerm_callIntegerp,
             evalTerm_callNot, evalTerm_callLessThan,
             evalTerm_constZero, evalTerm_constNil]
  generalize evalTerm env world a varX = v
  cases v with
  | number re im =>
    simp only [Builtin.natp, Builtin.integerp, Builtin.«if», Builtin.not,
               Builtin.lessThan, Builtin.numberParts]
    by_cases hInt : im = 0 ∧ re.den = 1
    · obtain ⟨hIm, hDen⟩ := hInt
      subst hIm
      -- Left: `0 ≤ re`; right: the negation of `re < 0`.
      -- Mathlib's order on `ℚ` (imported for the tactics below) relates them.
      simp [hDen]
    · have hNat : ¬ (im = 0 ∧ re.den = 1 ∧ 0 ≤ re) := by
        intro h
        exact hInt ⟨h.1, h.2.1⟩
      simp only [Value.ofBool, decide_eq_true_eq] at *
      simp [hInt, hNat]
  | character code => simp [Builtin.natp, Builtin.integerp, Builtin.«if»]
  | string chars => simp [Builtin.natp, Builtin.integerp, Builtin.«if»]
  | symbol sym => simp [Builtin.natp, Builtin.integerp, Builtin.«if»]
  | cons car cdr => simp [Builtin.natp, Builtin.integerp, Builtin.«if»]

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

/--
`axiomCommutativityOfPlus` is true in the model.

The axiom is the term `(EQUAL (BINARY-+ X Y) (BINARY-+ Y X))`,
which stands for the formula `(EQUAL (BINARY-+ X Y) (BINARY-+ Y X)) ≠ NIL`.
This holds because `BINARY-+` adds real and imaginary parts,
and addition of rationals is commutative.
-/
theorem trueInModel_axiomCommutativityOfPlus
    (env : PackageEnv) (world : Dictionary) :
    TrueInModel env world (.neq axiomCommutativityOfPlus constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomCommutativityOfPlus, Term.add, evalTerm_callEqual,
             evalTerm_callBinaryPlus]
  rw [Value.isNonNil_equal]
  simp only [Builtin.binaryPlus]
  rw [Rat.add_comm (Builtin.numberParts (evalTerm env world a varX)).1,
      Rat.add_comm (Builtin.numberParts (evalTerm env world a varX)).2]

/--
`axiomCompletionOfPlus` is true in the model.

The axiom is the term
`(EQUAL (BINARY-+ X Y)
        (IF (ACL2-NUMBERP X)
            (IF (ACL2-NUMBERP Y) (BINARY-+ X Y) X)
            (IF (ACL2-NUMBERP Y) Y 0)))`,
which stands for that term `≠ NIL`.
It says that a non-number argument of `BINARY-+` is treated as 0.
This holds because `Builtin.binaryPlus` treats non-numbers as 0
before adding, and adding 0 changes nothing.
-/
theorem trueInModel_axiomCompletionOfPlus
    (env : PackageEnv) (world : Dictionary) :
    TrueInModel env world (.neq axiomCompletionOfPlus constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomCompletionOfPlus, Term.add, evalTerm_callEqual,
             evalTerm_callBinaryPlus, evalTerm_callIf, evalTerm_callAcl2Numberp,
             evalTerm_constZero]
  rw [Value.isNonNil_equal]
  generalize evalTerm env world a varX = x
  generalize evalTerm env world a varY = y
  cases x <;> cases y <;>
    simp [Builtin.binaryPlus, Builtin.numberParts, Builtin.acl2Numberp,
          Builtin.«if», Value.t_ne_nil]

--------------------------------------------------------------------------------

/-!
## Arithmetic Operations (Sub-step 8)

The lemmas `Builtin.binaryPlus_eq` and so on say that
each arithmetic operation returns the number
whose parts are computed from the parts of the arguments
(`Builtin.numberParts`, which treats a non-number as 0).
With them, an algebraic axiom reduces to two identities on rationals,
one for the real part and one for the imaginary part,
which `ring` proves.
-/

@[simp] theorem Builtin.numberParts_number (re im : Rat) :
    Builtin.numberParts (.number re im) = (re, im) := rfl

theorem Builtin.binaryPlus_eq (x y : Value) :
    Builtin.binaryPlus x y
      = .number ((Builtin.numberParts x).1 + (Builtin.numberParts y).1)
                ((Builtin.numberParts x).2 + (Builtin.numberParts y).2) := rfl

theorem Builtin.unaryMinus_eq (x : Value) :
    Builtin.unaryMinus x
      = .number (-(Builtin.numberParts x).1) (-(Builtin.numberParts x).2) := rfl

theorem Builtin.binaryTimes_eq (x y : Value) :
    Builtin.binaryTimes x y
      = .number ((Builtin.numberParts x).1 * (Builtin.numberParts y).1
                   - (Builtin.numberParts x).2 * (Builtin.numberParts y).2)
                ((Builtin.numberParts x).1 * (Builtin.numberParts y).2
                   + (Builtin.numberParts x).2 * (Builtin.numberParts y).1) := rfl

/--
The reciprocal is given by one formula for every value.
When both parts are 0, the formula divides by 0,
which gives 0 in Lean, as the explicit case of `Builtin.unarySlash` does.
-/
theorem Builtin.unarySlash_eq (x : Value) :
    Builtin.unarySlash x
      = .number ((Builtin.numberParts x).1
                   / ((Builtin.numberParts x).1 * (Builtin.numberParts x).1
                      + (Builtin.numberParts x).2 * (Builtin.numberParts x).2))
                (-(Builtin.numberParts x).2
                   / ((Builtin.numberParts x).1 * (Builtin.numberParts x).1
                      + (Builtin.numberParts x).2 * (Builtin.numberParts x).2)) := by
  unfold Builtin.unarySlash
  generalize Builtin.numberParts x = p
  obtain ⟨re, im⟩ := p
  dsimp only
  split_ifs with h
  · simp [h.1, h.2]
  · rfl

/-- The real and imaginary parts of a rational number are both 0 only for 0. -/
theorem Rat.mul_self_add_mul_self_eq_zero {re im : Rat}
    (h : re * re + im * im = 0) : re = 0 ∧ im = 0 := by
  constructor <;> nlinarith [mul_self_nonneg re, mul_self_nonneg im]

theorem trueInModel_axiomFixDef
    (env : PackageEnv) (world : Dictionary) :
    TrueInModel env world axiomFixDef := by
  intro a _
  rw [axiomFixDef, holds_eq]
  simp only [evalTerm_callFix, evalTerm_callIf, evalTerm_callAcl2Numberp,
             evalTerm_constZero]
  generalize evalTerm env world a varX = x
  cases x <;> simp [Builtin.fix, Builtin.acl2Numberp, Builtin.«if», Value.t_ne_nil]

theorem trueInModel_axiomClosure
    (env : PackageEnv) (world : Dictionary) :
    TrueInModel env world (.neq axiomClosure constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomClosure, Term.and, Term.add, Term.mul, Term.neg, Term.inv,
             evalTerm_callIf, evalTerm_callAcl2Numberp, evalTerm_callBinaryPlus,
             evalTerm_callBinaryTimes, evalTerm_callUnaryMinus,
             evalTerm_callUnarySlash, evalTerm_constNil]
  simp [Builtin.binaryPlus_eq, Builtin.binaryTimes_eq, Builtin.unaryMinus_eq,
        Builtin.unarySlash_eq, Builtin.acl2Numberp, Builtin.«if», Value.t_ne_nil,
        Value.IsNonNil]

theorem trueInModel_axiomAssociativityOfPlus
    (env : PackageEnv) (world : Dictionary) :
    TrueInModel env world (.neq axiomAssociativityOfPlus constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomAssociativityOfPlus, Term.add, evalTerm_callEqual,
             evalTerm_callBinaryPlus]
  rw [Value.isNonNil_equal]
  simp only [Builtin.binaryPlus_eq, Builtin.numberParts_number, Value.number.injEq]
  constructor <;> ring

theorem trueInModel_axiomUnicityOf0
    (env : PackageEnv) (world : Dictionary) :
    TrueInModel env world (.neq axiomUnicityOf0 constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomUnicityOf0, Term.add, evalTerm_callEqual, evalTerm_callBinaryPlus,
             evalTerm_callFix, evalTerm_constZero]
  rw [Value.isNonNil_equal]
  generalize evalTerm env world a varX = x
  cases x <;> simp [Builtin.binaryPlus_eq, Builtin.fix, Builtin.numberParts]

theorem trueInModel_axiomInverseOfPlus
    (env : PackageEnv) (world : Dictionary) :
    TrueInModel env world (.neq axiomInverseOfPlus constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomInverseOfPlus, Term.add, Term.neg, evalTerm_callEqual,
             evalTerm_callBinaryPlus, evalTerm_callUnaryMinus, evalTerm_constZero]
  rw [Value.isNonNil_equal]
  simp only [Builtin.binaryPlus_eq, Builtin.unaryMinus_eq, Builtin.numberParts_number,
             Value.number.injEq]
  constructor <;> ring

theorem trueInModel_axiomAssociativityOfTimes
    (env : PackageEnv) (world : Dictionary) :
    TrueInModel env world (.neq axiomAssociativityOfTimes constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomAssociativityOfTimes, Term.mul, evalTerm_callEqual,
             evalTerm_callBinaryTimes]
  rw [Value.isNonNil_equal]
  simp only [Builtin.binaryTimes_eq, Builtin.numberParts_number, Value.number.injEq]
  constructor <;> ring

theorem trueInModel_axiomCommutativityOfTimes
    (env : PackageEnv) (world : Dictionary) :
    TrueInModel env world (.neq axiomCommutativityOfTimes constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomCommutativityOfTimes, Term.mul, evalTerm_callEqual,
             evalTerm_callBinaryTimes]
  rw [Value.isNonNil_equal]
  simp only [Builtin.binaryTimes_eq, Value.number.injEq]
  constructor <;> ring

theorem trueInModel_axiomUnicityOf1
    (env : PackageEnv) (world : Dictionary) :
    TrueInModel env world (.neq axiomUnicityOf1 constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomUnicityOf1, Term.mul, evalTerm_callEqual, evalTerm_callBinaryTimes,
             evalTerm_callFix, evalTerm_constOne]
  rw [Value.isNonNil_equal]
  generalize evalTerm env world a varX = x
  cases x <;> simp [Builtin.binaryTimes_eq, Builtin.fix, Builtin.numberParts]

theorem trueInModel_axiomInverseOfTimes
    (env : PackageEnv) (world : Dictionary) :
    TrueInModel env world (.neq axiomInverseOfTimes constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomInverseOfTimes, Term.and, Term.mul, Term.inv, evalTerm_callImplies,
             evalTerm_callIf, evalTerm_callAcl2Numberp, evalTerm_callNot,
             evalTerm_callEqual, evalTerm_callBinaryTimes, evalTerm_callUnarySlash,
             evalTerm_constZero, evalTerm_constOne, evalTerm_constNil]
  generalize evalTerm env world a varX = x
  cases x with
  | number re im =>
    by_cases h0 : re = 0 ∧ im = 0
    · simp [h0, Builtin.implies, Builtin.«if», Builtin.not, Builtin.equal,
            Builtin.acl2Numberp, Value.IsNonNil, Value.t_ne_nil]
    · have hd : re * re + im * im ≠ 0 := fun h => h0 (Rat.mul_self_add_mul_self_eq_zero h)
      have hEq : Builtin.binaryTimes (.number re im) (Builtin.unarySlash (.number re im))
          = .number 1 0 := by
        rw [Builtin.unarySlash_eq, Builtin.binaryTimes_eq]
        simp only [Builtin.numberParts_number, Value.number.injEq]
        constructor
        · -- Real part: `(re² + im²) / (re² + im²) = 1`.
          rw [show re * (re / (re * re + im * im)) - im * (-im / (re * re + im * im))
                = (re * re + im * im) / (re * re + im * im) by ring]
          exact div_self hd
        · -- Imaginary part: `(re im - im re) / (re² + im²) = 0`.
          ring
      simp [hEq, Builtin.implies, Value.IsNonNil]
  | _ =>
    simp [Builtin.implies, Builtin.«if», Builtin.acl2Numberp, Value.IsNonNil]

theorem trueInModel_axiomDistributivity
    (env : PackageEnv) (world : Dictionary) :
    TrueInModel env world (.neq axiomDistributivity constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomDistributivity, Term.add, Term.mul, evalTerm_callEqual,
             evalTerm_callBinaryPlus, evalTerm_callBinaryTimes]
  rw [Value.isNonNil_equal]
  simp only [Builtin.binaryPlus_eq, Builtin.binaryTimes_eq, Builtin.numberParts_number,
             Value.number.injEq]
  constructor <;> ring

theorem trueInModel_axiomCompletionOfTimes
    (env : PackageEnv) (world : Dictionary) :
    TrueInModel env world (.neq axiomCompletionOfTimes constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomCompletionOfTimes, Term.mul, evalTerm_callEqual,
             evalTerm_callBinaryTimes, evalTerm_callIf, evalTerm_callAcl2Numberp,
             evalTerm_constZero]
  rw [Value.isNonNil_equal]
  generalize evalTerm env world a varX = x
  generalize evalTerm env world a varY = y
  cases x <;> cases y <;>
    simp [Builtin.binaryTimes_eq, Builtin.numberParts, Builtin.acl2Numberp,
          Builtin.«if», Value.t_ne_nil]

theorem trueInModel_axiomCompletionOfUnaryMinus
    (env : PackageEnv) (world : Dictionary) :
    TrueInModel env world (.neq axiomCompletionOfUnaryMinus constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomCompletionOfUnaryMinus, Term.neg, evalTerm_callEqual,
             evalTerm_callUnaryMinus, evalTerm_callIf, evalTerm_callAcl2Numberp,
             evalTerm_constZero]
  rw [Value.isNonNil_equal]
  generalize evalTerm env world a varX = x
  cases x <;>
    simp [Builtin.unaryMinus_eq, Builtin.numberParts, Builtin.acl2Numberp,
          Builtin.«if», Value.t_ne_nil]

theorem trueInModel_axiomCompletionOfUnarySlash
    (env : PackageEnv) (world : Dictionary) :
    TrueInModel env world (.neq axiomCompletionOfUnarySlash constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomCompletionOfUnarySlash, Term.and, Term.inv, evalTerm_callEqual,
             evalTerm_callUnarySlash, evalTerm_callIf, evalTerm_callAcl2Numberp,
             evalTerm_callNot, evalTerm_constZero, evalTerm_constNil]
  rw [Value.isNonNil_equal]
  generalize evalTerm env world a varX = x
  cases x with
  | number re im =>
    by_cases h0 : re = 0 ∧ im = 0
    · simp [h0, Builtin.unarySlash, Builtin.«if», Builtin.not, Builtin.equal,
            Builtin.acl2Numberp, Value.t_ne_nil]
    · have hne : Value.number re im ≠ .number 0 0 := by
        intro h; cases h; exact h0 ⟨rfl, rfl⟩
      simp [hne, Builtin.«if», Builtin.not, Builtin.equal, Builtin.acl2Numberp,
            Value.t_ne_nil]
  | _ =>
    simp [Builtin.unarySlash, Builtin.numberParts, Builtin.«if»,
          Builtin.acl2Numberp]

--------------------------------------------------------------------------------

/-!
## Order, Integers and Kinds of Numbers (Sub-step 9, Part 2)

For a term axiom, the lemmas `Value.isNonNil_if`, `Value.isNonNil_implies`,
`Value.isNonNil_not` and `Value.isNonNil_lessThan` (in `Truth.lean`)
turn "the value counts as true" into an ordinary statement,
which is then proved by cases on the kind of each value.
-/

/-- The simp set used below for the number predicates of sub-step 9. -/
local macro "simp_numbers" : tactic =>
  `(tactic| simp [Builtin.acl2Numberp, Builtin.rationalp, Builtin.complexRationalp,
                  Builtin.integerp, Builtin.numberParts, evalConst,
                  Builtin.binaryPlus_eq, Builtin.unaryMinus_eq, Builtin.binaryTimes_eq])

/--
Split on the sign of a rational `q` (negative, zero or positive),
giving `simp` the facts that decide every comparison of `q` with 0.
-/
local macro "sign_cases " q:term : tactic =>
  `(tactic| (rcases lt_trichotomy $q 0 with h | h | h <;>
             first
             | (subst h)
             | simp only [h, h.le, h.ne, h.ne', not_lt.mpr h.le, not_le.mpr h]))

theorem trueInModel_axiomAcl2NumberpDef
    (env : PackageEnv) (world : Dictionary) :
    TrueInModel env world axiomAcl2NumberpDef := by
  intro a _
  rw [axiomAcl2NumberpDef, holds_eq]
  simp only [Term.or, evalTerm_callAcl2Numberp, evalTerm_callIf,
             evalTerm_callComplexRationalp, evalTerm_callRationalp]
  generalize evalTerm env world a varX = x
  cases x with
  | number re im => by_cases h : im = 0 <;> simp_numbers <;> simp [h, Builtin.«if»]
  | _ => simp_numbers; simp [Builtin.«if»]

theorem trueInModel_axiomDisjointComplexRationalpAndRationalp
    (env : PackageEnv) (world : Dictionary) :
    TrueInModel env world
      (.neq axiomDisjointComplexRationalpAndRationalp constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomDisjointComplexRationalpAndRationalp, Term.and, evalTerm_callIf,
             evalTerm_callImplies, evalTerm_callNot, evalTerm_callComplexRationalp,
             evalTerm_callRationalp, evalTerm_constNil]
  generalize evalTerm env world a varX = x
  cases x <;> simp_numbers

theorem trueInModel_axiomIntegerImpliesRational
    (env : PackageEnv) (world : Dictionary) :
    TrueInModel env world (.neq axiomIntegerImpliesRational constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomIntegerImpliesRational, evalTerm_callImplies, evalTerm_callIntegerp,
             evalTerm_callRationalp]
  generalize evalTerm env world a varX = x
  cases x <;> simp_numbers
  tauto

theorem trueInModel_axiomLessThanOnOthers
    (env : PackageEnv) (world : Dictionary) :
    TrueInModel env world (.neq axiomLessThanOnOthers constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomLessThanOnOthers, Term.add, Term.neg, evalTerm_callEqual,
             evalTerm_callLessThan, evalTerm_callBinaryPlus, evalTerm_callUnaryMinus,
             evalTerm_constZero]
  rw [Value.isNonNil_equal]
  generalize evalTerm env world a varX = x
  generalize evalTerm env world a varY = y
  -- Both sides are `ofBool` of a lexicographic comparison;
  -- `x - y < 0` compares the same parts as `x < y`.
  simp only [Builtin.lessThan, Builtin.binaryPlus_eq, Builtin.unaryMinus_eq,
             Builtin.numberParts_number]
  congr 2
  apply propext
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · left; linarith
    · right; constructor <;> linarith
  · rintro (h | ⟨h1, h2⟩)
    · left; linarith
    · right; constructor <;> linarith

theorem trueInModel_axiomZero
    (env : PackageEnv) (world : Dictionary) :
    TrueInModel env world (.neq axiomZero constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp [axiomZero, evalConst, Builtin.numberParts]

theorem trueInModel_axiomTrichotomy
    (env : PackageEnv) (world : Dictionary) :
    TrueInModel env world (.neq axiomTrichotomy constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomTrichotomy, Term.and, Term.or, Term.neg, evalTerm_callIf,
             evalTerm_callImplies, evalTerm_callAcl2Numberp, evalTerm_callLessThan,
             evalTerm_callEqual, evalTerm_callNot, evalTerm_callUnaryMinus,
             evalTerm_constZero, evalTerm_constNil]
  generalize evalTerm env world a varX = x
  cases x with
  | number re im =>
    -- With the signs of both parts known, every comparison is decided.
    simp_numbers
    sign_cases re <;> sign_cases im <;> simp
  | _ => simp_numbers

theorem trueInModel_axiomPositive
    (env : PackageEnv) (world : Dictionary) :
    TrueInModel env world (.neq axiomPositive constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomPositive, Term.and, Term.add, Term.mul, evalTerm_callIf,
             evalTerm_callImplies, evalTerm_callLessThan, evalTerm_callRationalp,
             evalTerm_callBinaryPlus, evalTerm_callBinaryTimes, evalTerm_constZero,
             evalTerm_constNil]
  generalize evalTerm env world a varX = x
  generalize evalTerm env world a varY = y
  cases x <;> cases y <;> simp_numbers
  -- Only the case of two numbers is left.
  rename_i xr xi yr yi
  constructor
  · -- The sum of two positive numbers is positive, in the lexicographic order.
    rintro (h1 | ⟨h1, h2⟩) (h3 | ⟨h3, h4⟩)
    · left; linarith
    · left; linarith
    · left; linarith
    · right; constructor <;> linarith
  · -- The product of two positive rationals is positive.
    rintro rfl rfl (h1 | ⟨h1, h2⟩) (h3 | ⟨h3, h4⟩)
    · left; simpa using mul_pos h1 h3
    all_goals simp_all

theorem trueInModel_axiomNonnegativeProduct
    (env : PackageEnv) (world : Dictionary) :
    TrueInModel env world (.neq axiomNonnegativeProduct constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomNonnegativeProduct, Term.leq, Term.mul, evalTerm_callImplies,
             evalTerm_callRationalp, evalTerm_callNot, evalTerm_callLessThan,
             evalTerm_callBinaryTimes, evalTerm_constZero]
  generalize evalTerm env world a varX = x
  cases x <;> simp_numbers
  -- A rational times itself is not negative.
  rintro rfl
  simpa using mul_self_nonneg _

theorem trueInModel_axiomInteger0
    (env : PackageEnv) (world : Dictionary) :
    TrueInModel env world (.neq axiomInteger0 constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp [axiomInteger0, Builtin.integerp, evalConst]

theorem trueInModel_axiomInteger1
    (env : PackageEnv) (world : Dictionary) :
    TrueInModel env world (.neq axiomInteger1 constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp [axiomInteger1, Builtin.integerp, evalConst]

theorem trueInModel_axiom0LessThan1
    (env : PackageEnv) (world : Dictionary) :
    TrueInModel env world (.neq axiom0LessThan1 constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp [axiom0LessThan1, evalConst, Builtin.numberParts]

theorem trueInModel_axiomIntegerStep
    (env : PackageEnv) (world : Dictionary) :
    TrueInModel env world (.neq axiomIntegerStep constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomIntegerStep, Term.and, Term.add, evalTerm_callImplies,
             evalTerm_callIf, evalTerm_callIntegerp, evalTerm_callBinaryPlus,
             evalTerm_constOne, evalTerm_constNil]
  -- The quoted -1 is `(UNARY-- 1)`, which evaluates to -1.
  have hMinusOne : evalTerm env world a (Term.int (-1)) = .number (-1) 0 := rfl
  rw [hMinusOne]
  generalize evalTerm env world a varX = x
  cases x <;> simp_numbers
  -- An integer plus 1, or plus -1, is an integer.
  rename_i re im
  rintro rfl hDen
  have hre : re = (re.num : ℚ) := ((Rat.den_eq_one_iff re).mp hDen).symm
  rw [hre]
  constructor
  · exact ⟨rfl, by exact_mod_cast Rat.den_intCast (re.num + 1)⟩
  · exact ⟨rfl, by exact_mod_cast Rat.den_intCast (re.num + -1)⟩

/--
`axiomCompletionOfLessThan` with its `LET` expanded:
Kestrel's `Term.let` substitutes the bound terms for `X1` and `Y1`.
`Term.subst` is irreducible, so this is proved with its equation lemmas.
-/
theorem axiomCompletionOfLessThan_eq :
    axiomCompletionOfLessThan =
      let x1 := callIf (callAcl2Numberp varX) varX constZero
      let y1 := callIf (callAcl2Numberp varY) varY constZero
      callEqual (callLessThan varX varY)
        (callIf (Term.and [callRationalp varX, callRationalp varY])
                (callLessThan varX varY)
                (Term.or [callLessThan (callRealpart x1) (callRealpart y1),
                          Term.and [callEqual (callRealpart x1) (callRealpart y1),
                                    callLessThan (callImagpart x1)
                                                 (callImagpart y1)]])) := by
  have hX1 : varX1 = .var (acl2Sym "X1") := rfl
  have hY1 : varY1 = .var (acl2Sym "Y1") := rfl
  have hne : acl2Sym "Y1" ≠ acl2Sym "X1" := by decide
  simp [axiomCompletionOfLessThan, Term.let, Term.or, Term.and, hX1, hY1, Term.subst,
    callEqual, callLessThan, callIf, callRealpart, callImagpart, callAcl2Numberp,
    List.toFinmap, hne]

theorem trueInModel_axiomCompletionOfLessThan
    (env : PackageEnv) (world : Dictionary) :
    TrueInModel env world (.neq axiomCompletionOfLessThan constNil) := by
  intro a _
  rw [holds_neq_constNil, axiomCompletionOfLessThan_eq]
  simp only [Term.and, Term.or, evalTerm_callEqual, evalTerm_callLessThan,
             evalTerm_callIf, evalTerm_callRationalp, evalTerm_callAcl2Numberp,
             evalTerm_callRealpart, evalTerm_callImagpart, evalTerm_constZero,
             evalTerm_constNil]
  rw [Value.isNonNil_equal]
  generalize evalTerm env world a varX = x
  generalize evalTerm env world a varY = y
  -- `X1` and `Y1` are `x` and `y` with non-numbers replaced by 0,
  -- so their parts are the parts given by `numberParts`.
  have hRe : ∀ v : Value,
      Builtin.realpart (Builtin.«if» (Builtin.acl2Numberp v) v (.number 0 0))
        = .number (Builtin.numberParts v).1 0 := by
    intro v; cases v <;> rfl
  have hIm : ∀ v : Value,
      Builtin.imagpart (Builtin.«if» (Builtin.acl2Numberp v) v (.number 0 0))
        = .number (Builtin.numberParts v).2 0 := by
    intro v; cases v <;> rfl
  simp only [hRe, hIm]
  -- If both are rational, the axiom's right side is `(< x y)` itself.
  -- Otherwise it is the lexicographic comparison of the parts,
  -- which is the definition of `Builtin.lessThan` (D9).
  generalize Builtin.«if» (Builtin.rationalp x) (Builtin.rationalp y) Value.nil = c
  by_cases hc : c = Value.nil
  · simp only [Builtin.«if», hc, ↓reduceIte, Builtin.lessThan, Builtin.equal,
               Builtin.numberParts_number, lt_irrefl, and_false, or_false]
    generalize Builtin.numberParts x = p
    generalize Builtin.numberParts y = q
    obtain ⟨xr, xi⟩ := p
    obtain ⟨yr, yi⟩ := q
    by_cases h1 : xr < yr
    · simp [h1, Value.ofBool]
    · by_cases h2 : xr = yr
      · subst h2; simp [Value.ofBool]
      · simp [h1, h2, Value.ofBool]
  · simp [Builtin.«if», hc]

--------------------------------------------------------------------------------

/-!
## Complex Numbers, Numerators and Denominators (Sub-step 9, Part 3)
-/

/-- The simp set used below for the number parts of sub-step 9. -/
local macro "simp_parts" : tactic =>
  `(tactic| simp [Builtin.acl2Numberp, Builtin.rationalp, Builtin.complexRationalp,
                  Builtin.integerp, Builtin.numberParts, evalConst,
                  Builtin.complex, Builtin.rationalOrZero, Builtin.realpart,
                  Builtin.imagpart, Builtin.numerator, Builtin.denominator])

theorem trueInModel_axiomRationalImplies1
    (env : PackageEnv) (world : Dictionary) :
    TrueInModel env world (.neq axiomRationalImplies1 constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomRationalImplies1, Term.and, evalTerm_callImplies, evalTerm_callIf,
             evalTerm_callRationalp, evalTerm_callIntegerp, evalTerm_callDenominator,
             evalTerm_callNumerator, evalTerm_callLessThan, evalTerm_constZero,
             evalTerm_constNil]
  generalize evalTerm env world a varX = x
  cases x <;> simp_parts
  all_goals
    rename_i re im
    by_cases hIm : im = 0 <;> simp [hIm, Rat.den_pos]

theorem trueInModel_axiomRationalImplies2
    (env : PackageEnv) (world : Dictionary) :
    TrueInModel env world (.neq axiomRationalImplies2 constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomRationalImplies2, Term.mul, Term.inv, evalTerm_callImplies,
             evalTerm_callRationalp, evalTerm_callEqual, evalTerm_callBinaryTimes,
             evalTerm_callUnarySlash, evalTerm_callNumerator, evalTerm_callDenominator]
  generalize evalTerm env world a varX = x
  cases x <;> simp_parts
  all_goals
    rename_i re im
    by_cases hIm : im = 0 <;> simp [hIm]
  -- `numerator * (/ denominator)` is `num / den`, which is the rational itself.
  rename_i re
  rw [Builtin.unarySlash_eq, Builtin.binaryTimes_eq]
  simp only [Builtin.numberParts_number, Value.number.injEq]
  have hd : (re.den : ℚ) ≠ 0 := by exact_mod_cast re.den_ne_zero
  constructor
  · rw [show (re.num : ℚ) * ((re.den : ℚ) / ((re.den : ℚ) * re.den + 0 * 0))
          - 0 * (-0 / ((re.den : ℚ) * re.den + 0 * 0)) = re.num / re.den by
          rw [mul_zero, add_zero, div_mul_cancel_right₀ hd]; ring]
    exact Rat.num_div_den re
  · simp

theorem trueInModel_axiomComplexImplies1
    (env : PackageEnv) (world : Dictionary) :
    TrueInModel env world (.neq axiomComplexImplies1 constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomComplexImplies1, Term.and, evalTerm_callIf, evalTerm_callRationalp,
             evalTerm_callRealpart, evalTerm_callImagpart, evalTerm_constNil]
  simp_parts

theorem trueInModel_axiomComplexDefinition
    (env : PackageEnv) (world : Dictionary) :
    TrueInModel env world (.neq axiomComplexDefinition constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomComplexDefinition, Term.and, Term.add, Term.mul,
             evalTerm_callImplies, evalTerm_callIf, evalTerm_callRationalp,
             evalTerm_callEqual, evalTerm_callComplex, evalTerm_callBinaryPlus,
             evalTerm_callBinaryTimes, evalTerm_constNil]
  have hI : evalTerm env world a (Term.complex 0 1) = .number 0 1 := rfl
  rw [hI]
  generalize evalTerm env world a varX = x
  generalize evalTerm env world a varY = y
  cases x <;> cases y <;> simp_parts
  -- Both are rational: their imaginary parts are 0,
  -- and `x + i y` computes to the number with parts `x` and `y`.
  rename_i xr xi yr yi
  rintro rfl rfl
  simp [Builtin.binaryPlus_eq, Builtin.binaryTimes_eq]

theorem trueInModel_axiomSquareOfI
    (env : PackageEnv) (world : Dictionary) :
    TrueInModel env world (.neq axiomSquareOfI constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomSquareOfI, Term.mul, evalTerm_callEqual, evalTerm_callBinaryTimes]
  have hI : evalTerm env world a (Term.complex 0 1) = .number 0 1 := rfl
  have hMinusOne : evalTerm env world a (Term.int (-1)) = .number (-1) 0 := rfl
  rw [hI, hMinusOne, Value.isNonNil_equal, Builtin.binaryTimes_eq]
  simp

theorem trueInModel_axiomNonzeroImagpart
    (env : PackageEnv) (world : Dictionary) :
    TrueInModel env world (.neq axiomNonzeroImagpart constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomNonzeroImagpart, evalTerm_callImplies, evalTerm_callComplexRationalp,
             evalTerm_callNot, evalTerm_callEqual, evalTerm_callImagpart,
             evalTerm_constZero]
  generalize evalTerm env world a varX = x
  cases x <;> simp_parts
  all_goals
    rename_i re im
    by_cases hIm : im = 0 <;> simp [hIm, eq_comm (a := (0 : ℚ))]

theorem trueInModel_axiomRealpartImagpartElim
    (env : PackageEnv) (world : Dictionary) :
    TrueInModel env world (.neq axiomRealpartImagpartElim constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomRealpartImagpartElim, evalTerm_callImplies, evalTerm_callAcl2Numberp,
             evalTerm_callEqual, evalTerm_callComplex, evalTerm_callRealpart,
             evalTerm_callImagpart]
  generalize evalTerm env world a varX = x
  cases x <;> simp_parts

theorem trueInModel_axiomRealpartComplex
    (env : PackageEnv) (world : Dictionary) :
    TrueInModel env world (.neq axiomRealpartComplex constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomRealpartComplex, Term.and, evalTerm_callImplies, evalTerm_callIf,
             evalTerm_callRationalp, evalTerm_callEqual, evalTerm_callRealpart,
             evalTerm_callComplex, evalTerm_constNil]
  generalize evalTerm env world a varX = x
  generalize evalTerm env world a varY = y
  cases x <;> cases y <;> simp_parts
  -- Both are rational: their imaginary parts are 0.
  rename_i xr xi yr yi
  rintro rfl rfl
  simp

theorem trueInModel_axiomImagpartComplex
    (env : PackageEnv) (world : Dictionary) :
    TrueInModel env world (.neq axiomImagpartComplex constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomImagpartComplex, Term.and, evalTerm_callImplies, evalTerm_callIf,
             evalTerm_callRationalp, evalTerm_callEqual, evalTerm_callImagpart,
             evalTerm_callComplex, evalTerm_constNil]
  generalize evalTerm env world a varX = x
  generalize evalTerm env world a varY = y
  cases x <;> cases y <;> simp_parts
  -- Both are rational: their imaginary parts are 0.
  rename_i xr xi yr yi
  rintro rfl rfl
  simp

/--
A positive integer that divides both the numerator and the denominator of a
rational is 1, because Lean's `Rat` is in lowest terms (`Rat.reduced`).
The integers are given as rationals with denominator 1, as in the model.
-/
theorem Rat.eq_one_of_dvd_num_den {x n r q : ℚ}
    (hn : n.den = 1) (hr : r.den = 1) (hq : q.den = 1) (hpos : 0 < n)
    (hnum : (x.num : ℚ) = n * r) (hden : (x.den : ℚ) = n * q) : n = 1 := by
  -- `n`, `r` and `q` are Lean integers.
  have en : n = (n.num : ℚ) := ((Rat.den_eq_one_iff n).mp hn).symm
  have er : r = (r.num : ℚ) := ((Rat.den_eq_one_iff r).mp hr).symm
  have eq' : q = (q.num : ℚ) := ((Rat.den_eq_one_iff q).mp hq).symm
  rw [en, er] at hnum
  rw [en, eq'] at hden
  have hnum' : x.num = n.num * r.num := by exact_mod_cast hnum
  have hden' : (x.den : ℤ) = n.num * q.num := by exact_mod_cast hden
  -- `|n|` divides both `|numerator|` and the denominator, which are coprime.
  have h1 : n.num.natAbs ∣ x.num.natAbs := Int.natAbs_dvd_natAbs.mpr ⟨_, hnum'⟩
  have h2 : n.num.natAbs ∣ x.den := by
    have := Int.natAbs_dvd_natAbs.mpr (⟨_, hden'⟩ : n.num ∣ (x.den : ℤ))
    simpa using this
  have h3 : n.num.natAbs ∣ Nat.gcd x.num.natAbs x.den := Nat.dvd_gcd h1 h2
  rw [x.reduced.gcd_eq_one, Nat.dvd_one] at h3
  have hpos' : 0 < n.num := Rat.num_pos.mpr hpos
  rw [en]
  have : n.num = 1 := by omega
  simp [this]

theorem trueInModel_axiomLowestTerms
    (env : PackageEnv) (world : Dictionary) :
    TrueInModel env world (.neq axiomLowestTerms constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomLowestTerms, Term.and, Term.mul, evalTerm_callImplies, evalTerm_callIf,
             evalTerm_callIntegerp, evalTerm_callRationalp, evalTerm_callLessThan,
             evalTerm_callEqual, evalTerm_callNumerator, evalTerm_callDenominator,
             evalTerm_callBinaryTimes, evalTerm_constZero, evalTerm_constOne,
             evalTerm_constNil]
  generalize evalTerm env world a varN = n
  generalize evalTerm env world a varX = x
  generalize evalTerm env world a varR = r
  generalize evalTerm env world a varQ = q
  -- Unpack the hypotheses: `n`, `r` and `q` are integers and `x` is rational.
  simp only [Value.isNonNil_implies, Value.isNonNil_if, Value.not_isNonNil_nil,
             and_false, or_false, Value.isNonNil_equal, Value.isNonNil_integerp,
             Value.isNonNil_rationalp, Value.isNonNil_lessThan]
  rintro ⟨⟨N, hN, rfl⟩, ⟨X, rfl⟩, ⟨R, hR, rfl⟩, ⟨Q, hQ, rfl⟩, hPos, hNum, hDen⟩
  simp only [Builtin.numerator, Builtin.denominator, Builtin.binaryTimes_eq,
             Builtin.numberParts_number, ↓reduceIte, Value.number.injEq] at hNum hDen
  simp only [Builtin.numberParts_number] at hPos
  simp only [Value.number.injEq, and_true]
  exact Rat.eq_one_of_dvd_num_den hN hR hQ (by simpa using hPos)
    (by simpa using hNum.1) (by simpa using hDen.1)

theorem trueInModel_axiomCompletionOfComplex
    (env : PackageEnv) (world : Dictionary) :
    TrueInModel env world (.neq axiomCompletionOfComplex constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomCompletionOfComplex, evalTerm_callEqual, evalTerm_callComplex,
             evalTerm_callIf, evalTerm_callRationalp, evalTerm_constZero]
  rw [Value.isNonNil_equal]
  generalize evalTerm env world a varX = x
  generalize evalTerm env world a varY = y
  -- An argument that is not rational counts as 0 in `COMPLEX`,
  -- so replacing it by 0 first changes nothing.
  have h : ∀ v : Value,
      Builtin.rationalOrZero (Builtin.«if» (Builtin.rationalp v) v (.number 0 0))
        = Builtin.rationalOrZero v := by
    intro v
    cases v with
    | number re im => by_cases hIm : im = 0 <;> simp_parts <;> simp [hIm, Builtin.«if»]
    | _ => simp_parts; simp [Builtin.«if»]
  simp only [Builtin.complex, h]

theorem trueInModel_axiomCompletionOfRealpart
    (env : PackageEnv) (world : Dictionary) :
    TrueInModel env world (.neq axiomCompletionOfRealpart constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomCompletionOfRealpart, evalTerm_callEqual, evalTerm_callRealpart,
             evalTerm_callIf, evalTerm_callAcl2Numberp, evalTerm_constZero]
  rw [Value.isNonNil_equal]
  generalize evalTerm env world a varX = x
  cases x <;> simp_parts <;> simp [Builtin.«if»]

theorem trueInModel_axiomCompletionOfImagpart
    (env : PackageEnv) (world : Dictionary) :
    TrueInModel env world (.neq axiomCompletionOfImagpart constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomCompletionOfImagpart, evalTerm_callEqual, evalTerm_callImagpart,
             evalTerm_callIf, evalTerm_callAcl2Numberp, evalTerm_constZero]
  rw [Value.isNonNil_equal]
  generalize evalTerm env world a varX = x
  cases x <;> simp_parts <;> simp [Builtin.«if»]

theorem trueInModel_axiomCompletionOfNumerator
    (env : PackageEnv) (world : Dictionary) :
    TrueInModel env world (.neq axiomCompletionOfNumerator constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomCompletionOfNumerator, evalTerm_callEqual, evalTerm_callNumerator,
             evalTerm_callIf, evalTerm_callRationalp, evalTerm_constZero]
  rw [Value.isNonNil_equal]
  generalize evalTerm env world a varX = x
  cases x <;> simp_parts <;> simp [Builtin.«if»]
  all_goals
    rename_i re im
    by_cases hIm : im = 0 <;> simp [hIm]

theorem trueInModel_axiomCompletionOfDenominator
    (env : PackageEnv) (world : Dictionary) :
    TrueInModel env world (.neq axiomCompletionOfDenominator constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomCompletionOfDenominator, evalTerm_callEqual, evalTerm_callDenominator,
             evalTerm_callIf, evalTerm_callRationalp, evalTerm_constOne]
  rw [Value.isNonNil_equal]
  generalize evalTerm env world a varX = x
  cases x <;> simp_parts <;> simp [Builtin.«if»]
  all_goals
    rename_i re im
    by_cases hIm : im = 0 <;> simp [hIm]

--------------------------------------------------------------------------------

/-!
## Characters and Strings (Sub-step 10)

The definition axioms of the recursive functions `CHARACTER-LISTP` and
`MAKE-CHARACTER-LIST` unfold the function by one step,
so they are proved by cases on the value (pair or not, character or not),
using the equation lemmas that Lean generates for the structural recursion;
no induction is needed.
-/

/--
The simp set used below for the character and string functions.
`IF`, `NOT` and `EQUAL` are left to the truth lemmas of `Truth.lean`,
and unfolded explicitly where a proof compares values.
-/
local macro "simp_chars" : tactic =>
  `(tactic| simp [Builtin.atom, Builtin.characterp, Builtin.stringp,
                  Builtin.charCode, Builtin.codeChar, Builtin.characterListp,
                  Builtin.makeCharacterList, Builtin.consp, Builtin.car, Builtin.cdr,
                  Builtin.cons, Builtin.integerp, Builtin.numberParts, evalConst])

/-- The same, also unfolding `IF`, `NOT`, `EQUAL` and `<`, for axioms that compare values. -/
local macro "simp_char_values" : tactic =>
  `(tactic| simp [Builtin.atom, Builtin.characterp, Builtin.stringp,
                  Builtin.charCode, Builtin.codeChar, Builtin.characterListp,
                  Builtin.makeCharacterList, Builtin.consp, Builtin.car, Builtin.cdr,
                  Builtin.cons, Builtin.integerp, Builtin.numberParts, evalConst,
                  Builtin.«if», Builtin.not, Builtin.equal, Builtin.lessThan])

theorem trueInModel_axiomCharacterListpDef
    (env : PackageEnv) (world : Dictionary) :
    TrueInModel env world axiomCharacterListpDef := by
  intro a _
  rw [axiomCharacterListpDef, holds_eq]
  simp only [Term.and, evalTerm_callCharacterListp, evalTerm_callIf, evalTerm_callConsp,
             evalTerm_callCharacterp, evalTerm_callCar, evalTerm_callCdr,
             evalTerm_callEqual, evalTerm_constNil]
  generalize evalTerm env world a varL = l
  -- A pair whose first element is a character, a pair whose first element is
  -- not, or not a pair: in each case both sides unfold to the same value.
  cases l with
  | cons h rest => cases h <;> simp_char_values
  | _ => simp_char_values

theorem trueInModel_axiomAtomDef
    (env : PackageEnv) (world : Dictionary) :
    TrueInModel env world axiomAtomDef := by
  intro a _
  rw [axiomAtomDef, holds_eq]
  simp only [evalTerm_callAtom, evalTerm_callNot, evalTerm_callConsp]
  generalize evalTerm env world a varX = x
  cases x <;> simp_char_values

theorem trueInModel_axiomMakeCharacterListDef
    (env : PackageEnv) (world : Dictionary) :
    TrueInModel env world axiomMakeCharacterListDef := by
  intro a _
  rw [axiomMakeCharacterListDef, holds_eq]
  simp only [evalTerm_callMakeCharacterList, evalTerm_callIf, evalTerm_callAtom,
             evalTerm_callCharacterp, evalTerm_callCar, evalTerm_callCdr,
             evalTerm_callCons, evalTerm_callCodeChar, evalTerm_constNil,
             evalTerm_constZero]
  generalize evalTerm env world a varX = x
  cases x with
  | cons h rest => cases h <;> simp_char_values
  | _ => simp_char_values

/-- A non-negative rational with denominator 1 is its numerator, as a natural number. -/
theorem Rat.natCast_num_toNat {re : ℚ} (hDen : re.den = 1) (h0 : 0 ≤ re) :
    ((re.num.toNat : ℕ) : ℚ) = re := by
  have hre : re = (re.num : ℚ) := ((Rat.den_eq_one_iff re).mp hDen).symm
  have hNum : 0 ≤ re.num := Rat.num_nonneg.mpr h0
  rw [show ((re.num.toNat : ℕ) : ℚ) = ((re.num.toNat : ℤ) : ℚ) by norm_cast,
      Int.toNat_of_nonneg hNum, ← hre]

theorem trueInModel_axiomCharCodeType
    (env : PackageEnv) (world : Dictionary) :
    TrueInModel env world (.neq axiomCharCodeType constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomCharCodeType, Term.and, Term.leq, evalTerm_callIf,
             evalTerm_callIntegerp, evalTerm_callNot, evalTerm_callLessThan,
             evalTerm_callCharCode, evalTerm_constZero, evalTerm_constNil]
  -- The quoted 256 evaluates to 256.
  have h256 : evalTerm env world a (Term.nat 256) = .number 256 0 := evalTerm_nat env world a 256
  rw [h256]
  generalize evalTerm env world a varX = x
  cases x <;> simp_chars
  -- A byte's code is below 256.
  exact UInt8.toNat_lt _

theorem trueInModel_axiomCodeCharType
    (env : PackageEnv) (world : Dictionary) :
    TrueInModel env world (.neq axiomCodeCharType constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomCodeCharType, evalTerm_callCharacterp, evalTerm_callCodeChar]
  generalize evalTerm env world a varN = n
  cases n <;> simp_chars
  split_ifs <;> simp

theorem trueInModel_axiomCodeCharCharCodeIsIdentity
    (env : PackageEnv) (world : Dictionary) :
    TrueInModel env world (.neq axiomCodeCharCharCodeIsIdentity constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomCodeCharCharCodeIsIdentity, evalTerm_callImplies,
             evalTerm_callCharacterp, evalTerm_callEqual, evalTerm_callCodeChar,
             evalTerm_callCharCode]
  generalize evalTerm env world a varC = c
  cases c <;> simp_chars
  -- The code of a byte is below 256, so the other case cannot happen.
  rename_i c
  have := UInt8.toNat_lt c
  omega

theorem trueInModel_axiomCharCodeCodeCharIsIdentity
    (env : PackageEnv) (world : Dictionary) :
    TrueInModel env world (.neq axiomCharCodeCodeCharIsIdentity constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomCharCodeCodeCharIsIdentity, Term.and, Term.leq, evalTerm_callImplies,
             evalTerm_callIf, evalTerm_callIntegerp, evalTerm_callNot,
             evalTerm_callLessThan, evalTerm_callEqual, evalTerm_callCharCode,
             evalTerm_callCodeChar, evalTerm_constZero, evalTerm_constNil]
  have h256 : evalTerm env world a (Term.nat 256) = .number 256 0 := evalTerm_nat env world a 256
  rw [h256]
  generalize evalTerm env world a varN = n
  cases n <;> simp_chars
  -- An integer `re` from 0 to 255 becomes the byte `re`, whose code is `re`.
  rename_i re im
  rintro rfl hDen h0 _ hLt
  have hLt' : re < 256 := by
    rcases hLt with h | ⟨_, h⟩
    · exact h
    · exact absurd h (lt_irrefl 0)
  have hCast := Rat.natCast_num_toNat hDen h0
  have hk : re.num.toNat < 256 := by
    have : ((re.num.toNat : ℕ) : ℚ) < 256 := by rw [hCast]; exact hLt'
    exact_mod_cast this
  simp [hDen, h0, hLt', Nat.mod_eq_of_lt hk, hCast]

theorem trueInModel_axiomStringpCoerceToString
    (env : PackageEnv) (world : Dictionary) :
    TrueInModel env world (.neq axiomStringpCoerceToString constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomStringpCoerceToString, evalTerm_callStringp, evalTerm_callCoerce,
             evalTerm_constString]
  -- Kestrel's constant `string` is the symbol `STRING`, which is not `LIST`.
  have hne : Value.symbol (lispSym "STRING") ≠ Builtin.listSymbol := by decide
  simp [Builtin.coerce, hne, Builtin.stringp]

theorem trueInModel_axiomCompletionOfCharCode
    (env : PackageEnv) (world : Dictionary) :
    TrueInModel env world (.neq axiomCompletionOfCharCode constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomCompletionOfCharCode, evalTerm_callEqual, evalTerm_callCharCode,
             evalTerm_callIf, evalTerm_callCharacterp, evalTerm_constZero]
  rw [Value.isNonNil_equal]
  generalize evalTerm env world a varX = x
  cases x <;> simp_char_values

theorem trueInModel_axiomCompletionOfCodeChar
    (env : PackageEnv) (world : Dictionary) :
    TrueInModel env world (.neq axiomCompletionOfCodeChar constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomCompletionOfCodeChar, Term.and, Term.geq, evalTerm_callEqual,
             evalTerm_callCodeChar, evalTerm_callIf, evalTerm_callIntegerp,
             evalTerm_callNot, evalTerm_callLessThan, evalTerm_constZero,
             evalTerm_constNil]
  have h256 : evalTerm env world a (Term.nat 256) = .number 256 0 := evalTerm_nat env world a 256
  rw [h256, Value.isNonNil_equal]
  generalize evalTerm env world a varX = x
  cases x <;> simp_char_values
  -- Left: `x` is an integer from 0 to 255 for our definition,
  -- while the axiom's condition is assumed to fail; but it holds for such `x`.
  rename_i re im
  intro hAx hIm hDen h0 hLt
  subst hIm
  have := hAx rfl hDen
  simp [not_lt.mpr h0, hLt] at this
