/-
Copyright (C) 2026 Beneficial AI Foundation
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
-/

--------------------------------------------------------------------------------

import ACL2Model.Axioms.Counts

--------------------------------------------------------------------------------

/-!
# Termination Lemmas

`ACL2-COUNT` decreases in the two recursion patterns used so far (D38):
- `(ZP N)` is `NIL`, and the recursive call is on `(1- N)`,
  which ACL2 translates to `(BINARY-+ '-1 N)`;
- `(CONSP X)` is not `NIL`, and the recursive call is on `(CAR X)` or `(CDR X)`.

They are stated on `Builtin.acl2CountNat`, the natural number that
`Builtin.acl2Count` returns as a value (`Builtin.acl2Count x = .number (acl2CountNat x) 0`),
so that a Lean definition can use `acl2CountNat` as its termination measure.
This is a start for Step 3, not a general termination theory.
-/

--------------------------------------------------------------------------------

namespace ACL2.Model

open ACL2.Logic

--------------------------------------------------------------------------------

/-- `ACL2-COUNT` of an integer is its absolute value. -/
theorem Builtin.rationalCount_intCast (m : Int) : Builtin.rationalCount (m : Rat) = m.natAbs := by
  simp [Builtin.rationalCount]

/--
`(ZP N)` is `NIL`, so `(1- N)` has a smaller `ACL2-COUNT`.

`(ZP N)` is `NIL` exactly when `N` is an integer and `(< 0 N)`,
so these are the hypotheses, stated with the built-in functions.
-/
theorem Builtin.acl2CountNat_decreases_of_pos (n : Value)
    (hInt : (Builtin.integerp n).IsNonNil)
    (hPos : (Builtin.lessThan (.number 0 0) n).IsNonNil) :
    Builtin.acl2CountNat (Builtin.binaryPlus (.number (-1) 0) n) < Builtin.acl2CountNat n := by
  obtain ⟨re, hDen, rfl⟩ := (Value.isNonNil_integerp n).mp hInt
  simp [Builtin.numberParts] at hPos
  have hRe := Rat.eq_num_of_den_eq_one hDen
  -- `N` is the integer `k`, and `(1- N)` is the integer `k - 1`.
  have hNum : 0 < re.num := by
    rw [hRe] at hPos
    exact_mod_cast hPos
  have hMinus : -1 + re = ((re.num - 1 : Int) : Rat) := by
    conv_lhs => rw [hRe]
    push_cast
    grind
  have hAfter : Builtin.acl2CountNat (Builtin.binaryPlus (.number (-1) 0) (.number re 0))
      = (re.num - 1).natAbs := by
    simp only [Builtin.binaryPlus_number, Rat.add_zero, Builtin.acl2CountNat, ↓reduceIte, hMinus,
      Builtin.rationalCount_intCast]
  have hBefore : Builtin.acl2CountNat (.number re 0) = re.num.natAbs := by
    simp only [Builtin.acl2CountNat, ↓reduceIte]
    conv_lhs => rw [hRe]
    rw [Builtin.rationalCount_intCast]
  rw [hAfter, hBefore]
  omega

/-- `(CONSP X)` is not `NIL`, so `(CAR X)` has a smaller `ACL2-COUNT`. -/
theorem Builtin.acl2CountNat_car_lt (x : Value) (h : (Builtin.consp x).IsNonNil) :
    Builtin.acl2CountNat (Builtin.car x) < Builtin.acl2CountNat x := by
  cases x with
  | cons a d => simp only [Builtin.car, Builtin.acl2CountNat]; omega
  | _ => simp [Builtin.consp] at h

/-- `(CONSP X)` is not `NIL`, so `(CDR X)` has a smaller `ACL2-COUNT`. -/
theorem Builtin.acl2CountNat_cdr_lt (x : Value) (h : (Builtin.consp x).IsNonNil) :
    Builtin.acl2CountNat (Builtin.cdr x) < Builtin.acl2CountNat x := by
  cases x with
  | cons a d => simp only [Builtin.cdr, Builtin.acl2CountNat]; omega
  | _ => simp [Builtin.consp] at h

end ACL2.Model
