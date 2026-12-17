/-
Copyright (C) 2026 Beneficial AI Foundation
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
-/

--------------------------------------------------------------------------------

import ACL2Model.LeanTypes.Nat

--------------------------------------------------------------------------------

/-!
# The Function `ZP`

`(ZP X)` is the usual stopping test of a recursion on natural numbers.
The definition that ACL2 stores is

`(IF (INTEGERP X) (NOT (< '0 X)) 'T)`

and the Lean meaning is transcribed from it (D33).
It is copied from the pilot, `ACL2Examples/Pilot.lean`.
-/

--------------------------------------------------------------------------------

namespace ACL2.Books.ACL2Functions

open ACL2.Model

--------------------------------------------------------------------------------

/-- `ZP`: `T` unless the argument is a positive integer. -/
def zp (x : Value) : Value :=
  if Builtin.integerp x = .nil then .t
  else Builtin.not (Builtin.lessThan (.number 0 0) x)

/-- `ZP` preserves well-formedness. -/
theorem wellFormed_zp (env : PackageEnv) (x : Value) : WellFormed env (zp x) := by
  unfold zp
  split <;> simp [Builtin.not]

--------------------------------------------------------------------------------

/-!
## On Encoded Natural Numbers
-/

/-- `ZP` is true for 0. -/
@[simp] theorem zp_ofNat_zero : zp (Value.ofNat 0) = .t := by
  decide

/-- `ZP` is false for a positive natural number. -/
@[simp] theorem zp_ofNat_succ (n : Nat) : zp (Value.ofNat (n + 1)) = .nil := by
  have hPos : (0 : Rat) < n + 1 := by exact_mod_cast Nat.succ_pos n
  simp [zp, Value.ofNat, Value.ofRat, Builtin.integerp, Builtin.lessThan, Builtin.numberParts,
        Builtin.not, hPos]

/-- `ZP` is true for a natural number exactly when it is 0. -/
theorem zp_ofNat_ne_nil_iff (n : Nat) : zp (Value.ofNat n) ≠ .nil ↔ n = 0 := by
  cases n <;> simp [Value.t_ne_nil]

--------------------------------------------------------------------------------

/-!
## Checks

The expected values come from running ACL2 8.7, with guard checking off.
-/

section Checks

-- `T` for 0, a negative number, a fraction, a complex number and non-numbers.
#guard zp (.number 0 0) == .t
#guard zp (.number (-1) 0) == .t
#guard zp (.number (1/2) 0) == .t
#guard zp (.number 1 1) == .t
#guard zp (.string (asciiBytes "ABC")) == .t
#guard zp .nil == .t

-- `NIL` for a positive integer.
#guard zp (.number 1 0) == .nil
#guard zp (.number 3 0) == .nil

end Checks

--------------------------------------------------------------------------------

end ACL2.Books.ACL2Functions
