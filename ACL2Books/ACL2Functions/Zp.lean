/-
Copyright (C) 2026 Beneficial AI Foundation
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
-/

--------------------------------------------------------------------------------

import ACL2Model.LeanTypes.Nat
import ACL2Model.Termination

--------------------------------------------------------------------------------

/-!
# The Function `ZP`

`(ZP X)` is the usual test that stops a recursion on natural numbers: it is true unless
`X` is a positive integer. For example, `(ZP 3)` is `NIL`, and `(ZP 0)`, `(ZP -1)` and
`(ZP "A")` are `T`.

The Lean meaning follows the definition that ACL2 stores:

`(IF (INTEGERP X) (NOT (< '0 X)) 'T)`
-/

--------------------------------------------------------------------------------

namespace ACL2.Books.ACL2Functions

open ACL2.Model

--------------------------------------------------------------------------------

/-- `ZP`: `T` unless the argument is a positive integer. -/
def zp (x : Value) : Value :=
  if Builtin.integerp x = .nil then .t
  else Builtin.not (Builtin.lessThan (.number 0 0) x)

/-- `ZP` always returns `T` or `NIL`, so its result is well-formed. -/
theorem wellFormed_zp (env : PackageEnv) (x : Value) : WellFormed env (zp x) := by
  simp [zp]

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

The expected values come from ACL2 8.7, run with guard checking off, so that it accepts
any arguments, as the logic does.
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

/-!
## Counting Down

Functions such as `MAKE-LIST-AC` and `NTHCDR` call themselves with `N - 1` until `ZP`
stops them. ACL2 justifies this with `(ACL2-COUNT N)`, and so do we: when `ZP` is `NIL`,
`N` is a positive integer, and `N - 1` has a smaller count.
-/

/-- When `ZP` is `NIL`, `(BINARY-+ '-1 N)` has a smaller `ACL2-COUNT` than `N`. -/
theorem acl2CountNat_decreases (n : Value) (h : zp n = .nil) :
    Builtin.acl2CountNat (Builtin.binaryPlus (.number (-1) 0) n) < Builtin.acl2CountNat n := by
  apply Builtin.acl2CountNat_decreases_of_pos
  · intro hNil
    simp [zp, hNil] at h
  · intro hNil
    simp [zp, hNil, Builtin.not] at h

/-- The same for `(BINARY-+ N '-1)`, which is how `NTHCDR` writes it. -/
theorem acl2CountNat_decreases_right (n : Value) (h : zp n = .nil) :
    Builtin.acl2CountNat (Builtin.binaryPlus n (.number (-1) 0)) < Builtin.acl2CountNat n := by
  rw [show Builtin.binaryPlus n (.number (-1) 0) = Builtin.binaryPlus (.number (-1) 0) n by
    simp [Builtin.binaryPlus, Rat.add_comm]]
  exact acl2CountNat_decreases n h

--------------------------------------------------------------------------------

end ACL2.Books.ACL2Functions
