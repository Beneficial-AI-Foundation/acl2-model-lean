/-
Copyright (C) 2026 Beneficial AI Foundation
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
-/

--------------------------------------------------------------------------------

import ACL2Model.LeanTypes.Rational

--------------------------------------------------------------------------------

/-!
# Natural Numbers as ACL2 Values

We encode Lean's natural numbers as ACL2 values,
and relate ACL2 functions on encoded natural numbers
to the corresponding Lean operations.

ACL2 has one kind of numbers, so a natural number `n` is encoded
as the rational `n` is (see `Rational.lean`).
-/

--------------------------------------------------------------------------------

namespace ACL2.Model

--------------------------------------------------------------------------------

/-!
## The Encoding
-/

/-- The ACL2 value of a Lean natural number. -/
def Value.ofNat (n : Nat) : Value :=
  Value.ofRat n

/-- Different natural numbers have different encodings. -/
theorem Value.ofNat_injective : Function.Injective Value.ofNat := by
  intro m n h
  exact Rat.natCast_inj.mp (Value.ofRat_injective h)

/-- Two encodings are equal exactly when the natural numbers are equal. -/
@[simp] theorem Value.ofNat_inj (m n : Nat) : Value.ofNat m = Value.ofNat n ↔ m = n :=
  Value.ofNat_injective.eq_iff

/-- Encoded natural numbers are well-formed, in every environment. -/
@[simp] theorem wellFormed_ofNat (env : PackageEnv) (n : Nat) : WellFormed env (Value.ofNat n) :=
  wellFormed_number env n 0

--------------------------------------------------------------------------------

/-!
## ACL2 Functions on Encoded Natural Numbers
-/

/-- `BINARY-+` on encoded natural numbers is the encoding of their sum. -/
@[simp] theorem Builtin.binaryPlus_ofNat (m n : Nat) :
    Builtin.binaryPlus (Value.ofNat m) (Value.ofNat n) = Value.ofNat (m + n) := by
  simp [Value.ofNat]

--------------------------------------------------------------------------------

/-!
## Checks
-/

#guard Value.ofNat 0 == .number 0 0
#guard Value.ofNat 3 == .number 3 0
#guard Builtin.binaryPlus (Value.ofNat 2) (Value.ofNat 3) == Value.ofNat 5

--------------------------------------------------------------------------------

end ACL2.Model
