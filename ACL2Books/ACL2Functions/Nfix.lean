/-
Copyright (C) 2026 Beneficial AI Foundation
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
-/

--------------------------------------------------------------------------------

import ACL2Model.LeanTypes.Nat

--------------------------------------------------------------------------------

/-!
# The Function `NFIX`

`(NFIX X)` turns any value into a natural number: it returns `X` if `X` is one, and 0
otherwise. For example, `(NFIX 3)` is 3, and `(NFIX -2)` and `(NFIX "A")` are 0.

The Lean meaning follows the definition that ACL2 stores:

`(IF (IF (INTEGERP X) (NOT (< X '0)) 'NIL) X '0)`
-/

--------------------------------------------------------------------------------

namespace ACL2.Books.ACL2Functions

open ACL2.Model

--------------------------------------------------------------------------------

/-- `NFIX`: the argument if it is a natural number, and 0 otherwise. -/
def nfix (x : Value) : Value :=
  if (if Builtin.integerp x = .nil then .nil
      else Builtin.not (Builtin.lessThan x (.number 0 0))) = .nil
  then .number 0 0
  else x

/-- `NFIX` of a well-formed value is well-formed. -/
theorem wellFormed_nfix (env : PackageEnv) (x : Value) (hx : WellFormed env x) :
    WellFormed env (nfix x) :=
  wellFormed_if _ x (.number 0 0) hx (wellFormed_number env 0 0)

--------------------------------------------------------------------------------

/-!
## On Encoded Natural Numbers
-/

/-- `NFIX` does not change an encoded natural number. -/
@[simp] theorem nfix_ofNat (n : Nat) : nfix (Value.ofNat n) = Value.ofNat n := by
  have hNonneg : ¬ ((n : Nat) : Rat) < 0 := by exact_mod_cast Nat.not_lt_zero n
  simp [nfix, Value.ofNat, Value.ofRat, Builtin.integerp, Builtin.lessThan, Builtin.numberParts,
        Builtin.not, hNonneg]

--------------------------------------------------------------------------------

/-!
## Checks

The expected values come from ACL2 8.7, run with guard checking off, so that it accepts
any arguments, as the logic does.
-/

section Checks

-- A natural number does not change.
#guard nfix (.number 0 0) == .number 0 0
#guard nfix (.number 3 0) == .number 3 0

-- 0 for a negative number, a fraction, a complex number and non-numbers.
#guard nfix (.number (-2) 0) == .number 0 0
#guard nfix (.number (5/2) 0) == .number 0 0
#guard nfix (.number 3 1) == .number 0 0
#guard nfix (.string (asciiBytes "ABC")) == .number 0 0
#guard nfix .nil == .number 0 0

end Checks

--------------------------------------------------------------------------------

end ACL2.Books.ACL2Functions
