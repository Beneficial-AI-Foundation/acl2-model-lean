/-
Copyright (C) 2026 Beneficial AI Foundation
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
-/

--------------------------------------------------------------------------------

import ACL2Model.Truth
import ACL2Model.LeanTypes.List
import ACL2Books.ACL2Functions.Zp

--------------------------------------------------------------------------------

/-!
# The Function `MAKE-LIST-AC`

`(MAKE-LIST-AC N VAL AC)` puts `N` copies of `VAL` in front of `AC`. For example,
`(MAKE-LIST-AC 2 'A '(B))` is `(A A B)`.

The Lean meaning follows the definition that ACL2 stores:

`(IF (ZP N) AC (MAKE-LIST-AC (BINARY-+ '-1 N) VAL (CONS VAL AC)))`

Lean accepts a recursion only if it sees that it ends. Here `N` goes down by 1 until `ZP`
stops it. As in ACL2, the measure is `(ACL2-COUNT N)` (see `Zp.lean`).
-/

--------------------------------------------------------------------------------

namespace ACL2.Books.ACL2Functions

open ACL2.Model

universe u

--------------------------------------------------------------------------------

/-- `MAKE-LIST-AC`: `n` copies of `val` in front of `ac`. -/
def makeListAc (n val ac : Value) : Value :=
  if h : zp n = .nil then
    makeListAc (Builtin.binaryPlus (.number (-1) 0) n) val (.cons val ac)
  else ac
termination_by Builtin.acl2CountNat n
decreasing_by exact acl2CountNat_decreases n h

/-- If `val` and `ac` are well-formed, so is the result of `MAKE-LIST-AC`. -/
theorem wellFormed_makeListAc (env : PackageEnv) (n val ac : Value)
    (hVal : WellFormed env val) (hAc : WellFormed env ac) :
    WellFormed env (makeListAc n val ac) := by
  fun_induction makeListAc n val ac <;> simp_all

--------------------------------------------------------------------------------

/-!
## On Encoded Values
-/

/-- Subtracting 1 from the encoding of `n + 1` gives the encoding of `n`. -/
theorem binaryPlus_neg_one_ofNat_succ (n : Nat) :
    Builtin.binaryPlus (.number (-1) 0) (Value.ofNat (n + 1)) = Value.ofNat n := by
  simp [Builtin.binaryPlus, Builtin.numberParts, Value.ofNat, Value.ofRat]

/-- On encoded values, `MAKE-LIST-AC` puts `n` copies of `v` in front of `l`. -/
theorem makeListAc_ofNat_ofListWith {α : Type u} (f : α → Value) (n : Nat) (v : α) (l : List α) :
    makeListAc (Value.ofNat n) (f v) (Value.ofListWith f l)
      = Value.ofListWith f (List.replicate n v ++ l) := by
  induction n generalizing l with
  | zero =>
    rw [makeListAc]
    simp [Value.t_ne_nil]
  | succ n ih =>
    rw [makeListAc]
    simp only [zp_ofNat_succ, ↓reduceDIte, binaryPlus_neg_one_ofNat_succ]
    exact (ih (v :: l)).trans (by rw [List.replicate_succ', List.append_assoc]; rfl)

--------------------------------------------------------------------------------

/-!
## Checks

The expected values come from ACL2 8.7, run with guard checking off, so that it accepts
any arguments, as the logic does.
-/

section Checks

-- No copies if `n` is 0, a negative number, a fraction, a complex number or a non-number.
#guard makeListAc (.number 0 0) .t (.number 7 0) == .number 7 0
#guard makeListAc (.number (-2) 0) .t (.number 7 0) == .number 7 0
#guard makeListAc (.number (5/2) 0) .t (.number 7 0) == .number 7 0
#guard makeListAc (.number 3 1) .t (.number 7 0) == .number 7 0
#guard makeListAc (.string (asciiBytes "3")) .t (.number 7 0) == .number 7 0
#guard makeListAc .nil .t (.number 7 0) == .number 7 0

-- `n` copies if `n` is a positive integer.
#guard makeListAc (.number 1 0) .t (.number 7 0) == .cons .t (.number 7 0)
#guard makeListAc (.number 3 0) .t (.number 7 0) == .cons .t (.cons .t (.cons .t (.number 7 0)))
#guard makeListAc (.number 3 0) .t .nil == .cons .t (.cons .t (.cons .t .nil))

end Checks

--------------------------------------------------------------------------------

end ACL2.Books.ACL2Functions
