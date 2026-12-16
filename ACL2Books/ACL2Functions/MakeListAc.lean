/-
Copyright (C) 2026 Beneficial AI Foundation
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
-/

--------------------------------------------------------------------------------

import ACL2Model.Truth
import ACL2Books.ACL2Functions.Zp

--------------------------------------------------------------------------------

/-!
# The Function `MAKE-LIST-AC`

`(MAKE-LIST-AC N VAL AC)` puts `N` copies of `VAL` in front of `AC`.
The definition that ACL2 stores is

`(IF (ZP N) AC (MAKE-LIST-AC (BINARY-+ '-1 N) VAL (CONS VAL AC)))`

and the Lean meaning is transcribed from it (D33).
Lean accepts the recursion with the explicit measure `natMeasure`.
All this is copied from the pilot, `ACL2Model/Examples/Pilot.lean`.
-/

--------------------------------------------------------------------------------

namespace ACL2.Books.ACL2Functions

open ACL2.Model

--------------------------------------------------------------------------------

/--
The termination measure of `MAKE-LIST-AC`:
the numerator of a rational, as a natural number, and 0 otherwise.
On a non-negative integer `n` it is `n`, which is ACL2's `(acl2-count n)`;
that is where the recursion happens.
-/
def natMeasure (n : Value) : Nat :=
  match n with
  | .number re im => if im = 0 then re.num.toNat else 0
  | _ => 0

/-- When `ZP` is `NIL`, subtracting 1 decreases the measure. -/
theorem natMeasure_decreases (n : Value) (h : zp n = .nil) :
    natMeasure (Builtin.binaryPlus (.number (-1) 0) n) < natMeasure n := by
  -- `zp n` is `NIL` only for an integer `k > 0`; then `n - 1` is `k - 1`.
  have hInt : (Builtin.integerp n).IsNonNil := by
    intro hNil
    simp [zp, hNil] at h
  have hPos : (Builtin.lessThan (.number 0 0) n).IsNonNil := by
    intro hNil
    simp [zp, hNil, Builtin.not] at h
  obtain ⟨re, hDen, rfl⟩ := (Value.isNonNil_integerp n).mp hInt
  simp [Builtin.numberParts] at hPos
  have hRe : re = (re.num : Rat) := (Rat.ext rfl hDen.symm : (re.num : Rat) = re).symm
  have hNum : 0 < re.num := by
    rw [hRe] at hPos
    exact_mod_cast hPos
  have hMinus : (-1 + re) = ((re.num - 1 : Int) : Rat) := by
    conv_lhs => rw [hRe]
    push_cast
    grind
  have hAfter : natMeasure (Builtin.binaryPlus (.number (-1) 0) (.number re 0))
      = (re.num - 1).toNat := by
    simp only [Builtin.binaryPlus, Builtin.numberParts, natMeasure]
    rw [hMinus, Rat.num_intCast]
    simp [Rat.add_zero]
  have hBefore : natMeasure (.number re 0) = re.num.toNat := by
    simp [natMeasure]
  rw [hAfter, hBefore]
  omega

/-- `MAKE-LIST-AC`: `n` copies of `val` in front of `ac`. -/
def makeListAc (n val ac : Value) : Value :=
  if h : zp n = .nil then
    makeListAc (Builtin.binaryPlus (.number (-1) 0) n) val (.cons val ac)
  else ac
termination_by natMeasure n
decreasing_by exact natMeasure_decreases n h

/-- `MAKE-LIST-AC` preserves well-formedness. -/
theorem wellFormed_makeListAc (env : PackageEnv) (n val ac : Value)
    (hVal : WellFormed env val) (hAc : WellFormed env ac) :
    WellFormed env (makeListAc n val ac) := by
  induction n, ac using makeListAc.induct val with
  | case1 n ac h ih =>
    rw [makeListAc]
    simp only [h, ↓reduceDIte]
    exact ih (by simp [hVal, hAc])
  | case2 n ac h =>
    rw [makeListAc]
    simp only [h, ↓reduceDIte]
    exact hAc

--------------------------------------------------------------------------------

/-!
## Checks

The expected values come from running ACL2 8.7, with guard checking off.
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
