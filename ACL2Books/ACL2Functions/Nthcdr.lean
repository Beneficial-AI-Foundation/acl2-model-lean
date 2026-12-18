/-
Copyright (C) 2026 Beneficial AI Foundation
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
-/

--------------------------------------------------------------------------------

import ACL2Model.LeanTypes.List
import ACL2Books.ACL2Functions.MakeListAc

--------------------------------------------------------------------------------

/-!
# The Function `NTHCDR`

`(NTHCDR N L)` drops the first `N` elements of the list `L`. For example,
`(NTHCDR 2 '(1 2 3))` is `(3)`. Like `MAKE-LIST-AC`, it treats an `N` that is not a
positive integer as 0.

The Lean meaning follows the definition that ACL2 stores:

`(IF (ZP N) L (NTHCDR (BINARY-+ N '-1) (CDR L)))`

The recursion ends for the same reason as that of `MAKE-LIST-AC`, with the same measure
`natMeasure`. Here `'-1` is the second argument of `BINARY-+`, not the first.
-/

--------------------------------------------------------------------------------

namespace ACL2.Books.ACL2Functions

open ACL2.Model

universe u

--------------------------------------------------------------------------------

/-- When `ZP` is `NIL`, adding -1 decreases the measure. -/
theorem natMeasure_decreases_right (n : Value) (h : zp n = .nil) :
    natMeasure (Builtin.binaryPlus n (.number (-1) 0)) < natMeasure n := by
  have hComm : Builtin.binaryPlus n (.number (-1) 0) = Builtin.binaryPlus (.number (-1) 0) n := by
    simp [Builtin.binaryPlus, Rat.add_comm]
  rw [hComm]
  exact natMeasure_decreases n h

/-- `NTHCDR`: `l` without its first `n` elements. -/
def nthcdr (n l : Value) : Value :=
  if h : zp n = .nil then
    nthcdr (Builtin.binaryPlus n (.number (-1) 0)) (Builtin.cdr l)
  else l
termination_by natMeasure n
decreasing_by exact natMeasure_decreases_right n h

/-- If `l` is well-formed, so is the result of `NTHCDR`. -/
theorem wellFormed_nthcdr (env : PackageEnv) (n l : Value) (hl : WellFormed env l) :
    WellFormed env (nthcdr n l) := by
  fun_induction nthcdr n l <;> simp_all

--------------------------------------------------------------------------------

/-!
## On Encoded Values
-/

/-- Adding -1 to the encoding of `n + 1` gives the encoding of `n`. -/
theorem binaryPlus_ofNat_succ_neg_one (n : Nat) :
    Builtin.binaryPlus (Value.ofNat (n + 1)) (.number (-1) 0) = Value.ofNat n := by
  simp [Builtin.binaryPlus, Builtin.numberParts, Value.ofNat, Value.ofRat]

/-- On encoded values, `NTHCDR` is `List.drop`. -/
theorem nthcdr_ofNat_ofListWith {α : Type u} (f : α → Value) (n : Nat) (l : List α) :
    nthcdr (Value.ofNat n) (Value.ofListWith f l) = Value.ofListWith f (l.drop n) := by
  induction n generalizing l with
  | zero =>
    rw [nthcdr]
    simp [Value.t_ne_nil]
  | succ n ih =>
    rw [nthcdr]
    simp only [zp_ofNat_succ, ↓reduceDIte, binaryPlus_ofNat_succ_neg_one]
    cases l with
    | nil => exact (ih []).trans (by simp)
    | cons x l => exact ih l

--------------------------------------------------------------------------------

/-!
## Checks

The expected values come from ACL2 8.7, run with guard checking off, so that it accepts
any arguments, as the logic does.
-/

section Checks

-- `(1 2 3)` without 0, 2 and 5 elements.
#guard nthcdr (.number 0 0) (.cons (.number 1 0) (.cons (.number 2 0) (.cons (.number 3 0) .nil)))
  == .cons (.number 1 0) (.cons (.number 2 0) (.cons (.number 3 0) .nil))
#guard nthcdr (.number 2 0) (.cons (.number 1 0) (.cons (.number 2 0) (.cons (.number 3 0) .nil)))
  == .cons (.number 3 0) .nil
#guard nthcdr (.number 5 0) (.cons (.number 1 0) (.cons (.number 2 0) (.cons (.number 3 0) .nil)))
  == .nil

-- The end of a list that does not end in `NIL`: `(NTHCDR 2 '(1 2 . 3))` is `3`.
#guard nthcdr (.number 2 0) (.cons (.number 1 0) (.cons (.number 2 0) (.number 3 0)))
  == .number 3 0

-- Nothing is dropped if `n` is negative, a fraction, a complex number or a non-number.
#guard nthcdr (.number (-1) 0) (.cons (.number 1 0) .nil) == .cons (.number 1 0) .nil
#guard nthcdr (.number (3/2) 0) (.cons (.number 1 0) .nil) == .cons (.number 1 0) .nil
#guard nthcdr (.number 1 1) (.cons (.number 1 0) .nil) == .cons (.number 1 0) .nil
#guard nthcdr (.string (asciiBytes "A")) (.cons (.number 1 0) .nil) == .cons (.number 1 0) .nil

-- An atom has no elements to drop: `(CDR 7)` is `NIL`.
#guard nthcdr (.number 1 0) (.number 7 0) == .nil

end Checks

--------------------------------------------------------------------------------

end ACL2.Books.ACL2Functions
