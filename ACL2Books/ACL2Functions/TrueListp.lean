/-
Copyright (C) 2026 Beneficial AI Foundation
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
-/

--------------------------------------------------------------------------------

import ACL2Model.Quoted
import ACL2Model.Truth
import ACL2Books.ACL2Functions.Eq

--------------------------------------------------------------------------------

/-!
# The Function `TRUE-LISTP`

`(TRUE-LISTP X)` tests whether `X` is a list that ends in `NIL`:
it is true for `(1 2)`, and false for `(1 2 . 3)` and for `7`.
The Lean meaning follows the definition that ACL2 stores:

`(IF (CONSP X) (TRUE-LISTP (CDR X)) (EQ X 'NIL))`

The test `(CONSP X)` is written as a pattern, so that Lean sees that the recursion ends.
-/

--------------------------------------------------------------------------------

namespace ACL2.Books.ACL2Functions

open ACL2.Model

--------------------------------------------------------------------------------

/-- `TRUE-LISTP`: `T` for a list that ends in `NIL`, and `NIL` otherwise. -/
def trueListp (x : Value) : Value :=
  match x with
  | .cons _ rest => trueListp rest
  | x => eq x .nil

/-- `TRUE-LISTP` always returns `T` or `NIL`, so its result is well-formed. -/
theorem wellFormed_trueListp (env : PackageEnv) (x : Value) : WellFormed env (trueListp x) := by
  induction x with
  | cons _ _ _ ih => exact ih
  | _ => exact wellFormed_eq env _ _

/-- `TRUE-LISTP` is true exactly for the lists of values, written the way ACL2 writes lists. -/
theorem trueListp_ne_nil_iff (x : Value) :
    trueListp x ≠ .nil ↔ ∃ l : List Value, x = Value.ofList l := by
  constructor
  · intro h
    induction x with
    | cons a b _ ih =>
      obtain ⟨l, rfl⟩ := ih h
      exact ⟨a :: l, rfl⟩
    | _ => exact ⟨[], (Value.isNonNil_equal _ _).mp h⟩
  · rintro ⟨l, rfl⟩
    induction l with
    | nil => exact Value.t_ne_nil
    | cons _ _ ih => exact ih

--------------------------------------------------------------------------------

/-!
## Checks

The expected values come from ACL2 8.7, run with guard checking off, so that it accepts
any arguments, as the logic does.
-/

section Checks

-- `T` for `NIL`, `(1 2)` and `(1 (2 . 3))`. Only the end of the list itself matters.
#guard trueListp .nil == .t
#guard trueListp (.cons (.number 1 0) (.cons (.number 2 0) .nil)) == .t
#guard trueListp (.cons (.number 1 0) (.cons (.cons (.number 2 0) (.number 3 0)) .nil)) == .t

-- `NIL` for `(1 . 2)` and `(1 2 . 3)`, which do not end in `NIL`.
#guard trueListp (.cons (.number 1 0) (.number 2 0)) == .nil
#guard trueListp (.cons (.number 1 0) (.cons (.number 2 0) (.number 3 0))) == .nil

-- `NIL` for an atom that is not `NIL`.
#guard trueListp (.number 7 0) == .nil
#guard trueListp .t == .nil
#guard trueListp (.string (asciiBytes "ABC")) == .nil

end Checks

--------------------------------------------------------------------------------

end ACL2.Books.ACL2Functions
