/-
Copyright (C) 2026 Beneficial AI Foundation
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
-/

--------------------------------------------------------------------------------

import ACL2Model.LeanTypes.List

--------------------------------------------------------------------------------

/-!
# The Function `FINALCDR`

`(FINALCDR X)` is what is left at the end of the list `X`, after all its pairs: the atom
that a proper list ends in. For example, `(FINALCDR '(1 2 . 3))` is `3`,
`(FINALCDR '(1 2))` is `NIL`, and `(FINALCDR 7)` is `7`.

The book defines this function, so it is here, and not in `ACL2Books/ACL2Functions/` with
the functions that come with ACL2 (D55). The Lean meaning follows the definition that ACL2
stores:

`(IF (CONSP X) (FINALCDR (CDR X)) X)`

The test `(CONSP X)` is written as a pattern, so that Lean sees that the recursion ends.
-/

--------------------------------------------------------------------------------

namespace ACL2.Books.ListsLight.Finalcdr

open ACL2.Model

universe u

--------------------------------------------------------------------------------

/-- `FINALCDR`: the atom at the end of a list. -/
def finalcdr (x : Value) : Value :=
  match x with
  | .cons _ rest => finalcdr rest
  | x => x

/-- If `x` is well-formed, so is the result of `FINALCDR`. -/
theorem wellFormed_finalcdr (env : PackageEnv) (x : Value) (hx : WellFormed env x) :
    WellFormed env (finalcdr x) := by
  fun_induction finalcdr x <;> simp_all

/-- An encoded Lean list ends in `NIL`. -/
@[simp] theorem finalcdr_ofListWith {α : Type u} (f : α → Value) (l : List α) :
    finalcdr (Value.ofListWith f l) = .nil := by
  induction l with
  | nil => rfl
  | cons x l ih => exact ih

--------------------------------------------------------------------------------

/-!
## Checks

The expected values come from ACL2 8.7, run with guard checking off, so that it accepts
any arguments, as the logic does.
-/

section Checks

#guard finalcdr (.cons (.number 1 0) (.cons (.number 2 0) (.number 3 0))) == .number 3 0
#guard finalcdr (.cons (.number 1 0) (.cons (.number 2 0) .nil)) == .nil
#guard finalcdr (.number 7 0) == .number 7 0
#guard finalcdr .nil == .nil

-- Only the pairs of the list itself count, not those of its elements.
#guard finalcdr (.cons (.cons (.number 1 0) (.number 2 0)) (.number 3 0)) == .number 3 0

end Checks

--------------------------------------------------------------------------------

end ACL2.Books.ListsLight.Finalcdr
