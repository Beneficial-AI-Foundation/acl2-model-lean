/-
Copyright (C) 2026 Beneficial AI Foundation
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
-/

--------------------------------------------------------------------------------

import ACL2Model.LeanTypes.List
import ACL2Books.ACL2Functions.Endp

--------------------------------------------------------------------------------

/-!
# The Function `BINARY-APPEND`

`(BINARY-APPEND X Y)` puts the elements of the list `X` in front of `Y`. ACL2's macro
`APPEND` stands for it. For example, `(APPEND '(1 2) '(3))` is `(1 2 3)`. Only the pairs
of `X` count: `(APPEND '(1 2 . 7) '(3))` is `(1 2 3)` too.

The Lean meaning follows the definition that ACL2 stores:

`(IF (ENDP X) Y (CONS (CAR X) (BINARY-APPEND (CDR X) Y)))`

The test `(ENDP X)` is written as a pattern, so that Lean sees that the recursion ends.
-/

--------------------------------------------------------------------------------

namespace ACL2.Books.ACL2Functions

open ACL2.Model

universe u

--------------------------------------------------------------------------------

/-- `BINARY-APPEND`: the elements of `x` in front of `y`. -/
def binaryAppend (x y : Value) : Value :=
  match x with
  | .cons a rest => .cons a (binaryAppend rest y)
  | _ => y

/-- If `x` and `y` are well-formed, so is the result of `BINARY-APPEND`. -/
theorem wellFormed_binaryAppend (env : PackageEnv) (x y : Value) (hx : WellFormed env x)
    (hy : WellFormed env y) : WellFormed env (binaryAppend x y) := by
  fun_induction binaryAppend x y <;> simp_all

--------------------------------------------------------------------------------

/-!
## On Encoded Lists
-/

/-- On encoded lists, `BINARY-APPEND` is `++`. -/
theorem binaryAppend_ofListWith {α : Type u} (f : α → Value) (l m : List α) :
    binaryAppend (Value.ofListWith f l) (Value.ofListWith f m) = Value.ofListWith f (l ++ m) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [binaryAppend, ih]

--------------------------------------------------------------------------------

/-!
## Checks

The expected values come from ACL2 8.7, run with guard checking off, so that it accepts
any arguments, as the logic does.
-/

section Checks

-- `(1 2)` and `(3)` give `(1 2 3)`; `NIL` and `(3)` give `(3)`.
#guard binaryAppend (.cons (.number 1 0) (.cons (.number 2 0) .nil)) (.cons (.number 3 0) .nil)
  == .cons (.number 1 0) (.cons (.number 2 0) (.cons (.number 3 0) .nil))
#guard binaryAppend .nil (.cons (.number 3 0) .nil) == .cons (.number 3 0) .nil

-- The second argument need not be a list: `(1 2)` and `7` give `(1 2 . 7)`.
#guard binaryAppend (.cons (.number 1 0) (.cons (.number 2 0) .nil)) (.number 7 0)
  == .cons (.number 1 0) (.cons (.number 2 0) (.number 7 0))

-- The end of the first argument is dropped: `(1 . 2)` and `(3)` give `(1 3)`.
#guard binaryAppend (.cons (.number 1 0) (.number 2 0)) (.cons (.number 3 0) .nil)
  == .cons (.number 1 0) (.cons (.number 3 0) .nil)

-- An atom as the first argument gives the second argument.
#guard binaryAppend (.number 7 0) (.cons (.number 3 0) .nil) == .cons (.number 3 0) .nil
#guard binaryAppend (.string (asciiBytes "AB")) (.number 5 0) == .number 5 0

end Checks

--------------------------------------------------------------------------------

end ACL2.Books.ACL2Functions
