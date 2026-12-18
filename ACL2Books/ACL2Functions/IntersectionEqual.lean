/-
Copyright (C) 2026 Beneficial AI Foundation
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
-/

--------------------------------------------------------------------------------

import ACL2Model.WellFormedness

--------------------------------------------------------------------------------

/-!
# The Function `INTERSECTION-EQUAL`

`(INTERSECTION-EQUAL L1 L2)` keeps the elements of the list `L1` that are also in `L2`,
in their order in `L1`. For example, `(INTERSECTION-EQUAL '(1 2 3) '(3 1))` is `(1 3)`.
The theorems use it as a test: it is `NIL` exactly when the lists have no element in
common.

The Lean meaning follows the definition that ACL2 stores:

```
(IF (ENDP L1)
    'NIL
    (IF (MEMBER-EQUAL (CAR L1) L2)
        (CONS (CAR L1) (INTERSECTION-EQUAL (CDR L1) L2))
        (INTERSECTION-EQUAL (CDR L1) L2)))
```

The test `(ENDP L1)` is written as a pattern, so that Lean sees that the recursion ends.
-/

--------------------------------------------------------------------------------

namespace ACL2.Books.ACL2Functions

open ACL2.Model

--------------------------------------------------------------------------------

/-- `INTERSECTION-EQUAL`: the elements of `l1` that are also in `l2`. -/
def intersectionEqual (l1 l2 : Value) : Value :=
  match l1 with
  | .cons a rest =>
    if Builtin.memberEqual a l2 = .nil then intersectionEqual rest l2
    else .cons a (intersectionEqual rest l2)
  | _ => .nil

/-- If `l1` is well-formed, so is the result of `INTERSECTION-EQUAL`. -/
theorem wellFormed_intersectionEqual (env : PackageEnv) (l1 l2 : Value)
    (hl1 : WellFormed env l1) : WellFormed env (intersectionEqual l1 l2) := by
  fun_induction intersectionEqual l1 l2 <;> simp_all

--------------------------------------------------------------------------------

/-!
## Checks

The expected values come from ACL2 8.7, run with guard checking off, so that it accepts
any arguments, as the logic does.
-/

section Checks

-- `(1 2 3)` and `(3 1)` give `(1 3)`: the order of the first list.
#guard intersectionEqual (.cons (.number 1 0) (.cons (.number 2 0) (.cons (.number 3 0) .nil)))
    (.cons (.number 3 0) (.cons (.number 1 0) .nil))
  == .cons (.number 1 0) (.cons (.number 3 0) .nil)

-- An element that occurs twice in the first list is kept twice: `(1 1 2)` and `(1)`.
#guard intersectionEqual (.cons (.number 1 0) (.cons (.number 1 0) (.cons (.number 2 0) .nil)))
    (.cons (.number 1 0) .nil)
  == .cons (.number 1 0) (.cons (.number 1 0) .nil)

-- The elements can be anything: `((1) "A")` and `("A" (1))` give `((1) "A")`.
#guard intersectionEqual (.cons (.cons (.number 1 0) .nil) (.cons (.string (asciiBytes "A")) .nil))
    (.cons (.string (asciiBytes "A")) (.cons (.cons (.number 1 0) .nil) .nil))
  == .cons (.cons (.number 1 0) .nil) (.cons (.string (asciiBytes "A")) .nil)

-- Only the elements of the lists count, not the atoms they end in.
-- `(1 2 . 3)` and `(3 2)` give `(2)`; `(1 2)` and `(1 . 2)` give `(1)`.
#guard intersectionEqual (.cons (.number 1 0) (.cons (.number 2 0) (.number 3 0)))
    (.cons (.number 3 0) (.cons (.number 2 0) .nil))
  == .cons (.number 2 0) .nil
#guard intersectionEqual (.cons (.number 1 0) (.cons (.number 2 0) .nil))
    (.cons (.number 1 0) (.number 2 0))
  == .cons (.number 1 0) .nil

-- An atom as either argument gives `NIL`.
#guard intersectionEqual (.cons (.number 1 0) (.cons (.number 2 0) .nil)) (.number 7 0) == .nil
#guard intersectionEqual (.number 7 0) (.cons (.number 1 0) .nil) == .nil

end Checks

--------------------------------------------------------------------------------

end ACL2.Books.ACL2Functions
