/-
Copyright (C) 2026 Beneficial AI Foundation
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
-/

--------------------------------------------------------------------------------

import ACL2Model.Termination
import ACL2Model.WellFormedness

--------------------------------------------------------------------------------

/-!
# The Function `EVENS`

`(EVENS L)` keeps the elements of the list `L` at the positions 0, 2, 4, …, counting from
0. For example, `(EVENS '(1 2 3 4 5))` is `(1 3 5)`.

The Lean meaning follows the definition that ACL2 stores:

`(IF (ENDP L) 'NIL (CONS (CAR L) (EVENS (CDR (CDR L)))))`

The test `(ENDP L)` is written as a pattern. The recursion skips two pairs, so it is not
on a part of the value, and Lean needs a measure: ACL2's own, `(ACL2-COUNT L)` (D38).
The first `CDR` makes it smaller, because `L` is a pair. The second one may be applied
to an atom, if `L` has one element or a list ends in an atom: `(CDR (CDR '(1 . 2)))` is
`(CDR 2)`, which is `NIL`. Then the size drops to 0, so it does not grow.
-/

--------------------------------------------------------------------------------

namespace ACL2.Books.ACL2Functions

open ACL2.Model

--------------------------------------------------------------------------------

/-- `CDR` never makes the size larger: on an atom it gives `NIL`, of size 0. -/
theorem acl2CountNat_cdr_le (x : Value) :
    Builtin.acl2CountNat (Builtin.cdr x) ≤ Builtin.acl2CountNat x := by
  have hNil : Builtin.acl2CountNat Value.nil = 0 := rfl
  cases x <;> simp [Builtin.cdr, Builtin.acl2CountNat, hNil]

/-- `EVENS`: the elements at the positions 0, 2, 4, … of a list. -/
def evens (l : Value) : Value :=
  match l with
  | .cons a rest => .cons a (evens (Builtin.cdr rest))
  | _ => .nil
termination_by Builtin.acl2CountNat l
decreasing_by
  have := acl2CountNat_cdr_le rest
  simp only [Builtin.acl2CountNat]
  omega

/-- If `l` is well-formed, so is the result of `EVENS`. -/
theorem wellFormed_evens (env : PackageEnv) (l : Value) (hl : WellFormed env l) :
    WellFormed env (evens l) := by
  fun_induction evens l <;> simp_all

--------------------------------------------------------------------------------

/-!
## Checks

The expected values come from ACL2 8.7, run with guard checking off, so that it accepts
any arguments, as the logic does.
-/

section Checks

-- `(1 2 3 4 5)` gives `(1 3 5)`, `(1)` gives `(1)`, and `NIL` gives `NIL`.
#guard evens (.cons (.number 1 0) (.cons (.number 2 0) (.cons (.number 3 0)
    (.cons (.number 4 0) (.cons (.number 5 0) .nil)))))
  == .cons (.number 1 0) (.cons (.number 3 0) (.cons (.number 5 0) .nil))
#guard evens (.cons (.number 1 0) .nil) == .cons (.number 1 0) .nil
#guard evens .nil == .nil

-- A list that ends in an atom: `(1 2 3 . 7)` gives `(1 3)`, and `(1 . 2)` gives `(1)`.
#guard evens (.cons (.number 1 0) (.cons (.number 2 0) (.cons (.number 3 0) (.number 7 0))))
  == .cons (.number 1 0) (.cons (.number 3 0) .nil)
#guard evens (.cons (.number 1 0) (.number 2 0)) == .cons (.number 1 0) .nil

-- An atom that is not `NIL` gives `NIL`.
#guard evens (.number 7 0) == .nil

-- The elements are kept as they are: `((1 . 2) 3 (4))` gives `((1 . 2) (4))`.
#guard evens (.cons (.cons (.number 1 0) (.number 2 0)) (.cons (.number 3 0)
    (.cons (.cons (.number 4 0) .nil) .nil)))
  == .cons (.cons (.number 1 0) (.number 2 0)) (.cons (.cons (.number 4 0) .nil) .nil)

end Checks

--------------------------------------------------------------------------------

end ACL2.Books.ACL2Functions
