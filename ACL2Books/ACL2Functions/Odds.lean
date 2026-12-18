/-
Copyright (C) 2026 Beneficial AI Foundation
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
-/

--------------------------------------------------------------------------------

import ACL2Books.ACL2Functions.Evens

--------------------------------------------------------------------------------

/-!
# The Function `ODDS`

`(ODDS L)` keeps the elements of the list `L` at the positions 1, 3, 5, …, counting from
0. For example, `(ODDS '(1 2 3 4 5))` is `(2 4)`.

The Lean meaning follows the definition that ACL2 stores:

`(EVENS (CDR L))`
-/

--------------------------------------------------------------------------------

namespace ACL2.Books.ACL2Functions

open ACL2.Model

--------------------------------------------------------------------------------

/-- `ODDS`: the elements at the positions 1, 3, 5, … of a list. -/
def odds (l : Value) : Value :=
  evens (Builtin.cdr l)

/-- If `l` is well-formed, so is the result of `ODDS`. -/
theorem wellFormed_odds (env : PackageEnv) (l : Value) (hl : WellFormed env l) :
    WellFormed env (odds l) := by
  simp [odds, wellFormed_evens, hl]

--------------------------------------------------------------------------------

/-!
## Checks

The expected values come from ACL2 8.7, run with guard checking off, so that it accepts
any arguments, as the logic does.
-/

section Checks

-- `(1 2 3 4 5)` gives `(2 4)`, `(1 2)` gives `(2)`, and `(1)` gives `NIL`.
#guard odds (.cons (.number 1 0) (.cons (.number 2 0) (.cons (.number 3 0)
    (.cons (.number 4 0) (.cons (.number 5 0) .nil)))))
  == .cons (.number 2 0) (.cons (.number 4 0) .nil)
#guard odds (.cons (.number 1 0) (.cons (.number 2 0) .nil)) == .cons (.number 2 0) .nil
#guard odds (.cons (.number 1 0) .nil) == .nil

-- A list that ends in an atom: `(1 2 . 3)` gives `(2)`.
#guard odds (.cons (.number 1 0) (.cons (.number 2 0) (.number 3 0)))
  == .cons (.number 2 0) .nil

-- An atom that is not `NIL` gives `NIL`.
#guard odds (.number 7 0) == .nil

end Checks

--------------------------------------------------------------------------------

end ACL2.Books.ACL2Functions
