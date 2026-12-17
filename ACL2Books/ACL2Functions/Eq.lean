/-
Copyright (C) 2026 Beneficial AI Foundation
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
-/

--------------------------------------------------------------------------------

import ACL2Model.WellFormedness

--------------------------------------------------------------------------------

/-!
# The Function `EQ`

`(EQ X Y)` tests whether two values are equal.
In the logic it is the same as `EQUAL`; only its guard is different,
and guards are not part of the logic.
The definition that ACL2 stores is

`(EQUAL X Y)`

and the Lean meaning is transcribed from it (D33).
-/

--------------------------------------------------------------------------------

namespace ACL2.Books.ACL2Functions

open ACL2.Model

--------------------------------------------------------------------------------

/-- `EQ`: `T` if the arguments are equal, and `NIL` otherwise. -/
def eq (x y : Value) : Value :=
  Builtin.equal x y

/-- `EQ` preserves well-formedness. -/
theorem wellFormed_eq (env : PackageEnv) (x y : Value) : WellFormed env (eq x y) :=
  wellFormed_ofBool env _

--------------------------------------------------------------------------------

/-!
## Checks

The expected values come from running ACL2 8.7, with guard checking off.
-/

section Checks

-- `T` for equal values, also for pairs, numbers and strings.
#guard eq .nil .nil == .t
#guard eq (.cons (.number 1 0) (.number 2 0)) (.cons (.number 1 0) (.number 2 0)) == .t
#guard eq (.number 1 0) (.number 1 0) == .t
#guard eq (.string (asciiBytes "A")) (.string (asciiBytes "A")) == .t

-- `NIL` for different values.
#guard eq (.number 1 0) (.number 2 0) == .nil
#guard eq (.string (asciiBytes "a")) (.string (asciiBytes "b")) == .nil

end Checks

--------------------------------------------------------------------------------

end ACL2.Books.ACL2Functions
