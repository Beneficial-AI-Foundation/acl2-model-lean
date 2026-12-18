/-
Copyright (C) 2026 Beneficial AI Foundation
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
-/

--------------------------------------------------------------------------------

import ACL2Model.WellFormedness

--------------------------------------------------------------------------------

/-!
# The Function `ENDP`

`(ENDP X)` tests whether a list is used up: it is true unless `X` is a pair. For example,
`(ENDP NIL)` and `(ENDP 7)` are `T`, and `(ENDP '(1))` is `NIL`.

The Lean meaning follows the definition that ACL2 stores:

`(ATOM X)`
-/

--------------------------------------------------------------------------------

namespace ACL2.Books.ACL2Functions

open ACL2.Model

--------------------------------------------------------------------------------

/-- `ENDP`: `T` unless the argument is a pair. -/
def endp (x : Value) : Value :=
  Builtin.atom x

/-- `ENDP` always returns `T` or `NIL`, so its result is well-formed. -/
theorem wellFormed_endp (env : PackageEnv) (x : Value) : WellFormed env (endp x) := by
  cases x <;> simp [endp, Builtin.atom]

--------------------------------------------------------------------------------

/-!
## Checks

The expected values come from ACL2 8.7, run with guard checking off, so that it accepts
any arguments, as the logic does.
-/

section Checks

#guard endp .nil == .t
#guard endp (.cons (.number 1 0) .nil) == .nil
#guard endp (.number 7 0) == .t
#guard endp (.string (asciiBytes "AB")) == .t

end Checks

--------------------------------------------------------------------------------

end ACL2.Books.ACL2Functions
