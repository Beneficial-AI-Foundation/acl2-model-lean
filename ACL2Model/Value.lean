/-
Copyright (C) 2026 Beneficial AI Foundation
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
-/

--------------------------------------------------------------------------------

import ACL2LogicalSemantics.Logic

--------------------------------------------------------------------------------

/-!
# ACL2 Values

We define a type of all the ACL2 values [PDL:3]:
numbers (complex rationals), characters, strings, symbols, and pairs.

Each ACL2 value has exactly one well-formed representation in this type,
so Lean's equality on well-formed values coincides with ACL2's `EQUAL`.
Well-formedness only restricts symbols (see the documentation of `Value`),
and will be defined separately.

The design decisions are recorded in `docs/DECISIONS.md` (D3 to D7).
-/

--------------------------------------------------------------------------------

namespace ACL2.Model

open ACL2.Logic (Symbol lispSym)

--------------------------------------------------------------------------------

/-!
## Values
-/

/--
ACL2 values [PDL:3].

- `number` is an ACL2 number, i.e. a complex rational,
  given by its real and imaginary parts.
  A rational number has imaginary part 0;
  this matches ACL2, where `(COMPLEX r 0)` is `r`.

- `character` is an ACL2 character, given by its code.
  ACL2 has exactly 256 characters, with codes 0 to 255.

- `string` is an ACL2 string,
  given by the codes of its characters.

- `symbol` is an ACL2 symbol [PDL:3.4],
  given by the name of its home package and its name.
  We reuse the `Symbol` type of the logic syntax.
  Not every `Symbol` is a real ACL2 symbol:
  the name must not be imported into the package
  (e.g. `CAR` in the `ACL2` package is really `COMMON-LISP::CAR`),
  and the package name must not be empty.
  These restrictions will be captured by a separate well-formedness predicate.

- `cons` is an ACL2 pair (cons pair).

ACL2 also allows "bad atoms", i.e. values of none of the above kinds
(see `ACL2.Logic.axiomBadAtomDef`), but does not require any to exist.
This model has none.
-/
inductive Value where
  | number (realPart : Rat) (imagPart : Rat)
  | character (code : UInt8)
  | string (chars : List UInt8)
  | symbol (sym : Symbol)
  | cons (car : Value) (cdr : Value)
deriving DecidableEq

--------------------------------------------------------------------------------

/-!
## Truth Values

ACL2 has no separate Boolean type:
false is the symbol `NIL`, and every other value counts as true.
Predicates return the symbol `T` for true.
-/

/-- The symbol `NIL`, i.e. `COMMON-LISP::NIL`. -/
def Value.nil : Value :=
  .symbol (lispSym "NIL")

/-- The symbol `T`, i.e. `COMMON-LISP::T`. -/
def Value.t : Value :=
  .symbol (lispSym "T")

/-- The ACL2 truth value of a Lean Boolean: `T` or `NIL`. -/
def Value.ofBool (b : Bool) : Value :=
  if b then .t else .nil
