/-
Copyright (C) 2026 Beneficial AI Foundation
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
-/

--------------------------------------------------------------------------------

import ACL2Model.Packages

--------------------------------------------------------------------------------

/-!
# Built-in ACL2 Functions on Values

We define Lean functions on `Value` for some ACL2 built-in functions.
These will be the interpretations of the corresponding function symbols
in the model.

Each function is defined directly on values,
rather than by transcribing its defining axiom in `ACL2.Logic`,
so that checking the axioms against these definitions is a real check.
The documentation of each function names the axioms that it must satisfy.

The functions are in the namespace `ACL2.Model.Builtin`,
and their names follow the names of the `call...` abbreviations
in `ACL2.Logic` (e.g. `Builtin.lessThan` for `callLessThan`).
-/

--------------------------------------------------------------------------------

namespace ACL2.Model.Builtin

--------------------------------------------------------------------------------

/-!
## Equality and Propositional Functions
-/

/--
`EQUAL` [man:equal]: `T` if the two values are equal, `NIL` otherwise.

See `axiomEqualDefT` and `axiomEqualDefNil` (axioms 2 and 3 in [PDL:9.1]).
-/
def equal (x y : Value) : Value :=
  Value.ofBool (x = y)

/--
`IF` [man:if]: the second argument if the first is not `NIL`,
otherwise the third argument.

See `axiomIfDefNil` and `axiomIfDefNotNil` (axioms 4 and 5 in [PDL:9.1]).
(The name needs guillemets because `if` is a Lean keyword.)
-/
def «if» (x y z : Value) : Value :=
  if x = .nil then z else y

/--
`NOT` [man:not]: `T` if the argument is `NIL`, otherwise `NIL`.

See `axiomNotDef` (axiom 6 in [PDL:9.1]).
-/
def not (p : Value) : Value :=
  Value.ofBool (p = .nil)

/--
`IMPLIES` [man:implies]:
`NIL` if the first argument is not `NIL` and the second is `NIL`,
otherwise `T`.

See `axiomImpliesDef` (axiom 7 in [PDL:9.1]).
-/
def implies (p q : Value) : Value :=
  Value.ofBool (p = .nil ∨ q ≠ .nil)

/--
`IFF` [man:iff]:
`T` if both arguments are `NIL` or both are not `NIL`, otherwise `NIL`.

See `axiomIffDef` (axiom 8 in [PDL:9.1]).
-/
def iff (p q : Value) : Value :=
  Value.ofBool ((p = .nil) ↔ (q = .nil))

/--
`BOOLEANP` [man:booleanp]:
`T` if the argument is the symbol `T` or the symbol `NIL`, otherwise `NIL`.
The symbols are compared exactly, package included.

See `axiomBooleanpDef` (axiom 9 in [PDL:9.2]).
-/
def booleanp (x : Value) : Value :=
  Value.ofBool (x = .t ∨ x = .nil)

--------------------------------------------------------------------------------

/-!
## Pairs
-/

/--
`CONS` [man:cons]: the pair of the two values.

See `axiomConspCons`, `axiomCarCons`, `axiomCdrCons`
(axioms 45, 47, 48 in [PDL:9.5]).
-/
def cons (x y : Value) : Value :=
  .cons x y

/--
`CAR` [man:car]: the first component of a pair, or `NIL` for a non-pair.

See `axiomCarCons` (axiom 47 in [PDL:9.5])
and `axiomCompletionOfCar` (axiom 76 in [PDL:9.8]).
-/
def car (x : Value) : Value :=
  match x with
  | .cons a _ => a
  | _ => .nil

/--
`CDR` [man:cdr]: the second component of a pair, or `NIL` for a non-pair.

See `axiomCdrCons` (axiom 48 in [PDL:9.5])
and `axiomCompletionOfCdr` (axiom 77 in [PDL:9.8]).
-/
def cdr (x : Value) : Value :=
  match x with
  | .cons _ d => d
  | _ => .nil

/--
`CONSP` [man:consp]: `T` for a pair, `NIL` otherwise.

See `axiomConspCons` (axiom 45 in [PDL:9.5]).
-/
def consp (x : Value) : Value :=
  match x with
  | .cons _ _ => .t
  | _ => .nil

--------------------------------------------------------------------------------

/-!
## Numbers
-/

/--
`ACL2-NUMBERP` [man:acl2-numberp]: `T` for a number, `NIL` otherwise.

See `axiomAcl2NumberpDef` (axiom 11 in [PDL:9.3]).
-/
def acl2Numberp (x : Value) : Value :=
  match x with
  | .number _ _ => .t
  | _ => .nil

/--
`INTEGERP` [man:integerp]: `T` for an integer, `NIL` otherwise.

An integer is a number with imaginary part 0
and a real part with denominator 1.
-/
def integerp (x : Value) : Value :=
  match x with
  | .number re im => Value.ofBool (im = 0 ∧ re.den = 1)
  | _ => .nil

/--
The real and imaginary parts of a value treated as a number:
a non-number is treated as 0.
This is the `FIX` [man:fix] of the value (see `axiomFixDef`),
split into its two parts.
-/
def numberParts (x : Value) : Rat × Rat :=
  match x with
  | .number re im => (re, im)
  | _ => (0, 0)

/--
`<` [man:<]: the order on numbers,
extended to complex numbers and to non-numbers.

`axiomCompletionOfLessThan` (axiom 75 in [PDL:9.8]) says:
non-numbers are treated as 0,
and complex numbers are compared lexicographically,
first by real part, then by imaginary part.
On rationals (imaginary part 0) this is the usual order,
so one lexicographic comparison covers both branches of that axiom.
-/
def lessThan (x y : Value) : Value :=
  let (xRe, xIm) := numberParts x
  let (yRe, yIm) := numberParts y
  Value.ofBool (xRe < yRe ∨ (xRe = yRe ∧ xIm < yIm))

/--
`BINARY-+` [man:binary-+]: addition of numbers,
extended to non-numbers.

`axiomCompletionOfPlus` (axiom 71 in [PDL:9.8]) says that
a non-number argument is treated as 0.
Numbers are complex rationals,
so they are added componentwise:
real part plus real part, imaginary part plus imaginary part.

See also `axiomCommutativityOfPlus` (axiom 17 in [PDL:9.4]).
-/
def binaryPlus (x y : Value) : Value :=
  let (xRe, xIm) := numberParts x
  let (yRe, yIm) := numberParts y
  .number (xRe + yRe) (xIm + yIm)

/--
`FIX` [man:fix]: the argument if it is a number, otherwise 0.

See `axiomFixDef` (axiom 18 in [PDL:9.4]).
-/
def fix (x : Value) : Value :=
  match x with
  | .number re im => .number re im
  | _ => .number 0 0

/--
`UNARY--` [man:unary--]: the negation of a number,
extended to non-numbers.

`axiomCompletionOfUnaryMinus` (axiom 73 in [PDL:9.8]) says that
a non-number argument is treated as 0.
Both parts of a complex number are negated.
-/
def unaryMinus (x : Value) : Value :=
  let (re, im) := numberParts x
  .number (-re) (-im)

/--
`BINARY-*` [man:binary-*]: multiplication of numbers,
extended to non-numbers.

`axiomCompletionOfTimes` (axiom 72 in [PDL:9.8]) says that
a non-number argument is treated as 0.
Numbers are complex rationals, so
`(a + b i) (c + d i) = (a c - b d) + (a d + b c) i`.
-/
def binaryTimes (x y : Value) : Value :=
  let (xRe, xIm) := numberParts x
  let (yRe, yIm) := numberParts y
  .number (xRe * yRe - xIm * yIm) (xRe * yIm + xIm * yRe)

/--
`UNARY- /` [man:unary- /]: the reciprocal of a number,
extended to 0 and to non-numbers.

`axiomCompletionOfUnarySlash` (axiom 74 in [PDL:9.8]) says that
the reciprocal of 0, or of a non-number, is 0.
Otherwise, the reciprocal of `a + b i` is
`(a - b i) / (a² + b²)`, where `a² + b²` is not 0.
-/
def unarySlash (x : Value) : Value :=
  let (re, im) := numberParts x
  if re = 0 ∧ im = 0 then .number 0 0
  else
    let d := re * re + im * im
    .number (re / d) (-im / d)

/--
`RATIONALP` [man:rationalp]: `T` for a rational number
(a number with imaginary part 0), `NIL` otherwise.
-/
def rationalp (x : Value) : Value :=
  match x with
  | .number _ im => Value.ofBool (im = 0)
  | _ => .nil

/--
`COMPLEX-RATIONALP` [man:complex-rationalp]: `T` for a complex number
that is not rational (a number with imaginary part not 0), `NIL` otherwise.
-/
def complexRationalp (x : Value) : Value :=
  match x with
  | .number _ im => Value.ofBool (im ≠ 0)
  | _ => .nil

/--
The rational number that a value stands for as an argument of `COMPLEX`:
the value itself if it is rational, otherwise 0
(see `axiomCompletionOfComplex`, axiom 80 in [PDL:9.8]).
-/
def rationalOrZero (x : Value) : Rat :=
  match x with
  | .number re im => if im = 0 then re else 0
  | _ => 0

/--
`COMPLEX` [man:complex]: the number with the given real and imaginary parts,
where an argument that is not rational counts as 0
(`axiomCompletionOfComplex`, axiom 80 in [PDL:9.8]).
When the imaginary part is 0, the result is the rational real part itself,
since a rational is a number with imaginary part 0 (D4).
-/
def complex (x y : Value) : Value :=
  .number (rationalOrZero x) (rationalOrZero y)

/--
`REALPART` [man:realpart]: the real part of a number, 0 for a non-number
(`axiomCompletionOfRealpart`, axiom 86 in [PDL:9.8]).
-/
def realpart (x : Value) : Value :=
  .number (numberParts x).1 0

/--
`IMAGPART` [man:imagpart]: the imaginary part of a number,
0 for a non-number
(`axiomCompletionOfImagpart`, axiom 83 in [PDL:9.8]).
-/
def imagpart (x : Value) : Value :=
  .number (numberParts x).2 0

/--
`NUMERATOR` [man:numerator]: the numerator of a rational in lowest terms,
0 for a value that is not rational
(`axiomCompletionOfNumerator`, axiom 85 in [PDL:9.8]).
Lean's `Rat` is always in lowest terms, with a positive denominator.
-/
def numerator (x : Value) : Value :=
  match x with
  | .number re im => if im = 0 then .number re.num 0 else .number 0 0
  | _ => .number 0 0

/--
`DENOMINATOR` [man:denominator]: the denominator of a rational in lowest
terms, which is positive, and 1 for a value that is not rational
(`axiomCompletionOfDenominator`, axiom 82 in [PDL:9.8]).
-/
def denominator (x : Value) : Value :=
  match x with
  | .number re im => if im = 0 then .number re.den 0 else .number 1 0
  | _ => .number 1 0

/--
`NATP` [man:natp]: `T` for a natural number
(a non-negative integer), `NIL` otherwise.

See `axiomNatpDef`.
-/
def natp (x : Value) : Value :=
  match x with
  | .number re im => Value.ofBool (im = 0 ∧ re.den = 1 ∧ 0 ≤ re)
  | _ => .nil

--------------------------------------------------------------------------------

/-!
## Characters and Strings

`CHARACTER-LISTP` and `MAKE-CHARACTER-LIST` are the first recursive functions.
They are defined by structural recursion on pairs:
each recursive call is on the `CDR` of a `.cons` value,
so Lean accepts the definition without a termination proof,
and each defining axiom unfolds the function by one step.
-/

/--
`ATOM` [man:atom]: `T` for a value that is not a pair, `NIL` for a pair.

See `axiomAtomDef` (axiom 80.1 in [PDL:9.8]).
-/
def atom (x : Value) : Value :=
  match x with
  | .cons _ _ => .nil
  | _ => .t

/-- `CHARACTERP` [man:characterp]: `T` for a character, `NIL` otherwise. -/
def characterp (x : Value) : Value :=
  match x with
  | .character _ => .t
  | _ => .nil

/-- `STRINGP` [man:stringp]: `T` for a string, `NIL` otherwise. -/
def stringp (x : Value) : Value :=
  match x with
  | .string _ => .t
  | _ => .nil

/--
`CHAR-CODE` [man:char-code]: the code of a character, from 0 to 255,
and 0 for a value that is not a character
(`axiomCompletionOfCharCode`, axiom 78 in [PDL:9.8]).
-/
def charCode (x : Value) : Value :=
  match x with
  | .character c => .number c.toNat 0
  | _ => .number 0 0

/--
`CODE-CHAR` [man:code-char]: the character with the given code,
if the argument is an integer from 0 to 255,
and the character with code 0 otherwise
(`axiomCompletionOfCodeChar`, axiom 79 in [PDL:9.8]).
-/
def codeChar (x : Value) : Value :=
  match x with
  | .number re im =>
    if im = 0 ∧ re.den = 1 ∧ 0 ≤ re ∧ re < 256
    then .character (UInt8.ofNat re.num.toNat)
    else .character 0
  | _ => .character 0

/--
`CHARACTER-LISTP` [man:character-listp]:
`T` for a list of characters ending in `NIL`, `NIL` otherwise.

See `axiomCharacterListpDef` (axiom 53 in [PDL:9.6]).
-/
def characterListp (x : Value) : Value :=
  match x with
  | .cons (.character _) rest => characterListp rest
  | .cons _ _ => .nil
  | _ => Value.ofBool (x = .nil)

/--
`MAKE-CHARACTER-LIST` [man:make-character-list]:
the list of the elements of a list,
with each element that is not a character replaced by
the character with code 0, and ending in `NIL`
whatever the original list ends in.

See `axiomMakeCharacterListDef` (axiom 80.2 in [PDL:9.8]).
-/
def makeCharacterList (x : Value) : Value :=
  match x with
  | .cons (.character c) rest => .cons (.character c) (makeCharacterList rest)
  | .cons _ rest => .cons (.character 0) (makeCharacterList rest)
  | _ => .nil

/--
The codes of the characters of a list, in order.
Elements that are not characters, and the end of the list, are ignored;
on a result of `makeCharacterList` nothing is ignored.
This is a helper for `coerce`, not an ACL2 function.
-/
def characterCodes (x : Value) : List UInt8 :=
  match x with
  | .cons (.character c) rest => c :: characterCodes rest
  | .cons _ rest => characterCodes rest
  | _ => []

/-- The list of the characters with the given codes, ending in `NIL`. -/
def listOfCharacters (codes : List UInt8) : Value :=
  match codes with
  | [] => .nil
  | c :: cs => .cons (.character c) (listOfCharacters cs)

/-- The symbol `COMMON-LISP::LIST`, the second argument of `COERCE` to lists. -/
def listSymbol : Value :=
  .symbol (ACL2.Logic.lispSym "LIST")

/--
`COERCE` [man:coerce]:
when the second argument is the symbol `LIST`,
the list of the characters of a string, or `NIL` if the first argument
is not a string;
for any other second argument, the string made from the characters of
`(MAKE-CHARACTER-LIST x)`
(`axiomCompletionOfCoerce`, axiom 81 in [PDL:9.8]).
So a string coerced to a string is the empty string,
since a string is an atom, which `MAKE-CHARACTER-LIST` turns into `NIL`.
-/
def coerce (x y : Value) : Value :=
  if y = listSymbol then
    match x with
    | .string codes => listOfCharacters codes
    | _ => .nil
  else .string (characterCodes (makeCharacterList x))

--------------------------------------------------------------------------------

/-!
## Symbols and Packages

`PKG-IMPORTS` and `INTERN-IN-PACKAGE-OF-SYMBOL` read the package environment
(D27); the other functions do not.
The four list functions are recursive in the style of `CHARACTER-LISTP`:
structural recursion on pairs, unfolded by one step in each defining axiom.
-/

/-- `SYMBOLP` [man:symbolp]: `T` for a symbol, `NIL` otherwise. -/
def symbolp (x : Value) : Value :=
  match x with
  | .symbol _ => .t
  | _ => .nil

/--
`SYMBOL-NAME` [man:symbol-name]: the name of a symbol, as a string,
and `""` for a value that is not a symbol
(`axiomCompletionOfSymbolName`, axiom 87 in [PDL:9.8]).
-/
def symbolName (x : Value) : Value :=
  match x with
  | .symbol sym => .string sym.name
  | _ => .string []

/--
`SYMBOL-PACKAGE-NAME` [man:symbol-package-name]:
the name of the home package of a symbol, as a string,
and `""` for a value that is not a symbol
(`axiomCompletionOfSymbolPackageName`, axiom 88 in [PDL:9.8]).
For a well-formed symbol, the stored package is its home package (D6, D27).
-/
def symbolPackageName (x : Value) : Value :=
  match x with
  | .symbol sym => .string sym.pack
  | _ => .string []

/--
`PKG-WITNESS` [man:pkg-witness]:
the symbol named `ACL2-PKG-WITNESS` in the package with the given name,
if it is a non-empty string, and in the `ACL2` package otherwise
(`axiomSymbolNamePkgWitness`, `axiomSymbolPackageNamePkgWitnessName`).
-/
def pkgWitness (x : Value) : Value :=
  match x with
  | .string pack@(_ :: _) => .symbol ⟨pack, witnessName⟩
  | _ => .symbol ⟨asciiBytes "ACL2", witnessName⟩

/-- The list of the given symbols, ending in `NIL`. -/
def listOfSymbols (syms : List ACL2.Logic.Symbol) : Value :=
  match syms with
  | [] => .nil
  | sym :: rest => .cons (.symbol sym) (listOfSymbols rest)

/--
`PKG-IMPORTS` [man:pkg-imports]:
the list of the symbols imported by the package with the given name,
in the environment's order,
and `NIL` for a value that is not a string
(`axiomCompletionOfPkgImports`).
-/
def pkgImports (env : PackageEnv) (x : Value) : Value :=
  match x with
  | .string pack => listOfSymbols (env.imports pack)
  | _ => .nil

/--
`INTERN-IN-PACKAGE-OF-SYMBOL` [man:intern-in-package-of-symbol]:
the symbol with name `x` in the home package `P` of the symbol `y`.
If `P` imports a symbol with that name, it is that symbol;
otherwise it is the symbol `P::x`.
`NIL` unless `x` is a string and `y` a symbol
(`axiomCompletionOfInternInPackageOfSymbol`, axiom 84 in [PDL:9.8]).
-/
def internInPackageOfSymbol (env : PackageEnv) (x y : Value) : Value :=
  match x, y with
  | .string name, .symbol sym =>
    match (env.imports sym.pack).find? (fun imp => imp.name = name) with
    | some imp => .symbol imp
    | none => .symbol ⟨sym.pack, name⟩
  | _, _ => .nil

/--
`MEMBER-SYMBOL-NAME` [man:member-symbol-name]:
the first tail of a list whose first element has name `str`,
and `NIL` if there is none.

See `axiomMemberSymbolNameDef` (axiom 66 in [PDL:9.7]).
-/
def memberSymbolName (str l : Value) : Value :=
  match l with
  | .cons x rest => if str = symbolName x then l else memberSymbolName str rest
  | _ => .nil

/--
`SYMBOL-LISTP` [man:symbol-listp]:
`T` for a list of symbols ending in `NIL`, `NIL` otherwise.

See `axiomSymbolListpDef`.
-/
def symbolListp (x : Value) : Value :=
  match x with
  | .cons (.symbol _) rest => symbolListp rest
  | .cons _ _ => .nil
  | _ => Value.ofBool (x = .nil)

/--
`MEMBER-EQUAL` [man:member]:
the first tail of a list whose first element is `x`,
and `NIL` if there is none.

See `axiomMemberEqualDef`.
-/
def memberEqual (x l : Value) : Value :=
  match l with
  | .cons y rest => if x = y then l else memberEqual x rest
  | _ => .nil

/--
`NO-DUPLICATESP-EQUAL` [man:no-duplicatesp]:
`T` if no element of a list occurs again later in it, `NIL` otherwise.

See `axiomNoDuplicatespEqualDef`.
-/
def noDuplicatespEqual (l : Value) : Value :=
  match l with
  | .cons x rest => if memberEqual x rest = .nil then noDuplicatespEqual rest else .nil
  | _ => .t

--------------------------------------------------------------------------------

/-!
## Lengths and Counts

`LEN` and `ACL2-COUNT` compute a natural number by structural recursion
(D26, D36); the ACL2 function returns that number as a value.
-/

/--
`POSP` [man:posp]: `T` for a positive integer, `NIL` otherwise.

See `axiomPospDef`.
-/
def posp (x : Value) : Value :=
  match x with
  | .number re im => Value.ofBool (im = 0 ∧ re.den = 1 ∧ 0 < re)
  | _ => .nil

/--
The number of pairs along the `CDR`s of a value,
which `LEN` returns.
-/
def lenNat (x : Value) : Nat :=
  match x with
  | .cons _ rest => 1 + lenNat rest
  | _ => 0

/--
`LEN` [man:len]: the number of elements of a list;
the final `CDR` is not counted, whatever it is.

See `axiomLenDef` (axiom 91 in [PDL:10.1]).
-/
def len (x : Value) : Value :=
  .number (lenNat x) 0

/--
`LENGTH` [man:length]: the number of characters of a string,
and `LEN` of any other value.

See `axiomLengthDef` (axiom 92 in [PDL:10.1]).
-/
def length (x : Value) : Value :=
  match x with
  | .string codes => .number codes.length 0
  | _ => len x

/--
`INTEGER-ABS` [man:integer-abs]: the absolute value of an integer,
0 for a value that is not an integer.

See `axiomIntegerAbsDef` (axiom 93 in [PDL:10.1]).
-/
def integerAbs (x : Value) : Value :=
  match x with
  | .number re im =>
    if im = 0 ∧ re.den = 1 then .number (if re < 0 then -re else re) 0 else .number 0 0
  | _ => .number 0 0

/--
The size of a rational, as `ACL2-COUNT` measures it:
the absolute value of an integer,
and the absolute value of the numerator plus the denominator otherwise
(in lowest terms, as Lean's `Rat` always is).
-/
def rationalCount (q : Rat) : Nat :=
  if q.den = 1 then q.num.natAbs else q.num.natAbs + q.den

/--
The size of a value, which `ACL2-COUNT` returns:
one more than the sizes of the two parts of a pair,
the size of a rational (`rationalCount`),
one more than the sizes of the two parts of a complex number,
the number of characters of a string, and 0 otherwise.
The parts of a complex number are rationals, so that case is computed
directly, and the recursion is structural on pairs only (D36).
-/
def acl2CountNat (x : Value) : Nat :=
  match x with
  | .cons a d => 1 + acl2CountNat a + acl2CountNat d
  | .number re im =>
    if im = 0 then rationalCount re else 1 + rationalCount re + rationalCount im
  | .string codes => codes.length
  | _ => 0

/--
`ACL2-COUNT` [man:acl2-count]: the size of a value, a natural number.

See `axiomAcl2CountDef` (axiom 94 in [PDL:10.1])
and `axiomAcl2CountType` (axiom 95).
-/
def acl2Count (x : Value) : Value :=
  .number (acl2CountNat x) 0

--------------------------------------------------------------------------------

/-!
## Ordinals

ACL2's ordinals below ε₀ in Cantor normal form [man:ordinals]:
a natural number is a finite ordinal, and
`ω^e₁·c₁ + … + ω^eₙ·cₙ + k` is the list `((e₁ . c₁) … (eₙ . cₙ) . k)`,
with exponents strictly decreasing, positive integer coefficients,
and a natural number `k` at the end.

The functions below are defined on every value.
A *non-pair* is a value that `O-FINP` accepts;
a *valid ordinal* is a value that `O-P` accepts.
A non-pair is a valid ordinal only if it is a natural number.
-/

/--
`O-FINP` [man:o-finp]: `T` for any non-pair, `NIL` for a pair.
It does not check that the value is a valid ordinal:
a non-pair is a valid (finite) ordinal only if `O-P` also accepts it,
which requires a natural number.

See `axiomOFinpDef`.
-/
def oFinp (x : Value) : Value :=
  match x with
  | .cons _ _ => .nil
  | _ => .t

/--
`O-FIRST-EXPT` [man:o-first-expt]: for a pair, the `CAR` of its `CAR`
(the first exponent, when the pair is a valid ordinal), and 0 for a non-pair.

See `axiomOFirstExptDef`.
-/
def oFirstExpt (x : Value) : Value :=
  match x with
  | .cons (.cons e _) _ => e
  | .cons _ _ => .nil
  | _ => .number 0 0

/--
`O-FIRST-COEFF` [man:o-first-coeff]: for a pair, the `CDR` of its `CAR`
(the first coefficient, when the pair is a valid ordinal),
and the value itself for a non-pair.

See `axiomOFirstCoeffDef`.
-/
def oFirstCoeff (x : Value) : Value :=
  match x with
  | .cons (.cons _ c) _ => c
  | .cons _ _ => .nil
  | _ => x

/--
`O-RST` [man:o-rst]: for a pair, its `CDR`
(the rest after the first term, when the pair is a valid ordinal),
and `NIL` for a non-pair.

See `axiomORstDef`.
-/
def oRst (x : Value) : Value :=
  match x with
  | .cons _ rest => rest
  | _ => .nil

/--
`O<` when the first argument is a non-pair:
`T` if the second is a pair, otherwise `<` on the two.
-/
def oLessThanFinite (x y : Value) : Value :=
  match y with
  | .cons _ _ => .t
  | _ => lessThan x y

/--
`O<` [man:o<]: the order on ordinals, defined on every value.
A non-pair is below every pair and compares with `<` to other non-pairs;
a pair is never below a non-pair.
Two pairs compare by their first exponents (with `O<`),
then by their first coefficients (with `<`), then by their rests (with `O<`).
On valid ordinals this is the order of Cantor normal forms.

Recursion is structural: the first exponent of `x` is a part of a part of `x`,
and its rest is a part of `x`. When the `CAR` of `x` is not a pair,
the first exponent is `NIL`. `NIL` is not a valid ordinal, but it is a non-pair,
and `O<` treats it like any non-pair, so `oLessThanFinite` gives the result (D39).

See `axiomOLessThanDef`.
-/
def oLessThan (x y : Value) : Value :=
  match x with
  | .cons xa xd =>
    match y with
    | .cons _ yd =>
      if oFirstExpt x ≠ oFirstExpt y then
        match xa with
        | .cons ex _ => oLessThan ex (oFirstExpt y)
        | _ => oLessThanFinite .nil (oFirstExpt y)
      else if oFirstCoeff x ≠ oFirstCoeff y then lessThan (oFirstCoeff x) (oFirstCoeff y)
      else oLessThan xd yd
    | _ => .nil
  | _ => oLessThanFinite x y

/--
`O-P` [man:o-p]: `T` for a valid ordinal (in Cantor normal form), `NIL` otherwise.
A non-pair is a valid ordinal when it is a natural number.
A pair is one when its `CAR` is a pair, its first exponent is a valid ordinal
other than 0, its first coefficient is a positive integer, its rest is a valid
ordinal, and the first exponent of the rest is `O<` its own first exponent.

See `axiomOPDef`.
-/
def oP (x : Value) : Value :=
  match x with
  | .cons xa xd =>
    match xa with
    | .cons e c =>
      if oP e ≠ .nil ∧ e ≠ .number 0 0 ∧ posp c ≠ .nil ∧ oP xd ≠ .nil then
        oLessThan (oFirstExpt xd) e
      else .nil
    | _ => .nil
  | _ => natp x

/--
`BAD-ATOM` [man:bad-atom]: `T` for a value that is none of the five kinds.
The model has no such values (D7), so it is always `NIL`.

See `axiomBadAtomDef`.
-/
def badAtom (_x : Value) : Value :=
  .nil

/--
`BAD-ATOM<=` [man:bad-atom<=]: the order on bad atoms.
The model has no bad atoms, so it is always `NIL` (D7).
-/
def badAtomLeq (_x _y : Value) : Value :=
  .nil

--------------------------------------------------------------------------------

/-!
## Checks

Each `#guard` evaluates a Boolean when the file is built,
and the build fails if it is `false`.
-/

section Checks

open Value (nil t)

/-- The number with the given real and imaginary parts, for the checks. -/
private def num (re : Rat) (im : Rat := 0) : Value := .number re im

-- EQUAL: structural equality; 1/2 written two ways is the same Rat.
#guard equal (num 1) (num 1) == t
#guard equal (num (1/2)) (num (2/4)) == t
#guard equal (num 1) (num 1 1) == nil
#guard equal nil t == nil

-- IF, NOT, IMPLIES: only NIL is false; e.g. 0 is true.
#guard «if» nil (num 1) (num 2) == num 2
#guard «if» (num 0) (num 1) (num 2) == num 1
#guard not nil == t
#guard not (num 0) == nil
#guard implies t nil == nil
#guard implies nil nil == t
#guard implies (num 5) (num 7) == t

-- IFF: both NIL, or both not NIL; any non-NIL value counts as true.
#guard iff nil nil == t
#guard iff t t == t
#guard iff (num 0) (.string []) == t
#guard iff (cons nil nil) t == t
#guard iff t nil == nil
#guard iff nil (num 1) == nil

-- BOOLEANP: only the symbols COMMON-LISP::T and COMMON-LISP::NIL.
#guard booleanp t == t
#guard booleanp nil == t
#guard booleanp (num 0) == nil
#guard booleanp (num 1) == nil
#guard booleanp (.string (asciiBytes "T")) == nil
#guard booleanp (cons t nil) == nil
-- `ACL2::T` is not well-formed, but `BOOLEANP` compares the exact symbol.
#guard booleanp (.symbol (ACL2.Logic.acl2Sym "T")) == nil
#guard booleanp (.symbol (ACL2.Logic.acl2Sym "NIL")) == nil

-- POSP: positive integers only.
#guard posp (num 0) == nil
#guard posp (num 1) == t
#guard posp (num (-1)) == nil
#guard posp (num (1/2)) == nil
#guard posp (num 1 1) == nil
#guard posp nil == nil

-- LEN: the final CDR is not counted, whatever it is.
#guard len nil == num 0
#guard len (cons (num 1) (cons (num 2) nil)) == num 2
#guard len (cons (num 1) (cons (num 2) (num 3))) == num 2
#guard len (.string [65, 66]) == num 0

-- LENGTH: characters of a string, LEN of anything else.
#guard length (.string [65, 66, 67]) == num 3
#guard length (.string []) == num 0
#guard length (cons (num 1) (cons (num 2) nil)) == num 2
#guard length (cons (num 1) (num 2)) == num 1
#guard length (num 5) == num 0

-- INTEGER-ABS: 0 for anything that is not an integer.
#guard integerAbs (num (-3)) == num 3
#guard integerAbs (num 4) == num 4
#guard integerAbs (num (-1/2)) == num 0
#guard integerAbs (num 1 1) == num 0
#guard integerAbs nil == num 0

-- ACL2-COUNT.
#guard acl2Count (num (-7)) == num 7
#guard acl2Count (num (-3/4)) == num 7
#guard acl2Count (num (2/4)) == num 3
#guard acl2Count (num 1 (-2)) == num 4
#guard acl2Count (num (1/2) 3) == num 7
#guard acl2Count (.string [65, 66, 67]) == num 3
#guard acl2Count (.character 65) == num 0
#guard acl2Count t == num 0
#guard acl2Count nil == num 0
#guard acl2Count (cons (num 1) nil) == num 2
#guard acl2Count (cons (cons (num 1) (num 2)) (cons (num (-3)) nil)) == num 9

-- Ordinals, written as ACL2 writes them.
/-- `ω^e·c + rest`, as the list `((e . c) . rest)`. -/
private def omegaTerm (e c rest : Value) : Value := cons (cons e c) rest
/-- ω = `((1 . 1) . 0)`. -/
private def ω : Value := omegaTerm (num 1) (num 1) (num 0)
/-- ω+1 = `((1 . 1) . 1)`. -/
private def ωPlus1 : Value := omegaTerm (num 1) (num 1) (num 1)
/-- ω·2 = `((1 . 2) . 0)`. -/
private def ωTimes2 : Value := omegaTerm (num 1) (num 2) (num 0)
/-- ω² = `((2 . 1) . 0)`. -/
private def ωSquared : Value := omegaTerm (num 2) (num 1) (num 0)
/-- ω^ω = `((ω . 1) . 0)`. -/
private def ωToω : Value := omegaTerm ω (num 1) (num 0)
/-- ω² + ω + 3 = `((2 . 1) (1 . 1) . 3)`. -/
private def ωSquaredPlus : Value := omegaTerm (num 2) (num 1) (omegaTerm (num 1) (num 1) (num 3))

-- O-FINP, O-FIRST-EXPT, O-FIRST-COEFF, O-RST.
#guard oFinp (num 3) == t
#guard oFinp ω == nil
#guard oFirstExpt (num 3) == num 0
#guard oFirstExpt ωSquared == num 2
#guard oFirstCoeff (num 3) == num 3
#guard oFirstCoeff ωTimes2 == num 2
#guard oRst (num 3) == nil
#guard oRst ωPlus1 == num 1
#guard oRst ωSquaredPlus == omegaTerm (num 1) (num 1) (num 3)

-- O<: natural numbers, a natural number against ω, and pairs (infinite ordinals).
#guard oLessThan (num 3) (num 5) == t
#guard oLessThan (num 5) (num 3) == nil
#guard oLessThan (num 1000) ω == t
#guard oLessThan ω (num 1000) == nil
#guard oLessThan ω ωPlus1 == t
#guard oLessThan ωPlus1 ω == nil
#guard oLessThan ω ω == nil
#guard oLessThan ωPlus1 ωTimes2 == t
#guard oLessThan ωTimes2 ωSquared == t
#guard oLessThan ωSquared ωTimes2 == nil
#guard oLessThan ωSquaredPlus ωToω == t
#guard oLessThan ωToω ωSquaredPlus == nil

-- O-P: valid ordinals.
#guard oP (num 0) == t
#guard oP (num 7) == t
#guard oP ω == t
#guard oP ωPlus1 == t
#guard oP ωSquared == t
#guard oP ωToω == t
#guard oP ωSquaredPlus == t
-- O-P: not ordinals.
#guard oP (num (-1)) == nil
#guard oP (num (1/2)) == nil
#guard oP nil == nil
#guard oP (.string [65]) == nil
-- Exponents in the wrong order: ω + ω².
#guard oP (omegaTerm (num 1) (num 1) (omegaTerm (num 2) (num 1) (num 0))) == nil
-- First exponent 0, coefficient 0, a negative tail, and a CAR that is not a pair.
#guard oP (omegaTerm (num 0) (num 1) (num 0)) == nil
#guard oP (omegaTerm (num 1) (num 0) (num 0)) == nil
#guard oP (omegaTerm (num 1) (num 1) (num (-1))) == nil
#guard oP (cons (num 1) (num 0)) == nil

-- BAD-ATOM and BAD-ATOM<=: always NIL (D7).
#guard badAtom (num 1) == nil
#guard badAtom (.string [65]) == nil
#guard badAtom nil == nil
#guard badAtomLeq (num 1) (num 2) == nil

-- CONS, CAR, CDR, CONSP; CAR and CDR of a non-pair are NIL.
#guard car (cons (num 1) (num 2)) == num 1
#guard cdr (cons (num 1) (num 2)) == num 2
#guard car (num 1) == nil
#guard cdr nil == nil
#guard consp (cons nil nil) == t
#guard consp nil == nil

-- ACL2-NUMBERP, INTEGERP.
#guard acl2Numberp (num 1 1) == t
#guard acl2Numberp nil == nil
#guard integerp (num (-3)) == t
#guard integerp (num (1/2)) == nil
#guard integerp (num 3 1) == nil
#guard integerp (.string []) == nil

-- <: usual order on rationals; non-numbers count as 0;
-- complex numbers compare by real part, then imaginary part.
#guard lessThan (num 1) (num 2) == t
#guard lessThan (num 2) (num 1) == nil
#guard lessThan (num 1) (num 1) == nil
#guard lessThan nil (num 1) == t
#guard lessThan (num (-1)) nil == t
#guard lessThan nil nil == nil
#guard lessThan (num 1 1) (num 1 2) == t
#guard lessThan (num 1 5) (num 2 0) == t
#guard lessThan (num 0 (-1)) nil == t

-- BINARY-+: rationals; complex numbers added componentwise,
-- including imaginary parts that cancel to give a rational;
-- non-numbers count as 0.
#guard binaryPlus (num 1) (num 2) == num 3
#guard binaryPlus (num (1/2)) (num (1/3)) == num (5/6)
#guard binaryPlus (num 1 2) (num 3 5) == num 4 7
#guard binaryPlus (num 1 2) (num 3 (-2)) == num 4
#guard binaryPlus nil (num 5) == num 5
#guard binaryPlus (num 1 1) (.string []) == num 1 1
#guard binaryPlus nil t == num 0

-- FIX: numbers unchanged, including complex ones; non-numbers become 0.
#guard fix (num (-1/2)) == num (-1/2)
#guard fix (num 1 2) == num 1 2
#guard fix nil == num 0
#guard fix (cons (num 1) (num 2)) == num 0

-- UNARY--: both parts negated; non-numbers count as 0.
#guard unaryMinus (num 3) == num (-3)
#guard unaryMinus (num 1 (-2)) == num (-1) 2
#guard unaryMinus t == num 0

-- BINARY-*: rationals; complex multiplication, e.g. i * i = -1;
-- non-numbers count as 0.
#guard binaryTimes (num 2) (num (1/3)) == num (2/3)
#guard binaryTimes (num 0 1) (num 0 1) == num (-1)
#guard binaryTimes (num 1 2) (num 3 4) == num (-5) 10
#guard binaryTimes (num 1 1) (num 1 (-1)) == num 2
#guard binaryTimes nil (num 5) == num 0

-- UNARY-/: reciprocals; (/ 0) is 0, and non-numbers count as 0.
#guard unarySlash (num 2) == num (1/2)
#guard unarySlash (num (-2/3)) == num (-3/2)
#guard unarySlash (num 0 1) == num 0 (-1)
#guard unarySlash (num 1 1) == num (1/2) (-1/2)
#guard binaryTimes (num 1 2) (unarySlash (num 1 2)) == num 1
#guard unarySlash (num 0) == num 0
#guard unarySlash (.string []) == num 0

-- RATIONALP, COMPLEX-RATIONALP: by the imaginary part; non-numbers are neither.
#guard rationalp (num (-1/2)) == t
#guard rationalp (num 1 1) == nil
#guard rationalp nil == nil
#guard complexRationalp (num 1 1) == t
#guard complexRationalp (num 3) == nil
#guard complexRationalp (.string []) == nil

-- COMPLEX: arguments that are not rational count as 0;
-- with imaginary part 0, the result is the rational itself.
#guard complex (num 1) (num 2) == num 1 2
#guard complex (num (1/2)) (num 0) == num (1/2)
#guard complex (num (2/4)) (num (-3)) == num (1/2) (-3)
#guard complex (num 1 1) (num 2) == num 0 2
#guard complex nil (num 2) == num 0 2
#guard complex (num 5) t == num 5

-- REALPART, IMAGPART: 0 for non-numbers.
#guard realpart (num 1 2) == num 1
#guard imagpart (num 1 2) == num 2
#guard realpart (num (-3/4)) == num (-3/4)
#guard imagpart (num (-3/4)) == num 0
#guard realpart nil == num 0
#guard imagpart (cons nil nil) == num 0

-- NUMERATOR, DENOMINATOR: in lowest terms, so 2/4 gives 1 and 2;
-- a negative rational has a negative numerator and a positive denominator;
-- for a value that is not rational, 0 and 1.
#guard numerator (num (2/4)) == num 1
#guard denominator (num (2/4)) == num 2
#guard numerator (num (-6/4)) == num (-3)
#guard denominator (num (-6/4)) == num 2
#guard numerator (num 5) == num 5
#guard denominator (num 5) == num 1
#guard numerator (num 1 1) == num 0
#guard denominator (num 1 1) == num 1
#guard numerator nil == num 0
#guard denominator nil == num 1

-- ATOM, CHARACTERP, STRINGP.
#guard atom nil == t
#guard atom (num 1) == t
#guard atom (cons nil nil) == nil
#guard characterp (.character 65) == t
#guard characterp (.string [65]) == nil
#guard characterp nil == nil
#guard stringp (.string [65, 66]) == t
#guard stringp (.string []) == t
#guard stringp (.character 65) == nil
#guard stringp nil == nil

-- CHAR-CODE: 0 for a non-character.
#guard charCode (.character 65) == num 65
#guard charCode (.character 255) == num 255
#guard charCode (num 65) == num 0
#guard charCode nil == num 0

-- CODE-CHAR: integers from 0 to 255; anything else gives the character 0.
#guard codeChar (num 65) == .character 65
#guard codeChar (num 255) == .character 255
#guard codeChar (num 0) == .character 0
#guard codeChar (num 256) == .character 0
#guard codeChar (num (-1)) == .character 0
#guard codeChar (num (1/2)) == .character 0
#guard codeChar (num 65 1) == .character 0
#guard codeChar nil == .character 0

-- CHARACTER-LISTP: lists of characters ending in NIL, including NIL itself.
#guard characterListp nil == t
#guard characterListp (cons (.character 65) (cons (.character 66) nil)) == t
#guard characterListp (cons (.character 65) (num 1)) == nil
#guard characterListp (cons (.character 65) (cons (num 1) nil)) == nil
#guard characterListp (.string [65]) == nil

-- MAKE-CHARACTER-LIST: non-characters become the character 0,
-- and the list ends in NIL whatever it ended in.
#guard makeCharacterList (cons (.character 65) (cons (num 1) nil))
  == cons (.character 65) (cons (.character 0) nil)
#guard makeCharacterList (cons (.character 65) (.character 66))
  == cons (.character 65) nil
#guard makeCharacterList (.string [65]) == nil
#guard makeCharacterList nil == nil

-- COERCE to LIST: the characters of a string; NIL for a non-string.
#guard coerce (.string [65, 66]) listSymbol
  == cons (.character 65) (cons (.character 66) nil)
#guard coerce (.string []) listSymbol == nil
#guard coerce (cons (.character 65) nil) listSymbol == nil

-- COERCE to anything else: the string of MAKE-CHARACTER-LIST.
#guard coerce (cons (.character 65) (cons (.character 66) nil)) (.symbol (ACL2.Logic.lispSym "STRING"))
  == .string [65, 66]
#guard coerce (cons (.character 65) (cons (num 1) nil)) nil == .string [65, 0]
#guard coerce (cons (.character 65) (.character 66)) nil == .string [65]
#guard coerce (.string [65, 66]) (.symbol (ACL2.Logic.lispSym "STRING")) == .string []
#guard coerce (num 5) nil == .string []

-- NATP.
#guard natp (num 0) == t
#guard natp (num 7) == t
#guard natp (num (-1)) == nil
#guard natp (num (1/2)) == nil
#guard natp (num 1 1) == nil
#guard natp nil == nil

-- Symbols and packages.
section SymbolChecks

open ACL2.Logic (lispSym acl2Sym)

/-- The string with the bytes of an ASCII string, for the checks. -/
private def str (s : String) : Value := .string (asciiBytes s)

/-- A symbol value in the `ACL2` package, for the checks. -/
private def acl2 (name : String) : Value := .symbol ⟨asciiBytes "ACL2", asciiBytes name⟩

/-- A test environment declaring `DEMO`, importing `COMMON-LISP::CAR` and `ACL2::FOO`. -/
private def demo : PackageEnv :=
  ⟨[(asciiBytes "DEMO", [lispSym "CAR", acl2Sym "FOO"])]⟩

-- SYMBOLP, SYMBOL-NAME and SYMBOL-PACKAGE-NAME, with their completions.
#guard symbolp t == t
#guard symbolp (acl2 "FOO") == t
#guard symbolp (str "FOO") == nil
#guard symbolp (cons t nil) == nil
#guard symbolName (.symbol (lispSym "CAR")) == str "CAR"
#guard symbolName (str "CAR") == str ""
#guard symbolName (num 3) == str ""
#guard symbolPackageName (.symbol (lispSym "CAR")) == str "COMMON-LISP"
#guard symbolPackageName (acl2 "FOO") == str "ACL2"
#guard symbolPackageName (str "ACL2") == str ""

-- PKG-WITNESS: in the named package if it is a non-empty string,
-- in `ACL2` for `""` and for a non-string.
#guard pkgWitness (str "FOO") == .symbol ⟨asciiBytes "FOO", witnessName⟩
#guard pkgWitness (str "") == acl2 "ACL2-PKG-WITNESS"
#guard pkgWitness (num 1) == acl2 "ACL2-PKG-WITNESS"
#guard pkgWitness (acl2 "FOO") == acl2 "ACL2-PKG-WITNESS"

-- PKG-IMPORTS: 973 symbols for `ACL2`, `NIL` for `COMMON-LISP`,
-- the declared imports in order for a declared package,
-- `NIL` for an undeclared package and for a non-string.
private def listLength : Value → Nat
  | .cons _ rest => listLength rest + 1
  | _ => 0
#guard listLength (pkgImports .empty (str "ACL2")) == 973
#guard symbolListp (pkgImports .empty (str "ACL2")) == t
#guard pkgImports .empty (str "COMMON-LISP") == nil
#guard pkgImports .empty (str "KEYWORD") == nil
#guard pkgImports demo (str "DEMO")
  == cons (.symbol (lispSym "CAR")) (cons (acl2 "FOO") nil)
#guard pkgImports .empty (str "DEMO") == nil
#guard pkgImports .empty (num 1) == nil
#guard pkgImports .empty (acl2 "ACL2") == nil

-- INTERN-IN-PACKAGE-OF-SYMBOL: `CAR` in the package of an `ACL2` symbol is
-- `COMMON-LISP::CAR`; `FOO` is `ACL2::FOO`.
#guard internInPackageOfSymbol .empty (str "CAR") (acl2 "FOO") == .symbol (lispSym "CAR")
#guard internInPackageOfSymbol .empty (str "NIL") (acl2 "FOO") == nil
#guard internInPackageOfSymbol .empty (str "FOO") (acl2 "BAR") == acl2 "FOO"
#guard internInPackageOfSymbol .empty (str "CAR") t == .symbol (lispSym "CAR")
#guard internInPackageOfSymbol .empty (str "FOO") t == .symbol (lispSym "FOO")
-- The witness of a package gives access to it, as in Kestrel's quoted symbols.
#guard internInPackageOfSymbol .empty (str "FOO") (pkgWitness (str "BAR"))
  == .symbol ⟨asciiBytes "BAR", asciiBytes "FOO"⟩
-- A declared package: imported names resolve to the imported symbols.
#guard internInPackageOfSymbol demo (str "FOO") (pkgWitness (str "DEMO")) == acl2 "FOO"
#guard internInPackageOfSymbol demo (str "BAZ") (pkgWitness (str "DEMO"))
  == .symbol ⟨asciiBytes "DEMO", asciiBytes "BAZ"⟩
-- Completion: `NIL` unless a string and a symbol.
#guard internInPackageOfSymbol .empty (acl2 "FOO") (acl2 "BAR") == nil
#guard internInPackageOfSymbol .empty (str "FOO") (str "ACL2") == nil
#guard internInPackageOfSymbol .empty (num 1) nil == nil

-- MEMBER-SYMBOL-NAME: the tail starting with the symbol of that name.
private def abc : Value := cons (acl2 "A") (cons (.symbol (lispSym "B")) (cons (acl2 "C") nil))
#guard memberSymbolName (str "B") abc == cons (.symbol (lispSym "B")) (cons (acl2 "C") nil)
#guard memberSymbolName (str "D") abc == nil
#guard memberSymbolName (str "") (cons (num 1) nil) == cons (num 1) nil
#guard memberSymbolName (str "A") (acl2 "A") == nil

-- SYMBOL-LISTP: lists of symbols ending in `NIL`.
#guard symbolListp abc == t
#guard symbolListp nil == t
#guard symbolListp (cons t (acl2 "A")) == nil
#guard symbolListp (cons t (cons (num 1) nil)) == nil
#guard symbolListp (str "A") == nil

-- MEMBER-EQUAL and NO-DUPLICATESP-EQUAL.
#guard memberEqual (acl2 "C") abc == cons (acl2 "C") nil
#guard memberEqual (num 1) abc == nil
#guard memberEqual (num 1) (cons (num 2) (num 1)) == nil
#guard noDuplicatespEqual abc == t
#guard noDuplicatespEqual (cons (num 1) (cons (num 2) (cons (num 1) nil))) == nil
#guard noDuplicatespEqual (num 5) == t
#guard noDuplicatespEqual (pkgImports .empty (str "ACL2")) == t

end SymbolChecks

end Checks
