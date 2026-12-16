/-
Copyright (C) 2026 Beneficial AI Foundation
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
-/

--------------------------------------------------------------------------------

import ACL2Model.Value

--------------------------------------------------------------------------------

/-!
# Packages and Well-Formed Values

We define the package environment of the model:
the symbols that each package imports [PDL:3.4].
The 5 built-in packages have the imports that the axioms
`ACL2.Logic.axiomLispPackage`, `ACL2.Logic.axiomKeywordPackage`,
`ACL2.Logic.axiomAcl2Package`, `ACL2.Logic.axiomAcl2InputChannelPackage`,
and `ACL2.Logic.axiomAcl2OutputChannelPackage` require;
the packages declared by books (with `defpkg`) are given by a table;
every other non-empty package name exists and imports nothing.

We then define when a value is well-formed in an environment:
every symbol in it is canonical,
i.e. its package is its true home package.
For example, `ACL2::CAR` is not well-formed,
because `CAR` is imported into `ACL2` from `COMMON-LISP`.

See D27 in `docs/DECISIONS.md`.
-/

--------------------------------------------------------------------------------

namespace ACL2.Model

open ACL2.Logic (Symbol commonLispSymbolsFromMainLispPackage)

--------------------------------------------------------------------------------

/-!
## Package Environments
-/

/-- The bytes of an ASCII string, as in Kestrel's `Symbol.fromStrings`. -/
def asciiBytes (str : String) : List UInt8 :=
  str.toList.map Char.toUInt8

/--
The name of the package witness symbols, `ACL2-PKG-WITNESS`,
i.e. ACL2's constant `*PKG-WITNESS-NAME*`.
-/
def witnessName : List UInt8 :=
  asciiBytes "ACL2-PKG-WITNESS"

/--
The built-in packages and their imports,
as required by the package axioms of `ACL2.Logic`.
-/
def builtinPackages : List (List UInt8 × List Symbol) :=
  [(asciiBytes "COMMON-LISP",         []),
   (asciiBytes "KEYWORD",             []),
   (asciiBytes "ACL2",                commonLispSymbolsFromMainLispPackage),
   (asciiBytes "ACL2-INPUT-CHANNEL",  []),
   (asciiBytes "ACL2-OUTPUT-CHANNEL", [])]

/--
A package environment:
the packages declared by books, each with the list of symbols it imports,
in the order of its `PKG-IMPORTS` equation.

The built-in packages are not part of the table:
they are looked up first, so a table cannot change them.
-/
structure PackageEnv where
  declared : List (List UInt8 × List Symbol)

/-- The environment with no declared packages. -/
def PackageEnv.empty : PackageEnv :=
  ⟨[]⟩

/--
The symbols imported by the package with the given name:
the built-in imports for a built-in package,
the declared imports for a declared package,
and none for any other package.
-/
def PackageEnv.imports (env : PackageEnv) (pack : List UInt8) : List Symbol :=
  match builtinPackages.lookup pack with
  | some syms => syms
  | none => (env.declared.lookup pack).getD []

/-- The names of the symbols imported by a package. -/
def PackageEnv.importNames (env : PackageEnv) (pack : List UInt8)
    : List (List UInt8) :=
  (env.imports pack).map Symbol.name

--------------------------------------------------------------------------------

/-!
## Canonical Symbols and Well-Formed Values
-/

/--
A symbol is canonical when its package is its true home package:
the package name is not empty,
and the symbol's name is not imported into that package.
-/
def PackageEnv.Canonical (env : PackageEnv) (sym : Symbol) : Prop :=
  sym.pack ≠ [] ∧ sym.name ∉ env.importNames sym.pack

instance (env : PackageEnv) : DecidablePred env.Canonical :=
  fun sym => inferInstanceAs (Decidable (sym.pack ≠ [] ∧ _))

/--
A value is well-formed when every symbol in it is canonical.
Numbers, characters, and strings are always well-formed.
-/
def WellFormed (env : PackageEnv) : Value → Prop
  | .symbol sym => env.Canonical sym
  | .cons x y => WellFormed env x ∧ WellFormed env y
  | .number _ _ | .character _ | .string _ => True

/-- Well-formedness is decidable, so it can be checked by computation. -/
instance WellFormed.decidable (env : PackageEnv) :
    (v : Value) → Decidable (WellFormed env v)
  | .symbol sym => inferInstanceAs (Decidable (env.Canonical sym))
  | .cons x y =>
    have := WellFormed.decidable env x
    have := WellFormed.decidable env y
    inferInstanceAs (Decidable (WellFormed env x ∧ WellFormed env y))
  | .number _ _ => isTrue trivial
  | .character _ => isTrue trivial
  | .string _ => isTrue trivial

--------------------------------------------------------------------------------

/-!
## Valid Environments
-/

/--
The conditions V1–V3 of D27 on the imports of one package:
- V1: every imported symbol is canonical;
- V2: no two imported symbols have the same name;
- V3: no imported symbol is named `ACL2-PKG-WITNESS`.
-/
def PackageEnv.ImportsOk (env : PackageEnv) (syms : List Symbol) : Prop :=
  (∀ sym ∈ syms, env.Canonical sym) ∧
  (syms.map Symbol.name).Nodup ∧
  witnessName ∉ syms.map Symbol.name

instance (env : PackageEnv) (syms : List Symbol) : Decidable (env.ImportsOk syms) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/--
A valid environment:
- V1–V3 hold for the imports of every package name;
- V4: the declared package names are non-empty, distinct, and not built-in.

V1–V3 quantify over every package name,
but only the built-in and declared packages import anything,
so checking them reduces to those packages (D27, question 2).
-/
structure PackageEnv.Valid (env : PackageEnv) : Prop where
  importsOk : ∀ pack, env.ImportsOk (env.imports pack)
  declaredNonempty : ∀ entry ∈ env.declared, entry.1 ≠ []
  declaredNotBuiltin : ∀ entry ∈ env.declared, builtinPackages.lookup entry.1 = none
  declaredDistinct : (env.declared.map Prod.fst).Nodup

--------------------------------------------------------------------------------

/-!
## Checks
-/

section Checks

open ACL2.Logic (lispSym acl2Sym)

-- The built-in packages, in every environment.
#guard PackageEnv.empty.imports (asciiBytes "COMMON-LISP") == []
#guard (PackageEnv.empty.imports (asciiBytes "ACL2")).length == 973
#guard PackageEnv.empty.imports (asciiBytes "KEYWORD") == []
#guard PackageEnv.empty.imports (asciiBytes "FOO") == []

-- A table cannot change a built-in package.
private def shadowing : PackageEnv :=
  ⟨[(asciiBytes "COMMON-LISP", [lispSym "CAR"])]⟩
#guard shadowing.imports (asciiBytes "COMMON-LISP") == []

-- A declared package, importing `COMMON-LISP::CAR` and `ACL2::FOO`.
private def demo : PackageEnv :=
  ⟨[(asciiBytes "DEMO", [lispSym "CAR", acl2Sym "FOO"])]⟩
#guard demo.imports (asciiBytes "DEMO") == [lispSym "CAR", acl2Sym "FOO"]

-- `T`, `NIL`, `COMMON-LISP::CAR` and the `ACL2` witness are well-formed;
-- `ACL2::CAR` and `ACL2::NIL` are not; nor is a symbol with an empty package.
#guard WellFormed .empty .t
#guard WellFormed .empty .nil
#guard WellFormed .empty (.symbol (lispSym "CAR"))
#guard WellFormed .empty (.symbol ⟨asciiBytes "ACL2", witnessName⟩)
#guard WellFormed .empty (.symbol (acl2Sym "FOO"))
#guard !(WellFormed .empty (.symbol (acl2Sym "CAR")) : Bool)
#guard !(WellFormed .empty (.symbol (acl2Sym "NIL")) : Bool)
#guard !(WellFormed .empty (.symbol ⟨[], asciiBytes "FOO"⟩) : Bool)

-- The witness of a package that no book declares is well-formed.
#guard WellFormed .empty (.symbol ⟨asciiBytes "FOO", witnessName⟩)

-- Imports make the same name non-canonical in the importing package only.
#guard !(WellFormed demo (.symbol ⟨asciiBytes "DEMO", asciiBytes "FOO"⟩) : Bool)
#guard WellFormed demo (.symbol (acl2Sym "FOO"))
#guard WellFormed .empty (.symbol ⟨asciiBytes "DEMO", asciiBytes "FOO"⟩)

-- Numbers, characters, strings, and pairs.
#guard WellFormed .empty (.number (1/2) 3)
#guard WellFormed .empty (.character 65)
#guard WellFormed .empty (.string (asciiBytes "CAR"))
#guard WellFormed .empty (.cons .t (.cons (.number 1 0) .nil))
#guard !(WellFormed .empty (.cons .t (.symbol (acl2Sym "CAR"))) : Bool)

-- V1–V3 hold for the built-in packages (computed, not yet proved).
#guard PackageEnv.empty.ImportsOk (PackageEnv.empty.imports (asciiBytes "ACL2"))
#guard PackageEnv.empty.ImportsOk (PackageEnv.empty.imports (asciiBytes "COMMON-LISP"))

-- They hold for the declared package of `demo`.
#guard demo.ImportsOk (demo.imports (asciiBytes "DEMO"))

-- V1 fails when a package imports a non-canonical symbol,
-- V2 when it imports two symbols with the same name,
-- V3 when it imports a symbol named `ACL2-PKG-WITNESS`.
#guard !(PackageEnv.empty.ImportsOk [acl2Sym "CAR"] : Bool)
#guard !(PackageEnv.empty.ImportsOk
          [lispSym "CAR", ⟨asciiBytes "FOO", asciiBytes "CAR"⟩] : Bool)
#guard !(PackageEnv.empty.ImportsOk [⟨asciiBytes "FOO", witnessName⟩] : Bool)

end Checks

--------------------------------------------------------------------------------

end ACL2.Model
