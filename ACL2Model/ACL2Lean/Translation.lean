/-
Copyright (C) 2026 Beneficial AI Foundation
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
-/

--------------------------------------------------------------------------------

import ACL2Model.PackageFacts
import ACL2Lean.NumericLemmas

--------------------------------------------------------------------------------

/-!
# From Our Values to ACL2Lean's Values

ACL2Lean (https://github.com/OathTech/ACL2Lean) has an interpreter for ACL2.
Its values have the type `ACL2.SExpr`; ours have the type `Value`.
This file translates our values into theirs (`Value.toSExpr`),
and proves that two different well-formed values have different translations
(`Value.toSExpr_injective`).

Numbers, characters, strings and pairs correspond directly.
Symbols need care, because the two projects write some of them differently:

| ACL2 symbol | In our model | In ACL2Lean |
| --- | --- | --- |
| `NIL` | the symbol `COMMON-LISP::NIL` | a value of its own, `SExpr.nil` |
| `:FOO` | the symbol `KEYWORD::FOO` | a keyword, `FOO` |
| `CAR` | the symbol `COMMON-LISP::CAR` | the symbol `ACL2::CAR` |
| `FOO` | the symbol `ACL2::FOO` | the same |

`CAR` stands for the 973 names that the package `ACL2` imports from `COMMON-LISP`.
We store such a symbol under its home package, `COMMON-LISP`.
ACL2Lean stores it under `ACL2`, the package in which books usually write it.

**Why only well-formed values.** Our type also has the value `ACL2::CAR`,
which is not a real ACL2 symbol. Its translation is the same as the one of
`COMMON-LISP::CAR`. `WellFormed` excludes it.

**Why not the other direction.** ACL2Lean's type has values that are the translation
of no well-formed value, for example its symbol `COMMON-LISP::CAR`.

See `docs/ACL2LEAN-PLAN.md` for what the translation is for.
-/

--------------------------------------------------------------------------------

namespace ACL2.Model

-- `Symbol` alone would mean ACL2Lean's type here, so Kestrel's is written `Logic.Symbol`.
open ACL2.Logic (lispSym acl2Sym commonLispSymbolsFromMainLispPackage)

--------------------------------------------------------------------------------

/-!
## Names

Kestrel's symbols, and ours, have names made of bytes. ACL2Lean's have Lean strings.
-/

/-- The string whose characters have the given codes. -/
def stringOfBytes (bytes : List UInt8) : String :=
  String.ofList (bytes.map fun b => Char.ofNat b.toNat)

/-- The bytes can be read back from the string. -/
theorem asciiBytes_stringOfBytes (bytes : List UInt8) :
    asciiBytes (stringOfBytes bytes) = bytes := by
  have code : ∀ n : Fin 256, (Char.ofNat n).toUInt8.toNat = n := by decide +kernel
  have byte (b : UInt8) : (Char.ofNat b.toNat).toUInt8 = b :=
    UInt8.toNat_inj.mp (code ⟨b.toNat, b.toNat_lt⟩)
  simp [asciiBytes, stringOfBytes, Function.comp_def, byte]

theorem stringOfBytes_injective : Function.Injective stringOfBytes :=
  Function.LeftInverse.injective asciiBytes_stringOfBytes

--------------------------------------------------------------------------------

/-!
## Symbols
-/

/-- The names that the package `ACL2` imports from `COMMON-LISP`, such as `CAR`. -/
def commonLispNames : List (List UInt8) :=
  commonLispSymbolsFromMainLispPackage.map Logic.Symbol.name

/--
The package under which ACL2Lean stores a symbol:
`ACL2` for a `COMMON-LISP` symbol that `ACL2` imports, and its home package otherwise.
-/
def acl2LeanPackage (sym : Logic.Symbol) : List UInt8 :=
  if sym.pack = asciiBytes "COMMON-LISP" ∧ sym.name ∈ commonLispNames then
    asciiBytes "ACL2"
  else
    sym.pack

/--
ACL2Lean accepts the symbol. It refuses keywords, and `NIL` and `T` in `COMMON-LISP`,
since it writes them in another way.
-/
theorem canonSym_acl2LeanPackage (sym : Logic.Symbol) (h : sym.pack ≠ asciiBytes "KEYWORD") :
    ACL2.canonSym (stringOfBytes (acl2LeanPackage sym)) (stringOfBytes sym.name) = true := by
  have string_eq (bytes : List UInt8) (str : String)
      (hStr : stringOfBytes (asciiBytes str) = str) :
      stringOfBytes bytes = str ↔ bytes = asciiBytes str := by
    rw [← stringOfBytes_injective.eq_iff, hStr]
  have hNil : asciiBytes "NIL" ∈ commonLispNames := by decide +kernel
  have hT : asciiBytes "T" ∈ commonLispNames := by decide +kernel
  have hLisp : asciiBytes "ACL2" ≠ asciiBytes "COMMON-LISP" := by decide
  have hKeyword : asciiBytes "ACL2" ≠ asciiBytes "KEYWORD" := by decide
  simp only [ACL2.canonSym, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_iff_ne, ne_eq,
    string_eq _ "COMMON-LISP" (by decide), string_eq _ "KEYWORD" (by decide),
    string_eq _ "NIL" (by decide), string_eq _ "T" (by decide)]
  unfold acl2LeanPackage
  split_ifs with hImported
  · exact ⟨.inl hLisp, hKeyword⟩
  · refine ⟨?_, h⟩
    by_cases hPack : sym.pack = asciiBytes "COMMON-LISP"
    · right
      constructor <;> intro hName <;> exact hImported ⟨hPack, by rwa [hName]⟩
    · exact .inl hPack

/-- The translation of a symbol. The table at the top of the file has examples. -/
def symbolToSExpr (sym : Logic.Symbol) : ACL2.SExpr :=
  if sym = lispSym "NIL" then
    .nil
  else if h : sym.pack = asciiBytes "KEYWORD" then
    .atom (.keyword (stringOfBytes sym.name))
  else
    .atom (.symbol ⟨stringOfBytes (acl2LeanPackage sym), stringOfBytes sym.name,
      canonSym_acl2LeanPackage sym h⟩)

/-- Different canonical symbols are stored differently in ACL2Lean. -/
theorem acl2LeanPackage_injective (env : PackageEnv) {sym sym' : Logic.Symbol}
    (h : env.Canonical sym) (h' : env.Canonical sym')
    (hPack : acl2LeanPackage sym = acl2LeanPackage sym') (hName : sym.name = sym'.name) :
    sym = sym' := by
  -- A canonical symbol of the package `ACL2` does not have an imported name.
  have notImported {s : Logic.Symbol} (hs : env.Canonical s) (hAcl2 : s.pack = asciiBytes "ACL2") :
      s.name ∉ commonLispNames := by
    have := hs.2
    rwa [hAcl2, PackageEnv.importNames, PackageEnv.imports_acl2] at this
  suffices sym.pack = sym'.pack by
    cases sym; cases sym'; simp_all
  unfold acl2LeanPackage at hPack
  split_ifs at hPack with h₁ h₂ h₂
  · rw [h₁.1, h₂.1]
  · exact absurd (hName ▸ h₁.2) (notImported h' hPack.symm)
  · exact absurd (hName ▸ h₂.2) (notImported h hPack)
  · exact hPack

/-- Different canonical symbols have different translations. -/
theorem symbolToSExpr_injective (env : PackageEnv) {sym sym' : Logic.Symbol}
    (h : env.Canonical sym) (h' : env.Canonical sym')
    (hEq : symbolToSExpr sym = symbolToSExpr sym') : sym = sym' := by
  unfold symbolToSExpr at hEq
  split_ifs at hEq with h₁ h₂ h₃ h₄ h₅ h₆
  all_goals simp only [ACL2.SExpr.atom.injEq, ACL2.Atom.keyword.injEq, ACL2.Atom.symbol.injEq,
    ACL2.Symbol.mk.injEq, stringOfBytes_injective.eq_iff, reduceCtorEq] at hEq
  · rw [h₁, h₂]
  · cases sym; cases sym'; simp_all
  · exact acl2LeanPackage_injective env h h' hEq.1 hEq.2

/-- A symbol is not translated to a pair. -/
theorem symbolToSExpr_ne_cons (sym : Logic.Symbol) (x y : ACL2.SExpr) :
    symbolToSExpr sym ≠ .cons x y := by
  unfold symbolToSExpr
  split_ifs <;> simp

--------------------------------------------------------------------------------

/-!
## Values
-/

/-- The translation of one of our values into one of ACL2Lean's. -/
def Value.toSExpr : Value → ACL2.SExpr
  | .number re im => ACL2.Logic.mkParts re im
  | .character code => .atom (.char code)
  | .string chars => .atom (.string chars)
  | .symbol sym => symbolToSExpr sym
  | .cons x y => .cons x.toSExpr y.toSExpr

@[simp] theorem Value.toSExpr_nil : Value.nil.toSExpr = .nil := by
  simp [Value.nil, Value.toSExpr, symbolToSExpr]

@[simp] theorem Value.toSExpr_t : Value.t.toSExpr = .t := by
  decide +kernel

@[simp] theorem Value.toSExpr_cons (x y : Value) :
    (Value.cons x y).toSExpr = .cons x.toSExpr y.toSExpr :=
  rfl

/-- A symbol is translated to `NIL`, a keyword or a symbol. -/
theorem symbolToSExpr_cases (sym : Logic.Symbol) :
    symbolToSExpr sym = .nil ∨ (∃ k, symbolToSExpr sym = .atom (.keyword k)) ∨
      ∃ s, symbolToSExpr sym = .atom (.symbol s) := by
  unfold symbolToSExpr
  split_ifs <;> simp

/--
Two different well-formed values have different translations.

So ACL2Lean's `EQUAL` on the translations can agree with our `EQUAL` on the values.
-/
theorem Value.toSExpr_injective (env : PackageEnv) {x y : Value}
    (hx : WellFormed env x) (hy : WellFormed env y) (h : x.toSExpr = y.toSExpr) : x = y := by
  induction x generalizing y with
  | number re im =>
    cases y with
    | number re' im' =>
      have := congrArg ACL2.Logic.numberParts h
      simp only [Value.toSExpr, ACL2.Logic.numberParts_mkParts, Prod.mk.injEq] at this
      rw [this.1, this.2]
    | symbol sym =>
      rcases symbolToSExpr_cases sym with h' | ⟨_, h'⟩ | ⟨_, h'⟩ <;>
        simp [Value.toSExpr, ACL2.Logic.mkParts, h'] at h
    | _ => simp [Value.toSExpr, ACL2.Logic.mkParts] at h
  | symbol sym =>
    cases y with
    | symbol sym' => rw [symbolToSExpr_injective env hx hy h]
    | _ =>
      rcases symbolToSExpr_cases sym with h' | ⟨_, h'⟩ | ⟨_, h'⟩ <;>
        simp [Value.toSExpr, ACL2.Logic.mkParts, h'] at h
  | cons a d iha ihd =>
    cases y with
    | cons a' d' =>
      simp only [Value.toSExpr, ACL2.SExpr.cons.injEq] at h
      rw [iha hx.1 hy.1 h.1, ihd hx.2 hy.2 h.2]
    | symbol sym => exact absurd h.symm (symbolToSExpr_ne_cons sym _ _)
    | _ => simp [Value.toSExpr, ACL2.Logic.mkParts] at h
  | character code =>
    cases y with
    | symbol sym =>
      rcases symbolToSExpr_cases sym with h' | ⟨_, h'⟩ | ⟨_, h'⟩ <;>
        simp [Value.toSExpr, h'] at h
    | _ => simp_all [Value.toSExpr, ACL2.Logic.mkParts]
  | string chars =>
    cases y with
    | symbol sym =>
      rcases symbolToSExpr_cases sym with h' | ⟨_, h'⟩ | ⟨_, h'⟩ <;>
        simp [Value.toSExpr, h'] at h
    | _ => simp_all [Value.toSExpr, ACL2.Logic.mkParts]

--------------------------------------------------------------------------------

/-!
## Checks
-/

section Checks

-- The rows of the table at the top of the file.
#guard Value.nil.toSExpr = .nil
#guard (Value.symbol ⟨asciiBytes "KEYWORD", asciiBytes "FOO"⟩).toSExpr = .atom (.keyword "FOO")
#guard (Value.symbol (lispSym "CAR")).toSExpr = .atom (.symbol { name := "CAR" })
#guard (Value.symbol (acl2Sym "FOO")).toSExpr = .atom (.symbol { name := "FOO" })

-- `ACL2::CAR` is not well-formed, and has the same translation as `COMMON-LISP::CAR`.
#guard (Value.symbol (acl2Sym "CAR")).toSExpr = (Value.symbol (lispSym "CAR")).toSExpr

-- A `COMMON-LISP` symbol that `ACL2` does not import keeps its package.
#guard (Value.symbol (lispSym "FOO")).toSExpr =
  .atom (.symbol { package := "COMMON-LISP", name := "FOO" })

-- Numbers: an integer, a fraction and a complex number.
#guard (Value.number 3 0).toSExpr = .atom (.number (.int 3))
#guard (Value.number (5/2) 0).toSExpr = .atom (.number (.rational 5 2 (by decide)))
#guard (Value.number 1 2).toSExpr = .atom (.number (.complex 1 2 (by decide)))

-- The list `(A "b")`.
#guard (Value.cons (.symbol (acl2Sym "A")) (.cons (.string [98]) .nil)).toSExpr =
  .cons (.atom (.symbol { name := "A" })) (.cons (.atom (.string [98])) .nil)

end Checks

--------------------------------------------------------------------------------

end ACL2.Model
