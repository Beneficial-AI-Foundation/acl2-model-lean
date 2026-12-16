/-
Copyright (C) 2026 Beneficial AI Foundation
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
-/

--------------------------------------------------------------------------------

import ACL2Model.PackageFacts
import ACL2Model.Evaluation

--------------------------------------------------------------------------------

/-!
# Quoted Values

The logic has no quoted constants:
Kestrel's abbreviations build them from function calls [PDL:7],
e.g. a quoted string is `(COERCE (LIST c1 ... cn) STRING)`
and a quoted symbol is
`(INTERN-IN-PACKAGE-OF-SYMBOL "name" (PKG-WITNESS "pack"))`.
We prove that each quoted value evaluates to the value it stands for,
for every environment, dictionary and assignment.

These are general lemmas, in the style of `evalTerm_nat`,
so that proofs rewrite with them instead of evaluating quoted values
by computation, which would be far too slow for large ones
such as the 973 quoted symbols of `ACL2.Logic.axiomAcl2Package` (D27).
-/

--------------------------------------------------------------------------------

namespace ACL2.Model

open ACL2.Logic (Symbol Term constNil constString symT symNil symString symList
  lispSym commonLispSymbolsFromMainLispPackage)

--------------------------------------------------------------------------------

/-!
## Lists of Values
-/

/-- The ACL2 list of the given values, ending in `NIL`. -/
def Value.ofList : List Value → Value
  | [] => .nil
  | v :: vs => .cons v (Value.ofList vs)

theorem Builtin.listOfCharacters_eq (codes : List UInt8) :
    Builtin.listOfCharacters codes = Value.ofList (codes.map .character) := by
  induction codes with
  | nil => rfl
  | cons c cs ih => simp [Builtin.listOfCharacters, Value.ofList, ih]

theorem Builtin.listOfSymbols_eq (syms : List Symbol) :
    Builtin.listOfSymbols syms = Value.ofList (syms.map .symbol) := by
  induction syms with
  | nil => rfl
  | cons s ss ih => simp [Builtin.listOfSymbols, Value.ofList, ih]

--------------------------------------------------------------------------------

/-!
## Quoted Characters, Strings and Lists
-/

section Quoted

variable (env : PackageEnv) (world : Dictionary) (a : Assignment)

/-- `CODE-CHAR` of the code of a character is that character. -/
theorem Builtin.codeChar_toNat (c : UInt8) :
    Builtin.codeChar (.number (c.toNat : Rat) 0) = .character c := by
  have hLt : (c.toNat : Rat) < 256 := by
    have := UInt8.toNat_lt c
    exact_mod_cast this
  have h0 : (0 : Rat) ≤ c.toNat := by exact_mod_cast Nat.zero_le _
  simp [Builtin.codeChar, hLt, h0]

/-- A quoted character evaluates to that character. -/
@[simp] theorem evalTerm_char (c : UInt8) :
    evalTerm env world a (Term.char c) = .character c := by
  simp only [Term.char, evalTerm_callCodeChar, evalTerm_nat]
  exact Builtin.codeChar_toNat c

/--
A quoted integer evaluates to that integer.
Kestrel writes a negative integer `-k` as `(UNARY-- k)`.
-/
theorem evalTerm_int (i : Int) :
    evalTerm env world a (Term.int i) = .number i 0 := by
  unfold Term.int
  split
  · next h =>
    rw [evalTerm_nat]
    have hNat : (i.toNat : Int) = i := Int.toNat_of_nonneg h
    congr 1
    exact_mod_cast hNat
  · next h =>
    simp only [Term.neg, evalTerm_callUnaryMinus, evalTerm_nat, Builtin.unaryMinus,
      Builtin.numberParts]
    have hNat : ((-i).toNat : Int) = -i := Int.toNat_of_nonneg (by omega)
    have hCast : (((-i).toNat : Nat) : Rat) = -(i : Rat) := by exact_mod_cast hNat
    congr 1
    rw [hCast, Rat.neg_neg]

/--
A quoted rational number evaluates to that number.
Kestrel writes a non-integer `p/q` in lowest terms as `(BINARY-* p (UNARY- / q))`.
-/
theorem evalTerm_rat (r : Rat) :
    evalTerm env world a (Term.rat r) = .number r 0 := by
  unfold Term.rat
  split
  · next h =>
    rw [evalTerm_int]
    congr 1
    exact Rat.ext rfl h.symm
  · simp only [Term.div, Term.inv, evalTerm_callBinaryTimes, evalTerm_callUnarySlash,
      evalTerm_int, evalTerm_nat, Builtin.binaryTimes, Builtin.unarySlash, Builtin.numberParts]
    have hDen : (r.den : Rat) ≠ 0 := by exact_mod_cast r.den_nz
    have hValue : (r.num : Rat) / (r.den : Rat) = r := by
      have h := Rat.num_divInt_den r
      rw [Rat.divInt_eq_div] at h
      exact_mod_cast h
    simp only [hDen]
    -- `p · (q / (q · q))` is `p / q`, which is `r`.
    conv_rhs => rw [← hValue]
    generalize (r.num : Rat) = p
    generalize (r.den : Rat) = q at hDen
    congr 1 <;> grind

/--
A quoted complex rational number evaluates to that number.
Kestrel writes it as the quoted real part when the imaginary part is 0,
and as `(COMPLEX re im)` otherwise.
-/
theorem evalTerm_complex (re im : Rat) :
    evalTerm env world a (Term.complex re im) = .number re im := by
  unfold Term.complex
  split
  · next h =>
    rw [evalTerm_rat, h]
  · simp [evalTerm_callComplex, evalTerm_rat, Builtin.complex, Builtin.rationalOrZero]

/-- A quoted list evaluates to the list of the values of its elements. -/
@[simp] theorem evalTerm_list (ts : List Term) :
    evalTerm env world a (Term.list ts) = Value.ofList (ts.map (evalTerm env world a)) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [Term.list, ih, Value.ofList, Builtin.cons]

/-- `MAKE-CHARACTER-LIST` leaves a list of characters unchanged. -/
theorem Builtin.makeCharacterList_characters (codes : List UInt8) :
    Builtin.makeCharacterList (Value.ofList (codes.map .character))
      = Value.ofList (codes.map .character) := by
  induction codes with
  | nil => rfl
  | cons c cs ih => simp [Value.ofList, Builtin.makeCharacterList, ih]

/-- The codes of a list of characters are the original codes. -/
theorem Builtin.characterCodes_characters (codes : List UInt8) :
    Builtin.characterCodes (Value.ofList (codes.map .character)) = codes := by
  induction codes with
  | nil => rfl
  | cons c cs ih => simp [Value.ofList, Builtin.characterCodes, ih]

/-- A quoted string evaluates to that string. -/
@[simp] theorem evalTerm_string (codes : List UInt8) :
    evalTerm env world a (Term.string codes) = .string codes := by
  have hString : Value.symbol (lispSym "STRING") ≠ Builtin.listSymbol := by decide
  simp only [Term.string, evalTerm_callCoerce, evalTerm_list, evalTerm_constString,
    List.map_map]
  have hChars : (List.map (evalTerm env world a ∘ Term.char) codes)
      = codes.map .character := by
    apply List.map_congr_left
    intro c _
    exact evalTerm_char env world a c
  rw [hChars]
  simp [Builtin.coerce, hString, Builtin.makeCharacterList_characters,
    Builtin.characterCodes_characters]

--------------------------------------------------------------------------------

/-!
## Quoted Symbols
-/

/-- `PKG-WITNESS` of a non-empty package name is the witness in that package. -/
theorem Builtin.pkgWitness_of_ne_nil {pack : List UInt8} (h : pack ≠ []) :
    Builtin.pkgWitness (.string pack) = .symbol ⟨pack, witnessName⟩ := by
  cases pack with
  | nil => exact absurd rfl h
  | cons _ _ => rfl

/--
Interning the name of a canonical symbol in its own package gives the symbol:
its name is not imported, so the package's own symbol is found.
-/
theorem Builtin.internInPackageOfSymbol_canonical {sym : Symbol} (h : env.Canonical sym)
    (other : List UInt8) :
    Builtin.internInPackageOfSymbol env (.string sym.name) (.symbol ⟨sym.pack, other⟩)
      = .symbol sym := by
  unfold Builtin.internInPackageOfSymbol
  have hNone : (env.imports sym.pack).find? (fun imp => decide (imp.name = sym.name))
      = none := by
    rw [List.find?_eq_none]
    intro imp hImp hName
    apply h.2
    exact List.mem_map.mpr ⟨imp, hImp, of_decide_eq_true hName⟩
  simp [hNone]

/--
A quoted canonical symbol evaluates to that symbol, in every environment.
The environment need not be valid: a canonical symbol's name is not imported
into its package, so interning finds the symbol itself.
-/
theorem evalTerm_symbol {sym : Symbol} (h : env.Canonical sym) :
    evalTerm env world a (Term.symbol sym) = .symbol sym := by
  simp only [Term.symbol, evalTerm_callInternInPackageOfSymbol, evalTerm_callPkgWitness,
    evalTerm_string, Builtin.pkgWitness_of_ne_nil h.1]
  exact Builtin.internInPackageOfSymbol_canonical env h witnessName

/-- A quoted list of canonical symbols evaluates to the list of the symbols. -/
theorem evalTerm_list_symbols (syms : List Symbol) (h : ∀ sym ∈ syms, env.Canonical sym) :
    evalTerm env world a (Term.list (syms.map Term.symbol))
      = Value.ofList (syms.map .symbol) := by
  rw [evalTerm_list, List.map_map]
  congr 1
  apply List.map_congr_left
  intro sym hSym
  exact evalTerm_symbol env world a (h sym hSym)

/-- The quoted symbols `T`, `NIL`, `STRING` and `LIST` evaluate as expected. -/
@[simp] theorem evalTerm_symT : evalTerm env world a symT = Value.t :=
  evalTerm_symbol env world a (env.canonical_commonLisp _)

@[simp] theorem evalTerm_symNil : evalTerm env world a symNil = Value.nil :=
  evalTerm_symbol env world a (env.canonical_commonLisp _)

@[simp] theorem evalTerm_symString :
    evalTerm env world a symString = .symbol (lispSym "STRING") :=
  evalTerm_symbol env world a (env.canonical_commonLisp _)

@[simp] theorem evalTerm_symList : evalTerm env world a symList = Builtin.listSymbol :=
  evalTerm_symbol env world a (env.canonical_commonLisp _)

/-- The constant `nil` and the quoted symbol `NIL` have the same value (D13). -/
theorem evalTerm_constNil_eq_symNil :
    evalTerm env world a constNil = evalTerm env world a symNil := by
  simp [evalConst]

/-- The constant `string` and the quoted symbol `STRING` have the same value (D13). -/
theorem evalTerm_constString_eq_symString :
    evalTerm env world a constString = evalTerm env world a symString := by
  simp [evalConst]

/--
The quoted list of the 973 symbols imported into `ACL2`,
as in `ACL2.Logic.axiomAcl2Package`, evaluates to the list of those symbols,
without evaluating the quoted list by computation.
-/
theorem evalTerm_commonLispSymbols :
    evalTerm env world a (Term.list (commonLispSymbolsFromMainLispPackage.map Term.symbol))
      = Value.ofList (commonLispSymbolsFromMainLispPackage.map .symbol) := by
  apply evalTerm_list_symbols
  intro sym hSym
  have hPack := pack_of_mem_commonLispSymbols hSym
  have := env.canonical_commonLisp sym.name
  rw [← hPack] at this
  exact this

end Quoted

--------------------------------------------------------------------------------

end ACL2.Model
