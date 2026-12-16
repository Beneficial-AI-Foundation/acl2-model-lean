/-
Copyright (C) 2026 Beneficial AI Foundation
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
-/

--------------------------------------------------------------------------------

import ACL2Model.Truth
import ACL2Model.Quoted
import ACL2Model.WellFormedness

--------------------------------------------------------------------------------

/-!
# Built-in Axioms about Symbols and Packages

We prove that the built-in axioms of sub-step 12
(symbols, packages, the list functions their axioms use,
and the `COERCE` axioms that mention the quoted symbol `LIST`)
are true in the model, exactly as they are stated in `ACL2.Logic`.

Unlike the axioms in `Numbers.lean` and `Characters.lean`,
they are stated for a valid package environment `env`
and the well-formedness predicate `WellFormed env` (D16, D27),
because some of them are false on non-canonical symbols such as `ACL2::CAR`.
They are stated uniformly in this form
even when the proof does not use validity or well-formedness.
-/

--------------------------------------------------------------------------------

namespace ACL2.Model

open ACL2.Logic

--------------------------------------------------------------------------------

/-!
## Lemmas about Characters and Strings
-/

/-- `MAKE-CHARACTER-LIST` of a result of `MAKE-CHARACTER-LIST` changes nothing. -/
theorem Builtin.makeCharacterList_idem (x : Value) :
    Builtin.makeCharacterList (Builtin.makeCharacterList x) = Builtin.makeCharacterList x := by
  induction x with
  | cons h rest _ ih => cases h <;> simp [Builtin.makeCharacterList, ih]
  | _ => rfl

/-- The characters of a list of characters, made into a string and back, are the list. -/
theorem Builtin.listOfCharacters_characterCodes (x : Value)
    (h : Builtin.characterListp x ≠ .nil) :
    Builtin.listOfCharacters (Builtin.characterCodes (Builtin.makeCharacterList x)) = x := by
  induction x with
  | cons hd rest _ ih =>
    cases hd with
    | character c =>
      simp only [Builtin.characterListp] at h
      simp [Builtin.makeCharacterList, Builtin.characterCodes, Builtin.listOfCharacters, ih h]
    | _ => simp [Builtin.characterListp] at h
  | symbol sym =>
    -- Not a pair: `CHARACTER-LISTP` holds only for `NIL`.
    simp only [Builtin.characterListp, ne_eq, Value.ofBool_eq_nil,
      decide_eq_false_iff_not, Decidable.not_not] at h
    rw [h]
    rfl
  | _ => simp [Builtin.characterListp, Value.nil] at h

@[simp] theorem Builtin.characterListp_nil : Builtin.characterListp .nil = .t :=
  rfl

/-- A list of characters satisfies `CHARACTER-LISTP`. -/
theorem Builtin.characterListp_listOfCharacters (codes : List UInt8) :
    Builtin.characterListp (Builtin.listOfCharacters codes) = .t := by
  induction codes with
  | nil => rfl
  | cons c cs ih => simp [Builtin.listOfCharacters, Builtin.characterListp, ih]

--------------------------------------------------------------------------------

/-!
## Lemmas about Lists of Symbols and Interning

`PKG-IMPORTS` returns `Builtin.listOfSymbols` of a package's imports,
and `INTERN-IN-PACKAGE-OF-SYMBOL` searches those imports with `List.find?`.
These lemmas relate the ACL2 list functions on such lists to that search.
-/

/-- A quoted ASCII string evaluates to the string of its bytes. -/
theorem evalTerm_stringAscii (env : PackageEnv) (world : Dictionary) (a : Assignment)
    (str : String) (h : str.all Char.isAscii) :
    evalTerm env world a (Term.stringAscii str h) = .string (asciiBytes str) :=
  evalTerm_string env world a _

@[simp] theorem Builtin.symbolListp_nil : Builtin.symbolListp .nil = .t :=
  rfl

@[simp] theorem Builtin.noDuplicatespEqual_nil : Builtin.noDuplicatespEqual .nil = .t :=
  rfl

/-- A list of symbols satisfies `SYMBOL-LISTP`. -/
theorem Builtin.symbolListp_listOfSymbols (syms : List Symbol) :
    Builtin.symbolListp (Builtin.listOfSymbols syms) = .t := by
  induction syms with
  | nil => rfl
  | cons s ss ih => simp [Builtin.listOfSymbols, Builtin.symbolListp, ih]

/-- A value that is none of the symbols of a list is not a `MEMBER-EQUAL` of it. -/
theorem Builtin.memberEqual_listOfSymbols_of_not_mem (x : Value) (syms : List Symbol)
    (h : ∀ s ∈ syms, Value.symbol s ≠ x) :
    Builtin.memberEqual x (Builtin.listOfSymbols syms) = .nil := by
  induction syms with
  | nil => rfl
  | cons s ss ih =>
    have hs : x ≠ .symbol s := fun hx => h s List.mem_cons_self hx.symm
    have hRest := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    simp [Builtin.listOfSymbols, Builtin.memberEqual, hs, hRest]

/-- A list of symbols with distinct names satisfies `NO-DUPLICATESP-EQUAL`. -/
theorem Builtin.noDuplicatespEqual_listOfSymbols (syms : List Symbol)
    (h : (syms.map Symbol.name).Nodup) :
    Builtin.noDuplicatespEqual (Builtin.listOfSymbols syms) = .t := by
  induction syms with
  | nil => rfl
  | cons s ss ih =>
    rw [List.map_cons, List.nodup_cons] at h
    have hNotMember : Builtin.memberEqual (.symbol s) (Builtin.listOfSymbols ss) = .nil := by
      apply Builtin.memberEqual_listOfSymbols_of_not_mem
      intro t ht hts
      injection hts with hts
      subst hts
      exact h.1 (List.mem_map_of_mem ht)
    simp [Builtin.listOfSymbols, Builtin.noDuplicatespEqual, hNotMember, ih h.2]

/-- If no symbol of a list has the name, `MEMBER-SYMBOL-NAME` of the name is `NIL`. -/
theorem Builtin.memberSymbolName_listOfSymbols_of_find?_none {name : List UInt8}
    {syms : List Symbol} (h : syms.find? (fun s => decide (s.name = name)) = none) :
    Builtin.memberSymbolName (.string name) (Builtin.listOfSymbols syms) = .nil := by
  induction syms with
  | nil => rfl
  | cons s ss ih =>
    by_cases hs : s.name = name
    · simp [hs] at h
    · simp only [List.find?_cons, hs, decide_false] at h
      have hName : Value.string name ≠ Builtin.symbolName (.symbol s) := by
        simp [Builtin.symbolName, Ne.symm hs]
      simp [Builtin.listOfSymbols, Builtin.memberSymbolName, hName, ih h]

/--
If the first symbol of a list with the name is `sym`,
`MEMBER-SYMBOL-NAME` of the name is a list that starts with `sym`.
-/
theorem Builtin.memberSymbolName_listOfSymbols_of_find?_some {name : List UInt8}
    {syms : List Symbol} {sym : Symbol}
    (h : syms.find? (fun s => decide (s.name = name)) = some sym) :
    ∃ rest, Builtin.memberSymbolName (.string name) (Builtin.listOfSymbols syms)
      = .cons (.symbol sym) rest := by
  induction syms with
  | nil => simp at h
  | cons s ss ih =>
    by_cases hs : s.name = name
    · simp only [List.find?_cons, hs, decide_true, Option.some.injEq] at h
      subst h
      exact ⟨Builtin.listOfSymbols ss, by simp [Builtin.listOfSymbols, Builtin.memberSymbolName,
        Builtin.symbolName, hs]⟩
    · simp only [List.find?_cons, hs, decide_false] at h
      have hName : Value.string name ≠ Builtin.symbolName (.symbol s) := by
        simp [Builtin.symbolName, Ne.symm hs]
      obtain ⟨rest, hRest⟩ := ih h
      exact ⟨rest, by simp [Builtin.listOfSymbols, Builtin.memberSymbolName, hName, hRest]⟩

/-- Interning a name that the package does not import gives the package's own symbol. -/
theorem Builtin.internInPackageOfSymbol_of_find?_none (env : PackageEnv)
    {name : List UInt8} {sym : Symbol}
    (h : (env.imports sym.pack).find? (fun s => decide (s.name = name)) = none) :
    Builtin.internInPackageOfSymbol env (.string name) (.symbol sym)
      = .symbol ⟨sym.pack, name⟩ := by
  simp [Builtin.internInPackageOfSymbol, h]

/-- Interning a name that the package imports gives the first imported symbol. -/
theorem Builtin.internInPackageOfSymbol_of_find?_some (env : PackageEnv)
    {name : List UInt8} {sym imp : Symbol}
    (h : (env.imports sym.pack).find? (fun s => decide (s.name = name)) = some imp) :
    Builtin.internInPackageOfSymbol env (.string name) (.symbol sym) = .symbol imp := by
  simp [Builtin.internInPackageOfSymbol, h]

--------------------------------------------------------------------------------

/-!
## The Axioms
-/

/-- The simp set for the symbol, package and list functions, unfolding `IF`, `NOT` and `EQUAL`. -/
local macro "simp_symbols" : tactic =>
  `(tactic| simp [Builtin.symbolp, Builtin.symbolName, Builtin.symbolPackageName,
                  Builtin.pkgWitness, Builtin.pkgImports, Builtin.memberSymbolName,
                  Builtin.symbolListp, Builtin.memberEqual, Builtin.noDuplicatespEqual,
                  Builtin.atom, Builtin.consp, Builtin.car, Builtin.cdr, Builtin.stringp,
                  Builtin.«if», Builtin.not, Builtin.equal, evalConst, Term.stringAscii,
                  asciiBytes])

variable (env : PackageEnv) (_hValid : env.Valid) (world : Dictionary)

-- Every axiom is stated for a valid environment, even when its proof
-- does not use validity (D16, D27); the linter that reports included but
-- unused section variables is turned off for that reason.
include _hValid
set_option linter.unusedSectionVars false

theorem trueInModel_axiomMemberSymbolNameDef :
    TrueInModel env world axiomMemberSymbolNameDef := by
  intro a _
  rw [axiomMemberSymbolNameDef, holds_eq]
  simp only [evalTerm_callMemberSymbolName, evalTerm_callIf, evalTerm_callNot,
             evalTerm_callConsp, evalTerm_callEqual, evalTerm_callSymbolName,
             evalTerm_callCar, evalTerm_callCdr, evalTerm_constNil]
  generalize evalTerm env world a varStr = str
  generalize evalTerm env world a varL = l
  -- A pair whose first element has that name, another pair, or not a pair:
  -- both sides unfold to the same value.
  cases l with
  | cons h rest =>
    by_cases hName : str = Builtin.symbolName h <;>
      simp [Builtin.memberSymbolName, Builtin.«if», Builtin.not, Builtin.equal,
        Builtin.consp, Builtin.car, Builtin.cdr, hName]
  | _ => simp_symbols

theorem trueInModel_axiomSymbolListpDef :
    TrueInModel env world axiomSymbolListpDef := by
  intro a _
  rw [axiomSymbolListpDef, holds_eq]
  simp only [Term.and, evalTerm_callSymbolListp, evalTerm_callIf, evalTerm_callAtom,
             evalTerm_callEqual, evalTerm_callSymbolp, evalTerm_callCar,
             evalTerm_callCdr, evalTerm_constNil]
  generalize evalTerm env world a varLst = l
  -- A pair whose first element is a symbol, another pair, or not a pair.
  cases l with
  | cons h rest => cases h <;> simp_symbols
  | _ => simp_symbols

theorem trueInModel_axiomMemberEqualDef :
    TrueInModel env world axiomMemberEqualDef := by
  intro a _
  rw [axiomMemberEqualDef, holds_eq]
  simp only [evalTerm_callMemberEqual, evalTerm_callIf, evalTerm_callAtom,
             evalTerm_callEqual, evalTerm_callCar, evalTerm_callCdr, evalTerm_constNil]
  generalize evalTerm env world a varX = x
  generalize evalTerm env world a varLst = l
  -- A pair whose first element is `x`, another pair, or not a pair.
  cases l with
  | cons h rest =>
    by_cases hEq : x = h <;>
      simp [Builtin.memberEqual, Builtin.«if», Builtin.equal, Builtin.atom,
        Builtin.car, Builtin.cdr, hEq]
  | _ => simp_symbols

theorem trueInModel_axiomNoDuplicatespEqualDef :
    TrueInModel env world axiomNoDuplicatespEqualDef := by
  intro a _
  rw [axiomNoDuplicatespEqualDef, holds_eq]
  simp only [evalTerm_callNoDuplicatespEqual, evalTerm_callIf, evalTerm_callAtom,
             evalTerm_callMemberEqual, evalTerm_callCar, evalTerm_callCdr,
             evalTerm_constNil, evalTerm_symT]
  generalize evalTerm env world a varL = l
  -- A pair whose first element occurs again, another pair, or not a pair.
  cases l with
  | cons h rest =>
    by_cases hMember : Builtin.memberEqual h rest = .nil <;>
      simp [Builtin.noDuplicatespEqual, Builtin.«if», Builtin.atom, Builtin.car,
        Builtin.cdr, hMember]
  | _ => simp_symbols

theorem trueInModel_axiomCoerceInverse1 :
    TrueInModel env world (.neq axiomCoerceInverse1 constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomCoerceInverse1, evalTerm_callImplies, evalTerm_callCharacterListp,
             evalTerm_callEqual, evalTerm_callCoerce, evalTerm_constString, evalTerm_symList,
             Value.isNonNil_implies, Value.isNonNil_equal]
  intro hList
  have hString : Value.symbol (lispSym "STRING") ≠ Builtin.listSymbol := by decide
  simp only [Builtin.coerce, hString, ↓reduceIte]
  exact Builtin.listOfCharacters_characterCodes _ hList

theorem trueInModel_axiomCoerceInverse2 :
    TrueInModel env world (.neq axiomCoerceInverse2 constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomCoerceInverse2, evalTerm_callImplies, evalTerm_callStringp,
             evalTerm_callEqual, evalTerm_callCoerce, evalTerm_constString, evalTerm_symList,
             Value.isNonNil_implies, Value.isNonNil_equal]
  have hString : Value.symbol (lispSym "STRING") ≠ Builtin.listSymbol := by decide
  generalize evalTerm env world a varX = x
  cases x <;> simp [Builtin.stringp, Builtin.coerce, hString, Builtin.listOfCharacters_eq,
    Builtin.makeCharacterList_characters, Builtin.characterCodes_characters]

theorem trueInModel_axiomCharacterListpCoerce :
    TrueInModel env world (.neq axiomCharacterListpCoerce constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomCharacterListpCoerce, evalTerm_callCharacterListp, evalTerm_callCoerce,
             evalTerm_symList]
  generalize evalTerm env world a varX = x
  cases x <;> simp [Builtin.coerce, Builtin.characterListp_listOfCharacters]

theorem trueInModel_axiomCompletionOfCoerce :
    TrueInModel env world (.neq axiomCompletionOfCoerce constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomCompletionOfCoerce, evalTerm_callEqual, evalTerm_callCoerce,
             evalTerm_callIf, evalTerm_callStringp, evalTerm_callMakeCharacterList,
             evalTerm_constString, evalTerm_constNil, evalTerm_symList, Value.isNonNil_equal]
  have hString : Value.symbol (lispSym "STRING") ≠ Builtin.listSymbol := by decide
  generalize evalTerm env world a varX = x
  generalize evalTerm env world a varY = y
  -- `y` is `LIST` or not; then `x` is a string or not.
  by_cases hY : y = Builtin.listSymbol
  · subst hY
    cases x <;> simp [Builtin.coerce, Builtin.«if», Builtin.equal, Builtin.stringp]
  · simp [Builtin.coerce, Builtin.«if», Builtin.equal, hY, hString,
      Builtin.makeCharacterList_idem]

theorem trueInModel_axiomSymbolPackageNamePkgWitnessName :
    TrueInModel env world
      (.neq axiomSymbolPackageNamePkgWitnessName constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomSymbolPackageNamePkgWitnessName, Term.and, evalTerm_callEqual,
             evalTerm_callSymbolPackageName, evalTerm_callPkgWitness, evalTerm_callIf,
             evalTerm_callStringp, evalTerm_callNot, evalTerm_constNil, Term.stringAscii,
             evalTerm_string, Value.isNonNil_equal]
  generalize evalTerm env world a varPkgName = p
  -- A non-empty string, the empty string, or not a string.
  cases p with
  | string codes => cases codes <;> simp_symbols
  | _ => simp_symbols

theorem trueInModel_axiomSymbolNamePkgWitness :
    TrueInModel env world (.neq axiomSymbolNamePkgWitness constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomSymbolNamePkgWitness, evalTerm_callEqual, evalTerm_callSymbolName,
             evalTerm_callPkgWitness, Term.stringAscii, evalTerm_string, Value.isNonNil_equal]
  generalize evalTerm env world a varPkgName = p
  -- Whatever the argument, the witness is named `ACL2-PKG-WITNESS`.
  unfold Builtin.pkgWitness
  split <;> rfl

theorem trueInModel_axiomSymbolpPkgWitness :
    TrueInModel env world (.neq axiomSymbolpPkgWitness constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomSymbolpPkgWitness, evalTerm_callSymbolp, evalTerm_callPkgWitness]
  generalize evalTerm env world a varX = x
  unfold Builtin.pkgWitness
  split <;> simp [Builtin.symbolp]

theorem trueInModel_axiomStringpSymbolName :
    TrueInModel env world (.neq axiomStringpSymbolName constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomStringpSymbolName, evalTerm_callStringp, evalTerm_callSymbolName]
  generalize evalTerm env world a varX = x
  cases x <;> simp_symbols

theorem trueInModel_axiomStringpSymbolPackageName :
    TrueInModel env world (.neq axiomStringpSymbolPackageName constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomStringpSymbolPackageName, evalTerm_callStringp, evalTerm_callSymbolPackageName]
  generalize evalTerm env world a varX = x
  cases x <;> simp_symbols

theorem trueInModel_axiomCompletionOfSymbolName :
    TrueInModel env world (.neq axiomCompletionOfSymbolName constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomCompletionOfSymbolName, evalTerm_callEqual, evalTerm_callSymbolName,
             evalTerm_callIf, evalTerm_callSymbolp, Term.stringAscii, evalTerm_string,
             Value.isNonNil_equal]
  generalize evalTerm env world a varX = x
  cases x <;> simp_symbols

theorem trueInModel_axiomCompletionOfSymbolPackageName :
    TrueInModel env world
      (.neq axiomCompletionOfSymbolPackageName constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomCompletionOfSymbolPackageName, evalTerm_callEqual,
             evalTerm_callSymbolPackageName, evalTerm_callIf, evalTerm_callSymbolp,
             Term.stringAscii, evalTerm_string, Value.isNonNil_equal]
  generalize evalTerm env world a varX = x
  cases x <;> simp_symbols

theorem trueInModel_axiomCompletionOfPkgImports :
    TrueInModel env world (.neq axiomCompletionOfPkgImports constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomCompletionOfPkgImports, evalTerm_callEqual, evalTerm_callPkgImports,
             evalTerm_callIf, evalTerm_callStringp, evalTerm_constNil, Value.isNonNil_equal]
  generalize evalTerm env world a varX = x
  cases x <;> simp_symbols

theorem trueInModel_axiomNilSymbol :
    TrueInModel env world (.neq axiomNilSymbol constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomNilSymbol, evalTerm_callEqual, evalTerm_constNil_eq_symNil,
             Value.isNonNil_equal]

theorem trueInModel_axiomStringSymbol :
    TrueInModel env world (.neq axiomStringSymbol constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomStringSymbol, evalTerm_callEqual, evalTerm_constString_eq_symString,
             Value.isNonNil_equal]

theorem trueInModel_axiomLispPackage :
    TrueInModel env world (.neq axiomLispPackage constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomLispPackage, evalTerm_callEqual, evalTerm_callPkgImports,
             evalTerm_stringAscii, evalTerm_constNil, Value.isNonNil_equal]
  rfl

theorem trueInModel_axiomKeywordPackage :
    TrueInModel env world (.neq axiomKeywordPackage constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomKeywordPackage, evalTerm_callEqual, evalTerm_callPkgImports,
             evalTerm_stringAscii, evalTerm_constNil, Value.isNonNil_equal]
  rfl

theorem trueInModel_axiomAcl2Package :
    TrueInModel env world (.neq axiomAcl2Package constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomAcl2Package, evalTerm_callEqual, evalTerm_callPkgImports,
             evalTerm_stringAscii, evalTerm_commonLispSymbols, Value.isNonNil_equal]
  -- Both sides are the list of the 973 symbols; neither is computed.
  show Builtin.listOfSymbols (env.imports (asciiBytes "ACL2")) = _
  rw [PackageEnv.imports_acl2, Builtin.listOfSymbols_eq]

theorem trueInModel_axiomAcl2InputChannelPackage :
    TrueInModel env world (.neq axiomAcl2InputChannelPackage constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomAcl2InputChannelPackage, evalTerm_callEqual, evalTerm_callPkgImports,
             evalTerm_stringAscii, evalTerm_constNil, Value.isNonNil_equal]
  rfl

theorem trueInModel_axiomAcl2OutputChannelPackage :
    TrueInModel env world (.neq axiomAcl2OutputChannelPackage constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomAcl2OutputChannelPackage, evalTerm_callEqual, evalTerm_callPkgImports,
             evalTerm_stringAscii, evalTerm_constNil, Value.isNonNil_equal]
  rfl

theorem trueInModel_axiomSymbolListpPkgImports :
    TrueInModel env world (.neq axiomSymbolListpPkgImports constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomSymbolListpPkgImports, evalTerm_callSymbolListp, evalTerm_callPkgImports]
  generalize evalTerm env world a varPkg = p
  -- A string gives a list of symbols; anything else gives `NIL`.
  cases p <;> simp [Builtin.pkgImports, Builtin.symbolListp_listOfSymbols]

theorem trueInModel_axiomNoDuplicatespEqPkgImports :
    TrueInModel env world (.neq axiomNoDuplicatespEqPkgImports constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomNoDuplicatespEqPkgImports, evalTerm_callNoDuplicatespEqual,
             evalTerm_callPkgImports]
  generalize evalTerm env world a varPkg = p
  cases p with
  | string pack =>
    -- V2 of the valid environment: the names a package imports are distinct.
    have hDistinct := (_hValid.importsOk pack).2.1
    simp [Builtin.pkgImports, Builtin.noDuplicatespEqual_listOfSymbols _ hDistinct]
  | _ => simp [Builtin.pkgImports]

theorem trueInModel_axiomSymbolpInternInPackageOfSymbol :
    TrueInModel env world
      (.neq axiomSymbolpInternInPackageOfSymbol constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomSymbolpInternInPackageOfSymbol, evalTerm_callSymbolp,
             evalTerm_callInternInPackageOfSymbol]
  generalize evalTerm env world a varX = x
  generalize evalTerm env world a varY = y
  -- The result is a symbol, or `NIL`, which is a symbol too.
  unfold Builtin.internInPackageOfSymbol
  split
  · split <;> simp [Builtin.symbolp]
  · simp [Builtin.symbolp, Value.nil]

theorem trueInModel_axiomSymbolNameInternInPackageOfSymbol :
    TrueInModel env world
      (.neq axiomSymbolNameInternInPackageOfSymbol constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomSymbolNameInternInPackageOfSymbol, Term.and, evalTerm_callImplies,
             evalTerm_callIf, evalTerm_callStringp, evalTerm_callSymbolp, evalTerm_callEqual,
             evalTerm_callSymbolName, evalTerm_callInternInPackageOfSymbol, evalTerm_constNil,
             Value.isNonNil_implies, Value.isNonNil_if, Value.isNonNil_equal]
  generalize evalTerm env world a varX = x
  generalize evalTerm env world a varY = y
  intro hHyp
  -- Only a string `x` and a symbol `y` satisfy the hypothesis.
  cases x with
  | string name =>
    cases y with
    | symbol sym =>
      -- The name is `name` whether an import is found or not.
      cases hFind : (env.imports sym.pack).find? (fun s => decide (s.name = name)) with
      | none =>
        simp [Builtin.internInPackageOfSymbol_of_find?_none env hFind, Builtin.symbolName]
      | some imp =>
        have hName := List.find?_some hFind
        simp only [decide_eq_true_eq] at hName
        simp [Builtin.internInPackageOfSymbol_of_find?_some env hFind, Builtin.symbolName, hName]
    | _ => simp [Builtin.stringp, Builtin.symbolp] at hHyp
  | _ => simp [Builtin.stringp] at hHyp

theorem trueInModel_axiomSymbolPackageNameInternInPackageOfSymbol :
    TrueInModel env world
      (.neq axiomSymbolPackageNameInternInPackageOfSymbol constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomSymbolPackageNameInternInPackageOfSymbol, Term.and, evalTerm_callImplies,
             evalTerm_callIf, evalTerm_callStringp, evalTerm_callSymbolp, evalTerm_callNot,
             evalTerm_callMemberSymbolName, evalTerm_callPkgImports,
             evalTerm_callSymbolPackageName, evalTerm_callEqual,
             evalTerm_callInternInPackageOfSymbol, evalTerm_constNil,
             Value.isNonNil_implies, Value.isNonNil_if, Value.isNonNil_not, Value.isNonNil_equal]
  generalize evalTerm env world a varX = x
  generalize evalTerm env world a varY = y
  intro hHyp
  cases x with
  | string name =>
    cases y with
    | symbol sym =>
      cases hFind : (env.imports sym.pack).find? (fun s => decide (s.name = name)) with
      | none =>
        -- No import has the name: the result is in the package of `y`.
        simp [Builtin.internInPackageOfSymbol_of_find?_none env hFind,
          Builtin.symbolPackageName]
      | some imp =>
        -- An import has the name: then `MEMBER-SYMBOL-NAME` is not `NIL`,
        -- which contradicts the hypothesis.
        obtain ⟨rest, hMember⟩ := Builtin.memberSymbolName_listOfSymbols_of_find?_some hFind
        simp [Builtin.stringp, Builtin.symbolp, Builtin.symbolPackageName, Builtin.pkgImports,
          hMember, Value.IsNonNil, Value.nil] at hHyp
    | _ => simp [Builtin.stringp, Builtin.symbolp] at hHyp
  | _ => simp [Builtin.stringp] at hHyp

theorem trueInModel_axiomInternInPackageOfSymbolIsIdentity :
    TrueInModel env world
      (.neq axiomInternInPackageOfSymbolIsIdentity constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomInternInPackageOfSymbolIsIdentity, Term.and, evalTerm_callImplies,
             evalTerm_callIf, evalTerm_callStringp, evalTerm_callSymbolp,
             evalTerm_callMemberSymbolName, evalTerm_callPkgImports,
             evalTerm_callSymbolPackageName, evalTerm_callEqual, evalTerm_callCar,
             evalTerm_callInternInPackageOfSymbol, evalTerm_constNil,
             Value.isNonNil_implies, Value.isNonNil_if, Value.isNonNil_equal]
  generalize evalTerm env world a varX = x
  generalize evalTerm env world a varY = y
  intro hHyp
  cases x with
  | string name =>
    cases y with
    | symbol sym =>
      cases hFind : (env.imports sym.pack).find? (fun s => decide (s.name = name)) with
      | none =>
        -- No import has the name: `MEMBER-SYMBOL-NAME` is `NIL`,
        -- which contradicts the hypothesis.
        simp [Builtin.stringp, Builtin.symbolp, Builtin.symbolPackageName, Builtin.pkgImports,
          Builtin.memberSymbolName_listOfSymbols_of_find?_none hFind] at hHyp
      | some imp =>
        -- Both sides are the first import with the name.
        obtain ⟨rest, hMember⟩ := Builtin.memberSymbolName_listOfSymbols_of_find?_some hFind
        simp [Builtin.internInPackageOfSymbol_of_find?_some env hFind,
          Builtin.symbolPackageName, Builtin.pkgImports, hMember, Builtin.car]
    | _ => simp [Builtin.stringp, Builtin.symbolp] at hHyp
  | _ => simp [Builtin.stringp] at hHyp

theorem trueInModel_axiomInternInPackageOfSymbolSymbolName :
    TrueInModel env world
      (.neq axiomInternInPackageOfSymbolSymbolName constNil) := by
  intro a hA
  -- `x` is well-formed: this is where the axiom needs well-formedness.
  have hX : WellFormed env (evalTerm env world a varX) := by
    simp only [varX, varName, evalTerm_var]
    exact hA _
  rw [holds_neq_constNil]
  simp only [axiomInternInPackageOfSymbolSymbolName, Term.and, evalTerm_callImplies,
             evalTerm_callIf, evalTerm_callSymbolp, evalTerm_callSymbolPackageName,
             evalTerm_callEqual, evalTerm_callInternInPackageOfSymbol, evalTerm_callSymbolName,
             evalTerm_constNil, Value.isNonNil_implies, Value.isNonNil_if, Value.isNonNil_equal]
  generalize evalTerm env world a varX = x at hX ⊢
  generalize evalTerm env world a varY = y
  intro hHyp
  cases x with
  | symbol sx =>
    have hCanonical : env.Canonical sx := hX
    cases y with
    | symbol sy =>
      -- `y` is in the package of `x`, and the name of `x` is not imported there,
      -- so interning finds `x` itself.
      obtain ⟨pack, name⟩ := sy
      simp [Builtin.symbolp, Builtin.symbolPackageName] at hHyp
      subst hHyp
      exact Builtin.internInPackageOfSymbol_canonical env hCanonical name
    | _ =>
      -- `y` is not a symbol, so its package name is empty; but the package
      -- name of a well-formed `x` is not.
      simp [Builtin.symbolp, Builtin.symbolPackageName] at hHyp
      exact absurd hHyp hCanonical.1
  | _ => simp [Builtin.symbolp] at hHyp

theorem trueInModel_axiomCompletionOfInternInPackageOfSymbol :
    TrueInModel env world
      (.neq axiomCompletionOfInternInPackageOfSymbol constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomCompletionOfInternInPackageOfSymbol, Term.and, evalTerm_callEqual,
             evalTerm_callInternInPackageOfSymbol, evalTerm_callIf, evalTerm_callStringp,
             evalTerm_callSymbolp, evalTerm_constNil, Value.isNonNil_equal]
  generalize evalTerm env world a varX = x
  generalize evalTerm env world a varY = y
  cases x <;> cases y <;>
    simp [Builtin.internInPackageOfSymbol, Builtin.«if», Builtin.stringp, Builtin.symbolp]

--------------------------------------------------------------------------------

end ACL2.Model
