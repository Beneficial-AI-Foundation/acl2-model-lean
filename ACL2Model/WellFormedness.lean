/-
Copyright (C) 2026 Beneficial AI Foundation
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
-/

--------------------------------------------------------------------------------

import ACL2Model.Evaluation
import ACL2Model.PackageFacts

--------------------------------------------------------------------------------

/-!
# Well-Formed Values in the Model

We prove two kinds of facts about the predicate `WellFormed env`.

Non-vacuity: the predicate accepts `T`, `NIL`, the `COMMON-LISP` symbols,
the package witness symbols, and all numbers, characters and strings,
and the assignment of `NIL` to every variable is well-formed,
so truth in the model is not vacuous;
it rejects `ACL2::CAR`.

Preservation (D14, D27):
in a valid environment, the constants are well-formed,
and every built-in function, and the `NIL` default for functions with no
meaning, give well-formed results on well-formed arguments.
Together with a world that preserves well-formedness,
this gives `PreservesWellFormed`, so evaluation gives well-formed values.
-/

--------------------------------------------------------------------------------

namespace ACL2.Model

open ACL2.Logic (Symbol Const commonLispSymbolsFromMainLispPackage lispSym acl2Sym)

variable (env : PackageEnv)

--------------------------------------------------------------------------------

/-!
## Well-Formedness of Each Kind of Value
-/

@[simp] theorem wellFormed_number (re im : Rat) : WellFormed env (.number re im) :=
  trivial

@[simp] theorem wellFormed_character (code : UInt8) : WellFormed env (.character code) :=
  trivial

@[simp] theorem wellFormed_string (codes : List UInt8) : WellFormed env (.string codes) :=
  trivial

@[simp] theorem wellFormed_symbol (sym : Symbol) :
    WellFormed env (.symbol sym) ↔ env.Canonical sym :=
  Iff.rfl

@[simp] theorem wellFormed_cons (x y : Value) :
    WellFormed env (.cons x y) ↔ WellFormed env x ∧ WellFormed env y :=
  Iff.rfl

--------------------------------------------------------------------------------

/-!
## Non-Vacuity
-/

/-- Every `COMMON-LISP` symbol is well-formed, in every environment. -/
@[simp] theorem wellFormed_lispSym (name : String) (h : name.all Char.isAscii) :
    WellFormed env (.symbol (lispSym name h)) :=
  env.canonical_commonLisp _

@[simp] theorem wellFormed_t : WellFormed env Value.t :=
  env.canonical_commonLisp _

@[simp] theorem wellFormed_nil : WellFormed env Value.nil :=
  env.canonical_commonLisp _

@[simp] theorem wellFormed_ofBool (b : Bool) : WellFormed env (Value.ofBool b) := by
  cases b <;> simp [Value.ofBool]

/-!
The next three lemmas let `simp` go through the branches of a definition, so that
most preservation proofs are one line.
-/

@[simp] theorem wellFormed_ite (c : Prop) [Decidable c] (x y : Value) :
    WellFormed env (if c then x else y) ↔ (c → WellFormed env x) ∧ (¬c → WellFormed env y) := by
  split <;> simp_all

@[simp] theorem wellFormed_dite (c : Prop) [Decidable c] (x : c → Value) (y : ¬c → Value) :
    WellFormed env (if h : c then x h else y h)
      ↔ (∀ h, WellFormed env (x h)) ∧ (∀ h, WellFormed env (y h)) := by
  split <;> simp_all

@[simp] theorem wellFormed_not (x : Value) : WellFormed env (Builtin.not x) := by
  simp [Builtin.not]

/-- The witness symbol of `ACL2` is well-formed, in every environment. -/
theorem wellFormed_witness_acl2 :
    WellFormed env (.symbol ⟨asciiBytes "ACL2", witnessName⟩) := by
  refine ⟨show asciiBytes "ACL2" ≠ [] by decide, ?_⟩
  simp only [PackageEnv.importNames, PackageEnv.imports_acl2]
  exact witnessName_not_mem_commonLispNames

/--
In a valid environment, the witness symbol of every non-empty package name
is well-formed, whether a book declares the package or not.
-/
theorem wellFormed_witness {env : PackageEnv} (hValid : env.Valid)
    {pack : List UInt8} (hPack : pack ≠ []) :
    WellFormed env (.symbol ⟨pack, witnessName⟩) :=
  ⟨hPack, (hValid.importsOk pack).2.2⟩

/-- `ACL2::CAR` is not well-formed, in any environment. -/
theorem not_wellFormed_acl2Car : ¬ WellFormed env (.symbol (acl2Sym "CAR")) := by
  intro h
  apply h.2
  show (acl2Sym "CAR").name ∈ (env.imports (asciiBytes "ACL2")).map Symbol.name
  rw [PackageEnv.imports_acl2]
  decide +kernel

/-- The assignment giving every variable the value `NIL` is well-formed. -/
theorem wellFormed_nilAssignment : ∀ x : Symbol, WellFormed env ((fun _ => Value.nil) x) :=
  fun _ => wellFormed_nil env

/-- The four constants are well-formed, in every environment. -/
theorem wellFormed_evalConst (c : Const) : WellFormed env (evalConst c) := by
  cases c
  · exact trivial
  · exact trivial
  · exact wellFormed_nil env
  · exact env.canonical_commonLisp _

--------------------------------------------------------------------------------

/-!
## Preservation by the Built-in Functions

Each function gives a well-formed result on well-formed arguments.
Most give a well-formed result whatever their arguments,
because they return numbers, characters, strings, `T`, `NIL`,
or lists of these.
-/

section Preservation

variable {env}

/-- A list of characters is well-formed. -/
theorem wellFormed_listOfCharacters (codes : List UInt8) :
    WellFormed env (Builtin.listOfCharacters codes) := by
  induction codes with
  | nil => simp [Builtin.listOfCharacters]
  | cons c cs ih => simp [Builtin.listOfCharacters, ih]

/-- A list of canonical symbols is well-formed. -/
theorem wellFormed_listOfSymbols (syms : List Symbol)
    (h : ∀ sym ∈ syms, env.Canonical sym) :
    WellFormed env (Builtin.listOfSymbols syms) := by
  induction syms with
  | nil => simp [Builtin.listOfSymbols]
  | cons sym rest ih =>
    simp only [Builtin.listOfSymbols, wellFormed_cons, wellFormed_symbol]
    exact ⟨h sym List.mem_cons_self, ih (fun s hs => h s (List.mem_cons_of_mem _ hs))⟩

@[simp] theorem wellFormed_if (x y z : Value) (hy : WellFormed env y) (hz : WellFormed env z) :
    WellFormed env (Builtin.«if» x y z) := by
  unfold Builtin.«if»; split <;> assumption

@[simp] theorem wellFormed_car (x : Value) (hx : WellFormed env x) :
    WellFormed env (Builtin.car x) := by
  cases x <;> simp_all [Builtin.car]

@[simp] theorem wellFormed_cdr (x : Value) (hx : WellFormed env x) :
    WellFormed env (Builtin.cdr x) := by
  cases x <;> simp_all [Builtin.cdr]

theorem wellFormed_oLessThanFinite (x y : Value) :
    WellFormed env (Builtin.oLessThanFinite x y) := by
  cases y <;> simp [Builtin.oLessThanFinite, Builtin.lessThan]

/-- `O<` always returns `T` or `NIL`, so its result is well-formed. -/
theorem wellFormed_oLessThan (x y : Value) : WellFormed env (Builtin.oLessThan x y) := by
  induction x, y using Builtin.oLessThan.induct <;> rw [Builtin.oLessThan.eq_def] <;>
    simp_all [wellFormed_oLessThanFinite, Builtin.lessThan]

theorem wellFormed_fix (x : Value) : WellFormed env (Builtin.fix x) := by
  cases x <;> simp [Builtin.fix]

theorem wellFormed_coerce (x y : Value) : WellFormed env (Builtin.coerce x y) := by
  unfold Builtin.coerce
  split
  · split
    · exact wellFormed_listOfCharacters _
    · exact wellFormed_nil env
  · exact trivial

theorem wellFormed_characterListp (x : Value) :
    WellFormed env (Builtin.characterListp x) := by
  induction x with
  | cons a b _ ihb => cases a <;> simp [Builtin.characterListp, ihb]
  | _ => simp [Builtin.characterListp]

theorem wellFormed_makeCharacterList (x : Value) :
    WellFormed env (Builtin.makeCharacterList x) := by
  induction x with
  | cons a b _ ihb => cases a <;> simp [Builtin.makeCharacterList, ihb]
  | _ => simp [Builtin.makeCharacterList]

theorem wellFormed_symbolListp (x : Value) :
    WellFormed env (Builtin.symbolListp x) := by
  induction x with
  | cons a b _ ihb => cases a <;> simp [Builtin.symbolListp, ihb]
  | _ => simp [Builtin.symbolListp]

theorem wellFormed_noDuplicatespEqual (x : Value) :
    WellFormed env (Builtin.noDuplicatespEqual x) := by
  induction x with
  | cons a b _ ihb => unfold Builtin.noDuplicatespEqual; split <;> simp [ihb]
  | _ => simp [Builtin.noDuplicatespEqual]

theorem wellFormed_memberSymbolName (str l : Value) (hl : WellFormed env l) :
    WellFormed env (Builtin.memberSymbolName str l) := by
  induction l with
  | cons a b _ ihb =>
    unfold Builtin.memberSymbolName
    split
    · exact hl
    · exact ihb hl.2
  | _ => simp [Builtin.memberSymbolName]

theorem wellFormed_memberEqual (x l : Value) (hl : WellFormed env l) :
    WellFormed env (Builtin.memberEqual x l) := by
  induction l with
  | cons a b _ ihb =>
    unfold Builtin.memberEqual
    split
    · exact hl
    · exact ihb hl.2
  | _ => simp [Builtin.memberEqual]

theorem wellFormed_pkgWitness (hValid : env.Valid) (x : Value) :
    WellFormed env (Builtin.pkgWitness x) := by
  unfold Builtin.pkgWitness
  split
  · exact wellFormed_witness hValid (List.cons_ne_nil _ _)
  · exact wellFormed_witness_acl2 env

theorem wellFormed_pkgImports (hValid : env.Valid) (x : Value) :
    WellFormed env (Builtin.pkgImports env x) := by
  unfold Builtin.pkgImports
  split
  · exact wellFormed_listOfSymbols _ (hValid.importsOk _).1
  · exact wellFormed_nil env

theorem wellFormed_internInPackageOfSymbol (hValid : env.Valid) (x y : Value)
    (hy : WellFormed env y) :
    WellFormed env (Builtin.internInPackageOfSymbol env x y) := by
  unfold Builtin.internInPackageOfSymbol
  split
  · rename_i name sym
    split
    · -- An imported symbol: canonical by V1.
      rename_i imp hFind
      exact (hValid.importsOk sym.pack).1 imp (List.mem_of_find?_eq_some hFind)
    · -- A new symbol `P::name`: `P` is non-empty since `y` is well-formed,
      -- and no import of `P` has that name.
      rename_i hFind
      refine ⟨hy.1, ?_⟩
      intro hMem
      obtain ⟨imp, hImp, hName⟩ := List.mem_map.mp hMem
      have := List.find?_eq_none.mp hFind imp hImp
      simp [hName] at this
  · exact wellFormed_nil env

end Preservation

--------------------------------------------------------------------------------

/-!
## Preservation by the Dictionaries and by Evaluation
-/

/--
A dictionary preserves a well-formedness predicate
when each meaning it gives, applied to well-formed arguments
of the right number, gives a well-formed result.
-/
def DictionaryPreserves (wellFormed : Value → Prop) (dict : Dictionary) : Prop :=
  ∀ (f : Symbol) (args : List Value) (g : List Value → Value),
    dict f args.length = some g → (∀ v ∈ args, wellFormed v) → wellFormed (g args)

/-- A function on argument lists preserves well-formedness. -/
def ArgsPreserve (wellFormed : Value → Prop) (g : List Value → Value) : Prop :=
  ∀ args : List Value, (∀ v ∈ args, wellFormed v) → wellFormed (g args)

/-- A dictionary given by a table preserves well-formedness if each entry does. -/
theorem dictionaryPreserves_ofTable {wellFormed : Value → Prop}
    {table : List (Symbol × Nat × (List Value → Value))}
    (h : ∀ entry ∈ table, ArgsPreserve wellFormed entry.2.2) :
    DictionaryPreserves wellFormed (Dictionary.ofTable table) := by
  intro f args g hDict hArgs
  obtain ⟨entry, hFind, rfl⟩ := Option.map_eq_some_iff.mp hDict
  exact h entry (List.mem_of_find?_eq_some hFind) args hArgs

section Arguments

variable {env}

theorem wellFormed_getD {args : List Value} (h : ∀ v ∈ args, WellFormed env v) (i : Nat) :
    WellFormed env (args.getD i .nil) := by
  rw [List.getD_eq_getElem?_getD]
  cases hGet : args[i]? with
  | none => exact wellFormed_nil env
  | some v => exact h v (List.mem_of_getElem? hGet)

theorem argsPreserve_unary {g : Value → Value}
    (hg : ∀ x, WellFormed env x → WellFormed env (g x)) :
    ArgsPreserve (WellFormed env) (unary g) :=
  fun _ h => hg _ (wellFormed_getD h 0)

theorem argsPreserve_binary {g : Value → Value → Value}
    (hg : ∀ x y, WellFormed env x → WellFormed env y → WellFormed env (g x y)) :
    ArgsPreserve (WellFormed env) (binary g) :=
  fun _ h => hg _ _ (wellFormed_getD h 0) (wellFormed_getD h 1)

theorem argsPreserve_ternary {g : Value → Value → Value → Value}
    (hg : ∀ x y z, WellFormed env x → WellFormed env y → WellFormed env z →
      WellFormed env (g x y z)) :
    ArgsPreserve (WellFormed env) (ternary g) :=
  fun _ h => hg _ _ _ (wellFormed_getD h 0) (wellFormed_getD h 1) (wellFormed_getD h 2)

end Arguments

/-- In a valid environment, every entry of the built-in table preserves well-formedness. -/
theorem Builtin.table_preserves {env : PackageEnv} (hValid : env.Valid) :
    ∀ entry ∈ Builtin.table env, ArgsPreserve (WellFormed env) entry.2.2 := by
  simp only [Builtin.table, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- EQUAL, IF, NOT, IMPLIES.
  · exact argsPreserve_binary fun _ _ _ _ => wellFormed_ofBool env _
  · exact argsPreserve_ternary fun x y z _ hy hz => wellFormed_if x y z hy hz
  · exact argsPreserve_unary fun _ _ => wellFormed_ofBool env _
  · exact argsPreserve_binary fun _ _ _ _ => wellFormed_ofBool env _
  -- CONS, CAR, CDR, CONSP.
  · exact argsPreserve_binary fun _ _ hx hy => ⟨hx, hy⟩
  · exact argsPreserve_unary wellFormed_car
  · exact argsPreserve_unary wellFormed_cdr
  · exact argsPreserve_unary fun x _ => by cases x <;> simp [Builtin.consp]
  -- ACL2-NUMBERP, INTEGERP, <, BINARY-+, UNARY--, BINARY-*, UNARY-/, FIX.
  · exact argsPreserve_unary fun x _ => by cases x <;> simp [Builtin.acl2Numberp]
  · exact argsPreserve_unary fun x _ => by cases x <;> simp [Builtin.integerp]
  · exact argsPreserve_binary fun _ _ _ _ => by simp [Builtin.lessThan]
  · exact argsPreserve_binary fun _ _ _ _ => by simp [Builtin.binaryPlus]
  · exact argsPreserve_unary fun _ _ => by simp [Builtin.unaryMinus]
  · exact argsPreserve_binary fun _ _ _ _ => by simp [Builtin.binaryTimes]
  · exact argsPreserve_unary fun _ _ => by
      unfold Builtin.unarySlash; split; split <;> simp
  · exact argsPreserve_unary fun x _ => wellFormed_fix x
  -- RATIONALP, COMPLEX-RATIONALP, COMPLEX, REALPART, IMAGPART,
  -- NUMERATOR, DENOMINATOR.
  · exact argsPreserve_unary fun x _ => by cases x <;> simp [Builtin.rationalp]
  · exact argsPreserve_unary fun x _ => by cases x <;> simp [Builtin.complexRationalp]
  · exact argsPreserve_binary fun _ _ _ _ => by simp [Builtin.complex]
  · exact argsPreserve_unary fun x _ => by cases x <;> simp [Builtin.realpart]
  · exact argsPreserve_unary fun x _ => by cases x <;> simp [Builtin.imagpart]
  · exact argsPreserve_unary fun x _ => by
      cases x <;> simp only [Builtin.numerator] <;> (try split) <;> simp
  · exact argsPreserve_unary fun x _ => by
      cases x <;> simp only [Builtin.denominator] <;> (try split) <;> simp
  -- ATOM, CHARACTERP, STRINGP, CHAR-CODE, CODE-CHAR,
  -- CHARACTER-LISTP, MAKE-CHARACTER-LIST, COERCE.
  · exact argsPreserve_unary fun x _ => by cases x <;> simp [Builtin.atom]
  · exact argsPreserve_unary fun x _ => by cases x <;> simp [Builtin.characterp]
  · exact argsPreserve_unary fun x _ => by cases x <;> simp [Builtin.stringp]
  · exact argsPreserve_unary fun x _ => by cases x <;> simp [Builtin.charCode]
  · exact argsPreserve_unary fun x _ => by
      cases x <;> simp only [Builtin.codeChar] <;> (try split) <;> simp
  · exact argsPreserve_unary fun x _ => wellFormed_characterListp x
  · exact argsPreserve_unary fun x _ => wellFormed_makeCharacterList x
  · exact argsPreserve_binary fun x y _ _ => wellFormed_coerce x y
  -- NATP.
  · exact argsPreserve_unary fun x _ => by cases x <;> simp [Builtin.natp]
  -- SYMBOLP, SYMBOL-NAME, SYMBOL-PACKAGE-NAME, PKG-WITNESS, PKG-IMPORTS,
  -- INTERN-IN-PACKAGE-OF-SYMBOL.
  · exact argsPreserve_unary fun x _ => by cases x <;> simp [Builtin.symbolp]
  · exact argsPreserve_unary fun x _ => by cases x <;> simp [Builtin.symbolName]
  · exact argsPreserve_unary fun x _ => by cases x <;> simp [Builtin.symbolPackageName]
  · exact argsPreserve_unary fun x _ => wellFormed_pkgWitness hValid x
  · exact argsPreserve_unary fun x _ => wellFormed_pkgImports hValid x
  · exact argsPreserve_binary fun x y _ hy => wellFormed_internInPackageOfSymbol hValid x y hy
  -- MEMBER-SYMBOL-NAME, SYMBOL-LISTP, MEMBER-EQUAL, NO-DUPLICATESP-EQUAL.
  · exact argsPreserve_binary fun x y _ hy => wellFormed_memberSymbolName x y hy
  · exact argsPreserve_unary fun x _ => wellFormed_symbolListp x
  · exact argsPreserve_binary fun x y _ hy => wellFormed_memberEqual x y hy
  · exact argsPreserve_unary fun x _ => wellFormed_noDuplicatespEqual x
  -- IFF, BOOLEANP.
  · exact argsPreserve_binary fun _ _ _ _ => wellFormed_ofBool env _
  · exact argsPreserve_unary fun _ _ => wellFormed_ofBool env _
  -- POSP, LEN, LENGTH, INTEGER-ABS, ACL2-COUNT.
  · exact argsPreserve_unary fun x _ => by cases x <;> simp [Builtin.posp]
  · exact argsPreserve_unary fun _ _ => by simp [Builtin.len]
  · exact argsPreserve_unary fun x _ => by cases x <;> simp [Builtin.length, Builtin.len]
  · exact argsPreserve_unary fun x _ => by
      cases x <;> simp only [Builtin.integerAbs] <;> (try split) <;> simp
  · exact argsPreserve_unary fun _ _ => by simp [Builtin.acl2Count]
  -- O-FINP, O-FIRST-EXPT, O-FIRST-COEFF, O-RST, O<, O-P, BAD-ATOM, BAD-ATOM<=.
  · exact argsPreserve_unary fun x _ => by cases x <;> simp [Builtin.oFinp]
  · exact argsPreserve_unary fun x hx => by
      unfold Builtin.oFirstExpt; split <;> simp_all
  · exact argsPreserve_unary fun x hx => by
      unfold Builtin.oFirstCoeff; split <;> simp_all
  · exact argsPreserve_unary fun x hx => by
      unfold Builtin.oRst; split <;> simp_all
  · exact argsPreserve_binary fun x y _ _ => wellFormed_oLessThan x y
  · exact argsPreserve_unary fun x _ => by
      unfold Builtin.oP; split
      · split
        · split
          · exact wellFormed_oLessThan _ _
          · exact wellFormed_nil env
        · exact wellFormed_nil env
      · cases x <;> simp [Builtin.natp]
  · exact argsPreserve_unary fun _ _ => wellFormed_nil env
  · exact argsPreserve_binary fun _ _ _ _ => wellFormed_nil env

/-- In a valid environment, the built-in dictionary preserves well-formedness. -/
theorem Builtin.dictionary_preserves {env : PackageEnv} (hValid : env.Valid) :
    DictionaryPreserves (WellFormed env) (Builtin.dictionary env) :=
  dictionaryPreserves_ofTable (Builtin.table_preserves hValid)

/--
In a valid environment, with a world that preserves
well-formedness, function application preserves well-formedness:
the built-in functions, the book functions,
and the `NIL` default for functions with no meaning.
-/
theorem preservesWellFormed {env : PackageEnv} (hValid : env.Valid) {world : Dictionary}
    (hWorld : DictionaryPreserves (WellFormed env) world) :
    PreservesWellFormed (WellFormed env) env world := by
  intro f args hArgs
  unfold applyFunction
  split
  · rename_i g hBuiltin
    exact Builtin.dictionary_preserves hValid f args g hBuiltin hArgs
  · split
    · rename_i g hFound
      exact hWorld f args g hFound hArgs
    · exact wellFormed_nil env

/--
In a valid environment, with a world that preserves
well-formedness, evaluation under a well-formed assignment
gives a well-formed value (the contract of D14).
-/
theorem evalTerm_wellFormedIn {env : PackageEnv} (hValid : env.Valid) {world : Dictionary}
    (hWorld : DictionaryPreserves (WellFormed env) world) {a : Assignment}
    (hAssignment : ∀ x, WellFormed env (a x)) (t : ACL2.Logic.Term) :
    WellFormed env (evalTerm env world a t) :=
  evalTerm_wellFormed (WellFormed env) env world a (wellFormed_evalConst env)
    (preservesWellFormed hValid hWorld) hAssignment t

/-- The empty world preserves well-formedness. -/
theorem dictionaryPreserves_none (wellFormed : Value → Prop) :
    DictionaryPreserves wellFormed (fun _ _ => none) := by
  intro _ _ _ h
  cases h

--------------------------------------------------------------------------------

end ACL2.Model
