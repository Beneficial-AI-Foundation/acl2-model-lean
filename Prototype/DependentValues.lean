/-
Copyright (C) 2026 Beneficial AI Foundation
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
-/

--------------------------------------------------------------------------------

import ACL2Model

--------------------------------------------------------------------------------

/-!
# Prototype: ACL2 Values as a Dependent Type

In the current model, `Value` also contains symbols that do not exist in ACL2,
such as `ACL2::CAR`, and theorems carry a hypothesis that excludes them.
Here the type itself excludes them: `Value P` contains only
the values that exist when the packages are `P`.

This is an experiment, to decide whether to change the model (it is not part of it).
It covers the functions on symbols and packages, three axioms,
and one recursive function that is not built in.
It reuses the package tables of the model and what is proved about them.
-/

--------------------------------------------------------------------------------

namespace ACL2.Prototype

open ACL2.Logic
open ACL2.Model (PackageEnv asciiBytes witnessName)

--------------------------------------------------------------------------------

/-!
## Packages, Symbols and Values
-/

/-- A package table together with the proof that it is valid. -/
structure Packages where
  table : PackageEnv
  valid : table.Valid

/-- Only the built-in packages. -/
def Packages.builtin : Packages :=
  ⟨.empty, PackageEnv.empty_valid⟩

/-- The symbols that exist when the packages are `P`. -/
structure Sym (P : Packages) where
  sym : Symbol
  canonical : P.table.Canonical sym
deriving DecidableEq

/-- The ACL2 values that exist when the packages are `P`. -/
inductive Value (P : Packages) where
  | number (realPart : Rat) (imagPart : Rat)
  | character (code : UInt8)
  | string (chars : List UInt8)
  | symbol (sym : Sym P)
  | cons (car : Value P) (cdr : Value P)
deriving DecidableEq

variable {P : Packages}

theorem Sym.ext_sym {s t : Sym P} (h : s.sym = t.sym) : s = t := by
  cases s; cases t; cases h; rfl

/-- A symbol of the `COMMON-LISP` package exists for all packages. -/
def Sym.lisp (name : String) : Sym P :=
  ⟨⟨asciiBytes "COMMON-LISP", asciiBytes name⟩, P.table.canonical_commonLisp _⟩

/-- The symbol named `ACL2-PKG-WITNESS` in a package. -/
def Sym.witness (pack : List UInt8) (h : pack ≠ []) : Sym P :=
  ⟨⟨pack, witnessName⟩, h, (P.valid.importsOk pack).2.2⟩

/-- The symbols that a package imports. -/
def Packages.imports (P : Packages) (pack : List UInt8) : List (Sym P) :=
  (P.table.imports pack).pmap Sym.mk (P.valid.importsOk pack).1

/-- A symbol is not imported into its own package. -/
theorem Sym.name_ne_of_mem_imports (s : Sym P) {imp : Sym P}
    (h : imp ∈ P.imports s.sym.pack) : imp.sym.name ≠ s.sym.name := by
  obtain ⟨s', hs', rfl⟩ := List.mem_pmap.mp h
  intro hName
  exact s.canonical.2 (List.mem_map.mpr ⟨s', hs', hName⟩)

/-!
Writing a symbol of the `ACL2` package in Lean needs a proof
that its name is not one of the 973 names that `ACL2` imports.
Kestrel writes these names as strings, and converting them to bytes
for each check takes about 9 seconds.
So we convert them once, and check against the result.
-/

open Lean Elab Term in
/-- The names imported into `ACL2`, computed when this file is compiled. -/
elab "importedNames%" : term =>
  return toExpr (commonLispSymbolsFromMainLispPackage.map fun s => s.name.map UInt8.toNat)

set_option maxRecDepth 100000 in
def importedNames : List (List Nat) := importedNames%

set_option maxRecDepth 100000 in
/-- The computed names are the right ones. -/
theorem importedNames_eq :
    commonLispSymbolsFromMainLispPackage.map (fun s => s.name.map UInt8.toNat) = importedNames := by
  decide +kernel

/-- A symbol of the `ACL2` package whose name is not imported exists for all packages. -/
def Sym.acl2 (name : String)
    (h : (asciiBytes name).map UInt8.toNat ∉ importedNames := by decide +kernel) : Sym P :=
  ⟨⟨asciiBytes "ACL2", asciiBytes name⟩, by
    refine ⟨by show asciiBytes "ACL2" ≠ []; decide, ?_⟩
    intro hMem
    obtain ⟨s, hs, hName⟩ := List.mem_map.mp hMem
    simp only at hName
    exact h (importedNames_eq ▸ List.mem_map.mpr ⟨s, hs, by rw [hName]⟩)⟩

def Value.nil : Value P := .symbol (.lisp "NIL")
def Value.t : Value P := .symbol (.lisp "T")
def Value.ofBool (b : Bool) : Value P := if b then .t else .nil

/-- Every value other than `NIL` counts as true. -/
def Value.IsNonNil (v : Value P) : Prop := v ≠ .nil

--------------------------------------------------------------------------------

/-!
## Built-in Functions

All but the functions on symbols are the definitions of the model, word for word.
-/

namespace Builtin

def equal (x y : Value P) : Value P := .ofBool (x = y)

def «if» (x y z : Value P) : Value P := if x = .nil then z else y

def not (p : Value P) : Value P := .ofBool (p = .nil)

def implies (p q : Value P) : Value P := .ofBool (p = .nil ∨ q ≠ .nil)

def cons (x y : Value P) : Value P := .cons x y

def car (x : Value P) : Value P :=
  match x with
  | .cons a _ => a
  | _ => .nil

def integerp (x : Value P) : Value P :=
  match x with
  | .number re im => .ofBool (im = 0 ∧ re.den = 1)
  | _ => .nil

def numberParts (x : Value P) : Rat × Rat :=
  match x with
  | .number re im => (re, im)
  | _ => (0, 0)

def lessThan (x y : Value P) : Value P :=
  let (xRe, xIm) := numberParts x
  let (yRe, yIm) := numberParts y
  .ofBool (xRe < yRe ∨ (xRe = yRe ∧ xIm < yIm))

def binaryPlus (x y : Value P) : Value P :=
  let (xRe, xIm) := numberParts x
  let (yRe, yIm) := numberParts y
  .number (xRe + yRe) (xIm + yIm)

def unaryMinus (x : Value P) : Value P :=
  let (re, im) := numberParts x
  .number (-re) (-im)

def stringp (x : Value P) : Value P :=
  match x with
  | .string _ => .t
  | _ => .nil

def symbolp (x : Value P) : Value P :=
  match x with
  | .symbol _ => .t
  | _ => .nil

def symbolName (x : Value P) : Value P :=
  match x with
  | .symbol s => .string s.sym.name
  | _ => .string []

def symbolPackageName (x : Value P) : Value P :=
  match x with
  | .symbol s => .string s.sym.pack
  | _ => .string []

/-- Both results are symbols that exist: this is now part of the definition. -/
def pkgWitness (x : Value P) : Value P :=
  match x with
  | .string (b :: bs) => .symbol (.witness (b :: bs) (List.cons_ne_nil _ _))
  | _ => .symbol (.witness (asciiBytes "ACL2") (by decide))

def listOfSymbols (syms : List (Sym P)) : Value P :=
  match syms with
  | [] => .nil
  | s :: rest => .cons (.symbol s) (listOfSymbols rest)

def pkgImports (x : Value P) : Value P :=
  match x with
  | .string pack => listOfSymbols (P.imports pack)
  | _ => .nil

/--
The symbol with the given name, seen from the package of `s`:
the imported symbol with that name if there is one, otherwise a symbol of the package itself.
-/
def intern (name : List UInt8) (s : Sym P) : Sym P :=
  match h : (P.imports s.sym.pack).find? (fun imp => imp.sym.name = name) with
  | some imp => imp
  | none => ⟨⟨s.sym.pack, name⟩, s.canonical.1, by
      intro hMem
      obtain ⟨imp, hImp, hName⟩ := List.mem_map.mp hMem
      have := List.find?_eq_none.mp h
        ⟨imp, (P.valid.importsOk _).1 imp hImp⟩ (List.mem_pmap.mpr ⟨imp, hImp, rfl⟩)
      simp_all⟩

def internInPackageOfSymbol (x y : Value P) : Value P :=
  match x, y with
  | .string name, .symbol s => .symbol (intern name s)
  | _, _ => .nil

def memberSymbolName (str l : Value P) : Value P :=
  match l with
  | .cons x rest => if str = symbolName x then l else memberSymbolName str rest
  | _ => .nil

end Builtin

--------------------------------------------------------------------------------

/-!
## Evaluation and Truth

There is no condition on the values of the variables.
-/

/-- The meanings of function symbols. They can only return values that exist. -/
abbrev Dictionary (P : Packages) := Symbol → Nat → Option (List (Value P) → Value P)

abbrev Assignment (P : Packages) := Symbol → Value P

def unary (g : Value P → Value P) (args : List (Value P)) : Value P :=
  g (args.getD 0 .nil)

def binary (g : Value P → Value P → Value P) (args : List (Value P)) : Value P :=
  g (args.getD 0 .nil) (args.getD 1 .nil)

def ternary (g : Value P → Value P → Value P → Value P) (args : List (Value P)) : Value P :=
  g (args.getD 0 .nil) (args.getD 1 .nil) (args.getD 2 .nil)

def Builtin.table : List (Symbol × Nat × (List (Value P) → Value P)) :=
  [(lispSym "EQUAL",        2, binary Builtin.equal),
   (lispSym "IF",           3, ternary Builtin.«if»),
   (lispSym "NOT",          1, unary Builtin.not),
   (acl2Sym "IMPLIES",      2, binary Builtin.implies),
   (lispSym "CONS",         2, binary Builtin.cons),
   (lispSym "CAR",          1, unary Builtin.car),
   (lispSym "INTEGERP",     1, unary Builtin.integerp),
   (lispSym "<",            2, binary Builtin.lessThan),
   (acl2Sym "BINARY-+",     2, binary Builtin.binaryPlus),
   (acl2Sym "UNARY--",      1, unary Builtin.unaryMinus),
   (lispSym "STRINGP",      1, unary Builtin.stringp),
   (lispSym "SYMBOLP",      1, unary Builtin.symbolp),
   (lispSym "SYMBOL-NAME",  1, unary Builtin.symbolName),
   (acl2Sym "SYMBOL-PACKAGE-NAME", 1, unary Builtin.symbolPackageName),
   (acl2Sym "PKG-WITNESS",  1, unary Builtin.pkgWitness),
   (acl2Sym "PKG-IMPORTS",  1, unary Builtin.pkgImports),
   (acl2Sym "INTERN-IN-PACKAGE-OF-SYMBOL", 2, binary Builtin.internInPackageOfSymbol),
   (acl2Sym "MEMBER-SYMBOL-NAME", 2, binary Builtin.memberSymbolName)]

def applyFunction (world : Dictionary P) (f : Symbol) (args : List (Value P)) : Value P :=
  match (Builtin.table.find? (fun entry => entry.1 = f ∧ entry.2.1 = args.length)) with
  | some entry => entry.2.2 args
  | none =>
    match world f args.length with
    | some g => g args
    | none => .nil

def evalConst (c : Const) : Value P :=
  match c with
  | .zero => .number 0 0
  | .one => .number 1 0
  | .nil => .nil
  | .string => .symbol (.lisp "STRING")

mutual

def evalTerm (world : Dictionary P) (a : Assignment P) (t : Term) : Value P :=
  match t with
  | .var x => a x
  | .const c => evalConst c
  | .call f args => applyFunction world f (evalTerms world a args)

def evalTerms (world : Dictionary P) (a : Assignment P) (ts : List Term) : List (Value P) :=
  match ts with
  | [] => []
  | t :: ts => evalTerm world a t :: evalTerms world a ts

end

def Holds (world : Dictionary P) (a : Assignment P) (φ : Formula) : Prop :=
  match φ with
  | .eq lhs rhs => evalTerm world a lhs = evalTerm world a rhs
  | .not arg => ¬ Holds world a arg
  | .or arg1 arg2 => Holds world a arg1 ∨ Holds world a arg2

/-- A formula is true when it holds for all values of its variables. -/
def TrueInModel (world : Dictionary P) (φ : Formula) : Prop :=
  ∀ a : Assignment P, Holds world a φ

--------------------------------------------------------------------------------

/-!
## Lemmas
-/

theorem Value.t_ne_nil : (Value.t : Value P) ≠ .nil := by
  intro h
  injection h with h
  have hName : asciiBytes "T" = asciiBytes "NIL" := congrArg (fun s => s.sym.name) h
  exact absurd hName (by decide)

@[simp] theorem Value.isNonNil_ofBool (b : Bool) :
    (Value.ofBool b : Value P).IsNonNil ↔ b = true := by
  cases b <;> simp [Value.ofBool, Value.IsNonNil, Value.t_ne_nil]

@[simp] theorem Value.isNonNil_t : (Value.t : Value P).IsNonNil := Value.t_ne_nil

@[simp] theorem Value.not_isNonNil_nil : ¬ (Value.nil : Value P).IsNonNil := fun h => h rfl

@[simp] theorem Value.isNonNil_equal (x y : Value P) :
    (Builtin.equal x y).IsNonNil ↔ x = y := by
  simp [Builtin.equal]

@[simp] theorem Value.isNonNil_if (c x y : Value P) :
    (Builtin.«if» c x y).IsNonNil
      ↔ (c.IsNonNil ∧ x.IsNonNil) ∨ (¬ c.IsNonNil ∧ y.IsNonNil) := by
  by_cases h : c = Value.nil <;> simp [Builtin.«if», Value.IsNonNil, h]

@[simp] theorem Value.isNonNil_implies (p q : Value P) :
    (Builtin.implies p q).IsNonNil ↔ (p.IsNonNil → q.IsNonNil) := by
  rw [Builtin.implies, Value.isNonNil_ofBool, decide_eq_true_eq]
  by_cases hp : p = Value.nil <;> simp [Value.IsNonNil, hp]

theorem holds_neq_constNil (world : Dictionary P) (a : Assignment P) (t : Term) :
    Holds world a (.neq t constNil) ↔ (evalTerm world a t).IsNonNil := by
  simp [Formula.neq, Holds, constNil, evalTerm, evalConst, Value.IsNonNil]

section Calls

variable (world : Dictionary P) (a : Assignment P) (t t1 t2 t3 : Term)

theorem evalTerm_callImplies : evalTerm world a (callImplies t1 t2)
    = Builtin.implies (evalTerm world a t1) (evalTerm world a t2) := rfl
theorem evalTerm_callIf : evalTerm world a (callIf t1 t2 t3)
    = Builtin.«if» (evalTerm world a t1) (evalTerm world a t2) (evalTerm world a t3) := rfl
theorem evalTerm_callEqual : evalTerm world a (callEqual t1 t2)
    = Builtin.equal (evalTerm world a t1) (evalTerm world a t2) := rfl
theorem evalTerm_callCons : evalTerm world a (callCons t1 t2)
    = Builtin.cons (evalTerm world a t1) (evalTerm world a t2) := rfl
theorem evalTerm_callCar : evalTerm world a (callCar t)
    = Builtin.car (evalTerm world a t) := rfl
theorem evalTerm_callStringp : evalTerm world a (callStringp t)
    = Builtin.stringp (evalTerm world a t) := rfl
theorem evalTerm_callSymbolp : evalTerm world a (callSymbolp t)
    = Builtin.symbolp (evalTerm world a t) := rfl
theorem evalTerm_callSymbolName : evalTerm world a (callSymbolName t)
    = Builtin.symbolName (evalTerm world a t) := rfl
theorem evalTerm_callSymbolPackageName : evalTerm world a (callSymbolPackageName t)
    = Builtin.symbolPackageName (evalTerm world a t) := rfl
theorem evalTerm_callPkgImports : evalTerm world a (callPkgImports t)
    = Builtin.pkgImports (evalTerm world a t) := rfl
theorem evalTerm_callMemberSymbolName : evalTerm world a (callMemberSymbolName t1 t2)
    = Builtin.memberSymbolName (evalTerm world a t1) (evalTerm world a t2) := rfl
theorem evalTerm_callInternInPackageOfSymbol :
    evalTerm world a (callInternInPackageOfSymbol t1 t2)
    = Builtin.internInPackageOfSymbol (evalTerm world a t1) (evalTerm world a t2) := rfl
theorem evalTerm_constNil : evalTerm world a constNil = .nil := rfl

end Calls

/-- `INTERN` finds an imported symbol. -/
theorem Builtin.intern_of_some {name : List UInt8} {s imp : Sym P}
    (h : (P.imports s.sym.pack).find? (fun i => i.sym.name = name) = some imp) :
    Builtin.intern name s = imp := by
  unfold Builtin.intern
  split <;> simp_all

/-- Interning the name of a symbol, seen from its own package, gives the symbol. -/
theorem Builtin.intern_name {s t : Sym P} (h : s.sym.pack = t.sym.pack) :
    Builtin.intern s.sym.name t = s := by
  unfold Builtin.intern
  split
  · rename_i imp hFind
    have hMem := List.mem_of_find?_eq_some hFind
    rw [← h] at hMem
    exact absurd (by simpa using List.find?_some hFind) (s.name_ne_of_mem_imports hMem)
  · exact Sym.ext_sym (by simp [← h])

theorem Builtin.memberSymbolName_of_none {name : List UInt8} {syms : List (Sym P)}
    (h : syms.find? (fun i => i.sym.name = name) = none) :
    Builtin.memberSymbolName (.string name) (Builtin.listOfSymbols syms) = .nil := by
  induction syms with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.find?_cons] at h
    split at h
    · cases h
    · rename_i hs
      have hs : name ≠ s.sym.name := fun e => by simp [e] at hs
      simp [Builtin.listOfSymbols, Builtin.memberSymbolName, Builtin.symbolName, hs, ih h]

theorem Builtin.memberSymbolName_of_some {name : List UInt8} {syms : List (Sym P)} {imp : Sym P}
    (h : syms.find? (fun i => i.sym.name = name) = some imp) :
    ∃ rest, Builtin.memberSymbolName (.string name) (Builtin.listOfSymbols syms)
      = .cons (.symbol imp) rest := by
  induction syms with
  | nil => simp at h
  | cons s ss ih =>
    by_cases hs : s.sym.name = name
    · simp only [List.find?_cons, hs, decide_true, Option.some.injEq] at h
      subst h
      exact ⟨Builtin.listOfSymbols ss, by
        simp [Builtin.listOfSymbols, Builtin.memberSymbolName, Builtin.symbolName, hs]⟩
    · simp only [List.find?_cons, hs, decide_false] at h
      obtain ⟨rest, hRest⟩ := ih h
      exact ⟨rest, by
        simp [Builtin.listOfSymbols, Builtin.memberSymbolName, Builtin.symbolName,
          Ne.symm hs, hRest]⟩

--------------------------------------------------------------------------------

/-!
## Three Axioms

An easy one, and the two that contradict each other on `ACL2::CAR`
when it is allowed as a value.
-/

section Axioms

variable (world : Dictionary P)

theorem trueInModel_axiomCarCons :
    TrueInModel world (.neq axiomCarCons constNil) := by
  intro a
  rw [holds_neq_constNil, axiomCarCons, evalTerm_callEqual, Value.isNonNil_equal]
  rfl

/-- In the model, this proof needs the well-formedness of `x`. -/
theorem trueInModel_axiomInternInPackageOfSymbolSymbolName :
    TrueInModel world (.neq axiomInternInPackageOfSymbolSymbolName constNil) := by
  intro a
  rw [holds_neq_constNil]
  simp only [axiomInternInPackageOfSymbolSymbolName, Term.and, evalTerm_callImplies,
    evalTerm_callIf, evalTerm_callSymbolp, evalTerm_callSymbolPackageName, evalTerm_callEqual,
    evalTerm_callInternInPackageOfSymbol, evalTerm_callSymbolName, evalTerm_constNil,
    Value.isNonNil_implies, Value.isNonNil_if, Value.isNonNil_equal]
  generalize evalTerm world a varX = x
  generalize evalTerm world a varY = y
  intro hHyp
  cases x with
  | symbol sx =>
    cases y with
    | symbol sy =>
      simp [Builtin.symbolp, Builtin.symbolPackageName] at hHyp
      exact congrArg Value.symbol (Builtin.intern_name hHyp)
    | _ =>
      simp [Builtin.symbolp, Builtin.symbolPackageName] at hHyp
      exact absurd hHyp sx.canonical.1
  | _ => simp [Builtin.symbolp] at hHyp

theorem trueInModel_axiomInternInPackageOfSymbolIsIdentity :
    TrueInModel world (.neq axiomInternInPackageOfSymbolIsIdentity constNil) := by
  intro a
  rw [holds_neq_constNil]
  simp only [axiomInternInPackageOfSymbolIsIdentity, Term.and, evalTerm_callImplies,
    evalTerm_callIf, evalTerm_callStringp, evalTerm_callSymbolp, evalTerm_callMemberSymbolName,
    evalTerm_callPkgImports, evalTerm_callSymbolPackageName, evalTerm_callEqual,
    evalTerm_callCar, evalTerm_callInternInPackageOfSymbol, evalTerm_constNil,
    Value.isNonNil_implies, Value.isNonNil_if, Value.isNonNil_equal]
  generalize evalTerm world a varX = x
  generalize evalTerm world a varY = y
  intro hHyp
  cases x with
  | string name =>
    cases y with
    | symbol s =>
      cases hFind : (P.imports s.sym.pack).find? (fun i => i.sym.name = name) with
      | none =>
        simp [Builtin.stringp, Builtin.symbolp, Builtin.symbolPackageName, Builtin.pkgImports,
          Builtin.memberSymbolName_of_none hFind] at hHyp
      | some imp =>
        obtain ⟨rest, hMember⟩ := Builtin.memberSymbolName_of_some hFind
        simp [Builtin.internInPackageOfSymbol, Builtin.intern_of_some hFind,
          Builtin.symbolPackageName, Builtin.pkgImports, hMember, Builtin.car]
    | _ => simp [Builtin.stringp, Builtin.symbolp] at hHyp
  | _ => simp [Builtin.stringp] at hHyp

end Axioms

--------------------------------------------------------------------------------

/-!
## A Recursive Function That Is Not Built In

`MAKE-LIST-AC`, as in `ACL2Model/Examples/Pilot.lean`.
There is nothing to prove about well-formedness.
-/

def zp (x : Value P) : Value P :=
  if Builtin.integerp x = .nil then .t
  else Builtin.not (Builtin.lessThan (.number 0 0) x)

def natMeasure (n : Value P) : Nat :=
  match n with
  | .number re im => if im = 0 then re.num.toNat else 0
  | _ => 0

theorem natMeasure_decreases (n : Value P) (h : zp n = .nil) :
    natMeasure (Builtin.binaryPlus (.number (-1) 0) n) < natMeasure n := by
  cases n with
  | number re im =>
    by_cases hInt : im = 0 ∧ re.den = 1
    · obtain ⟨rfl, hDen⟩ := hInt
      have hPos : 0 < re := by
        by_contra hNot
        simp [zp, Builtin.integerp, Builtin.lessThan, Builtin.numberParts, Builtin.not,
          hDen, hNot, Value.ofBool, Value.t_ne_nil] at h
      have hRe : re = (re.num : Rat) := (Rat.ext rfl hDen.symm : (re.num : Rat) = re).symm
      have hNum : 0 < re.num := Rat.num_pos.mpr hPos
      have hMinus : (-1 + re) = ((re.num - 1 : Int) : Rat) := by
        conv_lhs => rw [hRe]
        push_cast
        ring
      simp only [Builtin.binaryPlus, Builtin.numberParts, natMeasure, hMinus, Rat.num_intCast]
      simp
      omega
    · simp [zp, Builtin.integerp, hInt, Value.ofBool, Value.t_ne_nil] at h
  | _ => simp [zp, Builtin.integerp, Value.t_ne_nil] at h

def makeListAc (n val ac : Value P) : Value P :=
  if h : zp n = .nil then
    makeListAc (Builtin.binaryPlus (.number (-1) 0) n) val (.cons val ac)
  else ac
termination_by natMeasure n
decreasing_by exact natMeasure_decreases n h

def pilotWorld : Dictionary P := fun f arity =>
  if f = acl2Sym "ZP" ∧ arity = 1 then some (unary zp)
  else if f = acl2Sym "MAKE-LIST-AC" ∧ arity = 3 then some (ternary makeListAc)
  else none

/-- The definition of `MAKE-LIST-AC`, in Kestrel's syntax, is true. -/
theorem trueInModel_makeListAcDef :
    TrueInModel (P := P) pilotWorld ACL2.Model.Pilot.makeListAcDef := by
  intro a
  have hMinus : evalTerm (P := P) pilotWorld a (Term.int (-1)) = .number (-1) 0 := by
    rfl
  show makeListAc (a _) (a _) (a _)
    = Builtin.«if» (zp (a _)) (a _)
        (makeListAc (Builtin.binaryPlus (evalTerm pilotWorld a (Term.int (-1))) (a _)) (a _)
          (Builtin.cons (a _) (a _)))
  rw [hMinus]
  conv_lhs => rw [makeListAc]
  by_cases h : zp (a (acl2Sym "N")) = .nil <;> simp_all [Builtin.«if», Builtin.cons]

--------------------------------------------------------------------------------

/-!
## Checks
-/

section Checks

/-- A symbol written in Lean: Lean checks by computation that it exists. -/
def foo : Sym P := .acl2 "FOO"

-- `CAR` is imported, so `Sym.acl2 "CAR"` is refused.
example : (asciiBytes "CAR").map UInt8.toNat ∈ importedNames := by decide +kernel

/-- `ACL2::CAR` does not exist, whatever the packages are. -/
example : ¬ ∃ s : Sym P, s.sym = acl2Sym "CAR" := by
  rintro ⟨s, h⟩
  have hWellFormed : ACL2.Model.WellFormed P.table (.symbol (acl2Sym "CAR")) := h ▸ s.canonical
  exact ACL2.Model.not_wellFormed_acl2Car _ hWellFormed

private abbrev V := Value .builtin

-- `CAR`, seen from the `ACL2` package, is `COMMON-LISP::CAR`.
#guard Builtin.internInPackageOfSymbol (.string (asciiBytes "CAR")) (.symbol foo)
  == (.symbol (.lisp "CAR") : V)
-- `FOO`, seen from the `ACL2` package, is `ACL2::FOO`.
#guard Builtin.internInPackageOfSymbol (.string (asciiBytes "FOO")) (.symbol foo)
  == (.symbol foo : V)
#guard makeListAc (.number 3 0) (.symbol foo) .nil
  == (.cons (.symbol foo) (.cons (.symbol foo) (.cons (.symbol foo) .nil)) : V)

end Checks

end ACL2.Prototype
