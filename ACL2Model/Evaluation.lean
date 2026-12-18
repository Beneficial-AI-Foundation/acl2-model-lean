/-
Copyright (C) 2026 Beneficial AI Foundation
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
-/

--------------------------------------------------------------------------------

import ACL2Model.Builtin
import ACL2Model.Packages

--------------------------------------------------------------------------------

/-!
# Evaluation of Terms in the Model

We define how a term of the logic [PDL:4] evaluates to a value,
given values for its variables (an assignment)
and meanings for its function symbols (a dictionary).

Function symbols are looked up by symbol and arity,
because the logic treats the same symbol at different arities
as different functions (see the module documentation in `Syntax.lean`).
The built-in functions have fixed meanings,
which may depend on the package environment (see `Packages.lean`);
the meanings of other functions (e.g. those defined in books)
are a parameter of evaluation;
a function with no meaning yet returns `NIL`.

We prove that evaluating a substituted term
is evaluating the original term with the substituted values,
and that evaluation preserves any well-formedness predicate on values
that the constants, the assignment, and the functions preserve.
-/

--------------------------------------------------------------------------------

namespace ACL2.Model

open ACL2.Logic (Symbol Const Term Subst lispSym acl2Sym)

--------------------------------------------------------------------------------

/-!
## Dictionaries
-/

/--
A dictionary: the meaning of each function symbol at each arity, if any.

`dict f n` is the function that `f` denotes when applied to `n` arguments,
or `none` if `f` has no meaning at arity `n`.
The function receives the list of argument values,
which, when called by `applyFunction`, always has length `n`.
-/
abbrev Dictionary := Symbol → Nat → Option (List Value → Value)

/-- A unary function on values, as a function on argument lists. -/
def unary (g : Value → Value) (args : List Value) : Value :=
  g (args.getD 0 .nil)

/-- A binary function on values, as a function on argument lists. -/
def binary (g : Value → Value → Value) (args : List Value) : Value :=
  g (args.getD 0 .nil) (args.getD 1 .nil)

/-- A ternary function on values, as a function on argument lists. -/
def ternary (g : Value → Value → Value → Value) (args : List Value) : Value :=
  g (args.getD 0 .nil) (args.getD 1 .nil) (args.getD 2 .nil)

/--
The dictionary given by a table of `(symbol, arity, meaning)` entries. If two entries
have the same symbol and arity, the first one counts.
-/
def Dictionary.ofTable (table : List (Symbol × Nat × (List Value → Value))) : Dictionary :=
  fun f n => (table.find? (fun entry => entry.1 = f ∧ entry.2.1 = n)).map (fun entry => entry.2.2)

/--
The built-in functions defined so far, with their symbols and arities.

The symbols are the ones in the `call...` abbreviations in `ACL2.Logic`;
the `evalTerm_call...` theorems below check that they match.

The table takes the package environment as a parameter,
which `INTERN-IN-PACKAGE-OF-SYMBOL` and `PKG-IMPORTS` read (D27).
-/
def Builtin.table (env : PackageEnv) : List (Symbol × Nat × (List Value → Value)) :=
  [(lispSym "EQUAL",        2, binary Builtin.equal),
   (lispSym "IF",           3, ternary Builtin.«if»),
   (lispSym "NOT",          1, unary Builtin.not),
   (acl2Sym "IMPLIES",      2, binary Builtin.implies),
   (lispSym "CONS",         2, binary Builtin.cons),
   (lispSym "CAR",          1, unary Builtin.car),
   (lispSym "CDR",          1, unary Builtin.cdr),
   (lispSym "CONSP",        1, unary Builtin.consp),
   (acl2Sym "ACL2-NUMBERP", 1, unary Builtin.acl2Numberp),
   (lispSym "INTEGERP",     1, unary Builtin.integerp),
   (lispSym "<",            2, binary Builtin.lessThan),
   (acl2Sym "BINARY-+",     2, binary Builtin.binaryPlus),
   (acl2Sym "UNARY--",      1, unary Builtin.unaryMinus),
   (acl2Sym "BINARY-*",     2, binary Builtin.binaryTimes),
   (acl2Sym "UNARY-/",      1, unary Builtin.unarySlash),
   (acl2Sym "FIX",          1, unary Builtin.fix),
   (lispSym "RATIONALP",    1, unary Builtin.rationalp),
   (acl2Sym "COMPLEX-RATIONALP", 1, unary Builtin.complexRationalp),
   (lispSym "COMPLEX",      2, binary Builtin.complex),
   (lispSym "REALPART",     1, unary Builtin.realpart),
   (lispSym "IMAGPART",     1, unary Builtin.imagpart),
   (lispSym "NUMERATOR",    1, unary Builtin.numerator),
   (lispSym "DENOMINATOR",  1, unary Builtin.denominator),
   (lispSym "ATOM",         1, unary Builtin.atom),
   (lispSym "CHARACTERP",   1, unary Builtin.characterp),
   (lispSym "STRINGP",      1, unary Builtin.stringp),
   (lispSym "CHAR-CODE",    1, unary Builtin.charCode),
   (acl2Sym "CODE-CHAR",    1, unary Builtin.codeChar),
   (acl2Sym "CHARACTER-LISTP", 1, unary Builtin.characterListp),
   (acl2Sym "MAKE-CHARACTER-LIST", 1, unary Builtin.makeCharacterList),
   (acl2Sym "COERCE",       2, binary Builtin.coerce),
   (acl2Sym "NATP",         1, unary Builtin.natp),
   (lispSym "SYMBOLP",      1, unary Builtin.symbolp),
   (lispSym "SYMBOL-NAME",  1, unary Builtin.symbolName),
   (acl2Sym "SYMBOL-PACKAGE-NAME", 1, unary Builtin.symbolPackageName),
   (acl2Sym "PKG-WITNESS",  1, unary Builtin.pkgWitness),
   (acl2Sym "PKG-IMPORTS",  1, unary (Builtin.pkgImports env)),
   (acl2Sym "INTERN-IN-PACKAGE-OF-SYMBOL", 2,
    binary (Builtin.internInPackageOfSymbol env)),
   (acl2Sym "MEMBER-SYMBOL-NAME", 2, binary Builtin.memberSymbolName),
   (acl2Sym "SYMBOL-LISTP", 1, unary Builtin.symbolListp),
   (acl2Sym "MEMBER-EQUAL", 2, binary Builtin.memberEqual),
   (acl2Sym "NO-DUPLICATESP-EQUAL", 1, unary Builtin.noDuplicatespEqual),
   (acl2Sym "IFF",          2, binary Builtin.iff),
   (acl2Sym "BOOLEANP",     1, unary Builtin.booleanp),
   (acl2Sym "POSP",         1, unary Builtin.posp),
   (acl2Sym "LEN",          1, unary Builtin.len),
   (lispSym "LENGTH",       1, unary Builtin.length),
   (acl2Sym "INTEGER-ABS",  1, unary Builtin.integerAbs),
   (acl2Sym "ACL2-COUNT",   1, unary Builtin.acl2Count),
   (acl2Sym "O-FINP",       1, unary Builtin.oFinp),
   (acl2Sym "O-FIRST-EXPT", 1, unary Builtin.oFirstExpt),
   (acl2Sym "O-FIRST-COEFF", 1, unary Builtin.oFirstCoeff),
   (acl2Sym "O-RST",        1, unary Builtin.oRst),
   (acl2Sym "O<",           2, binary Builtin.oLessThan),
   (acl2Sym "O-P",          1, unary Builtin.oP),
   (acl2Sym "BAD-ATOM",     1, unary Builtin.badAtom),
   (acl2Sym "BAD-ATOM<=",   2, binary Builtin.badAtomLeq)]

/-- The dictionary of the built-in functions. -/
def Builtin.dictionary (env : PackageEnv) : Dictionary :=
  Dictionary.ofTable (Builtin.table env)

/--
Apply the function symbol `f` to the argument values `args`.

The built-in dictionary is consulted first,
so built-in functions keep their fixed meanings;
then the dictionary `world` of the other functions;
a function with no meaning in either returns `NIL`.
-/
def applyFunction
    (env : PackageEnv) (world : Dictionary) (f : Symbol) (args : List Value) : Value :=
  match Builtin.dictionary env f args.length with
  | some g => g args
  | none =>
    match world f args.length with
    | some g => g args
    | none => .nil

--------------------------------------------------------------------------------

/-!
## Evaluation
-/

/-- An assignment of values to variables. -/
abbrev Assignment := Symbol → Value

/--
The values of the constants [PDL:4] [PDL:T2].

`string` is the symbol `COMMON-LISP::STRING`,
as `ACL2.Logic.axiomStringSymbol` requires.
-/
def evalConst (c : Const) : Value :=
  match c with
  | .zero => .number 0 0
  | .one => .number 1 0
  | .nil => .nil
  | .string => .symbol (lispSym "STRING")

mutual

/-- The value of a term, given a dictionary and an assignment. -/
def evalTerm (env : PackageEnv) (world : Dictionary) (a : Assignment) (t : Term) : Value :=
  match t with
  | .var x => a x
  | .const c => evalConst c
  | .call f args => applyFunction env world f (evalTerms env world a args)

/-- The values of a list of terms. -/
def evalTerms (env : PackageEnv) (world : Dictionary) (a : Assignment) (ts : List Term)
    : List Value :=
  match ts with
  | [] => []
  | t :: ts => evalTerm env world a t :: evalTerms env world a ts

end

/-- The values of a list of terms are the values of its elements. -/
theorem evalTerms_eq_map (env : PackageEnv) (world : Dictionary) (a : Assignment) (ts : List Term) :
    evalTerms env world a ts = ts.map (evalTerm env world a) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [evalTerms, ih]

@[simp] theorem evalTerm_var (env : PackageEnv) (world : Dictionary) (a : Assignment) (x : Symbol) :
    evalTerm env world a (.var x) = a x := by
  simp [evalTerm]

@[simp] theorem evalTerm_const
    (env : PackageEnv) (world : Dictionary) (a : Assignment) (c : Const) :
    evalTerm env world a (.const c) = evalConst c := by
  simp [evalTerm]

theorem evalTerm_call (env : PackageEnv) (world : Dictionary) (a : Assignment)
    (f : Symbol) (args : List Term) :
    evalTerm env world a (.call f args)
      = applyFunction env world f (args.map (evalTerm env world a)) := by
  simp [evalTerm, evalTerms_eq_map]

--------------------------------------------------------------------------------

/-!
## Evaluation of Constants and Built-in Calls

These check that the constants and the symbols and arities
in the `call...` abbreviations of `ACL2.Logic`
evaluate to the intended values and built-in functions,
whatever the dictionary `world` of the other functions is.
-/

section BuiltinCalls

variable (env : PackageEnv) (world : Dictionary) (a : Assignment) (t t1 t2 t3 : Term)

open ACL2.Logic

@[simp] theorem evalTerm_constZero :
    evalTerm env world a constZero = .number 0 0 := rfl

@[simp] theorem evalTerm_constOne :
    evalTerm env world a constOne = .number 1 0 := rfl

@[simp] theorem evalTerm_constNil :
    evalTerm env world a constNil = .nil := rfl

@[simp] theorem evalTerm_constString :
    evalTerm env world a constString = .symbol (lispSym "STRING") := rfl

@[simp] theorem evalTerm_callEqual :
    evalTerm env world a (callEqual t1 t2)
      = Builtin.equal (evalTerm env world a t1) (evalTerm env world a t2) := by
  rfl

@[simp] theorem evalTerm_callIf :
    evalTerm env world a (callIf t1 t2 t3)
      = Builtin.«if» (evalTerm env world a t1) (evalTerm env world a t2)
                     (evalTerm env world a t3) := by
  rfl

@[simp] theorem evalTerm_callNot :
    evalTerm env world a (callNot t) = Builtin.not (evalTerm env world a t) := by
  rfl

@[simp] theorem evalTerm_callImplies :
    evalTerm env world a (callImplies t1 t2)
      = Builtin.implies (evalTerm env world a t1) (evalTerm env world a t2) := by
  rfl

@[simp] theorem evalTerm_callCons :
    evalTerm env world a (callCons t1 t2)
      = Builtin.cons (evalTerm env world a t1) (evalTerm env world a t2) := by
  rfl

@[simp] theorem evalTerm_callCar :
    evalTerm env world a (callCar t) = Builtin.car (evalTerm env world a t) := by
  rfl

@[simp] theorem evalTerm_callCdr :
    evalTerm env world a (callCdr t) = Builtin.cdr (evalTerm env world a t) := by
  rfl

@[simp] theorem evalTerm_callConsp :
    evalTerm env world a (callConsp t) = Builtin.consp (evalTerm env world a t) := by
  rfl

@[simp] theorem evalTerm_callAcl2Numberp :
    evalTerm env world a (callAcl2Numberp t)
      = Builtin.acl2Numberp (evalTerm env world a t) := by
  rfl

@[simp] theorem evalTerm_callIntegerp :
    evalTerm env world a (callIntegerp t) = Builtin.integerp (evalTerm env world a t) := by
  rfl

@[simp] theorem evalTerm_callLessThan :
    evalTerm env world a (callLessThan t1 t2)
      = Builtin.lessThan (evalTerm env world a t1) (evalTerm env world a t2) := by
  rfl

@[simp] theorem evalTerm_callBinaryPlus :
    evalTerm env world a (callBinaryPlus t1 t2)
      = Builtin.binaryPlus (evalTerm env world a t1) (evalTerm env world a t2) := by
  rfl

@[simp] theorem evalTerm_callUnaryMinus :
    evalTerm env world a (callUnaryMinus t)
      = Builtin.unaryMinus (evalTerm env world a t) := by
  rfl

@[simp] theorem evalTerm_callBinaryTimes :
    evalTerm env world a (callBinaryTimes t1 t2)
      = Builtin.binaryTimes (evalTerm env world a t1) (evalTerm env world a t2) := by
  rfl

@[simp] theorem evalTerm_callUnarySlash :
    evalTerm env world a (callUnarySlash t)
      = Builtin.unarySlash (evalTerm env world a t) := by
  rfl

@[simp] theorem evalTerm_callFix :
    evalTerm env world a (callFix t)
      = Builtin.fix (evalTerm env world a t) := by
  rfl

@[simp] theorem evalTerm_callRationalp :
    evalTerm env world a (callRationalp t)
      = Builtin.rationalp (evalTerm env world a t) := by
  rfl

@[simp] theorem evalTerm_callComplexRationalp :
    evalTerm env world a (callComplexRationalp t)
      = Builtin.complexRationalp (evalTerm env world a t) := by
  rfl

@[simp] theorem evalTerm_callComplex :
    evalTerm env world a (callComplex t1 t2)
      = Builtin.complex (evalTerm env world a t1) (evalTerm env world a t2) := by
  rfl

@[simp] theorem evalTerm_callRealpart :
    evalTerm env world a (callRealpart t)
      = Builtin.realpart (evalTerm env world a t) := by
  rfl

@[simp] theorem evalTerm_callImagpart :
    evalTerm env world a (callImagpart t)
      = Builtin.imagpart (evalTerm env world a t) := by
  rfl

@[simp] theorem evalTerm_callNumerator :
    evalTerm env world a (callNumerator t)
      = Builtin.numerator (evalTerm env world a t) := by
  rfl

@[simp] theorem evalTerm_callDenominator :
    evalTerm env world a (callDenominator t)
      = Builtin.denominator (evalTerm env world a t) := by
  rfl

@[simp] theorem evalTerm_callAtom :
    evalTerm env world a (callAtom t)
      = Builtin.atom (evalTerm env world a t) := by
  rfl

@[simp] theorem evalTerm_callCharacterp :
    evalTerm env world a (callCharacterp t)
      = Builtin.characterp (evalTerm env world a t) := by
  rfl

@[simp] theorem evalTerm_callStringp :
    evalTerm env world a (callStringp t)
      = Builtin.stringp (evalTerm env world a t) := by
  rfl

@[simp] theorem evalTerm_callCharCode :
    evalTerm env world a (callCharCode t)
      = Builtin.charCode (evalTerm env world a t) := by
  rfl

@[simp] theorem evalTerm_callCodeChar :
    evalTerm env world a (callCodeChar t)
      = Builtin.codeChar (evalTerm env world a t) := by
  rfl

@[simp] theorem evalTerm_callCharacterListp :
    evalTerm env world a (callCharacterListp t)
      = Builtin.characterListp (evalTerm env world a t) := by
  rfl

@[simp] theorem evalTerm_callMakeCharacterList :
    evalTerm env world a (callMakeCharacterList t)
      = Builtin.makeCharacterList (evalTerm env world a t) := by
  rfl

@[simp] theorem evalTerm_callCoerce :
    evalTerm env world a (callCoerce t1 t2)
      = Builtin.coerce (evalTerm env world a t1) (evalTerm env world a t2) := by
  rfl

@[simp] theorem evalTerm_callNatp :
    evalTerm env world a (callNatp t) = Builtin.natp (evalTerm env world a t) := by
  rfl

@[simp] theorem evalTerm_callSymbolp :
    evalTerm env world a (callSymbolp t) = Builtin.symbolp (evalTerm env world a t) := by
  rfl

@[simp] theorem evalTerm_callSymbolName :
    evalTerm env world a (callSymbolName t)
      = Builtin.symbolName (evalTerm env world a t) := by
  rfl

@[simp] theorem evalTerm_callSymbolPackageName :
    evalTerm env world a (callSymbolPackageName t)
      = Builtin.symbolPackageName (evalTerm env world a t) := by
  rfl

@[simp] theorem evalTerm_callPkgWitness :
    evalTerm env world a (callPkgWitness t)
      = Builtin.pkgWitness (evalTerm env world a t) := by
  rfl

@[simp] theorem evalTerm_callPkgImports :
    evalTerm env world a (callPkgImports t)
      = Builtin.pkgImports env (evalTerm env world a t) := by
  rfl

@[simp] theorem evalTerm_callInternInPackageOfSymbol :
    evalTerm env world a (callInternInPackageOfSymbol t1 t2)
      = Builtin.internInPackageOfSymbol env
          (evalTerm env world a t1) (evalTerm env world a t2) := by
  rfl

@[simp] theorem evalTerm_callMemberSymbolName :
    evalTerm env world a (callMemberSymbolName t1 t2)
      = Builtin.memberSymbolName (evalTerm env world a t1) (evalTerm env world a t2) := by
  rfl

@[simp] theorem evalTerm_callSymbolListp :
    evalTerm env world a (callSymbolListp t)
      = Builtin.symbolListp (evalTerm env world a t) := by
  rfl

@[simp] theorem evalTerm_callMemberEqual :
    evalTerm env world a (callMemberEqual t1 t2)
      = Builtin.memberEqual (evalTerm env world a t1) (evalTerm env world a t2) := by
  rfl

@[simp] theorem evalTerm_callNoDuplicatespEqual :
    evalTerm env world a (callNoDuplicatespEqual t)
      = Builtin.noDuplicatespEqual (evalTerm env world a t) := by
  rfl

@[simp] theorem evalTerm_callIff :
    evalTerm env world a (callIff t1 t2)
      = Builtin.iff (evalTerm env world a t1) (evalTerm env world a t2) := by
  rfl

@[simp] theorem evalTerm_callBooleanp :
    evalTerm env world a (callBooleanp t) = Builtin.booleanp (evalTerm env world a t) := by
  rfl

@[simp] theorem evalTerm_callPosp :
    evalTerm env world a (callPosp t) = Builtin.posp (evalTerm env world a t) := by
  rfl

@[simp] theorem evalTerm_callLen :
    evalTerm env world a (callLen t) = Builtin.len (evalTerm env world a t) := by
  rfl

@[simp] theorem evalTerm_callLength :
    evalTerm env world a (callLength t) = Builtin.length (evalTerm env world a t) := by
  rfl

@[simp] theorem evalTerm_callIntegerAbs :
    evalTerm env world a (callIntegerAbs t) = Builtin.integerAbs (evalTerm env world a t) := by
  rfl

@[simp] theorem evalTerm_callAcl2Count :
    evalTerm env world a (callAcl2Count t) = Builtin.acl2Count (evalTerm env world a t) := by
  rfl

@[simp] theorem evalTerm_callOFinp :
    evalTerm env world a (callOFinp t) = Builtin.oFinp (evalTerm env world a t) := by
  rfl

@[simp] theorem evalTerm_callOFirstExpt :
    evalTerm env world a (callOFirstExpt t) = Builtin.oFirstExpt (evalTerm env world a t) := by
  rfl

@[simp] theorem evalTerm_callOFirstCoeff :
    evalTerm env world a (callOFirstCoeff t) = Builtin.oFirstCoeff (evalTerm env world a t) := by
  rfl

@[simp] theorem evalTerm_callORst :
    evalTerm env world a (callORst t) = Builtin.oRst (evalTerm env world a t) := by
  rfl

@[simp] theorem evalTerm_callOLessThan :
    evalTerm env world a (callOLessThan t1 t2)
      = Builtin.oLessThan (evalTerm env world a t1) (evalTerm env world a t2) := by
  rfl

@[simp] theorem evalTerm_callOP :
    evalTerm env world a (callOP t) = Builtin.oP (evalTerm env world a t) := by
  rfl

@[simp] theorem evalTerm_callBadAtom :
    evalTerm env world a (callBadAtom t) = Builtin.badAtom (evalTerm env world a t) := by
  rfl

@[simp] theorem evalTerm_callBadAtomLeq :
    evalTerm env world a (callBadAtomLeq t1 t2)
      = Builtin.badAtomLeq (evalTerm env world a t1) (evalTerm env world a t2) := by
  rfl

end BuiltinCalls

--------------------------------------------------------------------------------

/-!
## Quoted Natural Numbers
-/

section QuotedNumbers

open ACL2.Logic

/--
A quoted natural number evaluates to that number.
Kestrel writes `n + 1` as `(BINARY-+ 1 n)`, so this is proved by induction;
`rfl` cannot do it for a number such as 256, since it would have to reduce
255 additions of Lean rationals.
-/
theorem evalTerm_nat (env : PackageEnv) (world : Dictionary) (a : Assignment) :
    ∀ n : Nat, evalTerm env world a (Term.nat n) = .number n 0
  | 0 => rfl
  | 1 => by simp [Term.nat, evalConst]
  | n + 2 => by
    rw [show Term.nat (n + 2) = Term.add [constOne, Term.nat (n + 1)] by
          simp [Term.nat]]
    simp only [Term.add, evalTerm_callBinaryPlus, evalTerm_constOne,
               evalTerm_nat env world a (n + 1), Builtin.binaryPlus]
    simp [Builtin.numberParts]
    constructor
    · exact_mod_cast (by omega : 1 + (n + 1) = n + 2)
    · exact Rat.add_zero 0

end QuotedNumbers

--------------------------------------------------------------------------------

/-!
## Evaluation and Substitution
-/

/--
The assignment obtained by applying a substitution and then evaluating:
a variable in the substitution gets the value of its term,
and any other variable keeps its value.
-/
def substAssignment (env : PackageEnv) (world : Dictionary) (a : Assignment) (σ : Subst)
    : Assignment :=
  fun x =>
    match σ.lookup x with
    | some u => evalTerm env world a u
    | none => a x

/--
Evaluating a substituted term is evaluating the term
with the substituted values.

The instantiation and induction rules of inference need this.
-/
theorem evalTerm_subst (env : PackageEnv) (world : Dictionary) (a : Assignment) (σ : Subst)
    (t : Term) :
    evalTerm env world a (t.subst σ) = evalTerm env world (substAssignment env world a σ) t := by
  match t with
  | .var x =>
    simp only [Term.subst, substAssignment, evalTerm_var]
    cases σ.lookup x <;> simp
  | .const c => simp [Term.subst]
  | .call f args =>
    simp only [Term.subst, evalTerm_call, List.map_map]
    congr 1
    apply List.map_congr_left
    intro u _
    exact evalTerm_subst env world a σ u

--------------------------------------------------------------------------------

/-!
## Preservation of Well-Formedness

Not every value is well-formed (see the documentation of `Value`).
Rather than restricting the type of values,
we prove that evaluation preserves well-formedness.
The well-formedness predicate is a parameter here;
the model's own predicate is `WellFormed env` (see `Packages.lean`).
-/

/--
A dictionary preserves a well-formedness predicate
when applying any function symbol to well-formed arguments
gives a well-formed result.
This covers the built-in functions,
the functions in the dictionary,
and the `NIL` result for functions with no meaning.
-/
def PreservesWellFormed
    (wellFormed : Value → Prop) (env : PackageEnv) (world : Dictionary) : Prop :=
  ∀ (f : Symbol) (args : List Value),
    (∀ v ∈ args, wellFormed v) → wellFormed (applyFunction env world f args)

/--
Evaluation preserves well-formedness:
if the constants, the assignment, and the dictionary preserve it,
then every term evaluates to a well-formed value.
-/
theorem evalTerm_wellFormed (wellFormed : Value → Prop) (env : PackageEnv) (world : Dictionary)
    (a : Assignment)
    (hConst : ∀ c, wellFormed (evalConst c))
    (hWorld : PreservesWellFormed wellFormed env world)
    (hAssignment : ∀ x, wellFormed (a x))
    (t : Term) :
    wellFormed (evalTerm env world a t) := by
  match t with
  | .var x => simpa using hAssignment x
  | .const c => simpa using hConst c
  | .call f args =>
    rw [evalTerm_call]
    apply hWorld
    intro v hv
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hv
    exact evalTerm_wellFormed wellFormed env world a hConst hWorld hAssignment u

/--
Substitution preserves well-formed assignments:
the assignment obtained from a substitution is well-formed
when the original assignment is.
-/
theorem substAssignment_wellFormed (wellFormed : Value → Prop)
    (env : PackageEnv) (world : Dictionary) (a : Assignment) (σ : Subst)
    (hConst : ∀ c, wellFormed (evalConst c))
    (hWorld : PreservesWellFormed wellFormed env world)
    (hAssignment : ∀ x, wellFormed (a x)) :
    ∀ x, wellFormed (substAssignment env world a σ x) := by
  intro x
  unfold substAssignment
  cases σ.lookup x with
  | some u => exact evalTerm_wellFormed wellFormed env world a hConst hWorld hAssignment u
  | none => exact hAssignment x

--------------------------------------------------------------------------------

/-!
## Checks

Each `#guard` evaluates a Boolean when the file is built,
and the build fails if it is `false`.
-/

section Checks

open ACL2.Logic

/-- A dictionary with no non-built-in functions. -/
private def emptyWorld : Dictionary := fun _ _ => none

/-- A dictionary with one function, `ACL2::TWICE` of arity 1. -/
private def twiceWorld : Dictionary := fun f n =>
  if f = acl2Sym "TWICE" ∧ n = 1
  then some (unary (fun x => Builtin.cons x x))
  else none

/-- The assignment giving every variable the value 0. -/
private def zeros : Assignment := fun _ => .number 0 0

-- Constants and built-in calls.
#guard evalTerm .empty emptyWorld zeros constString == .symbol (lispSym "STRING")
#guard evalTerm .empty emptyWorld zeros (callCar (callCons constOne constZero))
         == .number 1 0
#guard evalTerm .empty emptyWorld zeros (callNatp varX) == Value.t
#guard evalTerm .empty emptyWorld zeros (callIf varX constOne constZero) == .number 1 0

-- The same symbol at another arity is a different function:
-- `CAR` with two arguments has no meaning, so it returns `NIL`.
#guard evalTerm .empty emptyWorld zeros (.call (lispSym "CAR") [constOne, constOne])
         == Value.nil

-- A function with no meaning returns `NIL`.
#guard evalTerm .empty emptyWorld zeros (.call (acl2Sym "TWICE") [constOne]) == Value.nil

-- Quoted natural numbers are built from 0, 1 and `BINARY-+`:
-- the quoted 2 is `(BINARY-+ 1 1)`, and the quoted 3 is `(BINARY-+ 1 (BINARY-+ 1 1))`.
#guard evalTerm .empty emptyWorld zeros (Term.nat 2) == .number 2 0
#guard evalTerm .empty emptyWorld zeros (Term.nat 3) == .number 3 0

-- Quoted negative integers use `UNARY--`, and quoted fractions use
-- `BINARY-*` and `UNARY-/`: the quoted -1 is `(UNARY-- 1)`,
-- and the quoted 1/2 is `(BINARY-* 1 (UNARY-/ 2))`.
-- Since sub-step 8 these are built in, so these quoted numbers evaluate
-- correctly whatever the world.
#guard evalTerm .empty emptyWorld zeros (Term.int (-1)) == .number (-1) 0
#guard evalTerm .empty emptyWorld zeros (Term.rat (1/2)) == .number (1/2) 0
#guard evalTerm .empty emptyWorld zeros (Term.rat (-3/4)) == .number (-3/4) 0

-- Quoted complex numbers use `COMPLEX`, built in since sub-step 9:
-- the quoted 1-2i is `(COMPLEX 1 (UNARY-- 2))`.
#guard evalTerm .empty emptyWorld zeros (Term.complex 1 (-2)) == .number 1 (-2)
#guard evalTerm .empty emptyWorld zeros (Term.complex (1/2) (3/4)) == .number (1/2) (3/4)

-- Quoted characters are `(CODE-CHAR n)`, and quoted strings are
-- `(COERCE (LIST c1 ... cn) STRING)` with the constant `string`;
-- both are built in since sub-step 10.
#guard evalTerm .empty emptyWorld zeros (Term.char 65) == .character 65
#guard evalTerm .empty emptyWorld zeros (Term.char 0) == .character 0
#guard evalTerm .empty emptyWorld zeros (Term.char 255) == .character 255
#guard evalTerm .empty emptyWorld zeros (Term.string [65, 66, 67]) == .string [65, 66, 67]
#guard evalTerm .empty emptyWorld zeros (Term.string []) == .string []
#guard evalTerm .empty emptyWorld zeros (Term.stringAscii "ACL2") == .string [65, 67, 76, 50]

-- Quoted symbols are `(INTERN-IN-PACKAGE-OF-SYMBOL "name" (PKG-WITNESS "pack"))`;
-- both are built in since sub-step 12, so `T`, `NIL`, `STRING` and `LIST`
-- evaluate to themselves, and so does any canonical symbol.
#guard evalTerm .empty emptyWorld zeros symT == Value.t
#guard evalTerm .empty emptyWorld zeros symNil == Value.nil
#guard evalTerm .empty emptyWorld zeros symString == evalConst .string
#guard evalTerm .empty emptyWorld zeros symList == Builtin.listSymbol
#guard evalTerm .empty emptyWorld zeros (Term.symbol (acl2Sym "FOO")) == .symbol (acl2Sym "FOO")
#guard evalTerm .empty emptyWorld zeros (Term.symbol ⟨asciiBytes "BAR", asciiBytes "FOO"⟩)
         == .symbol ⟨asciiBytes "BAR", asciiBytes "FOO"⟩
-- A quoted name imported into its package resolves to its home symbol:
-- the quoted `ACL2::CAR` is `COMMON-LISP::CAR`.
#guard evalTerm .empty emptyWorld zeros (Term.symbol (acl2Sym "CAR")) == .symbol (lispSym "CAR")
-- In a declared package, quoted imported names resolve through its imports.
#guard evalTerm ⟨[(asciiBytes "DEMO", [acl2Sym "FOO"])]⟩ emptyWorld zeros
         (Term.symbol ⟨asciiBytes "DEMO", asciiBytes "FOO"⟩) == .symbol (acl2Sym "FOO")

-- A function supplied by a dictionary, only at its own arity.
#guard evalTerm .empty twiceWorld zeros (.call (acl2Sym "TWICE") [constOne])
         == .cons (.number 1 0) (.number 1 0)
#guard evalTerm .empty twiceWorld zeros (.call (acl2Sym "TWICE") [constOne, constOne])
         == Value.nil

-- A dictionary cannot change a built-in function.
#guard evalTerm .empty (fun _ _ => some (fun _ => Value.t)) zeros (callCar constOne)
         == Value.nil

end Checks
