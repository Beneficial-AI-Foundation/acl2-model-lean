/-
Copyright (C) 2026 Beneficial AI Foundation
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
-/

--------------------------------------------------------------------------------

import ACL2Model.ACL2Lean.Builtins

--------------------------------------------------------------------------------

/-!
# Running Kestrel's Terms in ACL2Lean's Interpreter

ACL2Lean's interpreter, `evalOpt`, runs a term. It gets:

- a number of steps, `fuel`: it gives no result if the steps are not enough;
- a `World`, with the definitions of the functions that are not built in;
- an `Env`, with the values of the variables.

This file connects it to our side:

1. `termToSExpr` translates one of Kestrel's terms into a term for the interpreter.
2. `worldOf` reads the definitions for the interpreter from Kestrel's formulas,
   such as the ones in the context `Φ` of a book.
3. `Runs` says that a term has a value: the interpreter gives it, with enough steps.
   `Computes` says the same for a function and the values of its arguments.
4. The rules below give the value of a term from the values of its parts.
-/

--------------------------------------------------------------------------------

namespace ACL2.Model

open ACL2.Logic (lispSym acl2Sym Term Formula callIf)

--------------------------------------------------------------------------------

/-!
## Translating Terms and Definitions
-/

mutual

/-- The translation of a term. Constants are quoted. -/
def termToSExpr : Term → SExpr
  | .var x => symbolToSExpr x
  | .const c => .cons (.atom (.symbol { name := "QUOTE" })) (.cons (evalConst c).toSExpr .nil)
  | .call f ts => .cons (symbolToSExpr f) (termsToSExpr ts)

/-- The translation of the arguments of a call. -/
def termsToSExpr : List Term → SExpr
  | [] => .nil
  | t :: ts => .cons (termToSExpr t) (termsToSExpr ts)

end

theorem toList?_termsToSExpr (ts : List Term) :
    (termsToSExpr ts).toList? = some (ts.map termToSExpr) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [termsToSExpr, SExpr.toList?, ih]

/-- The symbol of a variable, in ACL2Lean. -/
def variableSymbol : Term → Option Symbol
  | .var x => match symbolToSExpr x with
    | .atom (.symbol s) => some s
    | _ => none
  | _ => none

/--
A definition for the interpreter, from a formula `f(x₁, …, xₙ) = body`:
the symbol `f`, the variables and the body.
-/
def definitionOf : Formula → Option (Symbol × List Symbol × SExpr)
  | .eq (.call f ts) body =>
    match symbolToSExpr f, ts.mapM variableSymbol with
    | .atom (.symbol s), some formals => some (s, formals, termToSExpr body)
    | _, _ => none
  | _ => none

/-- The world with the definitions given by some formulas. -/
def worldOf (definitions : List Formula) : World :=
  { defs := ⟨definitions.filterMap definitionOf⟩ }

--------------------------------------------------------------------------------

/-!
## Having a Value
-/

/-- With enough steps, the interpreter gives the value `v` for the term `t`. -/
def Runs (w : World) (e : Env) (t v : SExpr) : Prop :=
  ∃ fuel, evalOpt fuel w e t = some v

/-- A term has at most one value, whatever the number of steps. -/
theorem Runs.unique {w : World} {e : Env} {t v v' : SExpr} (h : Runs w e t v)
    (h' : Runs w e t v') : v = v' := by
  obtain ⟨n, h⟩ := h
  obtain ⟨n', h'⟩ := h'
  have h := evalOpt_ge_fuel n (max n n') w e t v h (le_max_left _ _)
  have h' := evalOpt_ge_fuel n' (max n n') w e t v' h' (le_max_right _ _)
  exact Option.some.inj (h.symm.trans h')

/-- The terms `ts` have the values `vs`, one by one. -/
abbrev RunsAll (w : World) (e : Env) (ts : List Term) (vs : List Value) : Prop :=
  List.Forall₂ (fun t v => Runs w e (termToSExpr t) v.toSExpr) ts vs

/-- One number of steps is enough for all the arguments. -/
theorem RunsAll.exists_fuel {w : World} {e : Env} {ts : List Term} {vs : List Value}
    (h : RunsAll w e ts vs) :
    ∃ n, ∀ m ≥ n, (ts.map termToSExpr).mapM (fun t => evalOpt m w e t)
      = some (vs.map Value.toSExpr) := by
  induction h with
  | nil => exact ⟨0, fun _ _ => rfl⟩
  | cons h _ ih =>
    obtain ⟨n, h⟩ := h
    obtain ⟨n', ih⟩ := ih
    refine ⟨max n n', fun m hm => ?_⟩
    simp [List.mapM_cons, evalOpt_ge_fuel n m w e _ _ h (le_trans (le_max_left _ _) hm),
      ih m (le_trans (le_max_right _ _) hm)]

/--
The interpreter computes the value `v` for the function `f` on the values `args`:
a call of `f` has the value `v` whenever its arguments have the values `args`.
-/
def Computes (w : World) (f : Logic.Symbol) (args : List Value) (v : Value) : Prop :=
  ∀ (e : Env) (ts : List Term), RunsAll w e ts args → Runs w e (termToSExpr (.call f ts)) v.toSExpr

--------------------------------------------------------------------------------

/-!
## Rules

One rule for each kind of term.
-/

variable {w : World} {e : Env}

theorem runs_var {x : Logic.Symbol} {s : Symbol} {v : SExpr}
    (hs : symbolToSExpr x = .atom (.symbol s)) (hLegal : legalVariable s = true)
    (h : e.get? s = some v) : Runs w e (termToSExpr (.var x)) v :=
  ⟨1, by simp [termToSExpr, hs, evalOpt, evalOptStep, hLegal, h]⟩

theorem runs_const (c : Logic.Const) : Runs w e (termToSExpr (.const c)) (evalConst c).toSExpr :=
  ⟨1, by simp [termToSExpr, evalOpt, Symbol.isNamed]⟩

/-- Only the branch that is taken needs a value. A recursive function needs this. -/
theorem runs_if {c t₁ t₂ : Term} {x : Value} {v : SExpr}
    (hc : Runs w e (termToSExpr c) x.toSExpr)
    (h₁ : x ≠ .nil → Runs w e (termToSExpr t₁) v)
    (h₂ : x = .nil → Runs w e (termToSExpr t₂) v) :
    Runs w e (termToSExpr (callIf c t₁ t₂)) v := by
  have hIf : symbolToSExpr (lispSym "IF") = .atom (.symbol { name := "IF" }) := by decide +kernel
  obtain ⟨n, hc⟩ := hc
  by_cases hx : x = .nil
  · obtain ⟨n', h⟩ := h₂ hx
    refine ⟨max n n' + 1, ?_⟩
    have hc := evalOpt_ge_fuel n (max n n') w e _ _ hc (le_max_left _ _)
    have h := evalOpt_ge_fuel n' (max n n') w e _ _ h (le_max_right _ _)
    simp [callIf, termToSExpr, termsToSExpr, hIf, evalOpt, Symbol.isNamed, SExpr.toList?, hc, h, hx]
  · obtain ⟨n', h⟩ := h₁ hx
    refine ⟨max n n' + 1, ?_⟩
    have hc := evalOpt_ge_fuel n (max n n') w e _ _ hc (le_max_left _ _)
    have h := evalOpt_ge_fuel n' (max n n') w e _ _ h (le_max_right _ _)
    have hx' := toBool_toSExpr x
    simp only [hx, ne_eq, not_false_eq_true, decide_true] at hx'
    simp [-Logic.toBool, callIf, termToSExpr, termsToSExpr, hIf, evalOpt, Symbol.isNamed,
      SExpr.toList?, hc, h, hx']

/-- The value of a call, from the values of the arguments. -/
theorem Computes.runs {f : Logic.Symbol} {ts : List Term} {args : List Value} {v : Value}
    (h : Computes w f args v) (hArgs : RunsAll w e ts args) :
    Runs w e (termToSExpr (.call f ts)) v.toSExpr :=
  h e ts hArgs

/-- A function that is built into the interpreter, and not defined in the world. -/
theorem computes_builtin {f : Logic.Symbol} {s : Symbol} {args : List Value} {v : Value}
    (hs : symbolToSExpr f = .atom (.symbol s))
    (hSpecial : s.isNamed "QUOTE" = false ∧ s.isNamed "IF" = false)
    (hw : w.defs.get? s = none)
    (h : callBuiltinSym s (args.map Value.toSExpr) = some v.toSExpr) : Computes w f args v := by
  intro e ts hArgs
  obtain ⟨n, hn⟩ := hArgs.exists_fuel
  refine ⟨n + 1, ?_⟩
  simp [termToSExpr, hs, evalOpt, hSpecial.1, hSpecial.2, toList?_termsToSExpr, hn n le_rfl, hw, h]

/-- A function that is defined in the world: its value is the value of its body. -/
theorem computes_definition {f : Logic.Symbol} {s : Symbol} {formals : List Symbol}
    {body : Term} {args : List Value} {v : Value}
    (hs : symbolToSExpr f = .atom (.symbol s))
    (hSpecial : s.isNamed "QUOTE" = false ∧ s.isNamed "IF" = false)
    (hw : w.defs.get? s = some (formals, termToSExpr body))
    (hLength : formals.length = args.length)
    (h : Runs w (bindArgs formals (args.map Value.toSExpr)) (termToSExpr body) v.toSExpr) :
    Computes w f args v := by
  intro e ts hArgs
  obtain ⟨n, hn⟩ := hArgs.exists_fuel
  obtain ⟨n', h⟩ := h
  refine ⟨max n n' + 1, ?_⟩
  have h := evalOpt_ge_fuel n' (max n n') w _ _ _ h (le_max_right _ _)
  simp [termToSExpr, hs, evalOpt, hSpecial.1, hSpecial.2, toList?_termsToSExpr,
    hn _ (le_max_left _ _), hw, hLength, h]

/-!
## Symbols of the Package `ACL2`

The variables and functions of our books are all written with the package `ACL2` in
ACL2Lean, whether their home package is `ACL2` or `COMMON-LISP`. For a given name, Lean
checks the conditions by computation.
-/

/-- A variable written with `varName`. -/
theorem runs_varName {name : String} {hAscii : name.all Char.isAscii} {v : SExpr}
    (hCanon : canonSym "ACL2" name = true)
    (hs : symbolToSExpr (acl2Sym name hAscii) = .atom (.symbol ⟨"ACL2", name, hCanon⟩))
    (hLegal : legalVariable ⟨"ACL2", name, hCanon⟩ = true)
    (h : e.get? ⟨"ACL2", name, hCanon⟩ = some v) :
    Runs w e (termToSExpr (Logic.varName name hAscii)) v :=
  runs_var hs hLegal h

/-- No function that is built into the interpreter is defined in the world. -/
def NoBuiltinDefined (w : World) : Prop :=
  ∀ s : Symbol, s.name ∈ builtinNames → w.defs.get? s = none

/-- It is enough to look at the definitions of the world. -/
theorem noBuiltinDefined_of_entries
    (h : ∀ entry ∈ w.defs.entries, entry.1.name ∉ builtinNames) : NoBuiltinDefined w := by
  intro s hs
  unfold DefMap.get?
  generalize w.defs.entries = entries at h
  induction entries with
  | nil => rfl
  | cons entry entries ih =>
    have hEntry := h entry (by simp)
    have hne : (entry.1 == s) = false := by
      rw [beq_eq_false_iff_ne]
      rintro rfl
      exact hEntry hs
    simp only [DefMap.get?.go, hne, Bool.false_eq_true, ↓reduceIte]
    exact ih fun entry h' => h entry (by simp [h'])

/-- The lookup of a definition in `worldOf`: it is the first one for its symbol. -/
theorem get?_worldOf {φs : List Formula} (i : Nat) {φ : Formula} {s : Symbol}
    {d : List Symbol × SExpr} (hφ : φs[i]? = some φ) (hd : definitionOf φ = some (s, d))
    (hFirst : ∀ ψ ∈ φs.take i, (definitionOf ψ).map Prod.fst ≠ some s) :
    (worldOf φs).defs.get? s = some d := by
  simp only [worldOf, DefMap.get?]
  induction φs generalizing i with
  | nil => simp at hφ
  | cons ψ φs ih =>
    cases i with
    | zero =>
      obtain rfl : ψ = φ := by simpa using hφ
      simp [hd, DefMap.get?.go]
    | succ i =>
      have ih := ih i (by simpa using hφ) fun ψ' h => hFirst ψ' (by simp [h])
      have hne := hFirst ψ (by simp)
      cases hψ : definitionOf ψ with
      | none => simpa [hψ] using ih
      | some entry =>
        have : (entry.1 == s) = false := by simpa [hψ] using hne
        simpa [hψ, DefMap.get?.go, this] using ih

/--
A function with a definition among the formulas that the world was made from:
its value is the value of the body.
-/
theorem computes_worldOf {φs : List Formula} (i : Nat) {f : Logic.Symbol} {ts : List Term}
    {body : Term} {s : Symbol} {formals : List Symbol} {args : List Value} {v : Value}
    (hφ : φs[i]? = some (.eq (.call f ts) body))
    (hs : symbolToSExpr f = .atom (.symbol s))
    (hFormals : ts.mapM variableSymbol = some formals)
    (hFirst : ∀ ψ ∈ φs.take i, (definitionOf ψ).map Prod.fst ≠ some s)
    (hSpecial : s.isNamed "QUOTE" = false ∧ s.isNamed "IF" = false)
    (hLength : formals.length = args.length)
    (h : Runs (worldOf φs) (bindArgs formals (args.map Value.toSExpr)) (termToSExpr body)
      v.toSExpr) :
    Computes (worldOf φs) f args v :=
  computes_definition hs hSpecial
    (get?_worldOf i hφ (by simp [definitionOf, hs, hFormals]) hFirst) hLength h

--------------------------------------------------------------------------------

/-!
## Names from `COMMON-LISP`
-/

/-- The `COMMON-LISP` names that our terms use. -/
def lispNames : List String :=
  ["IF", "EQUAL", "NOT", "CONS", "CAR", "CDR", "CONSP", "ATOM", "SYMBOLP", "CHARACTERP",
   "STRINGP", "<", "INTEGERP", "RATIONALP", "NUMERATOR", "DENOMINATOR", "REALPART", "IMAGPART",
   "COMPLEX", "CHAR-CODE", "ENDP", "EQ", "NTHCDR"]

/-- Checked once for all the names, because the list of `COMMON-LISP` names is long. -/
theorem lispNames_spec : ∀ name ∈ lispNames, asciiBytes name ∈ commonLispNames ∧
    asciiBytes name ≠ asciiBytes "NIL" ∧ stringOfBytes (asciiBytes name) = name := by
  decide +kernel

/-- In ACL2Lean, these names are in the package `ACL2`. -/
theorem symbolToSExpr_lispSym {name : String} (hName : name ∈ lispNames)
    {hAscii : name.all Char.isAscii} (hCanon : canonSym "ACL2" name = true) :
    symbolToSExpr (lispSym name hAscii) = .atom (.symbol ⟨"ACL2", name, hCanon⟩) := by
  obtain ⟨hMem, hNil, hString⟩ := lispNames_spec name hName
  have hPack : (lispSym name hAscii).pack = asciiBytes "COMMON-LISP" := rfl
  have hSymName : (lispSym name hAscii).name = asciiBytes name := rfl
  have hne : lispSym name hAscii ≠ lispSym "NIL" := fun h =>
    hNil (congrArg Logic.Symbol.name h)
  have hKeyword : asciiBytes "COMMON-LISP" ≠ asciiBytes "KEYWORD" := by decide +kernel
  have hAcl2 : stringOfBytes (asciiBytes "ACL2") = "ACL2" := by decide +kernel
  simp [symbolToSExpr, hne, hPack, hKeyword, acl2LeanPackage, hSymName, hMem, hAcl2, hString]

/-- The translation of the name of a function, found by computation. -/
macro "symbol_value" : tactic =>
  `(tactic| first
    | exact symbolToSExpr_lispSym (by decide) _
    | decide +kernel)

--------------------------------------------------------------------------------

/-!
## Computing the Built-in Functions
-/

section Builtins

variable {w : World} (hw : NoBuiltinDefined w)

/-- `Computes` for a function built into the interpreter, from the fact that it agrees. -/
macro "computes_using" name:str hw:ident h:term : tactic =>
  `(tactic| exact computes_builtin (s := ⟨"ACL2", $name, by decide⟩) (by symbol_value)
      (by decide) ($hw _ (by decide +kernel))
      (by refine Eq.trans ?_ (congrArg some $h); rfl))

include hw

theorem computes_equal (env : PackageEnv) {x y : Value} (hx : WellFormed env x)
    (hy : WellFormed env y) : Computes w (lispSym "EQUAL") [x, y] (Builtin.equal x y) := by
  computes_using "EQUAL" hw (agree_equal env hx hy)

theorem computes_booleanp (env : PackageEnv) {x : Value} (hx : WellFormed env x) :
    Computes w (acl2Sym "BOOLEANP") [x] (Builtin.booleanp x) := by
  computes_using "BOOLEANP" hw (agree_booleanp env hx)

theorem computes_coerce (env : PackageEnv) (x : Value) {y : Value} (hy : WellFormed env y) :
    Computes w (acl2Sym "COERCE") [x, y] (Builtin.coerce x y) := by
  computes_using "COERCE" hw (agree_coerce env x hy)

theorem computes_implies (x y : Value) :
    Computes w (acl2Sym "IMPLIES") [x, y] (Builtin.implies x y) := by
  computes_using "IMPLIES" hw (agree_implies x y)

theorem computes_not (x : Value) :
    Computes w (lispSym "NOT") [x] (Builtin.not x) := by
  computes_using "NOT" hw (agree_not x)

theorem computes_iff (x y : Value) :
    Computes w (acl2Sym "IFF") [x, y] (Builtin.iff x y) := by
  computes_using "IFF" hw (agree_iff x y)

theorem computes_cons (x y : Value) :
    Computes w (lispSym "CONS") [x, y] (Builtin.cons x y) := by
  computes_using "CONS" hw (agree_cons x y)

theorem computes_car (x : Value) :
    Computes w (lispSym "CAR") [x] (Builtin.car x) := by
  computes_using "CAR" hw (agree_car x)

theorem computes_cdr (x : Value) :
    Computes w (lispSym "CDR") [x] (Builtin.cdr x) := by
  computes_using "CDR" hw (agree_cdr x)

theorem computes_consp (x : Value) :
    Computes w (lispSym "CONSP") [x] (Builtin.consp x) := by
  computes_using "CONSP" hw (agree_consp x)

theorem computes_atom (x : Value) :
    Computes w (lispSym "ATOM") [x] (Builtin.atom x) := by
  computes_using "ATOM" hw (agree_atom x)

theorem computes_symbolp (x : Value) :
    Computes w (lispSym "SYMBOLP") [x] (Builtin.symbolp x) := by
  computes_using "SYMBOLP" hw (agree_symbolp x)

theorem computes_characterp (x : Value) :
    Computes w (lispSym "CHARACTERP") [x] (Builtin.characterp x) := by
  computes_using "CHARACTERP" hw (agree_characterp x)

theorem computes_stringp (x : Value) :
    Computes w (lispSym "STRINGP") [x] (Builtin.stringp x) := by
  computes_using "STRINGP" hw (agree_stringp x)

theorem computes_acl2Numberp (x : Value) :
    Computes w (acl2Sym "ACL2-NUMBERP") [x] (Builtin.acl2Numberp x) := by
  computes_using "ACL2-NUMBERP" hw (agree_acl2Numberp x)

theorem computes_len (x : Value) :
    Computes w (acl2Sym "LEN") [x] (Builtin.len x) := by
  computes_using "LEN" hw (agree_len x)

theorem computes_binaryPlus (x y : Value) :
    Computes w (acl2Sym "BINARY-+") [x, y] (Builtin.binaryPlus x y) := by
  computes_using "BINARY-+" hw (agree_binaryPlus x y)

theorem computes_unaryMinus (x : Value) :
    Computes w (acl2Sym "UNARY--") [x] (Builtin.unaryMinus x) := by
  computes_using "UNARY--" hw (agree_unaryMinus x)

theorem computes_binaryTimes (x y : Value) :
    Computes w (acl2Sym "BINARY-*") [x, y] (Builtin.binaryTimes x y) := by
  computes_using "BINARY-*" hw (agree_binaryTimes x y)

theorem computes_unarySlash (x : Value) :
    Computes w (acl2Sym "UNARY-/") [x] (Builtin.unarySlash x) := by
  computes_using "UNARY-/" hw (agree_unarySlash x)

theorem computes_lessThan (x y : Value) :
    Computes w (lispSym "<") [x, y] (Builtin.lessThan x y) := by
  computes_using "<" hw (agree_lessThan x y)

theorem computes_integerp (x : Value) :
    Computes w (lispSym "INTEGERP") [x] (Builtin.integerp x) := by
  computes_using "INTEGERP" hw (agree_integerp x)

theorem computes_natp (x : Value) :
    Computes w (acl2Sym "NATP") [x] (Builtin.natp x) := by
  computes_using "NATP" hw (agree_natp x)

theorem computes_posp (x : Value) :
    Computes w (acl2Sym "POSP") [x] (Builtin.posp x) := by
  computes_using "POSP" hw (agree_posp x)

theorem computes_rationalp (x : Value) :
    Computes w (lispSym "RATIONALP") [x] (Builtin.rationalp x) := by
  computes_using "RATIONALP" hw (agree_rationalp x)

theorem computes_complexRationalp (x : Value) :
    Computes w (acl2Sym "COMPLEX-RATIONALP") [x] (Builtin.complexRationalp x) := by
  computes_using "COMPLEX-RATIONALP" hw (agree_complexRationalp x)

theorem computes_fix (x : Value) :
    Computes w (acl2Sym "FIX") [x] (Builtin.fix x) := by
  computes_using "FIX" hw (agree_fix x)

theorem computes_numerator (x : Value) :
    Computes w (lispSym "NUMERATOR") [x] (Builtin.numerator x) := by
  computes_using "NUMERATOR" hw (agree_numerator x)

theorem computes_denominator (x : Value) :
    Computes w (lispSym "DENOMINATOR") [x] (Builtin.denominator x) := by
  computes_using "DENOMINATOR" hw (agree_denominator x)

theorem computes_realpart (x : Value) :
    Computes w (lispSym "REALPART") [x] (Builtin.realpart x) := by
  computes_using "REALPART" hw (agree_realpart x)

theorem computes_imagpart (x : Value) :
    Computes w (lispSym "IMAGPART") [x] (Builtin.imagpart x) := by
  computes_using "IMAGPART" hw (agree_imagpart x)

theorem computes_complex (x y : Value) :
    Computes w (lispSym "COMPLEX") [x, y] (Builtin.complex x y) := by
  computes_using "COMPLEX" hw (agree_complex x y)

theorem computes_charCode (x : Value) :
    Computes w (lispSym "CHAR-CODE") [x] (Builtin.charCode x) := by
  computes_using "CHAR-CODE" hw (agree_charCode x)

theorem computes_codeChar (x : Value) :
    Computes w (acl2Sym "CODE-CHAR") [x] (Builtin.codeChar x) := by
  computes_using "CODE-CHAR" hw (agree_codeChar x)

end Builtins

--------------------------------------------------------------------------------

end ACL2.Model
