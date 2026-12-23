/-
Copyright (C) 2026 Beneficial AI Foundation
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
-/

--------------------------------------------------------------------------------

import ACL2Model.ACL2Lean.Interpreter
import ACL2Model.Truth

--------------------------------------------------------------------------------

/-!
# The Two Models Give a Term the Same Value

`Interpreter.lean` compares single functions. This file compares whole terms
(`runs_term`): if the interpreter computes each function that occurs in a term, then the
interpreter, with enough steps, gives the translation of the value that the term has in our
model.

So a theorem that is true in our model is also true for ACL2Lean's interpreter
(`trueInInterpreter_of_trueInModel`): its value there is not `NIL`, for all the values of
the variables that are translations of well-formed values.
-/

--------------------------------------------------------------------------------

namespace ACL2.Model

open ACL2.Logic (lispSym Term callIf constNil)

--------------------------------------------------------------------------------

/-!
## The Variables and the Functions of a Term
-/

mutual

/-- The variables that occur in a term. -/
def varsOf : Term → List Logic.Symbol
  | .var x => [x]
  | .const _ => []
  | .call _ ts => varsOfTerms ts

/-- The variables that occur in some terms. -/
def varsOfTerms : List Term → List Logic.Symbol
  | [] => []
  | t :: ts => varsOf t ++ varsOfTerms ts

end

mutual

/-- The functions that occur in a term, with their number of arguments. -/
def callsOf : Term → List (Logic.Symbol × Nat)
  | .var _ => []
  | .const _ => []
  | .call f ts => (f, ts.length) :: callsOfTerms ts

/-- The functions that occur in some terms, with their number of arguments. -/
def callsOfTerms : List Term → List (Logic.Symbol × Nat)
  | [] => []
  | t :: ts => callsOf t ++ callsOfTerms ts

end

--------------------------------------------------------------------------------

/-!
## The Values of a Term
-/

/-- `IF`: both branches have a value here, so it can be treated like the other functions. -/
theorem computes_if (w : World) (x y z : Value) :
    Computes w (lispSym "IF") [x, y, z] (Builtin.«if» x y z) := by
  intro e ts hArgs
  match ts, hArgs with
  | [c, t₁, t₂], .cons hc (.cons h₁ (.cons h₂ .nil)) =>
    refine runs_if (c := c) (t₁ := t₁) (t₂ := t₂) hc (fun h => ?_) (fun h => ?_)
    · simpa [Builtin.«if», h] using h₁
    · simpa [Builtin.«if», h] using h₂

/-- The interpreter computes the function `f` with `n` arguments as our model does. -/
def Agrees (env : PackageEnv) (world : Dictionary) (w : World) (f : Logic.Symbol) (n : Nat) :
    Prop :=
  ∀ args : List Value, args.length = n → (∀ x ∈ args, WellFormed env x) →
    Computes w f args (applyFunction env world f args)

section Agrees

variable {env : PackageEnv} {world : Dictionary} {w : World} {f : Logic.Symbol}

theorem agrees_unary {g : Value → Value} (h : ∀ x, WellFormed env x → Computes w f [x] (g x))
    (hf : ∀ x, applyFunction env world f [x] = g x) : Agrees env world w f 1 := by
  intro args hLength hArgs
  match args, hLength with
  | [x], _ => exact hf x ▸ h x (hArgs x (by simp))

theorem agrees_binary {g : Value → Value → Value}
    (h : ∀ x y, WellFormed env x → WellFormed env y → Computes w f [x, y] (g x y))
    (hf : ∀ x y, applyFunction env world f [x, y] = g x y) : Agrees env world w f 2 := by
  intro args hLength hArgs
  match args, hLength with
  | [x, y], _ => exact hf x y ▸ h x y (hArgs x (by simp)) (hArgs y (by simp))

theorem agrees_ternary {g : Value → Value → Value → Value}
    (h : ∀ x y z, Computes w f [x, y, z] (g x y z))
    (hf : ∀ x y z, applyFunction env world f [x, y, z] = g x y z) :
    Agrees env world w f 3 := by
  intro args hLength _
  match args, hLength with
  | [x, y, z], _ => exact hf x y z ▸ h x y z

end Agrees

section Terms

-- The hypotheses are used in the recursive calls between the two theorems.
set_option linter.unusedSectionVars false

variable {env : PackageEnv} (hValid : env.Valid) {world : Dictionary}
  (hWorld : DictionaryPreserves (WellFormed env) world) {w : World} {e : Env}
  {a : Assignment} (hAssignment : ∀ x, WellFormed env (a x))

include hValid hWorld hAssignment

mutual

/-- The interpreter and our model give a term the same value. -/
theorem runs_term (t : Term)
    (hVars : ∀ x ∈ varsOf t, Runs w e (termToSExpr (.var x)) (a x).toSExpr)
    (hCalls : ∀ call ∈ callsOf t, Agrees env world w call.1 call.2) :
    Runs w e (termToSExpr t) (evalTerm env world a t).toSExpr := by
  match t with
  | .var x => simpa using hVars x (by simp [varsOf])
  | .const c => simpa using runs_const c
  | .call f ts =>
    rw [evalTerm_call]
    refine (hCalls (f, ts.length) (by simp [callsOf]) _ (by simp) ?_).runs
      (runs_terms ts (fun x h => hVars x (by simpa [varsOf] using h))
        fun call h => hCalls call (by simp [callsOf, h]))
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    exact fun t _ => evalTerm_wellFormedIn hValid hWorld hAssignment t

/-- The same for the arguments of a call. -/
theorem runs_terms (ts : List Term)
    (hVars : ∀ x ∈ varsOfTerms ts, Runs w e (termToSExpr (.var x)) (a x).toSExpr)
    (hCalls : ∀ call ∈ callsOfTerms ts, Agrees env world w call.1 call.2) :
    RunsAll w e ts (ts.map (evalTerm env world a)) := by
  match ts with
  | [] => exact .nil
  | t :: ts =>
    exact .cons
      (runs_term t (fun x h => hVars x (by simp [varsOfTerms, h]))
        fun call h => hCalls call (by simp [callsOfTerms, h]))
      (runs_terms ts (fun x h => hVars x (by simp [varsOfTerms, h]))
        fun call h => hCalls call (by simp [callsOfTerms, h]))

end

end Terms

--------------------------------------------------------------------------------

/-!
## True Theorems
-/

/-- The variables `xs` with their values in ACL2Lean, given by the assignment `a`. -/
def envOf (a : Assignment) (xs : List Logic.Symbol) : Env :=
  ⟨xs.filterMap fun x => (variableSymbol (.var x)).map fun s => (s, (a x).toSExpr)⟩

/-- The interpreter accepts the names of the variables, and different variables stay different. -/
def GoodNames (xs : List Logic.Symbol) : Prop :=
  ∀ x ∈ xs, (variableSymbol (.var x)).any legalVariable = true ∧
    ∀ y ∈ xs, variableSymbol (.var y) = variableSymbol (.var x) → y = x

instance (xs : List Logic.Symbol) : Decidable (GoodNames xs) :=
  inferInstanceAs (Decidable (∀ x ∈ xs, _ ∧ ∀ y ∈ xs, _ → _))

theorem runs_envOf (w : World) (a : Assignment) {xs : List Logic.Symbol} (hNames : GoodNames xs)
    {x : Logic.Symbol} (hx : x ∈ xs) :
    Runs w (envOf a xs) (termToSExpr (.var x)) (a x).toSExpr := by
  obtain ⟨hLegal, hSame⟩ := hNames x hx
  obtain ⟨s, hs, hLegal⟩ := (Option.any_eq_true _ _).mp hLegal
  have hSymbol : symbolToSExpr x = .atom (.symbol s) := by
    simp only [variableSymbol] at hs
    split at hs
    · rename_i h
      rw [h, Option.some.inj hs]
    · exact absurd hs (by simp)
  refine runs_var hSymbol hLegal ?_
  simp only [envOf, Env.get?]
  clear hNames
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    by_cases hy : variableSymbol (.var y) = some s
    · obtain rfl := hSame y (by simp) (hy.trans hs.symm)
      simp [hy]
    · have hne : y ≠ x := fun h => hy (h ▸ hs)
      have ih := ih (by simpa [Ne.symm hne] using hx) fun z hz => hSame z (by simp [hz])
      cases h : variableSymbol (.var y) with
      | none => simpa [h] using ih
      | some s' =>
        have : (s == s') = false := by
          rw [beq_eq_false_iff_ne]
          rintro rfl
          exact hy h
        simpa [h, List.lookup, this] using ih

/--
A theorem `t` is true for ACL2Lean's interpreter: for all well-formed values of the
variables, the interpreter, with enough steps, gives `t` a value other than `NIL`.
-/
def TrueInInterpreter (env : PackageEnv) (w : World) (t : Term) : Prop :=
  ∀ a : Assignment, (∀ x, WellFormed env (a x)) →
    ∃ v, Runs w (envOf a (varsOf t)) (termToSExpr t) v ∧ v ≠ .nil

/-- A theorem that is true in our model is true for ACL2Lean's interpreter. -/
theorem trueInInterpreter_of_trueInModel {env : PackageEnv} (hValid : env.Valid)
    {world : Dictionary} (hWorld : DictionaryPreserves (WellFormed env) world) {w : World}
    {t : Term} (hNames : GoodNames (varsOf t))
    (hCalls : ∀ call ∈ callsOf t, Agrees env world w call.1 call.2)
    (h : TrueInModel env world (.neq t constNil)) : TrueInInterpreter env w t := by
  intro a ha
  refine ⟨_, runs_term hValid hWorld ha t (fun x hx => runs_envOf w a hNames hx) hCalls, ?_⟩
  rw [ne_eq, toSExpr_eq_nil_iff]
  exact h a ha

--------------------------------------------------------------------------------

end ACL2.Model
