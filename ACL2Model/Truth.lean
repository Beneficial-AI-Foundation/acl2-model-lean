/-
Copyright (C) 2026 Beneficial AI Foundation
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
-/

--------------------------------------------------------------------------------

import ACL2Model.Evaluation

--------------------------------------------------------------------------------

/-!
# Truth of Formulas in the Model

We define when a formula of the logic [PDL:5] holds under an assignment,
and when it is true in the model, i.e. holds under every assignment
of well-formed values to its variables.

Three notions must be kept apart:

- Equality in a formula: the formula `.eq t1 t2`
  holds when `t1` and `t2` evaluate to the same value.
  This is Lean's equality on values (`holds_eq`).

- ACL2's `EQUAL` function: `Builtin.equal x y` is a value,
  the symbol `T` when `x = y` and the symbol `NIL` otherwise
  (`Builtin.equal_eq_t`, `Builtin.equal_eq_nil`).

- A term counting as true: ACL2 treats every value other than `NIL` as true
  (`Value.IsNonNil`).
  A term axiom `t` stands for the formula `t ≠ NIL` [PDL:9.1],
  which holds when `t` evaluates to a value other than `NIL`
  (`holds_neq_constNil`).

They are linked by `Value.isNonNil_equal`:
`(EQUAL x y)` counts as true exactly when `x = y`.
-/

--------------------------------------------------------------------------------

namespace ACL2.Model

open ACL2.Logic (Symbol Term Formula Subst constNil)

--------------------------------------------------------------------------------

/-!
## Truth Values
-/

/-- `T` and `NIL` are different symbols. -/
@[simp] theorem Value.t_ne_nil : Value.t ≠ Value.nil := by
  decide

/--
A value counts as true in ACL2 when it is not `NIL`.
-/
def Value.IsNonNil (v : Value) : Prop :=
  v ≠ Value.nil

@[simp] theorem Value.ofBool_eq_t (b : Bool) : Value.ofBool b = Value.t ↔ b = true := by
  cases b <;> simp [Value.ofBool, Value.t_ne_nil.symm]

@[simp] theorem Value.ofBool_eq_nil (b : Bool) :
    Value.ofBool b = Value.nil ↔ b = false := by
  cases b <;> simp [Value.ofBool, Value.t_ne_nil]

@[simp] theorem Value.isNonNil_ofBool (b : Bool) :
    (Value.ofBool b).IsNonNil ↔ b = true := by
  cases b <;> simp [Value.IsNonNil, Value.ofBool, Value.t_ne_nil]

/-- `(EQUAL x y)` is `T` exactly when `x = y`. -/
@[simp] theorem Builtin.equal_eq_t (x y : Value) : Builtin.equal x y = Value.t ↔ x = y := by
  simp [Builtin.equal]

/-- `(EQUAL x y)` is `NIL` exactly when `x ≠ y`. -/
@[simp] theorem Builtin.equal_eq_nil (x y : Value) :
    Builtin.equal x y = Value.nil ↔ x ≠ y := by
  simp [Builtin.equal]

/-- `(EQUAL x y)` counts as true exactly when `x = y`. -/
@[simp] theorem Value.isNonNil_equal (x y : Value) :
    (Builtin.equal x y).IsNonNil ↔ x = y := by
  simp [Builtin.equal]

@[simp] theorem Value.ofBool_true : Value.ofBool true = Value.t := rfl

@[simp] theorem Value.ofBool_false : Value.ofBool false = Value.nil := rfl

@[simp] theorem Value.isNonNil_t : Value.t.IsNonNil := Value.t_ne_nil

@[simp] theorem Value.not_isNonNil_nil : ¬ Value.nil.IsNonNil := fun h => h rfl

/--
`(IF c x y)` counts as true exactly when
`c` counts as true and so does `x`, or `c` is `NIL` and `y` counts as true.
-/
@[simp] theorem Value.isNonNil_if (c x y : Value) :
    (Builtin.«if» c x y).IsNonNil
      ↔ (c.IsNonNil ∧ x.IsNonNil) ∨ (¬ c.IsNonNil ∧ y.IsNonNil) := by
  by_cases h : c = Value.nil <;> simp [Builtin.«if», Value.IsNonNil, h]

/-- `(NOT p)` counts as true exactly when `p` does not. -/
@[simp] theorem Value.isNonNil_not (p : Value) :
    (Builtin.not p).IsNonNil ↔ ¬ p.IsNonNil := by
  simp [Builtin.not, Value.IsNonNil]

/-- `(IMPLIES p q)` counts as true exactly when `p` counting as true implies `q` does. -/
@[simp] theorem Value.isNonNil_implies (p q : Value) :
    (Builtin.implies p q).IsNonNil ↔ (p.IsNonNil → q.IsNonNil) := by
  rw [Builtin.implies, Value.isNonNil_ofBool, decide_eq_true_eq]
  by_cases hp : p = Value.nil <;> simp [Value.IsNonNil, hp]

/-- `(RATIONALP v)` counts as true exactly when `v` is a rational number. -/
theorem Value.isNonNil_rationalp (v : Value) :
    (Builtin.rationalp v).IsNonNil ↔ ∃ re, v = .number re 0 := by
  cases v <;> simp [Builtin.rationalp]

/-- `(INTEGERP v)` counts as true exactly when `v` is a rational with denominator 1. -/
theorem Value.isNonNil_integerp (v : Value) :
    (Builtin.integerp v).IsNonNil ↔ ∃ re : Rat, re.den = 1 ∧ v = .number re 0 := by
  cases v <;> simp [Builtin.integerp]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h2, h1⟩
  · rintro ⟨h1, h2⟩; exact ⟨h2, h1⟩

/--
`(< x y)` counts as true exactly when the parts of `x` are below those of `y`
in the lexicographic order (D9).
-/
@[simp] theorem Value.isNonNil_lessThan (x y : Value) :
    (Builtin.lessThan x y).IsNonNil
      ↔ (Builtin.numberParts x).1 < (Builtin.numberParts y).1
        ∨ ((Builtin.numberParts x).1 = (Builtin.numberParts y).1
           ∧ (Builtin.numberParts x).2 < (Builtin.numberParts y).2) := by
  simp [Builtin.lessThan]

--------------------------------------------------------------------------------

/-!
## Truth of Formulas
-/

/--
A formula holds under a dictionary and an assignment [PDL:5].
-/
def Holds (env : PackageEnv) (world : Dictionary) (a : Assignment) (φ : Formula) : Prop :=
  match φ with
  | .eq lhs rhs => evalTerm env world a lhs = evalTerm env world a rhs
  | .not arg => ¬ Holds env world a arg
  | .or arg1 arg2 => Holds env world a arg1 ∨ Holds env world a arg2

/--
A formula is true in the model
when it holds under every assignment of well-formed values to the variables,
well-formed in the sense of `WellFormed env` (see `Packages.lean`).

The model is given by the package environment `env`
and the dictionary `world` of the non-built-in functions (D46).
-/
def TrueInModel (env : PackageEnv) (world : Dictionary) (φ : Formula) : Prop :=
  ∀ a : Assignment, (∀ x, WellFormed env (a x)) → Holds env world a φ

section HoldsLemmas

variable (env : PackageEnv) (world : Dictionary) (a : Assignment)
         (t lhs rhs : Term) (φ φ1 φ2 : Formula) (φs : List Formula)

/-- Equality in a formula is equality of the values. -/
@[simp] theorem holds_eq :
    Holds env world a (.eq lhs rhs) ↔ evalTerm env world a lhs = evalTerm env world a rhs :=
  Iff.rfl

@[simp] theorem holds_not : Holds env world a (.not φ) ↔ ¬ Holds env world a φ :=
  Iff.rfl

@[simp] theorem holds_or :
    Holds env world a (.or φ1 φ2) ↔ Holds env world a φ1 ∨ Holds env world a φ2 :=
  Iff.rfl

@[simp] theorem holds_neq :
    Holds env world a (.neq lhs rhs) ↔ evalTerm env world a lhs ≠ evalTerm env world a rhs :=
  Iff.rfl

@[simp] theorem holds_and :
    Holds env world a (.and φ1 φ2) ↔ Holds env world a φ1 ∧ Holds env world a φ2 := by
  simp [Formula.and]

@[simp] theorem holds_imp :
    Holds env world a (.imp φ1 φ2) ↔ (Holds env world a φ1 → Holds env world a φ2) := by
  simp [Formula.imp, imp_iff_not_or]

@[simp] theorem holds_impList :
    Holds env world a (.impList φs φ) ↔
      ((∀ ψ ∈ φs, Holds env world a ψ) → Holds env world a φ) := by
  induction φs with
  | nil => simp [Formula.impList]
  | cons ψ φs ih =>
    simp only [Formula.impList, List.foldr_cons] at ih ⊢
    simp [ih, and_imp]

@[simp] theorem holds_iff :
    Holds env world a (.iff φ1 φ2) ↔ (Holds env world a φ1 ↔ Holds env world a φ2) := by
  simp [Formula.iff, iff_def]

/--
The formula `t ≠ NIL`, which a term axiom `t` stands for,
holds when `t` counts as true.
-/
theorem holds_neq_constNil :
    Holds env world a (.neq t constNil) ↔ (evalTerm env world a t).IsNonNil := by
  simp [Value.IsNonNil, evalConst]

end HoldsLemmas

--------------------------------------------------------------------------------

/-!
## Truth and Substitution
-/

/--
A substituted formula holds
when the original formula holds with the substituted values.
-/
theorem holds_subst (env : PackageEnv) (world : Dictionary) (a : Assignment) (σ : Subst)
    (φ : Formula) :
    Holds env world a (φ.subst σ) ↔ Holds env world (substAssignment env world a σ) φ := by
  induction φ with
  | eq lhs rhs => simp [Formula.subst, evalTerm_subst]
  | not arg ih => simp [Formula.subst, ih]
  | or arg1 arg2 ih1 ih2 => simp [Formula.subst, ih1, ih2]

/--
Instances of true formulas are true,
provided that evaluation preserves well-formedness.

This is a check that the well-formedness contract is enough
for the instantiation rule of inference [PDL:5],
whose soundness this is.
-/
theorem trueInModel_subst (env : PackageEnv) (world : Dictionary)
    (hConst : ∀ c, WellFormed env (evalConst c))
    (hWorld : PreservesWellFormed (WellFormed env) env world)
    (φ : Formula) (σ : Subst) (h : TrueInModel env world φ) :
    TrueInModel env world (φ.subst σ) := by
  intro a ha
  rw [holds_subst]
  exact h _ (substAssignment_wellFormed (WellFormed env) env world a σ hConst hWorld ha)
