/-
Copyright (C) 2026 Beneficial AI Foundation
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
-/

--------------------------------------------------------------------------------

import ACL2Model.WellFormedness
import ACL2Model.ACL2Lean.Translation
import ACL2Lean.EvalOpt
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

--------------------------------------------------------------------------------

/-!
# The Built-in Functions Agree

ACL2Lean's interpreter has its own version of `CAR`, `BINARY-+` and the other built-in
functions, as Lean functions on `SExpr` (in the namespace `ACL2.Logic`).
This file proves that they agree with ours (in `ACL2.Model.Builtin`): translating the
arguments and applying their function gives the translation of what our function gives.

For example, for `CAR`:

    Logic.car x.toSExpr = (Builtin.car x).toSExpr

`EQUAL` needs its arguments to be well-formed, since only then do different values have
different translations. No other function here needs it.
-/

--------------------------------------------------------------------------------

namespace ACL2.Model

open ACL2.Logic (lispSym acl2Sym)

--------------------------------------------------------------------------------

/-!
## Truth Values
-/

theorem toSExpr_ofBool (b : Bool) : (Value.ofBool b).toSExpr = if b then .t else .nil := by
  cases b <;> simp [Value.ofBool]

/-- Only `NIL` is translated to `NIL`. -/
@[simp] theorem toSExpr_eq_nil_iff (x : Value) : x.toSExpr = .nil ↔ x = .nil := by
  constructor
  · intro h
    cases x with
    | symbol sym =>
      by_cases hNil : sym = lispSym "NIL"
      · rw [hNil]; rfl
      · simp only [Value.toSExpr, symbolToSExpr, hNil, ↓reduceIte] at h
        split at h <;> simp at h
    | _ => simp [Value.toSExpr, Logic.mkParts] at h
  · rintro rfl
    exact Value.toSExpr_nil

/-- The two projects agree on which values count as true. -/
@[simp] theorem toBool_toSExpr (x : Value) : Logic.toBool x.toSExpr = decide (x ≠ .nil) := by
  by_cases h : x = .nil
  · subst h; simp
  · have h' : x.toSExpr ≠ .nil := by simpa using h
    cases hx : x.toSExpr <;> simp_all

theorem agree_equal (env : PackageEnv) {x y : Value} (hx : WellFormed env x)
    (hy : WellFormed env y) :
    Logic.equal x.toSExpr y.toSExpr = (Builtin.equal x y).toSExpr := by
  have : x.toSExpr = y.toSExpr ↔ x = y :=
    ⟨Value.toSExpr_injective env hx hy, fun h => by rw [h]⟩
  simp [Builtin.equal, toSExpr_ofBool, this]

theorem agree_not (x : Value) : Logic.not x.toSExpr = (Builtin.not x).toSExpr := by
  by_cases h : x = .nil <;> simp [Builtin.not, toSExpr_ofBool, h]

theorem agree_implies (x y : Value) :
    Logic.implies x.toSExpr y.toSExpr = (Builtin.implies x y).toSExpr := by
  by_cases hx : x = .nil <;> by_cases hy : y = .nil <;>
    simp [Builtin.implies, toSExpr_ofBool, hx, hy]

theorem agree_iff (x y : Value) :
    Logic.iff x.toSExpr y.toSExpr = (Builtin.iff x y).toSExpr := by
  by_cases hx : x = .nil <;> by_cases hy : y = .nil <;>
    simp [Builtin.iff, toSExpr_ofBool, hx, hy]

/-- Only `T` is translated to `T`, among our values stored under the right package. -/
theorem agree_booleanp (env : PackageEnv) {x : Value} (hx : WellFormed env x) :
    Logic.booleanp x.toSExpr = (Builtin.booleanp x).toSExpr := by
  have : x.toSExpr = .t ↔ x = .t := by
    rw [← Value.toSExpr_t]
    exact ⟨Value.toSExpr_injective env hx (wellFormed_t env), fun h => by rw [h]⟩
  simp [Builtin.booleanp, toSExpr_ofBool, this]

--------------------------------------------------------------------------------

/-!
## Kinds of Values

A number, a character, a string, a pair and a symbol are each translated to a value of the
same kind, so a function that only looks at the kind agrees.
-/

/-- Unfold a function on a value of each kind; the case of a symbol has three forms. -/
local macro "by_kind" x:ident "using" ts:Lean.Parser.Tactic.simpLemma,* : tactic =>
  `(tactic| cases $x:ident with
    | symbol sym =>
      rcases symbolToSExpr_cases sym with h | ⟨_, h⟩ | ⟨_, h⟩ <;>
        simp [Value.toSExpr, h, $ts,*]
    | _ => simp [Value.toSExpr, Logic.mkParts, $ts,*])

theorem agree_cons (x y : Value) :
    Logic.cons x.toSExpr y.toSExpr = (Builtin.cons x y).toSExpr :=
  rfl

theorem agree_car (x : Value) : Logic.car x.toSExpr = (Builtin.car x).toSExpr := by
  by_kind x using Builtin.car

theorem agree_cdr (x : Value) : Logic.cdr x.toSExpr = (Builtin.cdr x).toSExpr := by
  by_kind x using Builtin.cdr

theorem agree_consp (x : Value) : Logic.consp x.toSExpr = (Builtin.consp x).toSExpr := by
  by_kind x using Builtin.consp

theorem agree_atom (x : Value) : Logic.atom x.toSExpr = (Builtin.atom x).toSExpr := by
  by_kind x using Builtin.atom

theorem agree_symbolp (x : Value) : Logic.symbolp x.toSExpr = (Builtin.symbolp x).toSExpr := by
  by_kind x using Builtin.symbolp

theorem agree_characterp (x : Value) :
    Logic.characterp x.toSExpr = (Builtin.characterp x).toSExpr := by
  by_kind x using Builtin.characterp

theorem agree_stringp (x : Value) : Logic.stringp x.toSExpr = (Builtin.stringp x).toSExpr := by
  by_kind x using Builtin.stringp

theorem agree_acl2Numberp (x : Value) :
    Logic.acl2Numberp x.toSExpr = (Builtin.acl2Numberp x).toSExpr := by
  by_kind x using Builtin.acl2Numberp

theorem agree_len (x : Value) : Logic.len x.toSExpr = (Builtin.len x).toSExpr := by
  have natNumber (n : Nat) : (Value.number n 0).toSExpr = .atom (.number (.int n)) := by
    simp [Value.toSExpr, Logic.mkParts, Number.fromParts, Number.fromRat]
  induction x with
  | cons a d _ ih =>
    rw [Builtin.len, natNumber] at ih ⊢
    simp [ih, Builtin.lenNat, Int.add_comm]
  | symbol sym =>
    rw [Builtin.len, natNumber]
    rcases symbolToSExpr_cases sym with h | ⟨_, h⟩ | ⟨_, h⟩ <;>
      simp [Value.toSExpr, h, Logic.len, Builtin.lenNat]
  | _ =>
    rw [Builtin.len, natNumber]
    simp [Value.toSExpr, Logic.mkParts, Logic.len, Builtin.lenNat]

--------------------------------------------------------------------------------

/-!
## Numbers

Both projects treat a value that is not a number as 0, and compute with the real and the
imaginary part. ACL2Lean has a faster path for rationals, so the first step of each proof
is that its function is the computation on the two parts.
-/

-- Keep the test for a complex number folded: the proofs below split on it.
attribute [-simp] Logic.isComplex

/-- The two parts of a number are the same in both. -/
@[simp] theorem numberParts_toSExpr (x : Value) :
    Logic.numberParts x.toSExpr = Builtin.numberParts x := by
  cases x with
  | number re im => exact Logic.numberParts_mkParts re im
  | symbol sym =>
    rcases symbolToSExpr_cases sym with h | ⟨_, h⟩ | ⟨_, h⟩ <;>
      simp [Value.toSExpr, h, Logic.numberParts, Logic.rationalValue, Builtin.numberParts]
  | _ => rfl

/-- A value that is not a complex number has the parts `(q, 0)`, with `q` its fraction. -/
theorem parts_of_not_complex {a : SExpr} (h : Logic.isComplex a = false) :
    Logic.numberParts a = (mkRat (Logic.toRat a).1 (Logic.toRat a).2, 0) := by
  rw [Logic.numberParts_of_not_complex a h, ← (Logic.rationalValue_num_den a).1,
    ← (Logic.rationalValue_num_den a).2, Rat.mkRat_self]

theorem toRat_den_pos (a : SExpr) : 0 < (Logic.toRat a).2 := by
  rw [← (Logic.rationalValue_num_den a).2]
  exact Rat.den_pos _

theorem neg_parts (a : SExpr) :
    Logic.neg a = Logic.mkParts (-(Logic.numberParts a).1) (-(Logic.numberParts a).2) := by
  cases h : Logic.isComplex a
  · simp [Logic.neg, h, parts_of_not_complex h, Logic.mkNumber_eq_fromRat, Logic.mkParts_zero,
      Rat.neg_mkRat]
  · simp [Logic.neg, h]

theorem times_parts (a b : SExpr) :
    Logic.times a b =
      Logic.mkParts
        ((Logic.numberParts a).1 * (Logic.numberParts b).1
          - (Logic.numberParts a).2 * (Logic.numberParts b).2)
        ((Logic.numberParts a).1 * (Logic.numberParts b).2
          + (Logic.numberParts a).2 * (Logic.numberParts b).1) := by
  cases ha : Logic.isComplex a <;> cases hb : Logic.isComplex b
  · simp [Logic.times, ha, hb, parts_of_not_complex, Logic.mkNumber_eq_fromRat,
      ← Logic.mkParts_zero, Rat.mkRat_mul_mkRat]
  all_goals simp [Logic.times, ha, hb]

theorem lt_parts (a b : SExpr) :
    Logic.lt a b =
      if (Logic.numberParts a).1 < (Logic.numberParts b).1 ∨
        ((Logic.numberParts a).1 = (Logic.numberParts b).1 ∧
          (Logic.numberParts a).2 < (Logic.numberParts b).2) then .t else .nil := by
  cases ha : Logic.isComplex a <;> cases hb : Logic.isComplex b
  · have hda := toRat_den_pos a
    have hdb := toRat_den_pos b
    have : (mkRat (Logic.toRat a).1 (Logic.toRat a).2 < mkRat (Logic.toRat b).1 (Logic.toRat b).2)
        ↔ (Logic.toRat a).1 * (Logic.toRat b).2 < (Logic.toRat b).1 * (Logic.toRat a).2 := by
      rw [Rat.mkRat_eq_div, Rat.mkRat_eq_div, div_lt_div_iff₀ (by exact_mod_cast hda)
        (by exact_mod_cast hdb)]
      exact_mod_cast Iff.rfl
    simp [Logic.lt, ha, hb, parts_of_not_complex, this]
  all_goals simp [Logic.lt, ha, hb]

theorem reciprocal_parts (a : SExpr) :
    Logic.reciprocal a =
      Logic.mkParts
        ((Logic.numberParts a).1 / ((Logic.numberParts a).1 * (Logic.numberParts a).1
          + (Logic.numberParts a).2 * (Logic.numberParts a).2))
        (-(Logic.numberParts a).2 / ((Logic.numberParts a).1 * (Logic.numberParts a).1
          + (Logic.numberParts a).2 * (Logic.numberParts a).2)) := by
  have hOne : Logic.numberParts (.atom (.number (.int 1))) = (1, 0) := rfl
  cases ha : Logic.isComplex a
  · have hd : ((Logic.toRat a).2 : Rat) ≠ 0 := by exact_mod_cast (toRat_den_pos a).ne'
    have hOne' : Logic.isComplex (.atom (.number (.int 1))) = false := rfl
    have hOneRat : Logic.toRat (.atom (.number (.int 1))) = (1, 1) := rfl
    simp only [Logic.reciprocal, Logic.div, ha, hOne', hOneRat, Bool.or_self, Bool.false_eq_true,
      ↓reduceIte, parts_of_not_complex ha]
    generalize (Logic.toRat a).1 = n at *
    generalize (Logic.toRat a).2 = d at *
    by_cases hn : n = 0
    · subst hn; simp [Logic.mkParts, Number.fromParts, Number.fromRat]
    · have hn' : (n : Rat) ≠ 0 := by exact_mod_cast hn
      simp only [beq_iff_eq, hn, ↓reduceIte, Logic.mkNumber_eq_fromRat, ← Logic.mkParts_zero]
      congr 1
      · rcases lt_or_gt_of_ne hn with h | h
        · have : ((n.natAbs : ℕ) : Rat) = -n := by
            rw [Nat.cast_natAbs, abs_of_neg h]; push_cast; ring
          simp only [h, ↓reduceIte, Rat.mkRat_eq_div]
          push_cast [this]
          field_simp
          ring
        · have : ((n.natAbs : ℕ) : Rat) = n := by
            rw [Nat.cast_natAbs, abs_of_pos h]
          simp only [not_lt.mpr h.le, ↓reduceIte, Rat.mkRat_eq_div]
          push_cast [this]
          field_simp
          ring
      · simp
  · simp [Logic.reciprocal, Logic.div, ha, hOne]

theorem agree_binaryPlus (x y : Value) :
    Logic.plus x.toSExpr y.toSExpr = (Builtin.binaryPlus x y).toSExpr := by
  simp [Logic.plus_parts, Builtin.binaryPlus, Value.toSExpr]

theorem agree_unaryMinus (x : Value) :
    Logic.neg x.toSExpr = (Builtin.unaryMinus x).toSExpr := by
  simp [neg_parts, Builtin.unaryMinus, Value.toSExpr]

theorem agree_binaryTimes (x y : Value) :
    Logic.times x.toSExpr y.toSExpr = (Builtin.binaryTimes x y).toSExpr := by
  simp [times_parts, Builtin.binaryTimes, Value.toSExpr]

theorem agree_unarySlash (x : Value) :
    Logic.reciprocal x.toSExpr = (Builtin.unarySlash x).toSExpr := by
  by_cases h : (Builtin.numberParts x).1 = 0 ∧ (Builtin.numberParts x).2 = 0
  · simp [reciprocal_parts, Builtin.unarySlash, Value.toSExpr, h.1, h.2]
  · simp [reciprocal_parts, Builtin.unarySlash, Value.toSExpr, h]

theorem agree_lessThan (x y : Value) :
    Logic.lt x.toSExpr y.toSExpr = (Builtin.lessThan x y).toSExpr := by
  rw [lt_parts]
  simp [Builtin.lessThan, toSExpr_ofBool]

/-- A translated integer. -/
@[simp] theorem toSExpr_int (n : Int) :
    (Value.number n 0).toSExpr = .atom (.number (.int n)) := by
  simp [Value.toSExpr, Logic.mkParts, Number.fromParts, Number.fromRat]

@[simp] theorem toSExpr_nat (n : Nat) :
    (Value.number n 0).toSExpr = .atom (.number (.int n)) :=
  toSExpr_int n

@[simp] theorem toSExpr_zero : (Value.number 0 0).toSExpr = .atom (.number (.int 0)) :=
  toSExpr_int 0

@[simp] theorem toSExpr_one : (Value.number 1 0).toSExpr = .atom (.number (.int 1)) :=
  toSExpr_int 1

/-- A translated fraction that is not an integer. -/
theorem toSExpr_fraction {q : Rat} (h : q.den ≠ 1) :
    ∃ hq, (Value.number q 0).toSExpr = .atom (.number (.rational q.num q.den hq)) := by
  have hq : canonRat q.num q.den = true := by
    have hPos := q.den_pos
    have hReduced : q.num.natAbs.gcd q.den = 1 := q.reduced
    simp only [canonRat, hReduced, Bool.and_eq_true, decide_eq_true_eq, beq_self_eq_true, and_true]
    omega
  exact ⟨hq, by simp [Value.toSExpr, Logic.mkParts, Number.fromParts, Number.fromRat, h]⟩

/-- A translated complex number. -/
theorem toSExpr_complex (re : Rat) {im : Rat} (h : im ≠ 0) :
    ∃ him, (Value.number re im).toSExpr = .atom (.number (.complex re im him)) := by
  have h' : im.num ≠ 0 := by simpa using h
  exact ⟨h', by simp [Value.toSExpr, Logic.mkParts, Number.fromParts, h]⟩

/-- A number is an integer, a fraction that is not an integer, or a complex number. -/
@[elab_as_elim]
theorem number_cases {P : Rat → Rat → Prop} (int : ∀ n : Int, P n 0)
    (fraction : ∀ q : Rat, q.den ≠ 1 → P q 0)
    (complex : ∀ re im : Rat, im ≠ 0 → P re im) (re im : Rat) : P re im := by
  by_cases him : im = 0
  · subst him
    by_cases hre : re.den = 1
    · have : re = re.num := by apply Rat.ext <;> simp [hre]
      rw [this]
      exact int _
    · exact fraction re hre
  · exact complex re im him

/-- Unfold a function on a value of each kind, with the three kinds of numbers. -/
macro "by_number" x:ident "using" ts:Lean.Parser.Tactic.simpLemma,* : tactic =>
  `(tactic| cases $x:ident with
    | number re im =>
      induction re, im using number_cases with
      | int n => simp [toSExpr_ofBool, $ts,*]
      | fraction q h =>
        obtain ⟨_, e⟩ := toSExpr_fraction h
        simp [e, h, toSExpr_ofBool, $ts,*]
      | complex re im h =>
        obtain ⟨_, e⟩ := toSExpr_complex re h
        simp [e, h, toSExpr_ofBool, $ts,*]
    | symbol sym =>
      rcases symbolToSExpr_cases sym with h | ⟨_, h⟩ | ⟨_, h⟩ <;>
        simp [Value.toSExpr, h, $ts,*]
    | _ => simp [Value.toSExpr, $ts,*])

theorem agree_integerp (x : Value) : Logic.integerp x.toSExpr = (Builtin.integerp x).toSExpr := by
  by_number x using Builtin.integerp

theorem agree_natp (x : Value) : Logic.natp x.toSExpr = (Builtin.natp x).toSExpr := by
  by_number x using Builtin.natp

theorem agree_posp (x : Value) : Logic.posp x.toSExpr = (Builtin.posp x).toSExpr := by
  by_number x using Builtin.posp

theorem agree_rationalp (x : Value) :
    Logic.rationalp x.toSExpr = (Builtin.rationalp x).toSExpr := by
  by_number x using Builtin.rationalp

theorem agree_complexRationalp (x : Value) :
    Logic.complexRationalp x.toSExpr = (Builtin.complexRationalp x).toSExpr := by
  by_number x using Builtin.complexRationalp, Logic.isComplex

theorem agree_fix (x : Value) : Logic.fix x.toSExpr = (Builtin.fix x).toSExpr := by
  by_number x using Builtin.fix

theorem agree_numerator (x : Value) :
    Logic.numerator x.toSExpr = (Builtin.numerator x).toSExpr := by
  by_number x using Builtin.numerator

theorem agree_denominator (x : Value) :
    Logic.denominator x.toSExpr = (Builtin.denominator x).toSExpr := by
  by_number x using Builtin.denominator

theorem agree_realpart (x : Value) :
    Logic.realpart x.toSExpr = (Builtin.realpart x).toSExpr := by
  have (q : Rat) : (Value.number q 0).toSExpr = .atom (.number (Number.fromRat q)) := rfl
  by_number x using Builtin.realpart, Builtin.numberParts, this, Number.fromRat

theorem agree_imagpart (x : Value) :
    Logic.imagpart x.toSExpr = (Builtin.imagpart x).toSExpr := by
  have (q : Rat) : (Value.number q 0).toSExpr = .atom (.number (Number.fromRat q)) := rfl
  by_number x using Builtin.imagpart, Builtin.numberParts, this, Number.fromRat

/-- A value counts as the same rational number in both. -/
theorem rationalValue_toSExpr (x : Value) :
    Logic.rationalValue x.toSExpr = Builtin.rationalOrZero x := by
  cases x with
  | number re im =>
    by_cases him : im = 0
    · subst him
      exact (Logic.rationalValue_fromRat re).trans (by simp [Builtin.rationalOrZero])
    · simp [Value.toSExpr, Logic.mkParts, Number.fromParts, him, Logic.rationalValue,
        Builtin.rationalOrZero]
  | symbol sym =>
    rcases symbolToSExpr_cases sym with h | ⟨_, h⟩ | ⟨_, h⟩ <;>
      simp [Value.toSExpr, h, Logic.rationalValue, Builtin.rationalOrZero]
  | _ => rfl

theorem agree_complex (x y : Value) :
    Logic.complex x.toSExpr y.toSExpr = (Builtin.complex x y).toSExpr := by
  simp [Logic.complex, rationalValue_toSExpr, Builtin.complex, Value.toSExpr]

--------------------------------------------------------------------------------

/-!
## Characters and Strings
-/

theorem agree_charCode (x : Value) :
    Logic.charCode x.toSExpr = (Builtin.charCode x).toSExpr := by
  by_kind x using Builtin.charCode

theorem agree_codeChar (x : Value) :
    Logic.codeChar x.toSExpr = (Builtin.codeChar x).toSExpr := by
  have bound (n : Int) : (n : Rat) < 256 ↔ n < 256 := by exact_mod_cast Iff.rfl
  have character (c : UInt8) : (Value.character c).toSExpr = .atom (.char c) := rfl
  by_number x using Builtin.codeChar, bound, character, apply_ite Value.toSExpr

/-- The two versions of `MAKE-CHARACTER-LIST` give the same codes. -/
theorem makeCharacterList_toSExpr (x : Value) :
    Logic.makeCharacterList x.toSExpr
      = Builtin.characterCodes (Builtin.makeCharacterList x) := by
  induction x with
  | cons a d _ ih =>
    cases a with
    | symbol sym =>
      rcases symbolToSExpr_cases sym with h | ⟨_, h⟩ | ⟨_, h⟩ <;>
        simp [Value.toSExpr, h, Logic.makeCharacterList, Builtin.makeCharacterList,
          Builtin.characterCodes, ih]
    | _ =>
      simp [Value.toSExpr, Logic.mkParts, Logic.makeCharacterList, Builtin.makeCharacterList,
        Builtin.characterCodes, ih]
  | symbol sym =>
    rcases symbolToSExpr_cases sym with h | ⟨_, h⟩ | ⟨_, h⟩ <;>
      simp [Value.toSExpr, h, Logic.makeCharacterList, Builtin.makeCharacterList,
        Builtin.characterCodes, Value.nil]
  | _ => rfl

theorem listOfCharacters_toSExpr (codes : List UInt8) :
    (Builtin.listOfCharacters codes).toSExpr
      = (codes.map fun c => SExpr.atom (.char c)).foldr .cons .nil := by
  induction codes with
  | nil => simp [Builtin.listOfCharacters]
  | cons c codes ih => simp [Builtin.listOfCharacters, Value.toSExpr, ih]

/-- `COERCE` compares its second argument with the symbol `LIST`. -/
theorem agree_coerce (env : PackageEnv) (x : Value) {y : Value} (hy : WellFormed env y) :
    Logic.coerce x.toSExpr y.toSExpr = (Builtin.coerce x y).toSExpr := by
  have hList : Builtin.listSymbol.toSExpr = .atom (.symbol { name := "LIST" }) := by
    decide +kernel
  have : y.toSExpr = .atom (.symbol { name := "LIST" }) ↔ y = Builtin.listSymbol := by
    rw [← hList]
    exact ⟨Value.toSExpr_injective env hy (env.canonical_commonLisp _), fun h => by rw [h]⟩
  simp only [Logic.coerce, Builtin.coerce, beq_iff_eq, this]
  split
  · cases x with
    | string codes => simp [Value.toSExpr, listOfCharacters_toSExpr]
    | symbol sym =>
      rcases symbolToSExpr_cases sym with h | ⟨_, h⟩ | ⟨_, h⟩ <;> simp [Value.toSExpr, h]
    | _ => simp [Value.toSExpr, Logic.mkParts]
  · simp [Value.toSExpr, makeCharacterList_toSExpr]

--------------------------------------------------------------------------------

end ACL2.Model
