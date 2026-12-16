/-
Copyright (C) 2026 Beneficial AI Foundation
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
-/

--------------------------------------------------------------------------------

import Mathlib.SetTheory.Ordinal.Notation
import ACL2Model.Axioms.Numbers
import ACL2Model.Axioms.Ordinals

--------------------------------------------------------------------------------

/-!
# Well-Foundedness of `O<` on Valid Ordinals

`O<` [man:o<] is well-founded on the values that `O-P` [man:o-p] accepts,
the valid ordinals (D43).
It is not well-founded on all values:
on non-pairs it is `<`, and `-1, -2, -3, …` descends forever.

The proof maps every value to Mathlib's ordinal notation `ONote`,
whose `oadd e n a` stands for `ω^e · n + a`,
the ordinal that ACL2's `((e . n) . a)` stands for.
We prove one direction only:
if `x` and `y` are valid ordinals and `(O< x y)` is true,
then the image of `x` is below the image of `y`.
Well-foundedness then comes from the well-foundedness of `<` on `ONote`.

This is the only file of the model that imports Mathlib's ordinals.
-/

--------------------------------------------------------------------------------

namespace ACL2.Model

open ACL2.Logic
open scoped Ordinal

--------------------------------------------------------------------------------

/-!
## Valid Ordinals
-/

/-- `(NATP x)` counts as true exactly when `x` is a natural number. -/
theorem Builtin.isNonNil_natp {x : Value} :
    (Builtin.natp x).IsNonNil ↔ ∃ n : ℕ, x = .number n 0 := by
  constructor
  · intro h
    cases x with
    | number re im =>
      simp only [Builtin.natp, Value.isNonNil_ofBool, decide_eq_true_eq] at h
      obtain ⟨hIm, hDen, h0⟩ := h
      exact ⟨re.num.toNat, by rw [Rat.natCast_num_toNat hDen h0, hIm]⟩
    | _ => simp [Builtin.natp] at h
  · rintro ⟨n, rfl⟩
    simp [Builtin.natp]

/-- `(POSP x)` counts as true exactly when `x` is a positive natural number. -/
theorem Builtin.isNonNil_posp {x : Value} :
    (Builtin.posp x).IsNonNil ↔ ∃ n : ℕ, 0 < n ∧ x = .number n 0 := by
  constructor
  · intro h
    cases x with
    | number re im =>
      simp only [Builtin.posp, Value.isNonNil_ofBool, decide_eq_true_eq] at h
      obtain ⟨hIm, hDen, h0⟩ := h
      refine ⟨re.num.toNat, ?_, by rw [Rat.natCast_num_toNat hDen h0.le, hIm]⟩
      have hCast := Rat.natCast_num_toNat hDen h0.le
      exact_mod_cast (hCast ▸ h0 : (0 : ℚ) < (re.num.toNat : ℕ))
    | _ => simp [Builtin.posp] at h
  · rintro ⟨n, hn, rfl⟩
    simp [Builtin.posp, hn]

/--
A valid ordinal is either a natural number,
or a pair `((e . c) . r)` that meets the conditions of `O-P`:
`e` is a valid ordinal other than 0, `c` is a positive integer,
`r` is a valid ordinal, and the first exponent of `r` is `O<` below `e`.
-/
theorem Builtin.oP_cases {x : Value} (h : (Builtin.oP x).IsNonNil) :
    (∃ n : ℕ, x = .number n 0) ∨
    ∃ e c r, x = .cons (.cons e c) r ∧ (Builtin.oP e).IsNonNil ∧ e ≠ .number 0 0 ∧
      (Builtin.posp c).IsNonNil ∧ (Builtin.oP r).IsNonNil ∧
      (Builtin.oLessThan (Builtin.oFirstExpt r) e).IsNonNil := by
  rw [Builtin.oP.eq_def] at h
  cases x with
  | cons xa xd =>
    cases xa with
    | cons e c =>
      right
      simp only at h
      split_ifs at h with hc
      · exact ⟨e, c, xd, rfl, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, h⟩
      · exact absurd rfl h
    | _ => exact absurd rfl h
  | number re im => exact Or.inl (Builtin.isNonNil_natp.mp h)
  | _ => exact absurd rfl h

--------------------------------------------------------------------------------

/-!
## The Map to `ONote`
-/

/-- The natural number a value stands for: the numerator of a number, cut at 0. -/
def Value.natPart : Value → ℕ
  | .number re _ => re.num.toNat
  | _ => 0

/--
The ordinal notation of a value.
On a valid ordinal, it is the ordinal the value stands for in ACL2;
on other values it is arbitrary, and nothing is proved about it.
-/
def Value.toONote : Value → ONote
  | .cons (.cons e c) r => ONote.oadd e.toONote c.natPart.toPNat' r.toONote
  | .cons _ _ => 0
  | v => ONote.ofNat v.natPart

@[simp] theorem Value.natPart_nat (n : ℕ) : (Value.number n 0).natPart = n := by
  simp [Value.natPart]

@[simp] theorem Value.toONote_nat (n : ℕ) : (Value.number n 0).toONote = ONote.ofNat n := by
  simp [Value.toONote]

@[simp] theorem Value.toONote_cons_cons (e c r : Value) :
    (Value.cons (.cons e c) r).toONote = ONote.oadd e.toONote c.natPart.toPNat' r.toONote :=
  rfl

/-- A natural number is below `ω ^ b` when `b` is not 0. -/
theorem Ordinal.natCast_lt_omega0_opow (k : ℕ) {b : Ordinal} (hb : 0 < b) :
    (k : Ordinal) < ω ^ b :=
  (Ordinal.natCast_lt_omega0 k).trans_le (Ordinal.left_le_opow ω hb)

/-- A valid ordinal other than 0 stands for an ordinal above 0. -/
theorem Value.repr_toONote_pos {e : Value} (he : (Builtin.oP e).IsNonNil)
    (hne : e ≠ .number 0 0) : 0 < e.toONote.repr := by
  rcases Builtin.oP_cases he with ⟨n, rfl⟩ | ⟨e', c', r', rfl, -⟩
  · have hn : n ≠ 0 := by rintro rfl; exact hne (by simp)
    simp only [Value.toONote_nat, ONote.repr_ofNat]
    exact_mod_cast Nat.pos_of_ne_zero hn
  · rw [Value.toONote_cons_cons]
    simpa only [ONote.repr_zero] using ONote.lt_def.mp (ONote.oadd_pos _ _ _)

--------------------------------------------------------------------------------

/-!
## Normal Form and Monotonicity
-/

/--
For a valid ordinal `x`, its notation is in Cantor normal form,
and `(O< x y)` for a valid ordinal `y` implies that the notation of `x` is below that of `y`.
Both are proved together, by strong induction on the size of `x`.
-/
theorem Value.toONote_spec : ∀ (n : ℕ) (x : Value), sizeOf x < n →
    ((Builtin.oP x).IsNonNil → x.toONote.NF) ∧
    ∀ y, (Builtin.oP x).IsNonNil → (Builtin.oP y).IsNonNil →
      (Builtin.oLessThan x y).IsNonNil → x.toONote < y.toONote
  | 0, _, hSize => absurd hSize (Nat.not_lt_zero _)
  | n + 1, x, hSize => by
    have ih := Value.toONote_spec n
    -- The normal form of `x`, from its parts.
    have hNF : (Builtin.oP x).IsNonNil → x.toONote.NF := by
      intro hx
      rcases Builtin.oP_cases hx with ⟨k, rfl⟩ | ⟨e, c, r, rfl, he, hne, -, hr, hdec⟩
      · rw [Value.toONote_nat]
        exact ONote.nf_ofNat k
      · simp only [Value.cons.sizeOf_spec] at hSize
        have hNFe := (ih e (by omega)).1 he
        have hNFr := (ih r (by omega)).1 hr
        have hPos := Value.repr_toONote_pos he hne
        rw [Value.toONote_cons_cons]
        refine ONote.NF.oadd hNFe _ ?_
        rcases Builtin.oP_cases hr with ⟨k, rfl⟩ | ⟨e2, c2, r2, rfl, he2, -⟩
        · -- A natural-number tail is below `ω ^ e`, since `e` is not 0.
          refine ONote.NF.below_of_lt' ?_ hNFr
          rw [Value.toONote_nat, ONote.repr_ofNat]
          exact Ordinal.natCast_lt_omega0_opow k hPos
        · -- Exponents decrease: the first exponent of the tail is below `e`.
          simp only [Value.cons.sizeOf_spec] at hSize
          have hlt := (ih e2 (by omega)).2 e he2 he (by simpa [Builtin.oFirstExpt] using hdec)
          rw [Value.toONote_cons_cons] at hNFr ⊢
          exact ONote.NF.below_of_lt (ONote.lt_def.mp hlt) hNFr
    refine ⟨hNF, fun y hx hy hxy => ?_⟩
    rcases Builtin.oP_cases hx with ⟨k, rfl⟩ | ⟨e, c, r, rfl, he, hne, hc, hr, -⟩
    · rcases Builtin.oP_cases hy with ⟨l, rfl⟩ | ⟨e', c', r', rfl, he', hne', -⟩
      · -- Two natural numbers: `O<` is `<`.
        simp [Builtin.oLessThan_of_not_cons, Builtin.oLessThanFinite, Builtin.lessThan,
          Builtin.numberParts] at hxy
        rw [Value.toONote_nat, Value.toONote_nat, ONote.lt_def, ONote.repr_ofNat,
          ONote.repr_ofNat]
        exact_mod_cast hxy
      · -- A natural number is below every pair, since the pair's exponent is not 0.
        rw [Value.toONote_nat, Value.toONote_cons_cons, ONote.lt_def, ONote.repr_ofNat]
        exact (Ordinal.natCast_lt_omega0_opow k (Value.repr_toONote_pos he' hne')).trans_le
          (ONote.omega0_le_oadd _ _ _)
    · rcases Builtin.oP_cases hy with ⟨l, rfl⟩ | ⟨e', c', r', rfl, he', -, hc', hr', -⟩
      · -- A pair is never `O<` below a natural number.
        rw [Builtin.oLessThan_cons_of_not_cons _ _ (by simp)] at hxy
        exact absurd rfl hxy
      · simp only [Value.cons.sizeOf_spec] at hSize
        have hNFx := hNF hx
        rw [Value.toONote_cons_cons] at hNFx
        rw [Builtin.oLessThan_cons_cons] at hxy
        simp only [Builtin.oFirstExpt, Builtin.oFirstCoeff] at hxy
        rw [Value.toONote_cons_cons, Value.toONote_cons_cons]
        by_cases hExp : e = e'
        · subst hExp
          by_cases hCoeff : c = c'
          · -- Same exponent and coefficient: compare the rests.
            subst hCoeff
            simp only [ne_eq, not_true_eq_false, ↓reduceIte] at hxy
            exact ONote.oadd_lt_oadd_3 ((ih r (by omega)).2 r' hr hr' hxy)
          · -- Same exponent, different coefficients.
            simp only [ne_eq, not_true_eq_false, ↓reduceIte, hCoeff, not_false_eq_true] at hxy
            obtain ⟨m, hm, rfl⟩ := Builtin.isNonNil_posp.mp hc
            obtain ⟨m', hm', rfl⟩ := Builtin.isNonNil_posp.mp hc'
            simp [Builtin.lessThan, Builtin.numberParts] at hxy
            refine ONote.oadd_lt_oadd_2 hNFx ?_
            simp [Nat.toPNat'_coe, hm, hm', hxy]
        · -- Different first exponents.
          simp only [ne_eq, hExp, not_false_eq_true, ↓reduceIte] at hxy
          exact ONote.oadd_lt_oadd_1 hNFx ((ih e (by omega)).2 e' he he' hxy)

/-- The notation of a valid ordinal is in Cantor normal form. -/
theorem Value.nf_toONote {x : Value} (hx : (Builtin.oP x).IsNonNil) : x.toONote.NF :=
  (Value.toONote_spec _ x (Nat.lt_succ_self _)).1 hx

/-- `O<` between valid ordinals implies `<` between their notations. -/
theorem Value.toONote_lt {x y : Value} (hx : (Builtin.oP x).IsNonNil)
    (hy : (Builtin.oP y).IsNonNil) (hxy : (Builtin.oLessThan x y).IsNonNil) :
    x.toONote < y.toONote :=
  (Value.toONote_spec _ x (Nat.lt_succ_self _)).2 y hx hy hxy

--------------------------------------------------------------------------------

/-!
## Well-Foundedness
-/

/-- The values that `O-P` accepts: the valid ordinals. -/
def OrdinalValue : Type := {v : Value // (Builtin.oP v).IsNonNil}

/-- `O<` is well-founded on the valid ordinals (D43). -/
theorem Builtin.oLessThan_wellFounded :
    WellFounded (fun x y : OrdinalValue => (Builtin.oLessThan x.1 y.1).IsNonNil) :=
  Subrelation.wf (r := InvImage (· < ·) (fun x : OrdinalValue => x.1.toONote.repr))
    (fun {x y} h => ONote.lt_def.mp (Value.toONote_lt x.2 y.2 h))
    (InvImage.wf _ wellFounded_lt)

end ACL2.Model
