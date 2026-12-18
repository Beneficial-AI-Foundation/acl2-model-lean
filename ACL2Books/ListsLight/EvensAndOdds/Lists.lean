/-
Copyright (C) 2026 Beneficial AI Foundation
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
-/

--------------------------------------------------------------------------------

import ACL2Model.LeanTypes.List
import ACL2Books.ACL2Functions.Odds
import ACL2Books.ACL2Functions.IntersectionEqual

--------------------------------------------------------------------------------

/-!
# Evens and Odds of Lean's Lists

Lean's library has no functions for the elements at even and at odd positions of a list,
so we define them here, following ACL2's definitions of `EVENS` and `ODDS`.

To turn ACL2's theorems into theorems about Lean's lists, `Corollaries.lean` translates
each element into an ACL2 value. Sending every element to `NIL` is not enough here: a
statement about duplicates or membership is about which elements are equal, so different
elements must stay different. So an element becomes a number: the position of its first
occurrence in a fixed list, the *support* list. For example, with the support list
`[a, b, a]`, the element `a` becomes 0 and `b` becomes 1. Two different elements of the
support list then become different numbers. What happens outside it does not matter,
because every list in a theorem has its elements in the support list.

Finding a position needs to compare elements, which not every type can do in a program.
The translation is only used inside proofs, so it compares them with classical logic,
and the theorems need no `[DecidableEq α]`.

The last section gives ACL2's functions on translated lists: each one matches a Lean
function or property.
-/

--------------------------------------------------------------------------------

namespace ACL2.Books.ListsLight.EvensAndOdds

open ACL2.Model

universe u

variable {α : Type u}

--------------------------------------------------------------------------------

/-!
## The Functions on Lean's Lists
-/

/-- The elements at the positions 0, 2, 4, … of a list. Like ACL2's `EVENS`. -/
def evens : List α → List α
  | [] => []
  | x :: rest => x :: evens rest.tail
termination_by l => l.length
decreasing_by simp; omega

/-- The elements at the positions 1, 3, 5, … of a list. Like ACL2's `ODDS`. -/
def odds (l : List α) : List α :=
  evens l.tail

/-- The elements of `evens l` are taken from `l`, in order. -/
theorem evens_sublist (l : List α) : (evens l).Sublist l := by
  fun_induction evens l with
  | case1 => exact List.Sublist.slnil
  | case2 x rest ih => exact (ih.trans (List.tail_sublist rest)).cons_cons x

/-- The elements of `odds l` are taken from `l`, in order. -/
theorem odds_sublist (l : List α) : (odds l).Sublist l :=
  (evens_sublist l.tail).trans (List.tail_sublist l)

--------------------------------------------------------------------------------

/-!
## The Translation by Position
-/

/-- The translation of an element: the position of its first occurrence in `s`. -/
noncomputable def position (s : List α) (x : α) : Value := by
  classical exact Value.ofNat (s.idxOf x)

theorem wellFormed_position (env : PackageEnv) (s : List α) (x : α) :
    WellFormed env (position s x) := by
  unfold position
  exact wellFormed_ofNat env _

/-- Two elements of `s` with the same translation are equal. -/
theorem eq_of_position_eq {s : List α} {x y : α} (hx : x ∈ s)
    (h : position s x = position s y) : x = y := by
  classical
  unfold position at h
  exact (List.idxOf_inj hx).mp (Value.ofNat_injective h)

/-- The translation of a list whose elements are in `s` is well-formed. -/
theorem wellFormed_ofListWith_position (env : PackageEnv) (s l : List α) :
    WellFormed env (Value.ofListWith (position s) l) :=
  wellFormed_ofListWith env _ (wellFormed_position env s) l

/-- A list without duplicates in `s` has a translation without duplicates. -/
theorem nodup_map_position {s l : List α} (hl : l ⊆ s) (h : l.Nodup) :
    (l.map (position s)).Nodup :=
  h.map_on fun _ hx _ _ hxy => eq_of_position_eq (hl hx) hxy

/-- Lists in `s` with the same translation are equal. -/
theorem eq_of_ofListWith_position_eq {s l m : List α} (hl : l ⊆ s)
    (h : Value.ofListWith (position s) l = Value.ofListWith (position s) m) : l = m := by
  induction l generalizing m with
  | nil => cases m with
    | nil => rfl
    | cons _ _ => cases h
  | cons x l ih => cases m with
    | nil => cases h
    | cons y m =>
      simp only [Value.ofListWith_cons, Value.cons.injEq] at h
      rw [eq_of_position_eq (hl List.mem_cons_self) h.1,
        ih (fun z hz => hl (List.mem_cons_of_mem x hz)) h.2]

--------------------------------------------------------------------------------

/-!
## ACL2's Functions on Translated Lists

These hold for any translation `f` of the elements.
-/

section Translated

variable (f : α → Value)

theorem cons_ne_nil (a b : Value) : Value.cons a b ≠ .nil := by
  intro h
  cases h

theorem cdr_ofListWith (l : List α) :
    Builtin.cdr (Value.ofListWith f l) = Value.ofListWith f l.tail := by
  cases l <;> rfl

/-- `CONSP` of a translated list is true exactly when the list is not empty. -/
theorem consp_ofListWith_ne_nil_iff (l : List α) :
    Builtin.consp (Value.ofListWith f l) ≠ .nil ↔ l ≠ [] := by
  cases l with
  | nil => exact iff_of_false (fun h => h rfl) (fun h => h rfl)
  | cons x l => simp [Builtin.consp, Value.t_ne_nil]

/-- On translated lists, `EVENS` is `evens`. -/
theorem evens_ofListWith (l : List α) :
    ACL2Functions.evens (Value.ofListWith f l) = Value.ofListWith f (evens l) := by
  fun_induction evens l with
  | case1 => rw [ACL2Functions.evens.eq_def]; rfl
  | case2 x rest ih =>
    rw [Value.ofListWith_cons, ACL2Functions.evens.eq_def]
    simp only [cdr_ofListWith, ih, Value.ofListWith_cons]

/-- On translated lists, `ODDS` is `odds`. -/
theorem odds_ofListWith (l : List α) :
    ACL2Functions.odds (Value.ofListWith f l) = Value.ofListWith f (odds l) := by
  rw [ACL2Functions.odds, cdr_ofListWith, evens_ofListWith, odds]

/-- `MEMBER-EQUAL` of `v` in a translated list is `NIL` when no element becomes `v`. -/
theorem memberEqual_ofListWith_eq_nil_iff (v : Value) (l : List α) :
    Builtin.memberEqual v (Value.ofListWith f l) = .nil ↔ ∀ x ∈ l, v ≠ f x := by
  induction l with
  | nil => exact iff_of_true rfl (by simp)
  | cons x l ih =>
    by_cases h : v = f x <;> simp [Builtin.memberEqual, h, ih, cons_ne_nil]

/-- `NO-DUPLICATESP-EQUAL` of a translated list says that the translation has no duplicates. -/
theorem noDuplicatespEqual_ofListWith_ne_nil_iff (l : List α) :
    Builtin.noDuplicatespEqual (Value.ofListWith f l) ≠ .nil ↔ (l.map f).Nodup := by
  induction l with
  | nil => exact iff_of_true Value.t_ne_nil List.nodup_nil
  | cons x l ih =>
    have step : Builtin.noDuplicatespEqual (Value.ofListWith f (x :: l))
        = if Builtin.memberEqual (f x) (Value.ofListWith f l) = .nil
          then Builtin.noDuplicatespEqual (Value.ofListWith f l) else .nil := rfl
    rw [step, List.map_cons, List.nodup_cons, ← ih, List.mem_map]
    split_ifs with h
    · rw [memberEqual_ofListWith_eq_nil_iff] at h
      exact ⟨fun hn => ⟨fun ⟨y, hy, hxy⟩ => h y hy hxy.symm, hn⟩, fun hn => hn.2⟩
    · rw [memberEqual_ofListWith_eq_nil_iff] at h
      simp only [not_forall, not_not] at h
      obtain ⟨y, hy, hxy⟩ := h
      exact iff_of_false (fun hn => hn rfl) (fun hn => hn.1 ⟨y, hy, hxy.symm⟩)

/-- `INTERSECTION-EQUAL` of translated lists is `NIL` when no elements become equal. -/
theorem intersectionEqual_ofListWith_eq_nil_iff (l1 l2 : List α) :
    ACL2Functions.intersectionEqual (Value.ofListWith f l1) (Value.ofListWith f l2) = .nil
      ↔ ∀ x ∈ l1, ∀ y ∈ l2, f x ≠ f y := by
  induction l1 with
  | nil => exact iff_of_true rfl (by simp)
  | cons x l1 ih =>
    have step : ACL2Functions.intersectionEqual (Value.ofListWith f (x :: l1))
          (Value.ofListWith f l2)
        = if Builtin.memberEqual (f x) (Value.ofListWith f l2) = .nil
          then ACL2Functions.intersectionEqual (Value.ofListWith f l1) (Value.ofListWith f l2)
          else .cons (f x) (ACL2Functions.intersectionEqual (Value.ofListWith f l1)
            (Value.ofListWith f l2)) := rfl
    rw [step, List.forall_mem_cons, ← ih]
    split_ifs with h
    · rw [memberEqual_ofListWith_eq_nil_iff] at h
      exact ⟨fun hn => ⟨h, hn⟩, fun hn => hn.2⟩
    · rw [memberEqual_ofListWith_eq_nil_iff] at h
      exact iff_of_false (cons_ne_nil _ _) (fun hn => h hn.1)

end Translated

/-- Lists whose translations have no equal elements are disjoint. -/
theorem disjoint_of_ne {β : Type _} (g : α → β) {l1 l2 : List α}
    (h : ∀ x ∈ l1, ∀ y ∈ l2, g x ≠ g y) : l1.Disjoint l2 :=
  fun _ hx hy => h _ hx _ hy rfl

/-- Disjoint lists in `s` have no elements with equal translations. -/
theorem position_ne_of_disjoint {s l1 l2 : List α} (hs : l1 ⊆ s) (h : l1.Disjoint l2) :
    ∀ x ∈ l1, ∀ y ∈ l2, position s x ≠ position s y := by
  intro x hx y hy hxy
  rw [eq_of_position_eq (hs hx) hxy] at hx
  exact h hx hy

--------------------------------------------------------------------------------

/-!
## Checks
-/

#guard evens [1, 2, 3, 4, 5] == [1, 3, 5]
#guard odds [1, 2, 3, 4, 5] == [2, 4]
#guard evens ([] : List Nat) == [] && odds [1] == []

--------------------------------------------------------------------------------

end ACL2.Books.ListsLight.EvensAndOdds
