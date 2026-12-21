/-
Copyright (C) 2026 Beneficial AI Foundation
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
-/

--------------------------------------------------------------------------------

import ACL2Books.ListsLight.EvensAndOdds.Lists
import ACL2Books.ListsLight.EvensAndOdds.Theorems

--------------------------------------------------------------------------------

/-!
# The Theorems of the Book, about Lean's Own Types

`Theorems.lean` has ACL2's theorems about ACL2 values. Here we turn them into theorems
about Lean's lists, with the four steps of `ACL2Books/ListsLight/MakeListAc/Corollaries.lean`:
translate the Lean values into ACL2 values, apply the ACL2 theorem, replace each ACL2
function by the Lean function it matches (`Lists.lean`), and translate the result back.

The functions `evens` and `odds` here are those on Lean's lists, from `Lists.lean`.

**The translation.** For the two theorems about `CONSP`, every element becomes `NIL`, as
in `Finalcdr/Corollaries.lean`: they only ask whether a list is empty. The others are
about which elements are equal, so an element becomes its position in a support list
(`Lists.lean`): `l` for a theorem about one list, `l₁ ++ l₂` for one about two lists,
and `a :: l` for one about `a` and `l`. Two different elements of the support list then
stay different.

Only one direction needs this. A property that ACL2's theorem concludes, such as "no two
elements become equal", carries back to the Lean lists for any translation. A property
that ACL2's theorem assumes, such as "the translation has no duplicates", must be shown
from the Lean lists, and this needs different elements to stay different.

Statements about elements in common are written with `List.Disjoint`, which says that
two lists have no element in common. So the theorems that ACL2 states as "if `A` has an
element in common with `B`, then so has `C`" appear here in the equivalent form "if `C`
has none, then neither has `A`".

Each theorem is followed by its list of axioms, which includes the axiom "ACL2 proved
this", except for `evens_of_cddr`: its ACL2 theorem is derived (D58), so it uses only
Lean's standard axioms. The build fails if a list changes.

Three theorems of the book have no version here; their docstrings in `Theorems.lean` say
why: `symbol-listp-of-evens`, `symbol-listp-of-odds`, and
`not-member-equal-of-odds-when-not-member-equal`, which says the same as
`not-member-equal-of-evens-when-not-member-equal`.
-/

--------------------------------------------------------------------------------

namespace ACL2.Books.ListsLight.EvensAndOdds

open ACL2.Model

universe u

--------------------------------------------------------------------------------

/-!
## Empty Results
-/

/--
`evens l` is empty exactly when `l` is.

From ACL2's `cons-of-evens`.
-/
theorem cons_of_evens {α : Type u} (l : List α) : evens l ≠ [] ↔ l ≠ [] := by
  let f : α → Value := fun _ => .nil
  have fromACL2 := cons_of_evens_value .empty PackageEnv.empty_valid (Value.ofListWith f l)
    (wellFormed_ofListWith _ f (fun _ => wellFormed_nil _) l)
  rw [evens_ofListWith] at fromACL2
  rw [← consp_ofListWith_ne_nil_iff f, fromACL2, consp_ofListWith_ne_nil_iff]

/--
info: 'ACL2.Books.ListsLight.EvensAndOdds.cons_of_evens' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 isTheorem_consOfEvens]
-/
#guard_msgs in
#print axioms cons_of_evens

/--
`odds l` is not empty exactly when `l` has at least two elements.

From ACL2's `cons-of-odds`.
-/
theorem cons_of_odds {α : Type u} (l : List α) : odds l ≠ [] ↔ 2 ≤ l.length := by
  let f : α → Value := fun _ => .nil
  have fromACL2 := cons_of_odds_value .empty PackageEnv.empty_valid (Value.ofListWith f l)
    (wellFormed_ofListWith _ f (fun _ => wellFormed_nil _) l)
  rw [odds_ofListWith, Builtin.lenNat_ofListWith] at fromACL2
  rw [← consp_ofListWith_ne_nil_iff f, fromACL2]
  simp only [ne_eq, Value.ofBool_eq_nil, decide_eq_false_iff_not, not_not]

/--
info: 'ACL2.Books.ListsLight.EvensAndOdds.cons_of_odds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 isTheorem_consOfOdds]
-/
#guard_msgs in
#print axioms cons_of_odds

--------------------------------------------------------------------------------

/-!
## Common Elements
-/

/--
If `l₁` and `l₂` have no element in common, neither have `evens l₁` and `l₂`.

From ACL2's `intersection-equal-when-intersection-equal-of-evens`.
-/
theorem intersection_equal_when_intersection_equal_of_evens {α : Type u} (l₁ l₂ : List α)
    (h : l₁.Disjoint l₂) : (evens l₁).Disjoint l₂ := by
  let f := position (l₁ ++ l₂)
  have wf := wellFormed_ofListWith_position .empty (l₁ ++ l₂)
  have hNone : ACL2Functions.intersectionEqual (Value.ofListWith f l₁) (Value.ofListWith f l₂)
      = .nil :=
    (intersectionEqual_ofListWith_eq_nil_iff f l₁ l₂).mpr
      (position_ne_of_disjoint (List.subset_append_left _ _) h)
  have fromACL2 : ACL2Functions.intersectionEqual
      (ACL2Functions.evens (Value.ofListWith f l₁)) (Value.ofListWith f l₂) = .nil :=
    Classical.byContradiction fun hCommon =>
      intersection_equal_when_intersection_equal_of_evens_value .empty PackageEnv.empty_valid
        _ _ (wf l₁) (wf l₂) hCommon hNone
  rw [evens_ofListWith, intersectionEqual_ofListWith_eq_nil_iff] at fromACL2
  exact disjoint_of_ne f fromACL2

/--
info: 'ACL2.Books.ListsLight.EvensAndOdds.intersection_equal_when_intersection_equal_of_evens' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 isTheorem_intersectionEqualWhenIntersectionEqualOfEvens]
-/
#guard_msgs in
#print axioms intersection_equal_when_intersection_equal_of_evens

/--
If `l₁` and `l₂` have no element in common, neither have `odds l₁` and `l₂`.

From ACL2's `intersection-equal-when-intersection-equal-of-odds`.
-/
theorem intersection_equal_when_intersection_equal_of_odds {α : Type u} (l₁ l₂ : List α)
    (h : l₁.Disjoint l₂) : (odds l₁).Disjoint l₂ := by
  let f := position (l₁ ++ l₂)
  have wf := wellFormed_ofListWith_position .empty (l₁ ++ l₂)
  have hNone : ACL2Functions.intersectionEqual (Value.ofListWith f l₁) (Value.ofListWith f l₂)
      = .nil :=
    (intersectionEqual_ofListWith_eq_nil_iff f l₁ l₂).mpr
      (position_ne_of_disjoint (List.subset_append_left _ _) h)
  have fromACL2 : ACL2Functions.intersectionEqual
      (ACL2Functions.odds (Value.ofListWith f l₁)) (Value.ofListWith f l₂) = .nil :=
    Classical.byContradiction fun hCommon =>
      intersection_equal_when_intersection_equal_of_odds_value .empty PackageEnv.empty_valid
        _ _ (wf l₁) (wf l₂) hCommon hNone
  rw [odds_ofListWith, intersectionEqual_ofListWith_eq_nil_iff] at fromACL2
  exact disjoint_of_ne f fromACL2

/--
info: 'ACL2.Books.ListsLight.EvensAndOdds.intersection_equal_when_intersection_equal_of_odds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 isTheorem_intersectionEqualWhenIntersectionEqualOfOdds]
-/
#guard_msgs in
#print axioms intersection_equal_when_intersection_equal_of_odds

/--
If neither `evens x` nor `odds x` has an element in common with `y`, then neither has `x`.

From ACL2's
`not-intersection-equal-when-not-intersection-equal-of-evens-and-intersection-equal-of-odds`.
-/
theorem not_intersection_equal_when_not_intersection_equal_of_evens_and_intersection_equal_of_odds
    {α : Type u} (x y : List α) (hEvens : (evens x).Disjoint y) (hOdds : (odds x).Disjoint y) :
    x.Disjoint y := by
  let f := position (x ++ y)
  have wf := wellFormed_ofListWith_position .empty (x ++ y)
  have inSupport (k : List α) (hk : k.Sublist x) : k ⊆ x ++ y :=
    fun _ hz => List.subset_append_left _ _ (hk.subset hz)
  have fromACL2 :=
    not_intersection_equal_when_not_intersection_equal_of_evens_and_intersection_equal_of_odds_value
      .empty PackageEnv.empty_valid (Value.ofListWith f x) (Value.ofListWith f y) (wf x) (wf y)
      (by rw [evens_ofListWith, intersectionEqual_ofListWith_eq_nil_iff]
          exact position_ne_of_disjoint (inSupport _ (evens_sublist x)) hEvens)
      (by rw [odds_ofListWith, intersectionEqual_ofListWith_eq_nil_iff]
          exact position_ne_of_disjoint (inSupport _ (odds_sublist x)) hOdds)
  rw [intersectionEqual_ofListWith_eq_nil_iff] at fromACL2
  exact disjoint_of_ne f fromACL2

/--
info: 'ACL2.Books.ListsLight.EvensAndOdds.not_intersection_equal_when_not_intersection_equal_of_evens_and_intersection_equal_of_odds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 isTheorem_notIntersectionEqualWhenNotIntersectionEqualOfEvensAndIntersectionEqualOfOdds]
-/
#guard_msgs in
#print axioms
  not_intersection_equal_when_not_intersection_equal_of_evens_and_intersection_equal_of_odds

/--
If `l` has no duplicates, then `evens l` and `odds l` have no element in common.

From ACL2's `not-intersection-equal-of-evens-and-odds-when-no-duplicatesp-equal`.
-/
theorem not_intersection_equal_of_evens_and_odds_when_no_duplicatesp_equal {α : Type u}
    (l : List α) (h : l.Nodup) : (evens l).Disjoint (odds l) := by
  let f := position l
  have fromACL2 := not_intersection_equal_of_evens_and_odds_when_no_duplicatesp_equal_value
    .empty PackageEnv.empty_valid (Value.ofListWith f l) (wellFormed_ofListWith_position _ l l)
    ((noDuplicatespEqual_ofListWith_ne_nil_iff f l).mpr (nodup_map_position (fun _ hx => hx) h))
  rw [evens_ofListWith, odds_ofListWith, intersectionEqual_ofListWith_eq_nil_iff] at fromACL2
  exact disjoint_of_ne f fromACL2

/--
info: 'ACL2.Books.ListsLight.EvensAndOdds.not_intersection_equal_of_evens_and_odds_when_no_duplicatesp_equal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 isTheorem_notIntersectionEqualOfEvensAndOddsWhenNoDuplicatespEqual]
-/
#guard_msgs in
#print axioms not_intersection_equal_of_evens_and_odds_when_no_duplicatesp_equal

/-- ACL2 has no functions as values, and functions cannot be compared in a program, but the
theorem applies to lists of functions too. -/
example (l : List (Nat → Nat)) (h : l.Nodup) : (evens l).Disjoint (odds l) :=
  not_intersection_equal_of_evens_and_odds_when_no_duplicatesp_equal l h

--------------------------------------------------------------------------------

/-!
## Members and Duplicates
-/

/--
Dropping the first two elements of `l` drops the first element of `evens l`.

From ACL2's `evens-of-cddr`.
-/
theorem evens_of_cddr {α : Type u} (l : List α) : evens l.tail.tail = (evens l).tail := by
  let f := position l
  have fromACL2 := evens_of_cddr_value .empty PackageEnv.empty_valid (Value.ofListWith f l)
    (wellFormed_ofListWith_position _ l l)
  rw [cdr_ofListWith, cdr_ofListWith, evens_ofListWith, evens_ofListWith, cdr_ofListWith]
    at fromACL2
  exact eq_of_ofListWith_position_eq
    ((evens_sublist _).trans ((List.tail_sublist _).trans (List.tail_sublist l))).subset fromACL2

/--
info: 'ACL2.Books.ListsLight.EvensAndOdds.evens_of_cddr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms evens_of_cddr

/--
If `a` is not in `l`, then it is not in `evens l`.

From ACL2's `not-member-equal-of-evens-when-not-member-equal`.
-/
theorem not_member_equal_of_evens_when_not_member_equal {α : Type u} (a : α) (l : List α)
    (h : a ∉ l) : a ∉ evens l := by
  let f := position (a :: l)
  have fromACL2 := not_member_equal_of_evens_when_not_member_equal_value .empty
    PackageEnv.empty_valid (f a) (Value.ofListWith f l) (wellFormed_position _ _ a)
    (wellFormed_ofListWith_position _ _ l)
    ((memberEqual_ofListWith_eq_nil_iff f (f a) l).mpr fun x hx hax =>
      h (eq_of_position_eq List.mem_cons_self hax ▸ hx))
  rw [evens_ofListWith, memberEqual_ofListWith_eq_nil_iff] at fromACL2
  exact fun ha => fromACL2 a ha rfl

/--
info: 'ACL2.Books.ListsLight.EvensAndOdds.not_member_equal_of_evens_when_not_member_equal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 isTheorem_notMemberEqualOfEvensWhenNotMemberEqual]
-/
#guard_msgs in
#print axioms not_member_equal_of_evens_when_not_member_equal

/--
If `l` has no duplicates, neither has `evens l`.

From ACL2's `no-duplicatesp-equal-of-evens`.
-/
theorem no_duplicatesp_equal_of_evens {α : Type u} (l : List α) (h : l.Nodup) :
    (evens l).Nodup := by
  let f := position l
  have fromACL2 := no_duplicatesp_equal_of_evens_value .empty PackageEnv.empty_valid
    (Value.ofListWith f l) (wellFormed_ofListWith_position _ l l)
    ((noDuplicatespEqual_ofListWith_ne_nil_iff f l).mpr (nodup_map_position (fun _ hx => hx) h))
  rw [evens_ofListWith, noDuplicatespEqual_ofListWith_ne_nil_iff] at fromACL2
  exact fromACL2.of_map f

/--
info: 'ACL2.Books.ListsLight.EvensAndOdds.no_duplicatesp_equal_of_evens' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 isTheorem_noDuplicatespEqualOfEvens]
-/
#guard_msgs in
#print axioms no_duplicatesp_equal_of_evens

/--
If `l` has no duplicates, neither has `odds l`.

From ACL2's `no-duplicatesp-equal-of-odds`.
-/
theorem no_duplicatesp_equal_of_odds {α : Type u} (l : List α) (h : l.Nodup) :
    (odds l).Nodup := by
  let f := position l
  have fromACL2 := no_duplicatesp_equal_of_odds_value .empty PackageEnv.empty_valid
    (Value.ofListWith f l) (wellFormed_ofListWith_position _ l l)
    ((noDuplicatespEqual_ofListWith_ne_nil_iff f l).mpr (nodup_map_position (fun _ hx => hx) h))
  rw [odds_ofListWith, noDuplicatespEqual_ofListWith_ne_nil_iff] at fromACL2
  exact fromACL2.of_map f

/--
info: 'ACL2.Books.ListsLight.EvensAndOdds.no_duplicatesp_equal_of_odds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 isTheorem_noDuplicatespEqualOfOdds]
-/
#guard_msgs in
#print axioms no_duplicatesp_equal_of_odds

--------------------------------------------------------------------------------

end ACL2.Books.ListsLight.EvensAndOdds
