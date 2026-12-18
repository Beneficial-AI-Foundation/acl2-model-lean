/-
Copyright (C) 2026 Beneficial AI Foundation
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
-/

--------------------------------------------------------------------------------

import ACL2Books.ListsLight.Finalcdr.Theorems

--------------------------------------------------------------------------------

/-!
# The Theorems of the Book, about Lean's Own Types

`Theorems.lean` has ACL2's theorems about ACL2 values. Here we turn them into theorems
about Lean's lists, with the four steps of `ACL2Books/ListsLight/MakeListAc/Corollaries.lean`:
translate the Lean values into ACL2 values, apply the ACL2 theorem, replace each ACL2
function by the Lean function it matches, and translate the result back.

In both theorems below every element becomes `NIL`, so they hold for lists of any type.
Different lists of the same length then have the same translation. This is enough here,
because each theorem only needs to know whether a list is empty.

Each theorem is followed by its list of axioms, which includes the axiom "ACL2 proved
this". The build fails if the list changes.

`FINALCDR-IFF` and `LEN-OF-FINALCDR-2` have no version here. Both are about the end of a
list, and every Lean list ends in `NIL`.
-/

--------------------------------------------------------------------------------

namespace ACL2.Books.ListsLight.Finalcdr

open ACL2.Model ACL2.Books.ACL2Functions

universe u

--------------------------------------------------------------------------------

/-!
## Dropping All Elements
-/

/--
Dropping as many elements as a list has leaves the empty list.

From ACL2's `nthcdr-of-len-same`.
-/
theorem nthcdr_of_len_same {α : Type u} (l : List α) : l.drop l.length = [] := by
  let f : α → Value := fun _ => .nil
  have fromACL2 := nthcdr_of_len_same_value .empty PackageEnv.empty_valid
    (Value.ofListWith f l) (wellFormed_ofListWith _ f (fun _ => wellFormed_nil _) l)
  rw [Builtin.len_ofListWith, nthcdr_ofNat_ofListWith, finalcdr_ofListWith] at fromACL2
  -- Only the empty list becomes `NIL`.
  cases h : l.drop l.length with
  | nil => rfl
  | cons x k =>
    rw [h] at fromACL2
    cases fromACL2

/--
info: 'ACL2.Books.ListsLight.Finalcdr.nthcdr_of_len_same' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 isTheorem_nthcdrOfLenSame]
-/
#guard_msgs in
#print axioms nthcdr_of_len_same

--------------------------------------------------------------------------------

/-!
## Appending to a List
-/

/--
Appending `m` to `l` leaves `l` unchanged exactly when `m` is empty.

From ACL2's `equal-of-append-same-arg1`.
-/
theorem equal_of_append_same_arg1 {α : Type u} (l m : List α) : l = l ++ m ↔ m = [] := by
  let f : α → Value := fun _ => .nil
  have hWf : ∀ k : List α, WellFormed .empty (Value.ofListWith f k) :=
    wellFormed_ofListWith _ f (fun _ => wellFormed_nil _)
  have fromACL2 := equal_of_append_same_arg1_value .empty PackageEnv.empty_valid
    (Value.ofListWith f l) (Value.ofListWith f m) (hWf l) (hWf m)
  rw [binaryAppend_ofListWith, finalcdr_ofListWith] at fromACL2
  constructor
  · -- Equal lists have equal translations, so ACL2's theorem says that `m` becomes `NIL`.
    -- Only the empty list does.
    intro h
    have hNil := fromACL2.mp (congrArg (Value.ofListWith f) h)
    cases m with
    | nil => rfl
    | cons x k => cases hNil
  · -- This direction would need different lists to have different translations, which is
    -- not true here. But it is the case `m = []`, where there is nothing to prove.
    rintro rfl
    exact (List.append_nil l).symm

/--
info: 'ACL2.Books.ListsLight.Finalcdr.equal_of_append_same_arg1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 isTheorem_equalOfAppendSameArg1]
-/
#guard_msgs in
#print axioms equal_of_append_same_arg1

/-- ACL2 has no functions as values, but the theorem applies to lists of functions too. -/
example (l m : List (Nat → Nat)) (h : l ++ m = l) : m = [] :=
  (equal_of_append_same_arg1 l m).mp h.symm

--------------------------------------------------------------------------------

end ACL2.Books.ListsLight.Finalcdr
