/-
Copyright (C) 2026 Beneficial AI Foundation
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
-/

--------------------------------------------------------------------------------

import ACL2Books.ListsLight.MakeListAc.Theorems

--------------------------------------------------------------------------------

/-!
# The Theorems of the Book, about Lean's Own Types

`Theorems.lean` has ACL2's theorems about ACL2 values. Here we turn them into theorems
about Lean's own types, such as `Nat` and `List`, in four steps:

1. translate the Lean values into ACL2 values;
2. apply the ACL2 theorem to them;
3. replace each ACL2 function by the Lean function it matches on translated values,
   for example `LEN` by `List.length`;
4. translate the result back to Lean.

We choose how to translate the elements of a list, and a good choice makes the theorem
more general. Each theorem below explains its choice.

Lean could prove these statements directly. To show that they come from ACL2, each one is
followed by its list of axioms, which includes the axiom "ACL2 proved this". The build
fails if the list changes.

`TRUE-LISTP-OF-MAKE-LIST-AC-TYPE` has no version here. It says that the result is a proper
list, and every Lean list is one.
-/

--------------------------------------------------------------------------------

namespace ACL2.Books.ListsLight.MakeListAc

open ACL2.Model ACL2.Books.ACL2Functions

universe u

--------------------------------------------------------------------------------

/-!
## The Length
-/

/--
Putting `n` copies of `v` in front of `l` adds `n` to the length.

From ACL2's `len-of-make-list-ac`.
-/
theorem len_of_make_list_ac {α : Type u} (n : Nat) (v : α) (l : List α) :
    (List.replicate n v ++ l).length = n + l.length := by
  -- Every element becomes `NIL`. The length does not depend on the elements,
  -- so this works for every type `α`, even one that ACL2 cannot represent.
  let f : α → Value := fun _ => .nil
  have fromACL2 :
      Builtin.len (makeListAc (Value.ofNat n) (f v) (Value.ofListWith f l))
        = Builtin.binaryPlus (nfix (Value.ofNat n)) (Builtin.len (Value.ofListWith f l)) :=
    len_of_make_list_ac_value .empty PackageEnv.empty_valid _ _ _
      (wellFormed_nil _) (wellFormed_ofListWith _ f (fun _ => wellFormed_nil _) l)
  rw [makeListAc_ofNat_ofListWith, Builtin.len_ofListWith, Builtin.len_ofListWith, nfix_ofNat,
    Builtin.binaryPlus_ofNat] at fromACL2
  exact Value.ofNat_injective fromACL2

/--
info: 'ACL2.Books.ListsLight.MakeListAc.len_of_make_list_ac' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 isTheorem_lenOfMakeListAc]
-/
#guard_msgs in
#print axioms len_of_make_list_ac

/-- ACL2 has no functions as values, but the theorem applies to lists of functions too. -/
example (g : Nat → Nat) (l : List (Nat → Nat)) :
    (List.replicate 3 g ++ l).length = 3 + l.length :=
  len_of_make_list_ac 3 g l

--------------------------------------------------------------------------------

/-!
## A Property of All Elements
-/

/--
All elements of `n` copies of `v` followed by `l` have the property `p` exactly when all
elements of `l` have it, and `v` has it or `n = 0`.

From ACL2's `character-listp-of-make-list-ac`.
-/
theorem character_listp_of_make_list_ac {α : Type u}
    (p : α → Prop) (n : Nat) (v : α) (l : List α) :
    (∀ x ∈ List.replicate n v ++ l, p x) ↔ (∀ x ∈ l, p x) ∧ (p v ∨ n = 0) := by
  classical
  -- ACL2's theorem only asks whether each element is a character. So an element with the
  -- property `p` becomes a character, and any other becomes `NIL`. Then "is a character"
  -- means "has the property `p`", and the theorem holds for any `p`.
  let f : α → Value := fun x => if p x then .character 65 else .nil
  have hWf : ∀ x, WellFormed .empty (f x) := by
    intro x
    by_cases h : p x <;> simp [f, h]
  have hChar : ∀ x, Builtin.characterp (f x) ≠ .nil ↔ p x := by
    intro x
    have hA : Builtin.characterp (.character 65) = .t := rfl
    have hNil : Builtin.characterp .nil = .nil := rfl
    by_cases h : p x <;> simp [f, h, hA, hNil, Value.t_ne_nil]
  have hChars : ∀ k : List α,
      Builtin.characterListp (Value.ofListWith f k) ≠ .nil ↔ ∀ x ∈ k, p x := by
    intro k
    simp only [Builtin.characterListp_ofListWith_ne_nil_iff, hChar]
  have fromACL2 := character_listp_of_make_list_ac_value .empty PackageEnv.empty_valid
    (Value.ofNat n) (f v) (Value.ofListWith f l) (hWf v) (wellFormed_ofListWith _ f hWf l)
  rw [makeListAc_ofNat_ofListWith] at fromACL2
  rw [← hChars, fromACL2, ← hChars, ← hChar, ← zp_ofNat_ne_nil_iff]
  split_ifs <;> simp_all

/--
info: 'ACL2.Books.ListsLight.MakeListAc.character_listp_of_make_list_ac' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 isTheorem_characterListpOfMakeListAc]
-/
#guard_msgs in
#print axioms character_listp_of_make_list_ac

/-- The theorem with `p` = "is positive": nothing about characters is left. -/
example (l : List Nat) (h : ∀ x ∈ l, 0 < x) : ∀ x ∈ List.replicate 3 5 ++ l, 0 < x :=
  (character_listp_of_make_list_ac (0 < ·) 3 5 l).mpr ⟨h, Or.inl (by decide)⟩

--------------------------------------------------------------------------------

end ACL2.Books.ListsLight.MakeListAc
