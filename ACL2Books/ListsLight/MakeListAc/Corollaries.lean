/-
Copyright (C) 2026 Beneficial AI Foundation
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
-/

--------------------------------------------------------------------------------

import ACL2Books.ListsLight.MakeListAc.Theorems

--------------------------------------------------------------------------------

/-!
# The Theorems of the Book, about Lean's Own Types

`Theorems.lean` has ACL2's theorems about the values of the model.
Here we derive from them theorems about Lean's numbers and lists,
whose statements do not mention ACL2.

There is one for `LEN-OF-MAKE-LIST-AC` and one for `CHARACTER-LISTP-OF-MAKE-LIST-AC`,
but none for `TRUE-LISTP-OF-MAKE-LIST-AC-TYPE`.
That theorem says that the result ends in `NIL`, as a list should.
In Lean every list ends properly, so it would say nothing.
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
Putting `n` copies of `v` in front of the list `l` gives a list
whose length is `n` plus the length of `l`.

**This theorem comes from ACL2.** It is `len-of-make-list-ac`,
from the book `kestrel/lists-light/make-list-ac`:

```lisp
(equal (len (make-list-ac n val acc))
       (+ (nfix n) (len acc)))
```

On Lean's numbers and lists, the ACL2 functions become:

- `(make-list-ac n val acc)`: `List.replicate n v ++ l`;
- `(len x)`: `List.length`;
- `(nfix n)`: `n` itself, since `n` is already a natural number;
- `+`: addition.

It rests on the axiom `isTheorem_lenOfMakeListAc`, which says that ACL2 proved the theorem.
-/
theorem len_of_make_list_ac {α : Type u} (n : Nat) (v : α) (l : List α) :
    (List.replicate n v ++ l).length = n + l.length := by
  -- Every element is translated to `NIL`. This forgets what the elements are,
  -- but the length of a list does not depend on them.
  -- So `α` can be any type, also one that ACL2 cannot represent.
  let f : α → Value := fun _ => .nil
  -- ACL2's theorem, for the translations of `n`, `v` and `l`.
  -- The book declares no package, so the empty environment is enough.
  have fromACL2 :
      Builtin.len (makeListAc (Value.ofNat n) (f v) (Value.ofListWith f l))
        = Builtin.binaryPlus (nfix (Value.ofNat n)) (Builtin.len (Value.ofListWith f l)) :=
    len_of_make_list_ac_value .empty PackageEnv.empty_valid _ _ _
      (wellFormed_nil _) (wellFormed_ofListWith _ f (fun _ => wellFormed_nil _) l)
  -- `MAKE-LIST-AC` is `List.replicate n v ++ l`.
  rw [makeListAc_ofNat_ofListWith] at fromACL2
  -- `LEN` is `List.length`, on both sides.
  rw [Builtin.len_ofListWith, Builtin.len_ofListWith] at fromACL2
  -- `NFIX` does not change `n`.
  rw [nfix_ofNat] at fromACL2
  -- `BINARY-+` is addition.
  rw [Builtin.binaryPlus_ofNat] at fromACL2
  -- Both sides are now translations of natural numbers,
  -- and different natural numbers have different translations.
  exact Value.ofNat_injective fromACL2

/-!
Lean can prove this statement directly, so the statement does not show where it comes from.
The list of axioms does. The build fails if this list changes.
-/

/--
info: 'ACL2.Books.ListsLight.MakeListAc.len_of_make_list_ac' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 isTheorem_lenOfMakeListAc]
-/
#guard_msgs in
#print axioms len_of_make_list_ac

--------------------------------------------------------------------------------

/-!
## Example
-/

/-- A list of functions: ACL2 has no functions as values, but the theorem still applies. -/
example (g : Nat → Nat) (l : List (Nat → Nat)) :
    (List.replicate 3 g ++ l).length = 3 + l.length :=
  len_of_make_list_ac 3 g l

--------------------------------------------------------------------------------

/-!
## A Property of All Elements
-/

/--
All elements of `n` copies of `v` followed by the list `l` have the property `p`
exactly when all elements of `l` have it, and `v` has it or there are no copies.

**This theorem comes from ACL2.** It is `character-listp-of-make-list-ac`,
from the book `kestrel/lists-light/make-list-ac`:

```lisp
(equal (character-listp (make-list-ac n x ac))
       (and (character-listp ac)
            (or (characterp x)
                (zp n))))
```

ACL2's theorem is about one property, being a character.
But we choose how to translate the elements to ACL2 values:
an element with the property `p` becomes a character, and any other becomes `NIL`.
So "is a character" in ACL2 means "has the property `p`" in Lean,
and the theorem holds for any property of the elements of any type.
With this translation, the ACL2 functions become:

- `(make-list-ac n x ac)`: `List.replicate n v ++ l`;
- `(characterp x)`: `p v`;
- `(character-listp x)`: all elements of the list have the property `p`;
- `(zp n)`: `n = 0`, since `n` is already a natural number;
- `equal`, `and`, `or`: "exactly when", "and", "or".

It rests on the axiom `isTheorem_characterListpOfMakeListAc`,
which says that ACL2 proved the theorem.
-/
theorem character_listp_of_make_list_ac {α : Type u}
    (p : α → Prop) (n : Nat) (v : α) (l : List α) :
    (∀ x ∈ List.replicate n v ++ l, p x) ↔ (∀ x ∈ l, p x) ∧ (p v ∨ n = 0) := by
  classical
  -- An element with the property `p` becomes the character `A`, and any other becomes `NIL`.
  let f : α → Value := fun x => if p x then .character 65 else .nil
  have hWf : ∀ x, WellFormed .empty (f x) := by
    intro x
    by_cases h : p x <;> simp [f, h]
  -- So `CHARACTERP` of a translated element says that it has the property `p`,
  have hChar : ∀ x, Builtin.characterp (f x) ≠ .nil ↔ p x := by
    intro x
    have hA : Builtin.characterp (.character 65) = .t := rfl
    have hNil : Builtin.characterp .nil = .nil := rfl
    by_cases h : p x <;> simp [f, h, hA, hNil, Value.t_ne_nil]
  -- and `CHARACTER-LISTP` of a translated list says that all its elements have it.
  have hChars : ∀ k : List α,
      Builtin.characterListp (Value.ofListWith f k) ≠ .nil ↔ ∀ x ∈ k, p x := by
    intro k
    simp only [Builtin.characterListp_ofListWith_ne_nil_iff, hChar]
  -- ACL2's theorem, for the translations of `n`, `v` and `l`.
  have fromACL2 := character_listp_of_make_list_ac_value .empty PackageEnv.empty_valid
    (Value.ofNat n) (f v) (Value.ofListWith f l) (hWf v) (wellFormed_ofListWith _ f hWf l)
  -- `MAKE-LIST-AC` is `List.replicate n v ++ l`.
  rw [makeListAc_ofNat_ofListWith] at fromACL2
  -- Both sides are true or false in ACL2 together. Say this with `p`, and `ZP` is `n = 0`.
  rw [← hChars, fromACL2, ← hChars, ← hChar, ← zp_ofNat_ne_nil_iff]
  -- What is left is ACL2's `IF` against Lean's "and" and "or".
  split_ifs <;> simp_all

/--
info: 'ACL2.Books.ListsLight.MakeListAc.character_listp_of_make_list_ac' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 isTheorem_characterListpOfMakeListAc]
-/
#guard_msgs in
#print axioms character_listp_of_make_list_ac

/-- If all elements of `l` are positive, they still are after putting three times 5 in front. -/
example (l : List Nat) (h : ∀ x ∈ l, 0 < x) : ∀ x ∈ List.replicate 3 5 ++ l, 0 < x :=
  (character_listp_of_make_list_ac (0 < ·) 3 5 l).mpr ⟨h, Or.inl (by decide)⟩

--------------------------------------------------------------------------------

end ACL2.Books.ListsLight.MakeListAc
