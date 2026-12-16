/-
Copyright (C) 2026 Beneficial AI Foundation
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
-/

--------------------------------------------------------------------------------

import ACL2Books.ListsLight.MakeListAc.Theorems

--------------------------------------------------------------------------------

/-!
# The Theorem of the Book, about Lean's Own Types

`Theorems.lean` has ACL2's theorem `LEN-OF-MAKE-LIST-AC` about the values of the model.
Here we derive from it a theorem about Lean's numbers and lists,
whose statement does not mention ACL2.
-/

--------------------------------------------------------------------------------

namespace ACL2.Books.ListsLight.MakeListAc

open ACL2.Model ACL2.Books.ACL2Functions

universe u

--------------------------------------------------------------------------------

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

end ACL2.Books.ListsLight.MakeListAc
