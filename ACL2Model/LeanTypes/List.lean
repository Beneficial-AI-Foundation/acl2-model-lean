/-
Copyright (C) 2026 Beneficial AI Foundation
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
-/

--------------------------------------------------------------------------------

import ACL2Model.Quoted
import ACL2Model.LeanTypes.Nat

--------------------------------------------------------------------------------

/-!
# Lists as ACL2 Values

We encode Lean's lists as ACL2 values,
and relate ACL2 functions on encoded lists
to the corresponding Lean operations.

A list is encoded as nested pairs that end in `NIL`, as ACL2 writes lists:
`[x, y]` becomes `(x . (y . NIL))`.
The elements can have any type, so the encoding takes as an input
a function `f` that encodes one element.
It uses `Value.ofList` (in `Quoted.lean`), which is for a list that already has values in it.

The encoding keeps different lists different only if `f` does this for elements.
Nothing here needs that, so `f` can be any function.
-/

--------------------------------------------------------------------------------

namespace ACL2.Model

universe u

variable {α : Type u}

--------------------------------------------------------------------------------

/-!
## The Encoding
-/

/-- The ACL2 value of a Lean list, where `f` encodes one element. -/
def Value.ofListWith (f : α → Value) (l : List α) : Value :=
  Value.ofList (l.map f)

@[simp] theorem Value.ofListWith_nil (f : α → Value) : Value.ofListWith f [] = .nil :=
  rfl

@[simp] theorem Value.ofListWith_cons (f : α → Value) (x : α) (l : List α) :
    Value.ofListWith f (x :: l) = .cons (f x) (Value.ofListWith f l) :=
  rfl

/-- An encoded list is well-formed if the encoded elements are. -/
theorem wellFormed_ofListWith (env : PackageEnv) (f : α → Value) (hf : ∀ x, WellFormed env (f x))
    (l : List α) : WellFormed env (Value.ofListWith f l) := by
  induction l with
  | nil => exact wellFormed_nil env
  | cons x l ih => exact (wellFormed_cons env _ _).mpr ⟨hf x, ih⟩

--------------------------------------------------------------------------------

/-!
## ACL2 Functions on Encoded Lists
-/

/-- The number of pairs of an encoded list is the length of the list. -/
theorem Builtin.lenNat_ofListWith (f : α → Value) (l : List α) :
    Builtin.lenNat (Value.ofListWith f l) = l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [Value.ofListWith_cons, Builtin.lenNat, ih, List.length_cons, Nat.add_comm]

/-- `LEN` of an encoded list is the encoding of its length. -/
@[simp] theorem Builtin.len_ofListWith (f : α → Value) (l : List α) :
    Builtin.len (Value.ofListWith f l) = Value.ofNat l.length := by
  rw [Builtin.len, Builtin.lenNat_ofListWith]
  rfl

--------------------------------------------------------------------------------

/-!
## Checks
-/

#guard Value.ofListWith Value.ofNat [] == .nil
#guard Value.ofListWith Value.ofNat [1, 2] == .cons (.number 1 0) (.cons (.number 2 0) .nil)
#guard Value.ofListWith (Value.ofListWith Value.ofNat) [[1], []]
  == .cons (.cons (.number 1 0) .nil) (.cons .nil .nil)
#guard Builtin.len (Value.ofListWith Value.ofNat [7, 7, 7]) == Value.ofNat 3

--------------------------------------------------------------------------------

end ACL2.Model
