/-
Copyright (C) 2026 Beneficial AI Foundation
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
-/

--------------------------------------------------------------------------------

import ACL2Model.Axioms.Numbers
import ACL2Model.WellFormedness

--------------------------------------------------------------------------------

/-!
# Rational Numbers as ACL2 Values

We encode Lean's rational numbers as ACL2 values,
and relate ACL2 functions on encoded rationals
to the corresponding Lean operations.
These lemmas are the bridge from theorems about values
to theorems about ordinary Lean rationals.

A rational `q` is encoded as the number with real part `q`
and imaginary part 0, which is how ACL2 rationals are represented
(see the documentation of `Value`).

ACL2's `EQUAL` on encoded rationals needs no lemma of its own:
by `Builtin.equal_eq_t` and `Value.ofRat_inj`,
`(EQUAL (ofRat p) (ofRat q))` is `T` exactly when `p = q`.

The last section derives a first typed theorem, `x + y = y + x` on `ℚ`,
from the truth of Kestrel's `axiomCommutativityOfPlus` in the model.
-/

--------------------------------------------------------------------------------

namespace ACL2.Model

open ACL2.Logic

--------------------------------------------------------------------------------

/-!
## The Encoding
-/

/-- The ACL2 value of a Lean rational: a number with imaginary part 0. -/
def Value.ofRat (q : Rat) : Value :=
  .number q 0

/-- Different rationals have different encodings. -/
theorem Value.ofRat_injective : Function.Injective Value.ofRat := by
  intro p q h
  injection h

/-- Two encodings are equal exactly when the rationals are equal. -/
@[simp] theorem Value.ofRat_inj (p q : Rat) : Value.ofRat p = Value.ofRat q ↔ p = q :=
  Value.ofRat_injective.eq_iff

--------------------------------------------------------------------------------

/-!
## ACL2 Functions on Encoded Rationals
-/

/-- `BINARY-+` on encoded rationals is the encoding of their sum. -/
@[simp] theorem Builtin.binaryPlus_ofRat (p q : Rat) :
    Builtin.binaryPlus (Value.ofRat p) (Value.ofRat q) = Value.ofRat (p + q) := by
  simp [Builtin.binaryPlus, Builtin.numberParts, Value.ofRat]

--------------------------------------------------------------------------------

/-!
## A First Typed Theorem

From the truth of `axiomCommutativityOfPlus` in the model,
we derive the commutativity of `+` on Lean's rationals.
The derivation uses only the lemmas above about the encoding,
not Lean's own commutativity of `+` on `ℚ`
(which is used, instead, to prove the axiom true in the model).

The derivation is stated first for every package environment and dictionary,
because truth of book theorems will come from soundness,
which gives truth for the book's environment and dictionary.
The assignment it uses is well-formed in every environment:
encoded rationals are numbers, and `NIL` is a `COMMON-LISP` symbol.
-/

/--
The assignment that gives the variables `X` and `Y` of the `ACL2` package
the encodings of `x` and `y`, and `NIL` to every other variable.
-/
def ratAssignmentXY (x y : Rat) : Assignment := fun s =>
  if s = acl2Sym "X" then Value.ofRat x
  else if s = acl2Sym "Y" then Value.ofRat y
  else Value.nil

/--
If `axiomCommutativityOfPlus` is true in the model,
for some package environment and dictionary,
then `+` on Lean's rationals is commutative.
-/
theorem Rat.add_comm_of_trueInModel
    (env : PackageEnv) (world : Dictionary)
    (h : TrueInModel env world (.neq axiomCommutativityOfPlus constNil))
    (x y : Rat) :
    x + y = y + x := by
  -- The assignment is well-formed.
  have hWellFormed : ∀ s, WellFormed env (ratAssignmentXY x y s) := by
    intro s
    unfold ratAssignmentXY
    split
    · exact wellFormed_number env x 0
    · split
      · exact wellFormed_number env y 0
      · exact wellFormed_nil env
  -- Truth of the axiom under this assignment:
  -- `(EQUAL (BINARY-+ X Y) (BINARY-+ Y X))` is not `NIL`.
  have hHolds := h (ratAssignmentXY x y) hWellFormed
  rw [holds_neq_constNil] at hHolds
  simp only [axiomCommutativityOfPlus, Term.add, evalTerm_callEqual,
             evalTerm_callBinaryPlus] at hHolds
  -- From ACL2's `EQUAL` to equality of values.
  rw [Value.isNonNil_equal] at hHolds
  -- The variables evaluate to the encodings of `x` and `y`.
  have hX : evalTerm env world (ratAssignmentXY x y) varX = Value.ofRat x := by
    simp [varX, varName, ratAssignmentXY]
  have hY : evalTerm env world (ratAssignmentXY x y) varY = Value.ofRat y := by
    have hYX : acl2Sym "Y" ≠ acl2Sym "X" := by decide
    simp [varY, varName, ratAssignmentXY, hYX]
  rw [hX, hY, Builtin.binaryPlus_ofRat, Builtin.binaryPlus_ofRat] at hHolds
  -- From equality of encodings to equality of rationals.
  exact Value.ofRat_injective hHolds

/--
Commutativity of `+` on Lean's rationals,
derived from Kestrel's `axiomCommutativityOfPlus` through the model
(milestone M2).
-/
theorem Rat.add_comm_from_model (x y : Rat) : x + y = y + x :=
  Rat.add_comm_of_trueInModel .empty (fun _ _ => none)
    (trueInModel_axiomCommutativityOfPlus _ _) x y

--------------------------------------------------------------------------------

/-!
## Checks
-/

#guard Value.ofRat (1/2) == .number (1/2) 0
#guard Builtin.binaryPlus (Value.ofRat (1/2)) (Value.ofRat (-1/2)) == Value.ofRat 0
#guard Builtin.equal (Value.ofRat (2/4)) (Value.ofRat (1/2)) == Value.t
#guard Builtin.equal (Value.ofRat 1) (Value.ofRat 2) == Value.nil
