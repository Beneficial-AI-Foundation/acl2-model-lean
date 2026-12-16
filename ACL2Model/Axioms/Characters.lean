/-
Copyright (C) 2026 Beneficial AI Foundation
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
-/

--------------------------------------------------------------------------------

import ACL2Model.Truth
import ACL2Model.Axioms.Numbers

--------------------------------------------------------------------------------

/-!
# Built-in Axioms about Characters and Strings

We prove that the built-in axioms of sub-step 10
(character codes, lists of characters, `ATOM`, and strings made by `COERCE`)
are true in the model, exactly as they are stated in `ACL2.Logic`.
The `COERCE` axioms that mention the quoted symbol `LIST` are in `Symbols.lean`.

As in `Numbers.lean`, these axioms hold in every package environment
and for every dictionary of non-built-in functions;
their proofs never use the well-formedness of the assignment (D16, D46).
-/

--------------------------------------------------------------------------------

namespace ACL2.Model

open ACL2.Logic

--------------------------------------------------------------------------------

/-!
## Characters and Strings (Sub-step 10)

The definition axioms of the recursive functions `CHARACTER-LISTP` and
`MAKE-CHARACTER-LIST` unfold the function by one step,
so they are proved by cases on the value (pair or not, character or not),
using the equation lemmas that Lean generates for the structural recursion;
no induction is needed.
-/

/--
The simp set used below for the character and string functions.
`IF`, `NOT` and `EQUAL` are left to the truth lemmas of `Truth.lean`,
and unfolded explicitly where a proof compares values.
-/
local macro "simp_chars" : tactic =>
  `(tactic| simp [Builtin.atom, Builtin.characterp, Builtin.stringp,
                  Builtin.charCode, Builtin.codeChar, Builtin.characterListp,
                  Builtin.makeCharacterList, Builtin.consp, Builtin.car, Builtin.cdr,
                  Builtin.cons, Builtin.integerp, Builtin.numberParts, evalConst])

/-- The same, also unfolding `IF`, `NOT`, `EQUAL` and `<`, for axioms that compare values. -/
local macro "simp_char_values" : tactic =>
  `(tactic| simp [Builtin.atom, Builtin.characterp, Builtin.stringp,
                  Builtin.charCode, Builtin.codeChar, Builtin.characterListp,
                  Builtin.makeCharacterList, Builtin.consp, Builtin.car, Builtin.cdr,
                  Builtin.cons, Builtin.integerp, Builtin.numberParts, evalConst,
                  Builtin.«if», Builtin.not, Builtin.equal, Builtin.lessThan])

theorem trueInModel_axiomCharacterListpDef
    (env : PackageEnv) (world : Dictionary) :
    TrueInModel env world axiomCharacterListpDef := by
  intro a _
  rw [axiomCharacterListpDef, holds_eq]
  simp only [Term.and, evalTerm_callCharacterListp, evalTerm_callIf, evalTerm_callConsp,
             evalTerm_callCharacterp, evalTerm_callCar, evalTerm_callCdr,
             evalTerm_callEqual, evalTerm_constNil]
  generalize evalTerm env world a varL = l
  -- A pair whose first element is a character, a pair whose first element is
  -- not, or not a pair: in each case both sides unfold to the same value.
  cases l with
  | cons h rest => cases h <;> simp_char_values
  | _ => simp_char_values

theorem trueInModel_axiomAtomDef
    (env : PackageEnv) (world : Dictionary) :
    TrueInModel env world axiomAtomDef := by
  intro a _
  rw [axiomAtomDef, holds_eq]
  simp only [evalTerm_callAtom, evalTerm_callNot, evalTerm_callConsp]
  generalize evalTerm env world a varX = x
  cases x <;> simp_char_values

theorem trueInModel_axiomMakeCharacterListDef
    (env : PackageEnv) (world : Dictionary) :
    TrueInModel env world axiomMakeCharacterListDef := by
  intro a _
  rw [axiomMakeCharacterListDef, holds_eq]
  simp only [evalTerm_callMakeCharacterList, evalTerm_callIf, evalTerm_callAtom,
             evalTerm_callCharacterp, evalTerm_callCar, evalTerm_callCdr,
             evalTerm_callCons, evalTerm_callCodeChar, evalTerm_constNil,
             evalTerm_constZero]
  generalize evalTerm env world a varX = x
  cases x with
  | cons h rest => cases h <;> simp_char_values
  | _ => simp_char_values

theorem trueInModel_axiomCharCodeType
    (env : PackageEnv) (world : Dictionary) :
    TrueInModel env world (.neq axiomCharCodeType constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomCharCodeType, Term.and, Term.leq, evalTerm_callIf,
             evalTerm_callIntegerp, evalTerm_callNot, evalTerm_callLessThan,
             evalTerm_callCharCode, evalTerm_constZero, evalTerm_constNil]
  -- The quoted 256 evaluates to 256.
  have h256 : evalTerm env world a (Term.nat 256) = .number 256 0 := evalTerm_nat env world a 256
  rw [h256]
  generalize evalTerm env world a varX = x
  cases x <;> simp_chars
  -- A byte's code is below 256.
  exact UInt8.toNat_lt _

theorem trueInModel_axiomCodeCharType
    (env : PackageEnv) (world : Dictionary) :
    TrueInModel env world (.neq axiomCodeCharType constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomCodeCharType, evalTerm_callCharacterp, evalTerm_callCodeChar]
  generalize evalTerm env world a varN = n
  cases n <;> simp_chars
  split_ifs <;> simp

theorem trueInModel_axiomCodeCharCharCodeIsIdentity
    (env : PackageEnv) (world : Dictionary) :
    TrueInModel env world (.neq axiomCodeCharCharCodeIsIdentity constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomCodeCharCharCodeIsIdentity, evalTerm_callImplies,
             evalTerm_callCharacterp, evalTerm_callEqual, evalTerm_callCodeChar,
             evalTerm_callCharCode]
  generalize evalTerm env world a varC = c
  cases c <;> simp_chars
  -- The code of a byte is below 256, so the other case cannot happen.
  rename_i c
  have := UInt8.toNat_lt c
  omega

theorem trueInModel_axiomCharCodeCodeCharIsIdentity
    (env : PackageEnv) (world : Dictionary) :
    TrueInModel env world (.neq axiomCharCodeCodeCharIsIdentity constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomCharCodeCodeCharIsIdentity, Term.and, Term.leq, evalTerm_callImplies,
             evalTerm_callIf, evalTerm_callIntegerp, evalTerm_callNot,
             evalTerm_callLessThan, evalTerm_callEqual, evalTerm_callCharCode,
             evalTerm_callCodeChar, evalTerm_constZero, evalTerm_constNil]
  have h256 : evalTerm env world a (Term.nat 256) = .number 256 0 := evalTerm_nat env world a 256
  rw [h256]
  generalize evalTerm env world a varN = n
  cases n <;> simp_chars
  -- An integer `re` from 0 to 255 becomes the byte `re`, whose code is `re`.
  rename_i re im
  rintro rfl hDen h0 _ hLt
  have hLt' : re < 256 := by
    rcases hLt with h | ⟨_, h⟩
    · exact h
    · exact absurd h (lt_irrefl 0)
  have hCast := Rat.natCast_num_toNat hDen h0
  have hk : re.num.toNat < 256 := by
    have : ((re.num.toNat : ℕ) : ℚ) < 256 := by rw [hCast]; exact hLt'
    exact_mod_cast this
  simp [hDen, h0, hLt', Nat.mod_eq_of_lt hk, hCast]

theorem trueInModel_axiomStringpCoerceToString
    (env : PackageEnv) (world : Dictionary) :
    TrueInModel env world (.neq axiomStringpCoerceToString constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomStringpCoerceToString, evalTerm_callStringp, evalTerm_callCoerce,
             evalTerm_constString]
  -- Kestrel's constant `string` is the symbol `STRING`, which is not `LIST`.
  have hne : Value.symbol (lispSym "STRING") ≠ Builtin.listSymbol := by decide
  simp [Builtin.coerce, hne, Builtin.stringp]

theorem trueInModel_axiomCompletionOfCharCode
    (env : PackageEnv) (world : Dictionary) :
    TrueInModel env world (.neq axiomCompletionOfCharCode constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomCompletionOfCharCode, evalTerm_callEqual, evalTerm_callCharCode,
             evalTerm_callIf, evalTerm_callCharacterp, evalTerm_constZero]
  rw [Value.isNonNil_equal]
  generalize evalTerm env world a varX = x
  cases x <;> simp_char_values

theorem trueInModel_axiomCompletionOfCodeChar
    (env : PackageEnv) (world : Dictionary) :
    TrueInModel env world (.neq axiomCompletionOfCodeChar constNil) := by
  intro a _
  rw [holds_neq_constNil]
  simp only [axiomCompletionOfCodeChar, Term.and, Term.geq, evalTerm_callEqual,
             evalTerm_callCodeChar, evalTerm_callIf, evalTerm_callIntegerp,
             evalTerm_callNot, evalTerm_callLessThan, evalTerm_constZero,
             evalTerm_constNil]
  have h256 : evalTerm env world a (Term.nat 256) = .number 256 0 := evalTerm_nat env world a 256
  rw [h256, Value.isNonNil_equal]
  generalize evalTerm env world a varX = x
  cases x <;> simp_char_values
  -- Left: `x` is an integer from 0 to 255 for our definition,
  -- while the axiom's condition is assumed to fail; but it holds for such `x`.
  rename_i re im
  intro hAx hIm hDen h0 hLt
  subst hIm
  have := hAx rfl hDen
  simp [not_lt.mpr h0, hLt] at this
