/-
Copyright (C) 2026 Beneficial AI Foundation
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
-/

--------------------------------------------------------------------------------

import ACL2Model.Quoted
import ACL2Model.Soundness
import ACL2Books.ACL2Functions.Zp
import ACL2Books.ACL2Functions.TrueListp
import ACL2Books.ACL2Functions.Endp
import ACL2Books.ACL2Functions.BinaryAppend
import ACL2Books.ACL2Functions.Nthcdr
import ACL2Books.ListsLight.Finalcdr.Finalcdr
import ACL2Books.ListsLight.Finalcdr.Formulas
import ACL2Books.ListsLight.Finalcdr.Derivations.LenOfFinalcdr2

--------------------------------------------------------------------------------

/-!
# The Theorems of the Book, about ACL2 Values

`Formulas.lean` has, for each theorem of the book, the axiom "ACL2 proved it from the
definitions in `Φ`". Here each one becomes a theorem about ACL2 values, in the four steps
of `ACL2Books/ListsLight/MakeListAc/Theorems.lean`:

1. give each function of the book its Lean meaning, in the dictionary `world`;
2. check that these meanings satisfy ACL2's definitions, that is, the formulas of `Φ`;
3. by soundness, what ACL2 proved from `Φ` is then true. This is the only step that uses
   the axiom;
4. choose the values of the variables, and read the formula as a statement about the
   Lean functions.

Steps 1 and 2 are shared by the four theorems.

One theorem, `LEN-OF-FINALCDR-2`, is *derived* (D58): `Derivations/LenOfFinalcdr2.lean`
proves it in Kestrel's proof system from the premises that ACL2's proof used, so step 3
uses no axiom. Its premises are not the book's `Φ`, so step 2 is done for them separately,
below.

The theorems hold for well-formed values, that is, values without junk (D54). The
variables here are lists, and their elements can be anything, so every variable needs
this hypothesis.
-/

--------------------------------------------------------------------------------

namespace ACL2.Books.ListsLight.Finalcdr

open ACL2.Logic ACL2.Model ACL2.Books.ACL2Functions

--------------------------------------------------------------------------------

/-!
## The Dictionary
-/

/-- The Lean meanings of the functions that the book uses and that are not built in. -/
def world : Dictionary := Dictionary.ofTable
  [(acl2Sym "FINALCDR",      1, unary finalcdr),
   (acl2Sym "ZP",            1, unary zp),
   (lispSym "EQ",            2, binary eq),
   (acl2Sym "TRUE-LISTP",    1, unary trueListp),
   (lispSym "ENDP",          1, unary endp),
   (acl2Sym "BINARY-APPEND", 2, binary binaryAppend),
   (lispSym "NTHCDR",        2, binary nthcdr)]

/-- The functions of `world` create no junk. -/
theorem world_preserves (env : PackageEnv) : DictionaryPreserves (WellFormed env) world := by
  refine dictionaryPreserves_ofTable ?_
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨argsPreserve_unary (wellFormed_finalcdr env),
    argsPreserve_unary fun x _ => wellFormed_zp env x,
    argsPreserve_binary fun x y _ _ => wellFormed_eq env x y,
    argsPreserve_unary fun x _ => wellFormed_trueListp env x,
    argsPreserve_unary fun x _ => wellFormed_endp env x,
    argsPreserve_binary (wellFormed_binaryAppend env),
    argsPreserve_binary fun n l _ hl => wellFormed_nthcdr env n l hl⟩

--------------------------------------------------------------------------------

/-!
## Evaluating Calls
-/

section Calls

variable (env : PackageEnv) (a : Assignment) (t t1 t2 : Term)

theorem evalTerm_callFinalcdr :
    evalTerm env world a (callFinalcdr t) = finalcdr (evalTerm env world a t) :=
  rfl

theorem evalTerm_callZp :
    evalTerm env world a (callZp t) = zp (evalTerm env world a t) :=
  rfl

theorem evalTerm_callEq :
    evalTerm env world a (callEq t1 t2)
      = eq (evalTerm env world a t1) (evalTerm env world a t2) :=
  rfl

theorem evalTerm_callTrueListp :
    evalTerm env world a (callTrueListp t) = trueListp (evalTerm env world a t) :=
  rfl

theorem evalTerm_callEndp :
    evalTerm env world a (callEndp t) = endp (evalTerm env world a t) :=
  rfl

theorem evalTerm_callBinaryAppend :
    evalTerm env world a (callBinaryAppend t1 t2)
      = binaryAppend (evalTerm env world a t1) (evalTerm env world a t2) :=
  rfl

theorem evalTerm_callNthcdr :
    evalTerm env world a (callNthcdr t1 t2)
      = nthcdr (evalTerm env world a t1) (evalTerm env world a t2) :=
  rfl

end Calls

--------------------------------------------------------------------------------

/-!
## The Definitions Are True

The Lean meanings are written by hand from ACL2's definitions. These proofs check that
they satisfy exactly the definitions that ACL2 stores. Where a Lean meaning tests for a
pair with a pattern, the proof looks at each kind of value.
-/

theorem trueInModel_finalcdrDef (env : PackageEnv) : TrueInModel env world finalcdrDef := by
  intro a _
  rw [finalcdrDef, holds_eq]
  simp only [evalTerm_callFinalcdr, evalTerm_callIf, evalTerm_callConsp, evalTerm_callCdr]
  cases evalTerm env world a (varName "X") <;> rfl

theorem trueInModel_zpDef (env : PackageEnv) : TrueInModel env world zpDef := by
  intro a _
  rw [zpDef, holds_eq]
  simp only [evalTerm_callZp, evalTerm_callIf, evalTerm_callIntegerp, evalTerm_callNot,
             evalTerm_callLessThan, evalTerm_constZero, evalTerm_symT]
  rfl

theorem trueInModel_eqDef (env : PackageEnv) : TrueInModel env world eqDef := by
  intro a _
  rw [eqDef, holds_eq]
  simp only [evalTerm_callEq, evalTerm_callEqual]
  rfl

theorem trueInModel_trueListpDef (env : PackageEnv) :
    TrueInModel env world trueListpDef := by
  intro a _
  rw [trueListpDef, holds_eq]
  simp only [evalTerm_callTrueListp, evalTerm_callIf, evalTerm_callConsp, evalTerm_callCdr,
             evalTerm_callEq, evalTerm_constNil]
  cases evalTerm env world a (varName "X") <;> rfl

theorem trueInModel_endpDef (env : PackageEnv) : TrueInModel env world endpDef := by
  intro a _
  rw [endpDef, holds_eq]
  simp only [evalTerm_callEndp, evalTerm_callAtom]
  rfl

theorem trueInModel_binaryAppendDef (env : PackageEnv) :
    TrueInModel env world binaryAppendDef := by
  intro a _
  rw [binaryAppendDef, holds_eq]
  simp only [evalTerm_callBinaryAppend, evalTerm_callIf, evalTerm_callEndp, evalTerm_callCons,
             evalTerm_callCar, evalTerm_callCdr]
  cases evalTerm env world a (varName "X") <;> rfl

theorem trueInModel_nthcdrDef (env : PackageEnv) : TrueInModel env world nthcdrDef := by
  intro a _
  rw [nthcdrDef, holds_eq]
  simp only [evalTerm_callNthcdr, evalTerm_callIf, evalTerm_callZp, evalTerm_callBinaryPlus,
             evalTerm_int, evalTerm_callCdr]
  generalize evalTerm env world a (varName "N") = n
  conv_lhs => rw [nthcdr]
  by_cases h : zp n = .nil <;> simp [h, Builtin.«if»]

/-- Every formula of `Φ` is true in the model. -/
theorem trueInModel_Φ (env : PackageEnv) : ∀ ψ ∈ Φ, TrueInModel env world ψ := by
  intro ψ hψ
  simp only [Φ, Finset.mem_insert, Finset.mem_singleton] at hψ
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := hψ
  · exact trueInModel_finalcdrDef env
  · exact trueInModel_zpDef env
  · exact trueInModel_eqDef env
  · exact trueInModel_trueListpDef env
  · exact trueInModel_endpDef env
  · exact trueInModel_binaryAppendDef env
  · exact trueInModel_nthcdrDef env

--------------------------------------------------------------------------------

/-!
## The Values of the Variables

The theorems use the variables `X` and `Y`. The first three use only `X`.
-/

/-- The assignment of `x` and `y` to `X` and `Y`, and of `NIL` to the rest. -/
def assignment (x y : Value) : Assignment := fun s =>
  if s = acl2Sym "X" then x
  else if s = acl2Sym "Y" then y
  else .nil

theorem wellFormed_assignment (env : PackageEnv) (x y : Value) (hx : WellFormed env x)
    (hy : WellFormed env y) (s : Symbol) : WellFormed env (assignment x y s) := by
  unfold assignment
  split_ifs <;> first | assumption | exact wellFormed_nil env

--------------------------------------------------------------------------------

/-!
## The End of a List
-/

/-- `FINALCDR-IFF` is true in the model, because ACL2 proved it. -/
theorem trueInModel_finalcdrIff (env : PackageEnv) (hValid : env.Valid) :
    TrueInModel env world finalcdrIffFormula :=
  trueInModel_of_isTheorem env hValid world (world_preserves env) Φ (trueInModel_Φ env)
    finalcdrIffFormula isTheorem_finalcdrIff

/--
A list ends in something other than `NIL` exactly when it is not a proper list.

From ACL2's `finalcdr-iff`.

**No version about Lean's own types:** every list in Lean ends properly, so both sides
would always be false.
-/
theorem finalcdr_iff_value (env : PackageEnv) (hValid : env.Valid) (x : Value)
    (hx : WellFormed env x) :
    finalcdr x ≠ .nil ↔ trueListp x = .nil := by
  have h := trueInModel_finalcdrIff env hValid (assignment x .nil)
    (wellFormed_assignment env x .nil hx (wellFormed_nil env))
  rw [finalcdrIffFormula, holds_neq_constNil] at h
  simp only [finalcdrIff, evalTerm_callIff, evalTerm_callFinalcdr, evalTerm_callNot,
             evalTerm_callTrueListp] at h
  have hX : evalTerm env world (assignment x .nil) (varName "X") = x := rfl
  rw [hX] at h
  simpa [Builtin.iff, Value.IsNonNil, Builtin.not, not_iff] using h

namespace LenOfFinalcdr2

/-!
The two premises of the derivation of `LEN-OF-FINALCDR-2` are true in the model: the type
prescription of `FINALCDR`, and one evaluation on constants.
-/

theorem trueInModel_typePrescriptionFinalcdr (env : PackageEnv) :
    TrueInModel env world typePrescriptionFinalcdr := by
  intro a _
  simp only [typePrescriptionFinalcdr, holds_neq, evalTerm_callNot, evalTerm_callConsp,
             evalTerm_callFinalcdr, evalTerm_constNil]
  generalize evalTerm env world a (varName "X") = x
  fun_induction finalcdr x <;> simp_all [Builtin.not, Builtin.consp]

theorem trueInModel_evaluation1 (env : PackageEnv) : TrueInModel env world evaluation1 := by
  intro a _
  simp [evaluation1]
  decide

theorem trueInModel_ΦAudit (env : PackageEnv) : ∀ ψ ∈ ΦAudit, TrueInModel env world ψ := by
  intro ψ h
  simp only [ΦAudit, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl
  · exact trueInModel_typePrescriptionFinalcdr env
  · exact trueInModel_evaluation1 env

end LenOfFinalcdr2

/-- `LEN-OF-FINALCDR-2` is true in the model, by its derivation: no axiom of ours is used. -/
theorem trueInModel_lenOfFinalcdr2 (env : PackageEnv) (hValid : env.Valid) :
    TrueInModel env world lenOfFinalcdr2Formula :=
  trueInModel_of_isTheorem env hValid world (world_preserves env) LenOfFinalcdr2.ΦAudit
    (LenOfFinalcdr2.trueInModel_ΦAudit env) lenOfFinalcdr2Formula isTheorem_lenOfFinalcdr2

/--
What is left at the end of a list has length 0.

From ACL2's `len-of-finalcdr-2`.

**No version about Lean's own types:** what is left at the end of a Lean list is always
`NIL`, so it would say that `NIL` has length 0.
-/
theorem len_of_finalcdr_2_value (env : PackageEnv) (hValid : env.Valid) (x : Value)
    (hx : WellFormed env x) :
    Builtin.len (finalcdr x) = .number 0 0 := by
  have h := trueInModel_lenOfFinalcdr2 env hValid (assignment x .nil)
    (wellFormed_assignment env x .nil hx (wellFormed_nil env))
  rw [lenOfFinalcdr2Formula, holds_neq_constNil] at h
  simp only [lenOfFinalcdr2, evalTerm_callEqual, evalTerm_callLen, evalTerm_callFinalcdr,
             evalTerm_constZero] at h
  rw [Value.isNonNil_equal] at h
  exact h

--------------------------------------------------------------------------------

/-!
## Dropping All Elements
-/

/-- `NTHCDR-OF-LEN-SAME` is true in the model, because ACL2 proved it. -/
theorem trueInModel_nthcdrOfLenSame (env : PackageEnv) (hValid : env.Valid) :
    TrueInModel env world nthcdrOfLenSameFormula :=
  trueInModel_of_isTheorem env hValid world (world_preserves env) Φ (trueInModel_Φ env)
    nthcdrOfLenSameFormula isTheorem_nthcdrOfLenSame

/--
Dropping as many elements as a list has leaves what is at its end.

From ACL2's `nthcdr-of-len-same`.
-/
theorem nthcdr_of_len_same_value (env : PackageEnv) (hValid : env.Valid) (x : Value)
    (hx : WellFormed env x) :
    nthcdr (Builtin.len x) x = finalcdr x := by
  have h := trueInModel_nthcdrOfLenSame env hValid (assignment x .nil)
    (wellFormed_assignment env x .nil hx (wellFormed_nil env))
  rw [nthcdrOfLenSameFormula, holds_neq_constNil] at h
  simp only [nthcdrOfLenSame, evalTerm_callEqual, evalTerm_callNthcdr, evalTerm_callLen,
             evalTerm_callFinalcdr] at h
  rw [Value.isNonNil_equal] at h
  exact h

--------------------------------------------------------------------------------

/-!
## Appending to a List
-/

/-- `EQUAL-OF-APPEND-SAME-ARG1` is true in the model, because ACL2 proved it. -/
theorem trueInModel_equalOfAppendSameArg1 (env : PackageEnv) (hValid : env.Valid) :
    TrueInModel env world equalOfAppendSameArg1Formula :=
  trueInModel_of_isTheorem env hValid world (world_preserves env) Φ (trueInModel_Φ env)
    equalOfAppendSameArg1Formula isTheorem_equalOfAppendSameArg1

/--
Appending `y` to `x` leaves `x` unchanged exactly when `y` is what is at the end of `x`.

From ACL2's `equal-of-append-same-arg1`.
-/
theorem equal_of_append_same_arg1_value (env : PackageEnv) (hValid : env.Valid) (x y : Value)
    (hx : WellFormed env x) (hy : WellFormed env y) :
    x = binaryAppend x y ↔ y = finalcdr x := by
  have h := trueInModel_equalOfAppendSameArg1 env hValid (assignment x y)
    (wellFormed_assignment env x y hx hy)
  rw [equalOfAppendSameArg1Formula, holds_neq_constNil] at h
  simp only [equalOfAppendSameArg1, evalTerm_callEqual, evalTerm_callBinaryAppend,
             evalTerm_callFinalcdr] at h
  rw [Value.isNonNil_equal] at h
  have hX : evalTerm env world (assignment x y) (varName "X") = x := rfl
  have hY : evalTerm env world (assignment x y) (varName "Y") = y := rfl
  rw [hX, hY] at h
  -- Two results of `EQUAL` are equal, so the two equalities hold together.
  simpa using congrArg Value.IsNonNil h

--------------------------------------------------------------------------------

end ACL2.Books.ListsLight.Finalcdr
