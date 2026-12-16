/-
Copyright (C) 2026 Beneficial AI Foundation
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
-/

--------------------------------------------------------------------------------

import ACL2Model.Quoted
import ACL2Model.Soundness
import ACL2Books.ACL2Functions.Nfix
import ACL2Books.ACL2Functions.MakeListAc
import ACL2Books.ListsLight.MakeListAc.Formulas

--------------------------------------------------------------------------------

/-!
# The Theorem of the Book, about ACL2 Values

`Formulas.lean` has the axiom "ACL2 proved `LEN-OF-MAKE-LIST-AC`".
Here it becomes a theorem about the values of the model, in these steps:

1. the dictionary `world` gives `ZP`, `NFIX` and `MAKE-LIST-AC` their Lean meanings,
   and it preserves well-formedness;
2. their definitions, which are the formulas of `Φ`, are true in the model;
3. by soundness, the theorem is true in the model;
4. for the values of its variables, this is an equality between Lean functions.

Only step 3 uses the axiom.
-/

--------------------------------------------------------------------------------

namespace ACL2.Books.ListsLight.MakeListAc

open ACL2.Logic ACL2.Model ACL2.Books.ACL2Functions

--------------------------------------------------------------------------------

/-!
## The Dictionary
-/

/-- The dictionary of this book: `ZP` and `NFIX` with one argument, `MAKE-LIST-AC` with three. -/
def world : Dictionary := fun f arity =>
  if f = acl2Sym "ZP" ∧ arity = 1 then some (unary zp)
  else if f = acl2Sym "NFIX" ∧ arity = 1 then some (unary nfix)
  else if f = acl2Sym "MAKE-LIST-AC" ∧ arity = 3 then some (ternary makeListAc)
  else none

/-- The dictionary preserves well-formedness, in every environment. -/
theorem world_preserves (env : PackageEnv) : DictionaryPreserves (WellFormed env) world := by
  intro f args g hg hArgs
  unfold world at hg
  split at hg
  · obtain rfl := Option.some.inj hg
    exact wellFormed_zp env _
  split at hg
  · obtain rfl := Option.some.inj hg
    exact wellFormed_nfix env _ (wellFormed_getD hArgs 0)
  split at hg
  · obtain rfl := Option.some.inj hg
    exact wellFormed_makeListAc env _ _ _ (wellFormed_getD hArgs 1) (wellFormed_getD hArgs 2)
  · cases hg

--------------------------------------------------------------------------------

/-!
## Evaluating Calls

None of the three functions is built in, so a call goes to `world`.
-/

section Calls

variable (env : PackageEnv) (a : Assignment) (t t1 t2 t3 : Term)

theorem evalTerm_callZp :
    evalTerm env world a (callZp t) = zp (evalTerm env world a t) :=
  rfl

theorem evalTerm_callNfix :
    evalTerm env world a (callNfix t) = nfix (evalTerm env world a t) :=
  rfl

theorem evalTerm_callMakeListAc :
    evalTerm env world a (callMakeListAc t1 t2 t3)
      = makeListAc (evalTerm env world a t1) (evalTerm env world a t2)
          (evalTerm env world a t3) :=
  rfl

end Calls

--------------------------------------------------------------------------------

/-!
## The Definitions Are True

This checks the transcriptions: each Lean meaning satisfies
exactly the definition that ACL2 stores.
The proofs need no condition on the environment.
-/

theorem trueInModel_zpDef (env : PackageEnv) : TrueInModel env world zpDef := by
  intro a _
  rw [zpDef, holds_eq]
  simp only [evalTerm_callZp, evalTerm_callIf, evalTerm_callIntegerp, evalTerm_callNot,
             evalTerm_callLessThan, evalTerm_constZero, evalTerm_symT]
  -- The transcription is the body, with `IF` unfolded.
  rfl

theorem trueInModel_nfixDef (env : PackageEnv) : TrueInModel env world nfixDef := by
  intro a _
  rw [nfixDef, holds_eq]
  simp only [evalTerm_callNfix, evalTerm_callIf, evalTerm_callIntegerp, evalTerm_callNot,
             evalTerm_callLessThan, evalTerm_constZero, evalTerm_constNil]
  -- The transcription is the body, with `IF` unfolded.
  rfl

theorem trueInModel_makeListAcDef (env : PackageEnv) :
    TrueInModel env world makeListAcDef := by
  intro a _
  rw [makeListAcDef, holds_eq]
  -- The quoted `-1` evaluates to `-1` by `evalTerm_int`.
  simp only [evalTerm_callMakeListAc, evalTerm_callIf, evalTerm_callZp,
             evalTerm_callBinaryPlus, evalTerm_int, evalTerm_callCons]
  generalize evalTerm env world a (varName "N") = n
  -- One unfolding of the well-founded definition, by its equation lemma.
  conv_lhs => rw [makeListAc]
  by_cases h : zp n = .nil <;> simp [h, Builtin.«if», Builtin.cons]

/-- Every formula of `Φ` is true in the model. -/
theorem trueInModel_Φ (env : PackageEnv) : ∀ ψ ∈ Φ, TrueInModel env world ψ := by
  intro ψ hψ
  simp only [Φ, Finset.mem_insert, Finset.mem_singleton] at hψ
  obtain rfl | rfl | rfl := hψ
  · exact trueInModel_zpDef env
  · exact trueInModel_nfixDef env
  · exact trueInModel_makeListAcDef env

--------------------------------------------------------------------------------

/-!
## The Theorem
-/

/-- `LEN-OF-MAKE-LIST-AC` is true in the model, because ACL2 proved it. -/
theorem trueInModel_lenOfMakeListAc (env : PackageEnv) (hValid : env.Valid) :
    TrueInModel env world lenOfMakeListAcFormula :=
  trueInModel_of_isTheorem env hValid world (world_preserves env) Φ (trueInModel_Φ env)
    lenOfMakeListAcFormula isTheorem_lenOfMakeListAc

/-- The assignment of `n`, `val` and `acc` to `N`, `VAL` and `ACC`, and of `NIL` to the rest. -/
def assignment (n val acc : Value) : Assignment := fun s =>
  if s = acl2Sym "N" then n
  else if s = acl2Sym "VAL" then val
  else if s = acl2Sym "ACC" then acc
  else .nil

theorem wellFormed_assignment (env : PackageEnv) (n val acc : Value) (hn : WellFormed env n)
    (hVal : WellFormed env val) (hAcc : WellFormed env acc) (s : Symbol) :
    WellFormed env (assignment n val acc s) := by
  unfold assignment
  split_ifs <;> first | assumption | exact wellFormed_nil env

/-- The length of `n` copies of `val` in front of `acc`, if `n` is well-formed too. -/
theorem len_of_make_list_ac_value_of_wellFormed (env : PackageEnv) (hValid : env.Valid)
    (n val acc : Value) (hn : WellFormed env n) (hVal : WellFormed env val)
    (hAcc : WellFormed env acc) :
    Builtin.len (makeListAc n val acc) = Builtin.binaryPlus (nfix n) (Builtin.len acc) := by
  have h := trueInModel_lenOfMakeListAc env hValid (assignment n val acc)
    (wellFormed_assignment env n val acc hn hVal hAcc)
  rw [lenOfMakeListAcFormula, holds_neq_constNil] at h
  simp only [lenOfMakeListAc, evalTerm_callEqual, evalTerm_callLen, evalTerm_callMakeListAc,
             evalTerm_callBinaryPlus, evalTerm_callNfix] at h
  -- From ACL2's `EQUAL` to equality of values.
  rw [Value.isNonNil_equal] at h
  -- The variables evaluate to `n`, `val` and `acc`.
  have hN : evalTerm env world (assignment n val acc) (varName "N") = n := rfl
  have hV : evalTerm env world (assignment n val acc) (varName "VAL") = val := rfl
  have hA : evalTerm env world (assignment n val acc) (varName "ACC") = acc := rfl
  rwa [hN, hV, hA] at h

/--
The imported theorem, for the values of the model:
the length of `n` copies of `val` in front of `acc` is `(NFIX n)` plus the length of `acc`.

There is no condition on `n`. If it is not an integer, it gives the same results as `NIL`,
so it does not matter whether it is well-formed.
-/
theorem len_of_make_list_ac_value (env : PackageEnv) (hValid : env.Valid) (n val acc : Value)
    (hVal : WellFormed env val) (hAcc : WellFormed env acc) :
    Builtin.len (makeListAc n val acc) = Builtin.binaryPlus (nfix n) (Builtin.len acc) := by
  by_cases h : Builtin.integerp n = .nil
  · have h0 : Builtin.integerp .nil = .nil := rfl
    have hMake : makeListAc n val acc = makeListAc .nil val acc := by
      conv_lhs => rw [makeListAc]
      conv_rhs => rw [makeListAc]
      simp [zp, h, h0]
    have hNfix : nfix n = nfix .nil := by simp [nfix, h, h0]
    rw [hMake, hNfix]
    exact len_of_make_list_ac_value_of_wellFormed env hValid .nil val acc
      (wellFormed_nil env) hVal hAcc
  · obtain ⟨re, _, rfl⟩ := (Value.isNonNil_integerp n).mp h
    exact len_of_make_list_ac_value_of_wellFormed env hValid _ val acc
      (wellFormed_number env re 0) hVal hAcc

--------------------------------------------------------------------------------

end ACL2.Books.ListsLight.MakeListAc
