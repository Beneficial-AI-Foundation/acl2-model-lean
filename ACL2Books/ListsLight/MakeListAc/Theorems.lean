/-
Copyright (C) 2026 Beneficial AI Foundation
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
-/

--------------------------------------------------------------------------------

import ACL2Model.Quoted
import ACL2Model.Soundness
import ACL2Books.ACL2Functions.Nfix
import ACL2Books.ACL2Functions.MakeListAc
import ACL2Books.ACL2Functions.TrueListp
import ACL2Books.ListsLight.MakeListAc.Formulas

--------------------------------------------------------------------------------

/-!
# The Theorems of the Book, about ACL2 Values

For each theorem of the book, `Formulas.lean` has an axiom that says "ACL2 proved it".
Here each one becomes a theorem about the values of the model, in these steps:

1. the dictionary `world` gives `ZP`, `NFIX`, `MAKE-LIST-AC`, `EQ` and `TRUE-LISTP`
   their Lean meanings, and it preserves well-formedness;
2. their definitions, which are the formulas of `Φ`, are true in the model;
3. by soundness, the theorem is true in the model;
4. for the values of its variables, this is a statement about Lean functions.

The three theorems share steps 1 and 2. Only step 3 uses the axiom.
-/

--------------------------------------------------------------------------------

namespace ACL2.Books.ListsLight.MakeListAc

open ACL2.Logic ACL2.Model ACL2.Books.ACL2Functions

--------------------------------------------------------------------------------

/-!
## The Dictionary
-/

/--
The dictionary of this book: `ZP`, `NFIX` and `TRUE-LISTP` with one argument,
`EQ` with two, and `MAKE-LIST-AC` with three.
-/
def world : Dictionary := fun f arity =>
  if f = acl2Sym "ZP" ∧ arity = 1 then some (unary zp)
  else if f = acl2Sym "NFIX" ∧ arity = 1 then some (unary nfix)
  else if f = acl2Sym "MAKE-LIST-AC" ∧ arity = 3 then some (ternary makeListAc)
  else if f = lispSym "EQ" ∧ arity = 2 then some (binary eq)
  else if f = acl2Sym "TRUE-LISTP" ∧ arity = 1 then some (unary trueListp)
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
  split at hg
  · obtain rfl := Option.some.inj hg
    exact wellFormed_eq env _ _
  split at hg
  · obtain rfl := Option.some.inj hg
    exact wellFormed_trueListp env _
  · cases hg

--------------------------------------------------------------------------------

/-!
## Evaluating Calls

None of the five functions is built in, so a call goes to `world`.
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

theorem evalTerm_callEq :
    evalTerm env world a (callEq t1 t2)
      = eq (evalTerm env world a t1) (evalTerm env world a t2) :=
  rfl

theorem evalTerm_callTrueListp :
    evalTerm env world a (callTrueListp t) = trueListp (evalTerm env world a t) :=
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

theorem trueInModel_eqDef (env : PackageEnv) : TrueInModel env world eqDef := by
  intro a _
  rw [eqDef, holds_eq]
  simp only [evalTerm_callEq, evalTerm_callEqual]
  -- The transcription is the body.
  rfl

theorem trueInModel_trueListpDef (env : PackageEnv) :
    TrueInModel env world trueListpDef := by
  intro a _
  rw [trueListpDef, holds_eq]
  simp only [evalTerm_callTrueListp, evalTerm_callIf, evalTerm_callConsp, evalTerm_callCdr,
             evalTerm_callEq, evalTerm_constNil]
  -- The transcription has a pattern where the body has `CONSP`, so look at each kind of value.
  cases evalTerm env world a (varName "X") <;> rfl

/-- Every formula of `Φ` is true in the model. -/
theorem trueInModel_Φ (env : PackageEnv) : ∀ ψ ∈ Φ, TrueInModel env world ψ := by
  intro ψ hψ
  simp only [Φ, Finset.mem_insert, Finset.mem_singleton] at hψ
  obtain rfl | rfl | rfl | rfl | rfl := hψ
  · exact trueInModel_zpDef env
  · exact trueInModel_nfixDef env
  · exact trueInModel_makeListAcDef env
  · exact trueInModel_eqDef env
  · exact trueInModel_trueListpDef env

--------------------------------------------------------------------------------

/-!
## No Condition on `N`

The axioms are about well-formed values.
But the value of `N` matters only if it is an integer, and integers are well-formed.
So the three theorems need no hypothesis about it.
-/

/--
For every `n` there is a well-formed value that `ZP`, `NFIX` and `MAKE-LIST-AC`
do not distinguish from `n`: `n` itself if it is an integer, and `NIL` otherwise.
-/
theorem exists_wellFormed_count (env : PackageEnv) (n : Value) :
    ∃ m, WellFormed env m ∧ zp n = zp m ∧ nfix n = nfix m ∧
      ∀ val ac, makeListAc n val ac = makeListAc m val ac := by
  by_cases h : Builtin.integerp n = .nil
  · have h0 : Builtin.integerp .nil = .nil := rfl
    have hZp : zp n = zp .nil := by simp [zp, h, h0]
    refine ⟨.nil, wellFormed_nil env, hZp, by simp [nfix, h, h0], fun val ac => ?_⟩
    -- `ZP` is true for both, so `MAKE-LIST-AC` returns `ac` for both.
    conv_lhs => rw [makeListAc]
    conv_rhs => rw [makeListAc]
    simp [zp, h, h0]
  · obtain ⟨re, _, rfl⟩ := (Value.isNonNil_integerp n).mp h
    exact ⟨_, wellFormed_number env re 0, rfl, rfl, fun _ _ => rfl⟩

--------------------------------------------------------------------------------

/-!
## The Length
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
  obtain ⟨m, hm, _, hNfix, hMake⟩ := exists_wellFormed_count env n
  rw [hMake, hNfix]
  exact len_of_make_list_ac_value_of_wellFormed env hValid m val acc hm hVal hAcc

--------------------------------------------------------------------------------

/-!
## Lists That End in `NIL`
-/

/-- `TRUE-LISTP-OF-MAKE-LIST-AC-TYPE` is true in the model, because ACL2 proved it. -/
theorem trueInModel_trueListpOfMakeListAcType (env : PackageEnv) (hValid : env.Valid) :
    TrueInModel env world trueListpOfMakeListAcTypeFormula :=
  trueInModel_of_isTheorem env hValid world (world_preserves env) Φ (trueInModel_Φ env)
    trueListpOfMakeListAcTypeFormula isTheorem_trueListpOfMakeListAcType

/--
The imported theorem, for the values of the model:
if `acc` is a list that ends in `NIL`, so is `acc` with `n` copies of `val` in front.
What `TRUE-LISTP` means is proved in `trueListp_ne_nil_iff`.

There is no condition on `n`, as in `len_of_make_list_ac_value`.

**No version about Lean's own types:** every list in Lean ends properly,
so it would say nothing.
-/
theorem true_listp_of_make_list_ac_type_value (env : PackageEnv) (hValid : env.Valid)
    (n val acc : Value) (hVal : WellFormed env val) (hAcc : WellFormed env acc)
    (hList : trueListp acc ≠ .nil) :
    trueListp (makeListAc n val acc) ≠ .nil := by
  obtain ⟨m, hm, _, _, hMake⟩ := exists_wellFormed_count env n
  rw [hMake]
  -- The variables are `N`, `VAL` and `ACC`, as in the theorem about the length.
  have h := trueInModel_trueListpOfMakeListAcType env hValid (assignment m val acc)
    (wellFormed_assignment env m val acc hm hVal hAcc)
  rw [trueListpOfMakeListAcTypeFormula, holds_neq_constNil] at h
  simp only [trueListpOfMakeListAcType, evalTerm_callImplies, evalTerm_callTrueListp,
             evalTerm_callMakeListAc] at h
  -- From ACL2's `IMPLIES` to Lean's implication.
  rw [Value.isNonNil_implies] at h
  -- The variables evaluate to `m`, `val` and `acc`.
  exact h hList

--------------------------------------------------------------------------------

/-!
## Lists of Characters
-/

/-- `CHARACTER-LISTP-OF-MAKE-LIST-AC` is true in the model, because ACL2 proved it. -/
theorem trueInModel_characterListpOfMakeListAc (env : PackageEnv) (hValid : env.Valid) :
    TrueInModel env world characterListpOfMakeListAcFormula :=
  trueInModel_of_isTheorem env hValid world (world_preserves env) Φ (trueInModel_Φ env)
    characterListpOfMakeListAcFormula isTheorem_characterListpOfMakeListAc

/--
The assignment of `n`, `x` and `ac` to `N`, `X` and `AC`, and of `NIL` to the rest.
The theorem about characters uses these names, and not `N`, `VAL` and `ACC`.
-/
def assignmentNXAc (n x ac : Value) : Assignment := fun s =>
  if s = acl2Sym "N" then n
  else if s = acl2Sym "X" then x
  else if s = acl2Sym "AC" then ac
  else .nil

theorem wellFormed_assignmentNXAc (env : PackageEnv) (n x ac : Value) (hn : WellFormed env n)
    (hx : WellFormed env x) (hAc : WellFormed env ac) (s : Symbol) :
    WellFormed env (assignmentNXAc n x ac s) := by
  unfold assignmentNXAc
  split_ifs <;> first | assumption | exact wellFormed_nil env

/--
The imported theorem, for the values of the model:
`n` copies of `x` in front of `ac` are a list of characters
if `ac` is one, and `x` is a character or there are no copies.

There is no condition on `n`, as in `len_of_make_list_ac_value`.
-/
theorem character_listp_of_make_list_ac_value (env : PackageEnv) (hValid : env.Valid)
    (n x ac : Value) (hx : WellFormed env x) (hAc : WellFormed env ac) :
    Builtin.characterListp (makeListAc n x ac)
      = if Builtin.characterListp ac = .nil then .nil
        else if Builtin.characterp x = .nil then zp n
        else Builtin.characterp x := by
  obtain ⟨m, hm, hZp, _, hMake⟩ := exists_wellFormed_count env n
  rw [hMake, hZp]
  have h := trueInModel_characterListpOfMakeListAc env hValid (assignmentNXAc m x ac)
    (wellFormed_assignmentNXAc env m x ac hm hx hAc)
  rw [characterListpOfMakeListAcFormula, holds_neq_constNil] at h
  simp only [characterListpOfMakeListAc, evalTerm_callEqual, evalTerm_callCharacterListp,
             evalTerm_callMakeListAc, evalTerm_callIf, evalTerm_callCharacterp,
             evalTerm_callZp, evalTerm_constNil] at h
  -- From ACL2's `EQUAL` to equality of values.
  rw [Value.isNonNil_equal] at h
  -- The variables evaluate to `m`, `x` and `ac`, and ACL2's `IF` is Lean's.
  exact h

--------------------------------------------------------------------------------

end ACL2.Books.ListsLight.MakeListAc
