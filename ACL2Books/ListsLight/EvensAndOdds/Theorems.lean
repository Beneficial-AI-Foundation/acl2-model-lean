/-
Copyright (C) 2026 Beneficial AI Foundation
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
-/

--------------------------------------------------------------------------------

import ACL2Model.Quoted
import ACL2Model.Soundness
import ACL2Books.ACL2Functions.Endp
import ACL2Books.ACL2Functions.Evens
import ACL2Books.ACL2Functions.Odds
import ACL2Books.ACL2Functions.IntersectionEqual
import ACL2Books.ListsLight.EvensAndOdds.Formulas
import ACL2Books.ListsLight.EvensAndOdds.Derivations.EvensOfCddr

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

Steps 1 and 2 are shared by the 13 theorems.

One theorem, `EVENS-OF-CDDR`, is *derived* (D58): `Derivations/EvensOfCddr.lean` proves
it in Kestrel's proof system from the premises that ACL2's proof used, so step 3 uses no
axiom. Its premises are not the book's `Φ`, so step 2 is done for them separately, below.

The theorems hold for well-formed values, that is, values without junk (D54). The
variables here are lists and elements, which can be anything, so every variable needs
this hypothesis.

ACL2 uses a value that is not `NIL` as true. So "`(NO-DUPLICATESP-EQUAL L)` is true"
becomes `Builtin.noDuplicatespEqual l ≠ .nil`, and "`(MEMBER-EQUAL A L)` is false"
becomes `Builtin.memberEqual a l = .nil`.
-/

--------------------------------------------------------------------------------

namespace ACL2.Books.ListsLight.EvensAndOdds

open ACL2.Logic ACL2.Model ACL2.Books.ACL2Functions

--------------------------------------------------------------------------------

/-!
## The Dictionary
-/

/-- The Lean meanings of the functions that the book uses and that are not built in. -/
def world : Dictionary := Dictionary.ofTable
  [(acl2Sym "EVENS",              1, unary evens),
   (lispSym "ENDP",               1, unary endp),
   (acl2Sym "ODDS",               1, unary odds),
   (acl2Sym "INTERSECTION-EQUAL", 2, binary intersectionEqual)]

/-- The functions of `world` create no junk. -/
theorem world_preserves (env : PackageEnv) : DictionaryPreserves (WellFormed env) world := by
  refine dictionaryPreserves_ofTable ?_
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨argsPreserve_unary (wellFormed_evens env),
    argsPreserve_unary fun x _ => wellFormed_endp env x,
    argsPreserve_unary (wellFormed_odds env),
    argsPreserve_binary fun l1 l2 hl1 _ => wellFormed_intersectionEqual env l1 l2 hl1⟩

--------------------------------------------------------------------------------

/-!
## Evaluating Calls
-/

section Calls

variable (env : PackageEnv) (a : Assignment) (t t1 t2 : Term)

theorem evalTerm_callEvens :
    evalTerm env world a (callEvens t) = evens (evalTerm env world a t) :=
  rfl

theorem evalTerm_callEndp :
    evalTerm env world a (callEndp t) = endp (evalTerm env world a t) :=
  rfl

theorem evalTerm_callOdds :
    evalTerm env world a (callOdds t) = odds (evalTerm env world a t) :=
  rfl

theorem evalTerm_callIntersectionEqual :
    evalTerm env world a (callIntersectionEqual t1 t2)
      = intersectionEqual (evalTerm env world a t1) (evalTerm env world a t2) :=
  rfl

end Calls

--------------------------------------------------------------------------------

/-!
## The Definitions Are True

The Lean meanings are written by hand from ACL2's definitions. These proofs check that
they satisfy exactly the definitions that ACL2 stores. Where a Lean meaning tests for a
pair with a pattern, the proof looks at each kind of value.
-/

theorem trueInModel_evensDef (env : PackageEnv) : TrueInModel env world evensDef := by
  intro a _
  rw [evensDef, holds_eq]
  simp only [evalTerm_callEvens, evalTerm_callIf, evalTerm_callEndp, evalTerm_constNil,
             evalTerm_callCons, evalTerm_callCar, evalTerm_callCdr]
  generalize evalTerm env world a (varName "L") = l
  conv_lhs => rw [evens.eq_def]
  cases l <;> rfl

theorem trueInModel_endpDef (env : PackageEnv) : TrueInModel env world endpDef := by
  intro a _
  rw [endpDef, holds_eq]
  simp only [evalTerm_callEndp, evalTerm_callAtom]
  rfl

theorem trueInModel_oddsDef (env : PackageEnv) : TrueInModel env world oddsDef := by
  intro a _
  rw [oddsDef, holds_eq]
  simp only [evalTerm_callOdds, evalTerm_callEvens, evalTerm_callCdr]
  rfl

theorem trueInModel_intersectionEqualDef (env : PackageEnv) :
    TrueInModel env world intersectionEqualDef := by
  intro a _
  rw [intersectionEqualDef, holds_eq]
  simp only [evalTerm_callIntersectionEqual, evalTerm_callIf, evalTerm_callEndp,
             evalTerm_constNil, evalTerm_callMemberEqual, evalTerm_callCons, evalTerm_callCar,
             evalTerm_callCdr]
  cases evalTerm env world a (varName "L1") <;> rfl

/-- Every formula of `Φ` is true in the model. -/
theorem trueInModel_Φ (env : PackageEnv) : ∀ ψ ∈ Φ, TrueInModel env world ψ := by
  intro ψ hψ
  simp only [Φ, Finset.mem_insert, Finset.mem_singleton] at hψ
  obtain rfl | rfl | rfl | rfl := hψ
  · exact trueInModel_evensDef env
  · exact trueInModel_endpDef env
  · exact trueInModel_oddsDef env
  · exact trueInModel_intersectionEqualDef env

--------------------------------------------------------------------------------

/-!
## The Values of the Variables

The theorems use the variables `L`, `L1`, `L2`, `X`, `Y` and `A`, at most two at a time.
An assignment is given as a list of variables and values, such as `[(acl2Sym "L", l)]`.
-/

/-- The assignment of the given values to the given names, and of `NIL` to the rest. -/
def assignment (pairs : List (Symbol × Value)) : Assignment := fun s =>
  ((pairs.find? fun p => p.1 = s).map Prod.snd).getD .nil

theorem wellFormed_assignment (env : PackageEnv) (pairs : List (Symbol × Value))
    (h : ∀ p ∈ pairs, WellFormed env p.2) (s : Symbol) :
    WellFormed env (assignment pairs s) := by
  unfold assignment
  cases hFind : pairs.find? fun p => p.1 = s with
  | none => exact wellFormed_nil env
  | some p => exact h p (List.mem_of_find?_eq_some hFind)

--------------------------------------------------------------------------------

/-!
## Lists of Symbols
-/

/-- `SYMBOL-LISTP-OF-EVENS` is true in the model, because ACL2 proved it. -/
theorem trueInModel_symbolListpOfEvens (env : PackageEnv) (hValid : env.Valid) :
    TrueInModel env world symbolListpOfEvensFormula :=
  trueInModel_of_isTheorem env hValid world (world_preserves env) Φ (trueInModel_Φ env)
    symbolListpOfEvensFormula isTheorem_symbolListpOfEvens

/--
If `l` is a list of symbols, so is `EVENS` of it.

From ACL2's `symbol-listp-of-evens`.

**No version about Lean's own types:** Lean's lists have no symbols of ACL2 in them.
For a list of ACL2 symbols, this is the theorem itself.
-/
theorem symbol_listp_of_evens_value (env : PackageEnv) (hValid : env.Valid) (l : Value)
    (hl : WellFormed env l) (hSymbols : Builtin.symbolListp l ≠ .nil) :
    Builtin.symbolListp (evens l) ≠ .nil := by
  let σ := assignment [(acl2Sym "L", l)]
  have h := trueInModel_symbolListpOfEvens env hValid σ
    (wellFormed_assignment env _ (by simpa using hl))
  have hL : evalTerm env world σ (varName "L") = l := rfl
  rw [symbolListpOfEvensFormula, holds_neq_constNil] at h
  simp only [hL, symbolListpOfEvens, evalTerm_callImplies, evalTerm_callSymbolListp,
             evalTerm_callEvens, Value.isNonNil_implies] at h
  exact h hSymbols

/-- `SYMBOL-LISTP-OF-ODDS` is true in the model, because ACL2 proved it. -/
theorem trueInModel_symbolListpOfOdds (env : PackageEnv) (hValid : env.Valid) :
    TrueInModel env world symbolListpOfOddsFormula :=
  trueInModel_of_isTheorem env hValid world (world_preserves env) Φ (trueInModel_Φ env)
    symbolListpOfOddsFormula isTheorem_symbolListpOfOdds

/--
If `l` is a list of symbols, so is `ODDS` of it.

From ACL2's `symbol-listp-of-odds`.

**No version about Lean's own types:** Lean's lists have no symbols of ACL2 in them.
For a list of ACL2 symbols, this is the theorem itself.
-/
theorem symbol_listp_of_odds_value (env : PackageEnv) (hValid : env.Valid) (l : Value)
    (hl : WellFormed env l) (hSymbols : Builtin.symbolListp l ≠ .nil) :
    Builtin.symbolListp (odds l) ≠ .nil := by
  let σ := assignment [(acl2Sym "L", l)]
  have h := trueInModel_symbolListpOfOdds env hValid σ
    (wellFormed_assignment env _ (by simpa using hl))
  have hL : evalTerm env world σ (varName "L") = l := rfl
  rw [symbolListpOfOddsFormula, holds_neq_constNil] at h
  simp only [hL, symbolListpOfOdds, evalTerm_callImplies, evalTerm_callSymbolListp,
             evalTerm_callOdds, Value.isNonNil_implies] at h
  exact h hSymbols

--------------------------------------------------------------------------------

/-!
## Empty Results
-/

/-- `CONS-OF-EVENS` is true in the model, because ACL2 proved it. -/
theorem trueInModel_consOfEvens (env : PackageEnv) (hValid : env.Valid) :
    TrueInModel env world consOfEvensFormula :=
  trueInModel_of_isTheorem env hValid world (world_preserves env) Φ (trueInModel_Φ env)
    consOfEvensFormula isTheorem_consOfEvens

/--
`EVENS` of `l` is a pair exactly when `l` is.

From ACL2's `cons-of-evens`.
-/
theorem cons_of_evens_value (env : PackageEnv) (hValid : env.Valid) (l : Value)
    (hl : WellFormed env l) :
    Builtin.consp (evens l) = Builtin.consp l := by
  let σ := assignment [(acl2Sym "L", l)]
  have h := trueInModel_consOfEvens env hValid σ
    (wellFormed_assignment env _ (by simpa using hl))
  have hL : evalTerm env world σ (varName "L") = l := rfl
  rw [consOfEvensFormula, holds_neq_constNil] at h
  simp only [hL, consOfEvens, evalTerm_callEqual, evalTerm_callConsp, evalTerm_callEvens,
             Value.isNonNil_equal] at h
  exact h

/-- `CONS-OF-ODDS` is true in the model, because ACL2 proved it. -/
theorem trueInModel_consOfOdds (env : PackageEnv) (hValid : env.Valid) :
    TrueInModel env world consOfOddsFormula :=
  trueInModel_of_isTheorem env hValid world (world_preserves env) Φ (trueInModel_Φ env)
    consOfOddsFormula isTheorem_consOfOdds

/--
`ODDS` of `l` is a pair exactly when `l` has at least two pairs.

From ACL2's `cons-of-odds`, where this is written `(NOT (< (LEN L) 2))`.
-/
theorem cons_of_odds_value (env : PackageEnv) (hValid : env.Valid) (l : Value)
    (hl : WellFormed env l) :
    Builtin.consp (odds l) = Value.ofBool (2 ≤ Builtin.lenNat l) := by
  let σ := assignment [(acl2Sym "L", l)]
  have h := trueInModel_consOfOdds env hValid σ
    (wellFormed_assignment env _ (by simpa using hl))
  have hL : evalTerm env world σ (varName "L") = l := rfl
  rw [consOfOddsFormula, holds_neq_constNil] at h
  simp only [hL, consOfOdds, evalTerm_callEqual, evalTerm_callConsp, evalTerm_callOdds,
             evalTerm_callNot, evalTerm_callLessThan, evalTerm_callLen, evalTerm_int,
             Value.isNonNil_equal] at h
  rw [h]
  simp [Builtin.not, Builtin.lessThan, Builtin.len, Builtin.numberParts]
  -- On natural numbers, `1 < n` is `2 ≤ n` by definition.
  rfl

--------------------------------------------------------------------------------

/-!
## Common Elements
-/

/-- `INTERSECTION-EQUAL-WHEN-INTERSECTION-EQUAL-OF-EVENS` is true in the model. -/
theorem trueInModel_intersectionEqualWhenIntersectionEqualOfEvens (env : PackageEnv)
    (hValid : env.Valid) :
    TrueInModel env world intersectionEqualWhenIntersectionEqualOfEvensFormula :=
  trueInModel_of_isTheorem env hValid world (world_preserves env) Φ (trueInModel_Φ env)
    intersectionEqualWhenIntersectionEqualOfEvensFormula
    isTheorem_intersectionEqualWhenIntersectionEqualOfEvens

/--
If `EVENS` of `l1` has an element in common with `l2`, then so has `l1`.

From ACL2's `intersection-equal-when-intersection-equal-of-evens`.
-/
theorem intersection_equal_when_intersection_equal_of_evens_value (env : PackageEnv)
    (hValid : env.Valid) (l1 l2 : Value) (hl1 : WellFormed env l1) (hl2 : WellFormed env l2)
    (hCommon : intersectionEqual (evens l1) l2 ≠ .nil) :
    intersectionEqual l1 l2 ≠ .nil := by
  let σ := assignment [(acl2Sym "L1", l1), (acl2Sym "L2", l2)]
  have h := trueInModel_intersectionEqualWhenIntersectionEqualOfEvens env hValid σ
    (wellFormed_assignment env _ (by simp [hl1, hl2]))
  have hL1 : evalTerm env world σ (varName "L1") = l1 := rfl
  have hL2 : evalTerm env world σ (varName "L2") = l2 := rfl
  rw [intersectionEqualWhenIntersectionEqualOfEvensFormula, holds_neq_constNil] at h
  simp only [hL1, hL2, intersectionEqualWhenIntersectionEqualOfEvens, evalTerm_callImplies,
             evalTerm_callIntersectionEqual, evalTerm_callEvens, Value.isNonNil_implies] at h
  exact h hCommon

/-- `INTERSECTION-EQUAL-WHEN-INTERSECTION-EQUAL-OF-ODDS` is true in the model. -/
theorem trueInModel_intersectionEqualWhenIntersectionEqualOfOdds (env : PackageEnv)
    (hValid : env.Valid) :
    TrueInModel env world intersectionEqualWhenIntersectionEqualOfOddsFormula :=
  trueInModel_of_isTheorem env hValid world (world_preserves env) Φ (trueInModel_Φ env)
    intersectionEqualWhenIntersectionEqualOfOddsFormula
    isTheorem_intersectionEqualWhenIntersectionEqualOfOdds

/--
If `ODDS` of `l1` has an element in common with `l2`, then so has `l1`.

From ACL2's `intersection-equal-when-intersection-equal-of-odds`.
-/
theorem intersection_equal_when_intersection_equal_of_odds_value (env : PackageEnv)
    (hValid : env.Valid) (l1 l2 : Value) (hl1 : WellFormed env l1) (hl2 : WellFormed env l2)
    (hCommon : intersectionEqual (odds l1) l2 ≠ .nil) :
    intersectionEqual l1 l2 ≠ .nil := by
  let σ := assignment [(acl2Sym "L1", l1), (acl2Sym "L2", l2)]
  have h := trueInModel_intersectionEqualWhenIntersectionEqualOfOdds env hValid σ
    (wellFormed_assignment env _ (by simp [hl1, hl2]))
  have hL1 : evalTerm env world σ (varName "L1") = l1 := rfl
  have hL2 : evalTerm env world σ (varName "L2") = l2 := rfl
  rw [intersectionEqualWhenIntersectionEqualOfOddsFormula, holds_neq_constNil] at h
  simp only [hL1, hL2, intersectionEqualWhenIntersectionEqualOfOdds, evalTerm_callImplies,
             evalTerm_callIntersectionEqual, evalTerm_callOdds, Value.isNonNil_implies] at h
  exact h hCommon

/-- `NOT-INTERSECTION-EQUAL-WHEN-NOT-INTERSECTION-EQUAL-OF-EVENS-AND-…` is true in the model. -/
theorem trueInModel_notIntersectionEqualWhenNotIntersectionEqualOfEvensAndIntersectionEqualOfOdds
    (env : PackageEnv) (hValid : env.Valid) :
    TrueInModel env world
      notIntersectionEqualWhenNotIntersectionEqualOfEvensAndIntersectionEqualOfOddsFormula :=
  trueInModel_of_isTheorem env hValid world (world_preserves env) Φ (trueInModel_Φ env)
    notIntersectionEqualWhenNotIntersectionEqualOfEvensAndIntersectionEqualOfOddsFormula
    isTheorem_notIntersectionEqualWhenNotIntersectionEqualOfEvensAndIntersectionEqualOfOdds

/--
If neither `EVENS` of `x` nor `ODDS` of `x` has an element in common with `y`, then
neither has `x`.

From ACL2's
`not-intersection-equal-when-not-intersection-equal-of-evens-and-intersection-equal-of-odds`.
-/
theorem not_intersection_equal_when_not_intersection_equal_of_evens_and_intersection_equal_of_odds_value
    (env : PackageEnv) (hValid : env.Valid) (x y : Value) (hx : WellFormed env x)
    (hy : WellFormed env y) (hEvens : intersectionEqual (evens x) y = .nil)
    (hOdds : intersectionEqual (odds x) y = .nil) :
    intersectionEqual x y = .nil := by
  let σ := assignment [(acl2Sym "X", x), (acl2Sym "Y", y)]
  have h :=
    trueInModel_notIntersectionEqualWhenNotIntersectionEqualOfEvensAndIntersectionEqualOfOdds
      env hValid σ
    (wellFormed_assignment env _ (by simp [hx, hy]))
  have hX : evalTerm env world σ (varName "X") = x := rfl
  have hY : evalTerm env world σ (varName "Y") = y := rfl
  rw [notIntersectionEqualWhenNotIntersectionEqualOfEvensAndIntersectionEqualOfOddsFormula,
    holds_neq_constNil] at h
  simp only [hX, hY, notIntersectionEqualWhenNotIntersectionEqualOfEvensAndIntersectionEqualOfOdds,
             evalTerm_callImplies, evalTerm_callIf, evalTerm_callNot,
             evalTerm_callIntersectionEqual, evalTerm_callEvens, evalTerm_callOdds,
             evalTerm_constNil, Value.isNonNil_implies, Value.isNonNil_if,
             Value.isNonNil_not, Value.not_isNonNil_nil, and_false, or_false] at h
  simpa [Value.IsNonNil] using
    h ⟨by simpa [Value.IsNonNil] using hEvens, by simpa [Value.IsNonNil] using hOdds⟩

/-- `NOT-INTERSECTION-EQUAL-OF-EVENS-AND-ODDS-WHEN-NO-DUPLICATESP-EQUAL` is true in the model. -/
theorem trueInModel_notIntersectionEqualOfEvensAndOddsWhenNoDuplicatespEqual (env : PackageEnv)
    (hValid : env.Valid) :
    TrueInModel env world notIntersectionEqualOfEvensAndOddsWhenNoDuplicatespEqualFormula :=
  trueInModel_of_isTheorem env hValid world (world_preserves env) Φ (trueInModel_Φ env)
    notIntersectionEqualOfEvensAndOddsWhenNoDuplicatespEqualFormula
    isTheorem_notIntersectionEqualOfEvensAndOddsWhenNoDuplicatespEqual

/--
If `l` has no duplicates, then `EVENS` and `ODDS` of `l` have no element in common.

From ACL2's `not-intersection-equal-of-evens-and-odds-when-no-duplicatesp-equal`.
-/
theorem not_intersection_equal_of_evens_and_odds_when_no_duplicatesp_equal_value
    (env : PackageEnv) (hValid : env.Valid) (l : Value) (hl : WellFormed env l)
    (hNoDup : Builtin.noDuplicatespEqual l ≠ .nil) :
    intersectionEqual (evens l) (odds l) = .nil := by
  let σ := assignment [(acl2Sym "L", l)]
  have h := trueInModel_notIntersectionEqualOfEvensAndOddsWhenNoDuplicatespEqual env hValid σ
    (wellFormed_assignment env _ (by simpa using hl))
  have hL : evalTerm env world σ (varName "L") = l := rfl
  rw [notIntersectionEqualOfEvensAndOddsWhenNoDuplicatespEqualFormula, holds_neq_constNil] at h
  simp only [hL, notIntersectionEqualOfEvensAndOddsWhenNoDuplicatespEqual, evalTerm_callImplies,
             evalTerm_callNoDuplicatespEqual, evalTerm_callNot, evalTerm_callIntersectionEqual,
             evalTerm_callEvens, evalTerm_callOdds, Value.isNonNil_implies,
             Value.isNonNil_not] at h
  simpa [Value.IsNonNil] using h hNoDup

--------------------------------------------------------------------------------

/-!
## Members and Duplicates
-/

namespace EvensOfCddr

/-!
The five premises of the derivation of `EVENS-OF-CDDR` are true in the model: ACL2's
definition of `EVENS`, the rule `DEFAULT-CDR`, and three evaluations on constants.
-/

theorem trueInModel_definitionEvens (env : PackageEnv) :
    TrueInModel env world definitionEvens := by
  intro a _
  rw [definitionEvens, holds_eq]
  simp only [evalTerm_callEvens, evalTerm_callIf, evalTerm_callConsp, evalTerm_constNil,
             evalTerm_callCons, evalTerm_callCar, evalTerm_callCdr]
  generalize evalTerm env world a (varName "L") = l
  conv_lhs => rw [evens.eq_def]
  cases l <;> rfl

theorem trueInModel_rewriteDefaultCdr (env : PackageEnv) :
    TrueInModel env world rewriteDefaultCdr := by
  intro a _
  simp only [rewriteDefaultCdr, holds_neq, evalTerm_callImplies, evalTerm_callNot,
             evalTerm_callConsp, evalTerm_callEqual, evalTerm_callCdr, evalTerm_constNil]
  generalize evalTerm env world a (varName "X") = x
  cases x <;> simp [Builtin.implies, Builtin.not, Builtin.consp, Builtin.equal, Builtin.cdr]

theorem trueInModel_evaluation1 (env : PackageEnv) : TrueInModel env world evaluation1 := by
  intro a _
  simp [evaluation1]
  decide

theorem trueInModel_evaluation2 (env : PackageEnv) : TrueInModel env world evaluation2 := by
  intro a _
  simp only [evaluation2, holds_neq, evalTerm_callEqual, evalTerm_callEvens, evalTerm_constNil]
  rw [evens.eq_def]
  decide

theorem trueInModel_evaluation3 (env : PackageEnv) : TrueInModel env world evaluation3 := by
  intro a _
  simp [evaluation3]
  decide

theorem trueInModel_ΦAudit (env : PackageEnv) : ∀ ψ ∈ ΦAudit, TrueInModel env world ψ := by
  intro ψ h
  simp only [ΦAudit, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact trueInModel_definitionEvens env
  · exact trueInModel_evaluation1 env
  · exact trueInModel_rewriteDefaultCdr env
  · exact trueInModel_evaluation2 env
  · exact trueInModel_evaluation3 env

end EvensOfCddr

/-- `EVENS-OF-CDDR` is true in the model, by its derivation: no axiom of ours is used. -/
theorem trueInModel_evensOfCddr (env : PackageEnv) (hValid : env.Valid) :
    TrueInModel env world evensOfCddrFormula :=
  trueInModel_of_isTheorem env hValid world (world_preserves env) EvensOfCddr.ΦAudit
    (EvensOfCddr.trueInModel_ΦAudit env) evensOfCddrFormula isTheorem_evensOfCddr

/--
Dropping two elements from a list drops one element from `EVENS` of it.

From ACL2's `evens-of-cddr`.
-/
theorem evens_of_cddr_value (env : PackageEnv) (hValid : env.Valid) (x : Value)
    (hx : WellFormed env x) :
    evens (Builtin.cdr (Builtin.cdr x)) = Builtin.cdr (evens x) := by
  let σ := assignment [(acl2Sym "X", x)]
  have h := trueInModel_evensOfCddr env hValid σ
    (wellFormed_assignment env _ (by simpa using hx))
  have hX : evalTerm env world σ (varName "X") = x := rfl
  rw [evensOfCddrFormula, holds_neq_constNil] at h
  simp only [hX, evensOfCddr, evalTerm_callEqual, evalTerm_callEvens, evalTerm_callCdr,
             Value.isNonNil_equal] at h
  exact h

/-- `NOT-MEMBER-EQUAL-OF-EVENS-WHEN-NOT-MEMBER-EQUAL` is true in the model. -/
theorem trueInModel_notMemberEqualOfEvensWhenNotMemberEqual (env : PackageEnv)
    (hValid : env.Valid) :
    TrueInModel env world notMemberEqualOfEvensWhenNotMemberEqualFormula :=
  trueInModel_of_isTheorem env hValid world (world_preserves env) Φ (trueInModel_Φ env)
    notMemberEqualOfEvensWhenNotMemberEqualFormula
    isTheorem_notMemberEqualOfEvensWhenNotMemberEqual

/--
If `a` is not in `l`, then it is not in `EVENS` of `l`.

From ACL2's `not-member-equal-of-evens-when-not-member-equal`.
-/
theorem not_member_equal_of_evens_when_not_member_equal_value (env : PackageEnv)
    (hValid : env.Valid) (a l : Value) (ha : WellFormed env a) (hl : WellFormed env l)
    (hNotIn : Builtin.memberEqual a l = .nil) :
    Builtin.memberEqual a (evens l) = .nil := by
  let σ := assignment [(acl2Sym "A", a), (acl2Sym "L", l)]
  have h := trueInModel_notMemberEqualOfEvensWhenNotMemberEqual env hValid σ
    (wellFormed_assignment env _ (by simp [ha, hl]))
  have hA : evalTerm env world σ (varName "A") = a := rfl
  have hL : evalTerm env world σ (varName "L") = l := rfl
  rw [notMemberEqualOfEvensWhenNotMemberEqualFormula, holds_neq_constNil] at h
  simp only [hA, hL, notMemberEqualOfEvensWhenNotMemberEqual, evalTerm_callImplies,
             evalTerm_callNot, evalTerm_callMemberEqual, evalTerm_callEvens, Value.isNonNil_implies,
             Value.isNonNil_not] at h
  simpa [Value.IsNonNil] using h (by simpa [Value.IsNonNil] using hNotIn)

/-- `NOT-MEMBER-EQUAL-OF-ODDS-WHEN-NOT-MEMBER-EQUAL` is true in the model. -/
theorem trueInModel_notMemberEqualOfOddsWhenNotMemberEqual (env : PackageEnv)
    (hValid : env.Valid) :
    TrueInModel env world notMemberEqualOfOddsWhenNotMemberEqualFormula :=
  trueInModel_of_isTheorem env hValid world (world_preserves env) Φ (trueInModel_Φ env)
    notMemberEqualOfOddsWhenNotMemberEqualFormula
    isTheorem_notMemberEqualOfOddsWhenNotMemberEqual

/--
If `a` is not in `l`, then it is not in `EVENS` of `l`. Despite its name, the ACL2 theorem
is about `EVENS`, not `ODDS`.

From ACL2's `not-member-equal-of-odds-when-not-member-equal`. In Kestrel's book, its
statement is a copy of that of `not-member-equal-of-evens-when-not-member-equal`, and
ACL2 stores it that way. We import it as ACL2 stores it.

**No version about Lean's own types:** it says the same as
`not_member_equal_of_evens_when_not_member_equal`, whose version about Lean's types has
the plain name.
-/
theorem not_member_equal_of_odds_when_not_member_equal_value (env : PackageEnv)
    (hValid : env.Valid) (a l : Value) (ha : WellFormed env a) (hl : WellFormed env l)
    (hNotIn : Builtin.memberEqual a l = .nil) :
    Builtin.memberEqual a (evens l) = .nil := by
  let σ := assignment [(acl2Sym "A", a), (acl2Sym "L", l)]
  have h := trueInModel_notMemberEqualOfOddsWhenNotMemberEqual env hValid σ
    (wellFormed_assignment env _ (by simp [ha, hl]))
  have hA : evalTerm env world σ (varName "A") = a := rfl
  have hL : evalTerm env world σ (varName "L") = l := rfl
  rw [notMemberEqualOfOddsWhenNotMemberEqualFormula, holds_neq_constNil] at h
  simp only [hA, hL, notMemberEqualOfOddsWhenNotMemberEqual, evalTerm_callImplies, evalTerm_callNot,
             evalTerm_callMemberEqual, evalTerm_callEvens, Value.isNonNil_implies,
             Value.isNonNil_not] at h
  simpa [Value.IsNonNil] using h (by simpa [Value.IsNonNil] using hNotIn)

/-- `NO-DUPLICATESP-EQUAL-OF-EVENS` is true in the model, because ACL2 proved it. -/
theorem trueInModel_noDuplicatespEqualOfEvens (env : PackageEnv) (hValid : env.Valid) :
    TrueInModel env world noDuplicatespEqualOfEvensFormula :=
  trueInModel_of_isTheorem env hValid world (world_preserves env) Φ (trueInModel_Φ env)
    noDuplicatespEqualOfEvensFormula isTheorem_noDuplicatespEqualOfEvens

/--
If `l` has no duplicates, neither has `EVENS` of `l`.

From ACL2's `no-duplicatesp-equal-of-evens`.
-/
theorem no_duplicatesp_equal_of_evens_value (env : PackageEnv) (hValid : env.Valid) (l : Value)
    (hl : WellFormed env l) (hNoDup : Builtin.noDuplicatespEqual l ≠ .nil) :
    Builtin.noDuplicatespEqual (evens l) ≠ .nil := by
  let σ := assignment [(acl2Sym "L", l)]
  have h := trueInModel_noDuplicatespEqualOfEvens env hValid σ
    (wellFormed_assignment env _ (by simpa using hl))
  have hL : evalTerm env world σ (varName "L") = l := rfl
  rw [noDuplicatespEqualOfEvensFormula, holds_neq_constNil] at h
  simp only [hL, noDuplicatespEqualOfEvens, evalTerm_callImplies, evalTerm_callNoDuplicatespEqual,
             evalTerm_callEvens, Value.isNonNil_implies] at h
  exact h hNoDup

/-- `NO-DUPLICATESP-EQUAL-OF-ODDS` is true in the model, because ACL2 proved it. -/
theorem trueInModel_noDuplicatespEqualOfOdds (env : PackageEnv) (hValid : env.Valid) :
    TrueInModel env world noDuplicatespEqualOfOddsFormula :=
  trueInModel_of_isTheorem env hValid world (world_preserves env) Φ (trueInModel_Φ env)
    noDuplicatespEqualOfOddsFormula isTheorem_noDuplicatespEqualOfOdds

/--
If `l` has no duplicates, neither has `ODDS` of `l`.

From ACL2's `no-duplicatesp-equal-of-odds`.
-/
theorem no_duplicatesp_equal_of_odds_value (env : PackageEnv) (hValid : env.Valid) (l : Value)
    (hl : WellFormed env l) (hNoDup : Builtin.noDuplicatespEqual l ≠ .nil) :
    Builtin.noDuplicatespEqual (odds l) ≠ .nil := by
  let σ := assignment [(acl2Sym "L", l)]
  have h := trueInModel_noDuplicatespEqualOfOdds env hValid σ
    (wellFormed_assignment env _ (by simpa using hl))
  have hL : evalTerm env world σ (varName "L") = l := rfl
  rw [noDuplicatespEqualOfOddsFormula, holds_neq_constNil] at h
  simp only [hL, noDuplicatespEqualOfOdds, evalTerm_callImplies, evalTerm_callNoDuplicatespEqual,
             evalTerm_callOdds, Value.isNonNil_implies] at h
  exact h hNoDup

--------------------------------------------------------------------------------

end ACL2.Books.ListsLight.EvensAndOdds
