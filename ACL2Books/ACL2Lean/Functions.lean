/-
Copyright (C) 2026 Beneficial AI Foundation
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
-/

--------------------------------------------------------------------------------

import ACL2Books.ListsLight.EvensAndOdds.Theorems
import ACL2Books.ListsLight.Finalcdr.Theorems
import ACL2Books.ListsLight.MakeListAc.Theorems
import ACL2Model.ACL2Lean.Interpreter

--------------------------------------------------------------------------------

/-!
# The Functions of the Books Agree

For a function from an ACL2 book there are two versions:

- **in ACL2Lean**, ACL2's definition, a term that the interpreter runs;
- **in our model**, a Lean function that we wrote, such as `makeListAc`.

This file proves that they agree. For `MAKE-LIST-AC` (`computes_makeListAc`):
for all values `n`, `val` and `ac`, the interpreter, with enough steps, gives the
translation of `makeListAc n val ac`.

The definitions that the interpreter runs are not written here. They are read from the
formulas in the files `Formulas.lean`, which the script wrote from ACL2's answers, and,
for `MEMBER-EQUAL`, `CHARACTER-LISTP` and `SYMBOL-LISTP`, from Kestrel's axioms
(`interpreterWorld`).

The proof for a recursive function follows the recursion of our Lean function.
At each step, the rules of `Interpreter.lean` give the value of the body, and the
induction hypothesis gives the value of the recursive call.
-/

--------------------------------------------------------------------------------

namespace ACL2.Model

open ACL2.Logic (lispSym acl2Sym Term Formula)
open ACL2.Books.ACL2Functions ACL2.Books.ListsLight

--------------------------------------------------------------------------------

/-!
## The World of the Interpreter
-/

/--
The definitions that the interpreter gets.

`ZP`, `NFIX`, `ENDP` and `TRUE-LISTP` are not here, because the interpreter has them
built in.
-/
def interpreterDefinitions : List Formula :=
  [MakeListAc.makeListAcDef,
   Finalcdr.finalcdrDef, Finalcdr.binaryAppendDef,
   EvensAndOdds.evensDef, EvensAndOdds.oddsDef, EvensAndOdds.intersectionEqualDef,
   Logic.axiomMemberEqualDef, Logic.axiomCharacterListpDef,
   Logic.axiomSymbolListpDef, MakeListAc.eqDef, Finalcdr.nthcdrDef]

/-- The world of the interpreter. -/
abbrev interpreterWorld : World := worldOf interpreterDefinitions

theorem noBuiltinDefined_interpreterWorld : NoBuiltinDefined interpreterWorld :=
  noBuiltinDefined_of_entries (by decide +kernel)

--------------------------------------------------------------------------------

/-!
## Four Functions of the Books That Are Built into the Interpreter
-/

theorem agree_zp (n : Value) : Logic.zp n.toSExpr = (zp n).toSExpr := by
  by_number n using zp, Builtin.integerp, Builtin.lessThan, Builtin.numberParts, Builtin.not,
    Value.ofBool, apply_ite Value.toSExpr

theorem agree_nfix (x : Value) : Logic.nfix x.toSExpr = (nfix x).toSExpr := by
  have swap (n : Int) (a b : SExpr) : (if n < 0 then a else b) = if 0 ≤ n then b else a := by
    by_cases h : 0 ≤ n
    · simp [h, not_lt.mpr h]
    · simp [h, not_le.mp h]
  by_number x using nfix, Builtin.integerp, Builtin.lessThan, Builtin.numberParts, Builtin.not,
    Value.ofBool, apply_ite Value.toSExpr, swap

theorem agree_endp (x : Value) : Logic.endp x.toSExpr = (endp x).toSExpr :=
  agree_atom x

theorem agree_trueListp (x : Value) : Logic.trueListp x.toSExpr = (trueListp x).toSExpr := by
  induction x with
  | cons a d _ ih => simpa [Logic.trueListp, trueListp] using ih
  | symbol sym =>
    have h := toSExpr_eq_nil_iff (.symbol sym)
    simp only [trueListp, eq, Builtin.equal, toSExpr_ofBool, ← h, decide_eq_true_eq]
    rcases symbolToSExpr_cases sym with h | ⟨_, h⟩ | ⟨_, h⟩ <;>
      simp [Value.toSExpr, h, Logic.trueListp]
  | _ =>
    simp [Value.toSExpr, Logic.mkParts, Logic.trueListp, trueListp, eq, Builtin.equal,
      Value.nil, Value.ofBool]
    exact Value.toSExpr_nil.symm

--------------------------------------------------------------------------------

section Books

variable {w : World} (hw : NoBuiltinDefined w)

include hw

theorem computes_zp (x : Value) : Computes w (acl2Sym "ZP") [x] (zp x) := by
  computes_using "ZP" hw (agree_zp x)

theorem computes_nfix (x : Value) : Computes w (acl2Sym "NFIX") [x] (nfix x) := by
  computes_using "NFIX" hw (agree_nfix x)

theorem computes_endp (x : Value) : Computes w (lispSym "ENDP") [x] (endp x) := by
  computes_using "ENDP" hw (agree_endp x)

theorem computes_trueListp (x : Value) : Computes w (acl2Sym "TRUE-LISTP") [x] (trueListp x) := by
  computes_using "TRUE-LISTP" hw (agree_trueListp x)

end Books

--------------------------------------------------------------------------------

/-!
## `MAKE-LIST-AC`
-/

/-- The value of a variable, found by computation. -/
local macro "variable_value" : tactic =>
  `(tactic| exact runs_varName (by decide) (by decide +kernel) (by decide +kernel) rfl)

/--
Reduce `Computes` for a defined function to the value of the body of its definition,
the one at position `i` in `interpreterDefinitions`.
-/
local macro "by_definition" i:num name:str formals:term : tactic =>
  `(tactic| refine computes_worldOf $i (s := ⟨"ACL2", $name, by decide⟩) (formals := $formals)
      rfl (by symbol_value) (by decide +kernel) (by decide +kernel) (by decide) rfl ?_)

theorem computes_makeListAc (n val ac : Value) :
    Computes interpreterWorld (acl2Sym "MAKE-LIST-AC") [n, val, ac] (makeListAc n val ac) := by
  have hw := noBuiltinDefined_interpreterWorld
  fun_induction makeListAc n val ac with
  | case1 n ac h ih =>
    by_definition 0 "MAKE-LIST-AC" [{ name := "N" }, { name := "VAL" }, { name := "AC" }]
    refine runs_if (x := zp n) ((computes_zp hw n).runs (.cons (by variable_value) .nil))
      (fun h' => absurd h h') fun _ => ?_
    refine ih.runs (.cons ?_ (.cons (by variable_value) (.cons ?_ .nil)))
    · refine (computes_binaryPlus hw _ _).runs (.cons ?_ (.cons (by variable_value) .nil))
      exact (computes_unaryMinus hw (.number 1 0)).runs (.cons (runs_const .one) .nil)
    · exact (computes_cons hw _ _).runs
        (.cons (by variable_value) (.cons (by variable_value) .nil))
  | case2 n ac h =>
    by_definition 0 "MAKE-LIST-AC" [{ name := "N" }, { name := "VAL" }, { name := "AC" }]
    exact runs_if (x := zp n) ((computes_zp hw n).runs (.cons (by variable_value) .nil))
      (fun _ => by variable_value) (fun h' => absurd h' h)

--------------------------------------------------------------------------------

/-!
## The Other Functions
-/

theorem computes_eq (env : PackageEnv) {x y : Value} (hx : WellFormed env x)
    (hy : WellFormed env y) : Computes interpreterWorld (lispSym "EQ") [x, y] (eq x y) := by
  by_definition 9 "EQ" [{ name := "X" }, { name := "Y" }]
  exact (computes_equal noBuiltinDefined_interpreterWorld env hx hy).runs
    (.cons (by variable_value) (.cons (by variable_value) .nil))

theorem computes_finalcdr (x : Value) :
    Computes interpreterWorld (acl2Sym "FINALCDR") [x] (Finalcdr.finalcdr x) := by
  have hw := noBuiltinDefined_interpreterWorld
  fun_induction Finalcdr.finalcdr x with
  | case1 a rest ih =>
    by_definition 1 "FINALCDR" [{ name := "X" }]
    refine runs_if ((computes_consp hw (.cons a rest)).runs (.cons (by variable_value) .nil))
      (fun _ => ?_) (fun h => absurd h Value.t_ne_nil)
    exact ih.runs (.cons ((computes_cdr hw (.cons a rest)).runs (.cons (by variable_value) .nil)) .nil)
  | case2 x h =>
    by_definition 1 "FINALCDR" [{ name := "X" }]
    have hAtom : Builtin.consp x = .nil := by
      cases x with
      | cons a d => exact absurd rfl (h a d)
      | _ => rfl
    exact runs_if ((computes_consp hw x).runs (.cons (by variable_value) .nil))
      (fun h' => absurd hAtom h') (fun _ => by variable_value)

theorem computes_binaryAppend (x y : Value) :
    Computes interpreterWorld (acl2Sym "BINARY-APPEND") [x, y] (binaryAppend x y) := by
  have hw := noBuiltinDefined_interpreterWorld
  fun_induction binaryAppend x y with
  | case1 a rest ih =>
    by_definition 2 "BINARY-APPEND" [{ name := "X" }, { name := "Y" }]
    refine runs_if ((computes_endp hw (.cons a rest)).runs (.cons (by variable_value) .nil))
      (fun h => absurd rfl h) (fun _ => ?_)
    refine (computes_cons hw _ _).runs (.cons ?_ (.cons (ih.runs (.cons ?_ (.cons ?_ .nil))) .nil))
    · exact (computes_car hw (.cons a rest)).runs (.cons (by variable_value) .nil)
    · exact (computes_cdr hw (.cons a rest)).runs (.cons (by variable_value) .nil)
    · variable_value
  | case2 x h =>
    by_definition 2 "BINARY-APPEND" [{ name := "X" }, { name := "Y" }]
    have hAtom : endp x ≠ .nil := by
      cases x with
      | cons a d => exact absurd rfl (h a d)
      | _ => exact Value.t_ne_nil
    exact runs_if ((computes_endp hw x).runs (.cons (by variable_value) .nil))
      (fun _ => by variable_value) (fun h' => absurd h' hAtom)

theorem computes_nthcdr (n l : Value) :
    Computes interpreterWorld (lispSym "NTHCDR") [n, l] (nthcdr n l) := by
  have hw := noBuiltinDefined_interpreterWorld
  fun_induction nthcdr n l with
  | case1 n l h ih =>
    by_definition 10 "NTHCDR" [{ name := "N" }, { name := "L" }]
    refine runs_if (x := zp n) ((computes_zp hw n).runs (.cons (by variable_value) .nil))
      (fun h' => absurd h h') fun _ => ?_
    refine ih.runs (.cons ?_ (.cons ?_ .nil))
    · refine (computes_binaryPlus hw _ _).runs (.cons (by variable_value) (.cons ?_ .nil))
      exact (computes_unaryMinus hw (.number 1 0)).runs (.cons (runs_const .one) .nil)
    · exact (computes_cdr hw _).runs (.cons (by variable_value) .nil)
  | case2 n l h =>
    by_definition 10 "NTHCDR" [{ name := "N" }, { name := "L" }]
    exact runs_if (x := zp n) ((computes_zp hw n).runs (.cons (by variable_value) .nil))
      (fun _ => by variable_value) (fun h' => absurd h' h)

theorem computes_evens (l : Value) :
    Computes interpreterWorld (acl2Sym "EVENS") [l] (evens l) := by
  have hw := noBuiltinDefined_interpreterWorld
  fun_induction evens l with
  | case1 a rest ih =>
    by_definition 3 "EVENS" [{ name := "L" }]
    refine runs_if ((computes_endp hw (.cons a rest)).runs (.cons (by variable_value) .nil))
      (fun h => absurd rfl h) (fun _ => ?_)
    refine (computes_cons hw _ _).runs (.cons ?_ (.cons (ih.runs (.cons ?_ .nil)) .nil))
    · exact (computes_car hw (.cons a rest)).runs (.cons (by variable_value) .nil)
    · refine (computes_cdr hw rest).runs (.cons ?_ .nil)
      exact (computes_cdr hw (.cons a rest)).runs (.cons (by variable_value) .nil)
  | case2 l h =>
    by_definition 3 "EVENS" [{ name := "L" }]
    have hAtom : endp l ≠ .nil := by
      cases l with
      | cons a d => exact absurd rfl (h a d)
      | _ => exact Value.t_ne_nil
    exact runs_if ((computes_endp hw l).runs (.cons (by variable_value) .nil))
      (fun _ => runs_const .nil) (fun h' => absurd h' hAtom)

theorem computes_odds (l : Value) : Computes interpreterWorld (acl2Sym "ODDS") [l] (odds l) := by
  by_definition 4 "ODDS" [{ name := "L" }]
  exact (computes_evens _).runs (.cons ((computes_cdr noBuiltinDefined_interpreterWorld l).runs
    (.cons (by variable_value) .nil)) .nil)

theorem computes_memberEqual (env : PackageEnv) {x l : Value} (hx : WellFormed env x)
    (hl : WellFormed env l) :
    Computes interpreterWorld (acl2Sym "MEMBER-EQUAL") [x, l] (Builtin.memberEqual x l) := by
  have hw := noBuiltinDefined_interpreterWorld
  induction l with
  | cons y rest _ ih =>
    obtain ⟨hy, hrest⟩ : WellFormed env y ∧ WellFormed env rest := by simpa using hl
    by_definition 6 "MEMBER-EQUAL" [{ name := "X" }, { name := "LST" }]
    refine runs_if ((computes_atom hw (.cons y rest)).runs (.cons (by variable_value) .nil))
      (fun h => absurd rfl h) (fun _ => ?_)
    refine runs_if ((computes_equal hw env hx hy).runs (.cons (by variable_value)
      (.cons ((computes_car hw (.cons y rest)).runs (.cons (by variable_value) .nil)) .nil)))
      (fun h => ?_) (fun h => ?_)
    · have hxy : x = y := by simpa [Builtin.equal, Value.ofBool] using h
      rw [Builtin.memberEqual, ite_eq_left hxy]
      variable_value
    · have hxy : x ≠ y := by simpa [Builtin.equal, Value.ofBool] using h
      rw [Builtin.memberEqual, ite_eq_right hxy]
      exact (ih hrest).runs (.cons (by variable_value)
        (.cons ((computes_cdr hw (.cons y rest)).runs (.cons (by variable_value) .nil)) .nil))
  | number | character | string | symbol =>
    by_definition 6 "MEMBER-EQUAL" [{ name := "X" }, { name := "LST" }]
    refine runs_if ((computes_atom hw _).runs (.cons (by variable_value) .nil))
      (fun _ => runs_const .nil) (fun h => ?_)
    exact absurd h Value.t_ne_nil

theorem computes_intersectionEqual (env : PackageEnv) {l1 l2 : Value} (hl1 : WellFormed env l1)
    (hl2 : WellFormed env l2) :
    Computes interpreterWorld (acl2Sym "INTERSECTION-EQUAL") [l1, l2]
      (intersectionEqual l1 l2) := by
  have hw := noBuiltinDefined_interpreterWorld
  induction l1 with
  | cons a rest _ ih =>
    obtain ⟨ha, hrest⟩ : WellFormed env a ∧ WellFormed env rest := by simpa using hl1
    by_definition 5 "INTERSECTION-EQUAL" [{ name := "L1" }, { name := "L2" }]
    refine runs_if ((computes_endp hw (.cons a rest)).runs (.cons (by variable_value) .nil))
      (fun h => absurd rfl h) (fun _ => ?_)
    have hCar := (computes_car hw (.cons a rest)).runs (e := bindArgs
      [{ name := "L1" }, { name := "L2" }] ([Value.cons a rest, l2].map Value.toSExpr))
      (ts := [Logic.varName "L1"]) (.cons (by variable_value) .nil)
    have hRest := (ih hrest).runs (e := bindArgs
      [{ name := "L1" }, { name := "L2" }] ([Value.cons a rest, l2].map Value.toSExpr))
      (.cons ((computes_cdr hw (.cons a rest)).runs (ts := [Logic.varName "L1"])
        (.cons (by variable_value) .nil))
        (.cons (a := Logic.varName "L2") (by variable_value) .nil))
    refine runs_if ((computes_memberEqual env ha hl2).runs
      (.cons hCar (.cons (by variable_value) .nil))) (fun h => ?_) (fun h => ?_)
    · rw [intersectionEqual, ite_eq_right h]
      exact (computes_cons hw _ _).runs (.cons hCar (.cons hRest .nil))
    · rw [intersectionEqual, ite_eq_left h]
      exact hRest
  | _ =>
    by_definition 5 "INTERSECTION-EQUAL" [{ name := "L1" }, { name := "L2" }]
    refine runs_if ((computes_endp hw _).runs (.cons (by variable_value) .nil))
      (fun _ => runs_const .nil) (fun h => ?_)
    exact absurd h Value.t_ne_nil

theorem computes_characterListp (env : PackageEnv) {l : Value} (hl : WellFormed env l) :
    Computes interpreterWorld (acl2Sym "CHARACTER-LISTP") [l] (Builtin.characterListp l) := by
  have hw := noBuiltinDefined_interpreterWorld
  induction l with
  | cons a rest _ ih =>
    obtain ⟨_, hrest⟩ : WellFormed env a ∧ WellFormed env rest := by simpa using hl
    by_definition 7 "CHARACTER-LISTP" [{ name := "L" }]
    refine runs_if ((computes_consp hw (.cons a rest)).runs (.cons (by variable_value) .nil))
      (fun _ => ?_) (fun h => absurd h Value.t_ne_nil)
    refine runs_if ((computes_characterp hw a).runs
      (.cons ((computes_car hw (.cons a rest)).runs (.cons (by variable_value) .nil)) .nil))
      (fun h => ?_) (fun h => ?_)
    · have : Builtin.characterListp (.cons a rest) = Builtin.characterListp rest := by
        cases a <;> first | rfl | exact absurd rfl h
      rw [this]
      exact (ih hrest).runs
        (.cons ((computes_cdr hw (.cons a rest)).runs (.cons (by variable_value) .nil)) .nil)
    · have : Builtin.characterListp (.cons a rest) = .nil := by
        cases a <;> first | rfl | exact absurd h Value.t_ne_nil
      rw [this]
      exact runs_const .nil
  | _ =>
    by_definition 7 "CHARACTER-LISTP" [{ name := "L" }]
    refine runs_if ((computes_consp hw _).runs (.cons (by variable_value) .nil))
      (fun h => absurd rfl h) (fun _ => ?_)
    exact (computes_equal hw env hl (y := .nil) (by simp)).runs
      (.cons (by variable_value) (.cons (runs_const .nil) .nil))

theorem computes_symbolListp (env : PackageEnv) {l : Value} (hl : WellFormed env l) :
    Computes interpreterWorld (acl2Sym "SYMBOL-LISTP") [l] (Builtin.symbolListp l) := by
  have hw := noBuiltinDefined_interpreterWorld
  induction l with
  | cons a rest _ ih =>
    obtain ⟨_, hrest⟩ : WellFormed env a ∧ WellFormed env rest := by simpa using hl
    by_definition 8 "SYMBOL-LISTP" [{ name := "LST" }]
    refine runs_if ((computes_atom hw (.cons a rest)).runs (.cons (by variable_value) .nil))
      (fun h => absurd rfl h) (fun _ => ?_)
    refine runs_if ((computes_symbolp hw a).runs
      (.cons ((computes_car hw (.cons a rest)).runs (.cons (by variable_value) .nil)) .nil))
      (fun h => ?_) (fun h => ?_)
    · have : Builtin.symbolListp (.cons a rest) = Builtin.symbolListp rest := by
        cases a <;> first | rfl | exact absurd rfl h
      rw [this]
      exact (ih hrest).runs
        (.cons ((computes_cdr hw (.cons a rest)).runs (.cons (by variable_value) .nil)) .nil)
    · have : Builtin.symbolListp (.cons a rest) = .nil := by
        cases a <;> first | rfl | exact absurd h Value.t_ne_nil
      rw [this]
      exact runs_const .nil
  | _ =>
    by_definition 8 "SYMBOL-LISTP" [{ name := "LST" }]
    refine runs_if ((computes_atom hw _).runs (.cons (by variable_value) .nil))
      (fun _ => ?_) (fun h => ?_)
    · exact (computes_equal hw env hl (y := .nil) (by simp)).runs
        (.cons (by variable_value) (.cons (runs_const .nil) .nil))
    · exact absurd h Value.t_ne_nil

--------------------------------------------------------------------------------

/-!
## Checks

The interpreter really runs: `(MAKE-LIST-AC 2 7 'NIL)` gives `(7 7)`.
-/

section Checks

-- Enough steps.
#guard evalOpt 20 interpreterWorld {}
    (termToSExpr (.call (acl2Sym "MAKE-LIST-AC") [.int 2, .int 7, Logic.constNil]))
  == some (makeListAc (.number 2 0) (.number 7 0) .nil).toSExpr

-- Too few steps: no result, rather than a wrong one.
#guard evalOpt 3 interpreterWorld {}
    (termToSExpr (.call (acl2Sym "MAKE-LIST-AC") [.int 2, .int 7, Logic.constNil]))
  == none

end Checks

--------------------------------------------------------------------------------

end ACL2.Model
