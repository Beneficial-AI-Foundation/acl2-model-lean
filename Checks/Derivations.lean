/-
Copyright (C) 2026 Beneficial AI Foundation
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
-/

--------------------------------------------------------------------------------

import ACL2Books

--------------------------------------------------------------------------------

/-!
# The Size of the Derived Imports

This file proves nothing. For each derived import (D58), it counts the applications of
Kestrel's rules (the constructors of `IsTheorem`) in its derivation, through every lemma
of our libraries that the derivation uses, as many times as it uses it. It fails if a
count differs from the baseline below, so that a change in size is seen and recorded.

Run it after `lake build`: `lake env lean Checks/Derivations.lean`.
-/

--------------------------------------------------------------------------------

open Lean

/-- The derivations, with their number of applications of Kestrel's rules. -/
def baseline : List (Name × Nat) :=
  [(`ACL2.Books.ListsLight.EvensAndOdds.isTheorem_evensOfCddr, 2918),
   (`ACL2.Books.ListsLight.Finalcdr.isTheorem_lenOfFinalcdr2, 640)]

/-- Is this constant from one of our libraries, so that its proof is counted? -/
def isOurs (name : Name) : CoreM Bool := do
  let env ← getEnv
  let some index := env.getModuleIdxFor? name | return false
  let module := env.header.moduleNames[index.toNat]!
  return (`ACL2Model).isPrefixOf module || (`ACL2Books).isPrefixOf module

/-- What is counted already: the theorems, and the subterms (a proof repeats many). -/
structure Counted where
  theorems : NameMap Nat := {}
  terms : Std.HashMap Expr Nat := {}

/-- The applications of Kestrel's rules in the proof of `name`. -/
partial def ruleCount (name : Name) : StateT Counted CoreM Nat := do
  if let some known := (← get).theorems.find? name then return known
  let some (.thmInfo info) := (← getEnv).find? name | return 0
  let rec count (e : Expr) : StateT Counted CoreM Nat := do
    if let some known := (← get).terms[e]? then return known
    let n ← match e with
      | .const c _ =>
        if c.getPrefix == ``ACL2.Logic.IsTheorem && c != ``ACL2.Logic.IsTheorem then
          pure 1
        else if ← isOurs c then ruleCount c else pure 0
      | .app f a => pure ((← count f) + (← count a))
      | .lam _ t b _ | .forallE _ t b _ => pure ((← count t) + (← count b))
      | .letE _ t v b _ => pure ((← count t) + (← count v) + (← count b))
      | .mdata _ b | .proj _ _ b => count b
      | _ => pure 0
    modify fun s => { s with terms := s.terms.insert e n }
    return n
  let total ← count info.value
  modify fun s => { s with theorems := s.theorems.insert name total }
  return total

run_cmd Elab.Command.liftCoreM do
  let mut lines : Array String := #[]
  let mut problems : Array String := #[]
  for (name, expected) in baseline do
    let found ← (ruleCount name).run' {}
    lines := lines.push s!"- {name}: {found} applications of Kestrel's rules"
    if found != expected then
      problems := problems.push s!"{name}: {found} applications, not {expected}"
  unless problems.isEmpty do
    throwError "The size of a derivation changed; update the baseline in this file and in \
      docs/PLAN.md:\n{"\n".intercalate (problems.toList.map ("- " ++ ·))}"
  logInfo s!"The derivations have their baseline size:\n{"\n".intercalate lines.toList}"
