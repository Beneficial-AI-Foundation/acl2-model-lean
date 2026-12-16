/-
Copyright (C) 2026 Beneficial AI Foundation
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
-/

--------------------------------------------------------------------------------

import Lean.Elab.Command
import Lean.Util.CollectAxioms
import ACL2Model

--------------------------------------------------------------------------------

/-!
# Check of the Axioms Used by the Model

This file proves nothing. It looks at every theorem and definition
of our modules (those whose name starts with `ACL2Model`),
including the ones that Lean generates, and fails if one of them:

- is itself an axiom, or
- uses an axiom other than Lean's three standard ones,
  `propext`, `Classical.choice` and `Quot.sound`,
  directly or through anything it depends on.

A successful build is not enough.
Lean accepts a proof that contains `sorry`, with only a warning,
and it accepts any new `axiom` with no warning at all.
In both cases `lake build` succeeds, although something is not proved.
Lean does record which axioms each theorem uses
(`sorry` is recorded as the axiom `sorryAx`), and this file reads that record.

Run it after `lake build`, since it reads the compiled files:
`lake env lean Checks/Axioms.lean`.
It is not part of the library, so `lake build` does not run it (D53).
-/

--------------------------------------------------------------------------------

open Lean

/-- The axioms that a theorem or definition of the model may use. -/
def allowedAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

/-- The most problems printed, since one `sorry` can affect many theorems. -/
def maxShown : Nat := 30

/-- What is wrong with the declaration `name`: one line per problem, none if it is fine. -/
def problemsOf (module name : Name) : CoreM (Array String) := do
  let shown := s!"{(privateToUserName? name).getD name} (in {module})"
  if (← getConstInfo name) matches .axiomInfo _ then
    return #[s!"{shown} is itself an axiom"]
  let bad := (← collectAxioms name).filter (!allowedAxioms.contains ·)
  return bad.map fun ax =>
    if ax == ``sorryAx then s!"{shown} uses the axiom sorryAx: a proof is missing (`sorry`)"
    else s!"{shown} uses the axiom {ax}"

run_cmd Elab.Command.liftCoreM do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut theorems : Nat := 0
  let mut definitions : Nat := 0
  let mut others : Nat := 0
  let mut problems : Array String := #[]
  for module in env.header.moduleNames, data in env.header.moduleData do
    unless (`ACL2Model).isPrefixOf module do continue
    for name in data.constNames do
      -- Lean repeats some of the lemmas it generates in several modules; count them once.
      if seen.contains name then continue
      seen := seen.insert name
      match ← getConstInfo name with
      | .thmInfo _ => theorems := theorems + 1
      | .defnInfo _ => definitions := definitions + 1
      | _ => others := others + 1
      problems := problems ++ (← problemsOf module name)
  -- Finding nothing to check must not count as a success.
  if theorems == 0 then
    throwError "The check of the axioms found no theorems in the modules of ACL2Model."
  unless problems.isEmpty do
    let lines := (problems.toList.take maxShown).map ("- " ++ ·)
    let rest :=
      if problems.size > maxShown then s!"\n… and {problems.size - maxShown} more" else ""
    throwError "The check of the axioms failed: {problems.size} problem(s).\n\
      {"\n".intercalate lines}{rest}"
  logInfo s!"The check of the axioms passed: {theorems} theorems, {definitions} definitions \
    and {others} other declarations\nuse only {", ".intercalate (allowedAxioms.map toString)}."
