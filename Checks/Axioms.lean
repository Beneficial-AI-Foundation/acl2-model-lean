/-
Copyright (C) 2026 Beneficial AI Foundation
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
-/

--------------------------------------------------------------------------------

import Lean.Elab.Command
import Lean.Util.CollectAxioms
import ACL2Model
import ACL2Examples
import ACL2Books

--------------------------------------------------------------------------------

/-!
# Check of the Axioms Used by the Model, the Examples and the Imported Books

This file proves nothing. It looks at every theorem and definition
of our modules, including the ones that Lean generates.

In the model and the examples (the modules whose name starts with `ACL2Model`
or `ACL2Examples`), it fails if one of them:

- is itself an axiom, or
- uses an axiom other than Lean's three standard ones,
  `propext`, `Classical.choice` and `Quot.sound`,
  directly or through anything it depends on.

In the imported books (the modules whose name starts with `ACL2Books`),
each theorem rests on an axiom that says "ACL2 proved this" (D55).
Such an axiom is accepted only if:

- it is in a module `ACL2Books.….Formulas`, which `scripts/extract_book.py` writes, and
- its type is written as `IsTheorem Φ φ`, with Kestrel's `IsTheorem`.
  A type that only unfolds to this is not accepted.

The theorems and definitions of the books may use these axioms
and Lean's three standard ones, and nothing else.
The accepted axioms are printed, since they are what we trust.
The module `ACL2Books.ACL2Lean.Functions`, which compares our functions with ACL2Lean's
interpreter, may not use them: it is checked like the model.

A theorem of a book can also be *derived* (D58): Lean checks a derivation of it, and no
axiom says "ACL2 proved this". For each derived theorem, the list `derivedTheorems` below
names the results that rest on it. Each of them must be a theorem, and use only Lean's
standard axioms.

A successful build is not enough.
Lean accepts a proof that contains `sorry`, with only a warning,
and it accepts any new `axiom` with no warning at all.
In both cases `lake build` succeeds, although something is not proved.
Lean does record which axioms each theorem uses
(`sorry` is recorded as the axiom `sorryAx`), and this file reads that record.

Run it after `lake build`, since it reads the compiled files:
`lake env lean Checks/Axioms.lean`.
It is not part of the libraries, so `lake build` does not run it (D53).
-/

--------------------------------------------------------------------------------

open Lean

/-- Lean's standard axioms, which every theorem and definition may use. -/
def standardAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

/-- The most problems printed, since one `sorry` can affect many theorems. -/
def maxShown : Nat := 30

/-- Is this a module of formulas, `ACL2Books.….Formulas`, written by the script? -/
def isFormulasModule (module : Name) : Bool :=
  (`ACL2Books).isPrefixOf module && module.getString! == "Formulas"
    && module.components.length ≥ 3

/-- Is this constant an axiom that we accept as "ACL2 proved this"? -/
def isTrustedAxiom (module : Name) (info : ConstantInfo) : Bool :=
  info matches .axiomInfo _ && isFormulasModule module
    && info.type.isAppOfArity ``ACL2.Logic.IsTheorem 2

/--
What is wrong with the declaration `name`: one line per problem, none if it is fine.
The list `trusted` has the axioms that are accepted besides Lean's standard ones.
-/
def problemsOf (trusted : List Name) (module name : Name) : CoreM (Array String) := do
  let shown := s!"{(privateToUserName? name).getD name} (in {module})"
  if (← getConstInfo name) matches .axiomInfo _ then
    if trusted.contains name then return #[]
    if isFormulasModule module then
      return #[s!"{shown} is an axiom whose type is not of the form `IsTheorem Φ φ`"]
    return #[s!"{shown} is itself an axiom"]
  let bad := (← collectAxioms name).filter (!(standardAxioms ++ trusted).contains ·)
  return bad.map fun ax =>
    if ax == ``sorryAx then s!"{shown} uses the axiom sorryAx: a proof is missing (`sorry`)"
    else s!"{shown} uses the axiom {ax}"

/--
Check the modules of one library, those whose names start with `library`.
Only a library with `hasTrustedAxioms` may have axioms that say "ACL2 proved this".
-/
def checkLibrary (library : Name) (hasTrustedAxioms : Bool) : CoreM Unit := do
  let env ← getEnv
  let mut trusted : List Name := []
  if hasTrustedAxioms then
    for module in env.header.moduleNames, data in env.header.moduleData do
      for name in data.constNames do
        if isTrustedAxiom module (← getConstInfo name) then trusted := trusted ++ [name]
  let mut seen : NameSet := {}
  let mut theorems : Nat := 0
  let mut definitions : Nat := 0
  let mut others : Nat := 0
  let mut problems : Array String := #[]
  for module in env.header.moduleNames, data in env.header.moduleData do
    unless library.isPrefixOf module do continue
    for name in data.constNames do
      -- Lean repeats some of the lemmas it generates in several modules; count them once.
      if seen.contains name then continue
      seen := seen.insert name
      match ← getConstInfo name with
      | .thmInfo _ => theorems := theorems + 1
      | .defnInfo _ => definitions := definitions + 1
      | _ => others := others + 1
      problems := problems ++ (← problemsOf trusted module name)
  -- Finding nothing to check must not count as a success.
  if theorems == 0 then
    throwError "The check of the axioms found no theorems in the modules of {library}."
  unless problems.isEmpty do
    let lines := (problems.toList.take maxShown).map ("- " ++ ·)
    let rest :=
      if problems.size > maxShown then s!"\n… and {problems.size - maxShown} more" else ""
    throwError "The check of the axioms of {library} failed: {problems.size} problem(s).\n\
      {"\n".intercalate lines}{rest}"
  let also := if hasTrustedAxioms then " and the trusted axioms below" else ""
  logInfo s!"The check of the axioms of {library} passed: {theorems} theorems, \
    {definitions} definitions and {others} other declarations\n\
    use only {", ".intercalate (standardAxioms.map toString)}{also}."
  if hasTrustedAxioms then
    logInfo s!"Trusted axioms, each saying \"ACL2 proved this\": {trusted.length}\n\
      {"\n".intercalate (trusted.map fun name => s!"- {name}")}"

/--
The derived imports (D58): the derivation, and the results about ACL2 values, about
Lean's types and about ACL2Lean's interpreter that rest on it. None of them may use an axiom of ours.
-/
def derivedTheorems : List Name :=
  [`ACL2.Books.ListsLight.EvensAndOdds.isTheorem_evensOfCddr,
   `ACL2.Books.ListsLight.EvensAndOdds.trueInModel_evensOfCddr,
   `ACL2.Books.ListsLight.EvensAndOdds.evens_of_cddr_value,
   `ACL2.Books.ListsLight.EvensAndOdds.evens_of_cddr,
   `ACL2.Books.ListsLight.Finalcdr.isTheorem_lenOfFinalcdr2,
   `ACL2.Books.ListsLight.Finalcdr.trueInModel_lenOfFinalcdr2,
   `ACL2.Books.ListsLight.Finalcdr.len_of_finalcdr_2_value,
   `ACL2.Books.ACL2Lean.EvensAndOdds.evensOfCddr,
   `ACL2.Books.ACL2Lean.Finalcdr.lenOfFinalcdr2]

/-- Check that each derived result is a theorem that uses only Lean's standard axioms. -/
def checkDerived : CoreM Unit := do
  let mut problems : Array String := #[]
  for name in derivedTheorems do
    match (← getEnv).find? name with
    | some (.thmInfo _) =>
      let bad := (← collectAxioms name).filter (!standardAxioms.contains ·)
      unless bad.isEmpty do
        problems := problems.push s!"{name} uses the axioms {bad.toList}"
    | some _ => problems := problems.push s!"{name} is not a theorem"
    | none => problems := problems.push s!"{name} is missing"
  unless problems.isEmpty do
    throwError "The check of the derived imports failed:\n\
      {"\n".intercalate (problems.toList.map ("- " ++ ·))}"
  logInfo s!"The check of the derived imports passed: {derivedTheorems.length} theorems \
    use only {", ".intercalate (standardAxioms.map toString)}:\n\
    {"\n".intercalate (derivedTheorems.map fun name => s!"- {name}")}"

run_cmd Elab.Command.liftCoreM (checkLibrary `ACL2Model (hasTrustedAxioms := false))

run_cmd Elab.Command.liftCoreM (checkLibrary `ACL2Examples (hasTrustedAxioms := false))

run_cmd Elab.Command.liftCoreM (checkLibrary `ACL2Books.ACL2Lean.Functions
    (hasTrustedAxioms := false))

run_cmd Elab.Command.liftCoreM (checkLibrary `ACL2Books (hasTrustedAxioms := true))

run_cmd Elab.Command.liftCoreM checkDerived
