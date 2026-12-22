/-
Copyright (C) 2026 Beneficial AI Foundation
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
-/

--------------------------------------------------------------------------------

import Lean.Elab.Command
import Lean.Util.CollectAxioms
import ACL2Books

--------------------------------------------------------------------------------

/-!
# The Map of the Imported Theorems

This file writes `docs/THEOREMS.md`: for each theorem of an imported book,
its version about ACL2 values and its versions about Lean's own types.
Run it after `lake build`, from the main folder of the repository:

`lake env lean scripts/write_theorems.lean`

Everything comes from the books, so there is nothing to write by hand:

- the ACL2 names, and their order, are those of `book.txt`;
- the version about ACL2 values is the theorem in `Theorems.lean` with the ACL2 name
  and the suffix `_value` (D55);
- the versions about Lean's types are the theorems in `Corollaries.lean` whose proof
  uses the axiom "ACL2 proved this" of the ACL2 theorem. Lean records this. If the ACL2
  theorem is derived (D58), there is no axiom: they are the theorems whose proof uses the
  derivation, which is a theorem with the same name;
- what they say is the first paragraph of their docstrings.

If there is no version about Lean's types, the docstring of the version about ACL2 values
has to say why, in a paragraph that starts with the text `noVersion` below.

The script stops, and writes nothing, if something is missing.
-/

--------------------------------------------------------------------------------

open Lean

/-- The start of the paragraph that says why there is no version about Lean's types. -/
def noVersion : String :=
  "**No version about Lean's own types:**"

/-- The paragraphs of the docstring of a theorem, each on one line. -/
def paragraphsOf (name : Name) : CoreM (List String) := do
  let some doc ← findDocString? (← getEnv) name
    | throwError "{name} has no docstring"
  return (doc.splitOn "\n\n").map fun paragraph =>
    " ".intercalate ((paragraph.splitOn "\n").map (·.trimAscii.toString) |>.filter (· ≠ ""))

/-- The words of an ACL2 name, in lower case and without its package. -/
def wordsOf (symbol : String) : List String :=
  ((symbol.splitOn "::").getLast!.toLower).splitOn "-"

/--
The axiom that says "ACL2 proved this", as `extract_book.py` names it.
For a derived theorem (D58), the theorem with this name is its derivation.
-/
def axiomOf (book : Name) (symbol : String) : Name :=
  let words := wordsOf symbol
  book ++ .mkSimple ("isTheorem_" ++ words.head! ++ String.join (words.tail!.map (·.capitalize)))

/--
Does the proof of `name` use the theorem `target`, directly or through other declarations
of the books? Lean records the axioms that a proof uses, but not the theorems.
-/
partial def usesTheorem (target name : Name) : StateT NameSet CoreM Bool := do
  if name == target then return true
  if (← get).contains name then return false
  modify (·.insert name)
  let some value := ((← getEnv).find? name).bind (·.value? (allowOpaque := true))
    | return false
  for used in value.getUsedConstants do
    if (`ACL2.Books).isPrefixOf used then
      if ← usesTheorem target used then return true
  return false

/-- Does the proof of `name` rest on `evidence`, an axiom or a derivation? -/
def restsOn (evidence name : Name) : CoreM Bool := do
  if (← getConstInfo evidence) matches .axiomInfo _ then
    return (← collectAxioms name).contains evidence
  (usesTheorem evidence name).run' {}

/-- The theorems that a person wrote in a module, in the order of the file. -/
def theoremsOf (module : Name) : CoreM (List Name) := do
  let env ← getEnv
  let some index := env.getModuleIdx? module
    | throwError "{module} is missing, or ACL2Books.lean does not import it"
  let mut found : Array (Nat × Name) := #[]
  for name in env.header.moduleData[index]!.constNames do
    unless (← getConstInfo name) matches .thmInfo _ do continue
    if name.isInternalDetail then continue
    -- Lean generates some theorems too, but they have no place in the file.
    let some ranges ← findDeclarationRanges? name | continue
    found := found.push (ranges.range.pos.line, name)
  return (found.qsort fun a b => a.1 < b.1).toList.map (·.2)

/-- The part of the map for one book. `folder` is, for example, `ListsLight.MakeListAc`. -/
def bookSection (folder : Name) : CoreM String := do
  let path := "ACL2Books/" ++ "/".intercalate (folder.components.map toString)
  let namesIn := `ACL2.Books ++ folder
  let lines := ((← IO.FS.readFile s!"{path}/book.txt").splitOn "\n").map fun line =>
    (((line.splitOn "#").head!.splitOn " ").filter (· ≠ ""))
  let entries (kind : String) : List String :=
    lines.filterMap fun
      | [k, name] | [k, name, "derived"] => if k == kind then some name else none
      | _ => none
  let [book] := entries "book" | throwError "{path}/book.txt must have one book"
  let aboutValues ← theoremsOf (`ACL2Books ++ folder ++ `Theorems)
  let aboutTypes ← theoremsOf (`ACL2Books ++ folder ++ `Corollaries)
  let mut rows := ""
  let mut meanings := ""
  let mut mapped : List Name := []
  for symbol in entries "theorem" do
    let evidence := axiomOf namesIn symbol
    let acl2Name := "-".intercalate (wordsOf symbol)
    let value := namesIn ++ .mkSimple ("_".intercalate (wordsOf symbol) ++ "_value")
    unless aboutValues.contains value do
      throwError "{acl2Name}: there is no theorem {value} in Theorems.lean"
    unless ← restsOn evidence value do
      throwError "{value} does not use {evidence}"
    let derived := (← getConstInfo evidence) matches .thmInfo _
    let versions ← aboutTypes.filterM (restsOn evidence)
    mapped := mapped ++ versions
    let reasons := (← paragraphsOf value).filter (·.startsWith noVersion)
    let shown (name : Name) := s!"`{name.getString!}`"
    let cell ← match versions, reasons with
      | [], [reason] => do
        meanings := meanings ++ s!"- `{acl2Name}` has no version about Lean's own types:\
          {reason.drop noVersion.length}\n"
        pure "none, see below"
      | [], _ => throwError "{value}: there is no version about Lean's types, so its docstring \
          needs one paragraph that starts with \"{noVersion}\""
      | _, [] => do
        for name in versions do
          meanings := meanings ++ s!"- {shown name}: {(← paragraphsOf name).head!}\n"
        pure (", ".intercalate (versions.map shown))
      | _, _ => throwError "{value}: its docstring says that there is no version about Lean's \
          types, but there is: {versions}"
    let kind := if derived then " (derived)" else ""
    rows := rows ++ s!"| `{acl2Name}`{kind} | {shown value} | {cell} |\n"
  for name in aboutTypes do
    unless mapped.contains name do
      throwError "{name} is in Corollaries.lean, but does not use a theorem of the book"
  return s!"
## `{book}`

Theorems imported: {(entries "theorem").length}. The Lean files are in
[`{path}/`](../{path}/).

| ACL2 theorem | About ACL2 values | About Lean's own types |
| --- | --- | --- |
{rows}
**About Lean's own types:**

{meanings}"

/-- The text before the first book. -/
def introduction : String :=
"# The imported theorems

<!-- GENERATED by scripts/write_theorems.lean. Do not edit it: run the script again. -->

A map from ACL2 to Lean. For each imported theorem of an ACL2 book, it gives:

- **its version about ACL2 values,** in `Theorems.lean`. This is the direct translation, and
  its name ends in `_value`;
- **its versions about Lean's own types,** in `Corollaries.lean`, such as `Nat` and `List`.
  They are derived from the first one, and do not mention ACL2.

What we trust for each theorem, and why, is in [`IMPORTS.md`](IMPORTS.md). The rules for the
names are in D55 of [`DECISIONS.md`](DECISIONS.md). A theorem marked *(derived)* rests on a
derivation that Lean checks, not on an axiom (D58); the others are assumed, and the table
\"Which imports can be derived\" in [`IMPORTS.md`](IMPORTS.md) says why each one still is.
"

run_cmd Elab.Command.liftCoreM do
  -- A book is a folder with a module `Formulas`.
  let folders := (← getEnv).header.moduleNames.toList.filterMap fun module =>
    if (`ACL2Books).isPrefixOf module && module.getString! == "Formulas" then
      some (module.getPrefix.replacePrefix `ACL2Books .anonymous)
    else none
  if folders.isEmpty then throwError "there are no imported books"
  -- A book that `ACL2Books.lean` does not import would be left out, so stop instead.
  let files ← System.FilePath.walkDir "ACL2Books"
  let books := files.filter (·.fileName == some "book.txt")
  unless books.size == folders.length do
    throwError "there are {books.size} files book.txt, but ACL2Books.lean imports the \
      formulas of {folders.length} book(s)"
  let folders := folders.mergeSort fun a b => a.toString ≤ b.toString
  let sections ← folders.mapM bookSection
  IO.FS.writeFile "docs/THEOREMS.md" (introduction ++ String.join sections)
  logInfo s!"Wrote docs/THEOREMS.md, with {folders.length} book(s)"
