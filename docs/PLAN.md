# Plan for the ACL2 Model

This file records the goal, the approach, the steps and the milestones of the
model of the ACL2 logic. Design decisions are in `DECISIONS.md`.

## Goal

Bring ACL2's theorems into Lean as statements that people can use in their own
Lean projects and specifications, without redoing the proofs, and with a
precise account of what is trusted.

What is trusted, for each imported theorem, is exactly two things:

1. **ACL2 proved the theorem.**
2. **The extraction is faithful:** the Kestrel formula `φ` and the context
   `Φ` (the definitions and constraints the theorem depends on) represent the
   ACL2 theorem and its context correctly. Lean cannot detect an exporter that
   mistranslates the theorem or leaves a definition or constraint out of `Φ`.
   This is why every import keeps an audit trail (Steps 4 and 5).

Two consequences of this trust boundary:

- **The model depends on a fixed Kestrel revision:** currently commit
  `130d6c3` of Kestrel's repository (2026-12-15, D47), pinned in
  `lakefile.toml`. Each import records the revision it was checked against,
  and an update to a newer revision is checked by rebuilding (see "Where the
  work lives").
- **A wrong extraction does not always show up.** It may give an
  inconsistency, but it may also give a consistent but wrong theorem: a
  statement Lean accepts, about a formula that is not the one ACL2 proved. So
  the audit trail matters even when the build passes and `#print axioms`
  looks right.

Everything else is proved in Lean: that the model satisfies `Φ`, that what is
provable is true in the model, and that the typed Lean statement follows.

## Approach: four layers

| Layer | What it is | Trusted or proved |
| --- | --- | --- |
| 0 | For each ACL2 theorem, one axiom `IsTheorem Φ φ`, in Kestrel's proof system: "ACL2 proved this formula" | trusted (the only axioms) |
| 1 | The model: a Lean type `Value` of all ACL2 values, a Lean function for each ACL2 function symbol (the dictionary), truth of formulas, proofs that Kestrel's built-in axioms are true in the model, and soundness (what is provable is true) | proved |
| 2 | Each ACL2 theorem as a Lean theorem about `Value`, derived from Layer 0 by soundness | proved |
| 3 | Where useful, versions on ordinary Lean types (`Nat`, `Int`, `Rat`, lists), derived from Layer 2 through "agrees" lemmas | proved |

- The model gives **soundness, not completeness**: every formula
  provable from axioms that are true in the model (for a valid package
  environment and a world that preserves well-formedness) is itself true in
  the model, which is all we need. Some statements true in the model are not ACL2
  theorems (for example "there are no bad atoms").
- Layer 3 is done selectively, for the theorems people will use, not for
  every theorem. It may later be produced on demand by a tactic.
- Books are processed in dependency order. Each book adds its own function
  definitions to the dictionary, with a proof that their defining equations
  hold in the model.

## Where the work lives

- Repository: `acl2-model-lean`, branch `master`, a project of its own (D50).
  Kestrel's
  [`acl2-in-lean`](https://github.com/KestrelInstitute/acl2-in-lean) is a Lake
  dependency (package `acl2`), pinned to a fixed revision in `lakefile.toml`.
  None of Kestrel's files are copied here; Mathlib comes through Kestrel's
  package.
- Layout: the root module `ACL2Model.lean`, the modules under `ACL2Model/`
  (module names `ACL2Model.…`, namespace `ACL2.Model`; the proofs of the
  built-in axioms are in `ACL2Model/Axioms/`, D51), the documentation
  under `docs/`, and `LICENSE` and `LICENSES.md` at the top level. Our modules
  import Kestrel's as `ACL2LogicalSemantics.Logic…`.
- The theorems imported from ACL2 books are in a second library: the root module
  `ACL2Books.lean`, and the modules under `ACL2Books/` (D52, D55). The script that
  runs ACL2 is in `scripts/`, and the check of the axioms is in `Checks/` (D53).
- Examples are in a third library, `ACL2Examples/` (D56). It has the pilot.
- The connection with ACL2Lean's own model is in `ACL2Model/ACL2Lean/`, and in
  `ACL2Books/ACL2Lean/` for the functions and theorems of the books (D59). See
  [`ACL2LEAN-PLAN.md`](ACL2LEAN-PLAN.md).
- Build everything with `lake build`. After a fresh clone, run
  `lake exe cache get` first, to download the compiled Mathlib files.
- To update to a newer Kestrel revision:
  1. change `rev` of the `acl2` requirement in `lakefile.toml` to the new
     commit, given in full (a short id fails);
  2. run `lake update acl2`, which also updates `lake-manifest.json`, then
     `lake exe cache get`;
  3. rebuild with `lake build`, and adapt the model if Kestrel's names or
     axioms changed;
  4. record the new revision here (in "The model depends on a fixed Kestrel
     revision" above) and in a decision in `DECISIONS.md`, as D47 did.
- `ACL2Model/ACL2Lean/` contains third-party code: two files copied from ACL2Lean,
  under ACL2Lean's own BSD 3-Clause license (`ACL2Model/ACL2Lean/LICENSE`), next
  to our `Instance.lean` (D49, `docs/ACL2LEAN.md`).
- The work may later be offered to Kestrel as a contribution, so it follows
  their style.

## Steps

Status: ✅ done, ⏳ in progress, ☐ to do.

### Step 1: the value type, first functions, first checks ✅

Status: done. All seven sub-steps are complete, and M1 and M2 hold.

1. ✅ Read and summarize Kestrel's logic (syntax, axioms, provability).
2. ✅ Set up the root module `ACL2Model.lean`.
3. ✅ Design the type `Value`: numbers as a pair of rationals, characters and
   strings as bytes, Kestrel's `Symbol`, pairs; `NIL` and `T` are symbols; no
   bad atoms; well-formedness of symbols as a separate predicate
   (`DECISIONS.md`, D3 to D7).
4. ✅ The first 12 built-in functions (`equal`, `if`, `not`, `implies`,
   `cons`, `car`, `cdr`, `consp`, `acl2-numberp`, `integerp`, `<`, `natp`),
   checked with `#guard` (D8, D9).
5. ✅ Evaluation of Kestrel terms and truth of Kestrel formulas.
   - Look up functions by symbol **and arity**: Kestrel treats the same
     symbol at different arities as independent functions (`Syntax.lean`).
   - Make the dictionary a parameter of the evaluator. Built-in functions
     have fixed meanings; functions defined in books are supplied per book
     (Step 4 onward), and their defining equations in `Φ` must hold. Every
     call has a meaning, with a well-formed default (such as `NIL`) for
     functions not defined yet.
   - Prove early the lemma connecting evaluation and substitution: evaluating
     a substituted term is evaluating the term with the substituted values.
     The instantiation and induction rules both need it.
   - State what each of Kestrel's four constants (`zero`, `one`, `nil`,
     `string`) evaluates to.
   - Decide how evaluation preserves well-formedness: a subtype of
     well-formed values, or a preservation theorem.
   - Keep three notions separate, each with its own lemmas: equality in a
     formula (`eq`), ACL2's `EQUAL` function returning `T`, and a term
     counting as true because its value is not `NIL`.
6. ✅ Prove `axiomNatpDef` and `axiomCarCons` true in the model, exactly as
   Kestrel states them.
7. ✅ A first end-to-end check of the goal, with no soundness and no `sorry`:
   add `binary-+` to the dictionary; prove `axiomCommutativityOfPlus` true in
   the model; encode a Lean rational `q` as `.number q 0`; prove that ACL2 `+`
   on encoded rationals is the encoding of the Lean sum, and that `EQUAL` on
   encoded rationals is `T` exactly when they are equal; derive
   `∀ x y : ℚ, x + y = y + x`.

### Step 2: all built-in axioms ✅

Status: done. All 129 built-in axioms are proved true in the model, and M3
holds (`ACL2Model/Axioms.lean`).

Goal: every built-in axiom of Kestrel's `Axioms.lean` true in the model. There
are 129: 33 formula axioms (`formulaAxioms`) and 96 term axioms
(`termAxioms`). There were 120 when this step was planned; Kestrel later split
two of them (D47).

Why this order. Kestrel writes a quoted symbol such as `T` as "intern the
string `"T"` in the package of a witness symbol", and a quoted string is built
from character codes with `code-char` and `coerce`. So every axiom that
mentions a quoted symbol (`T`, `NIL`, `LIST`, …) needs numbers, then characters
and strings, then packages and symbols. Axioms that turn out to need a later
sub-step are moved there, and the move is recorded in `DECISIONS.md`.

8. ✅ Arithmetic operations.
   - Functions: `unary-minus`, `binary-*`, `unary-/`, and `fix` (the unit
     axioms, such as `axiomUnicityOf0`, call `fix`).
   - Axioms: closure (`axiomClosure`), associativity, commutativity, units,
     inverses, distributivity, the definition of `fix`, and the completion
     axioms (what happens on non-numbers).
   - After this, quoted negative and fractional numbers evaluate correctly.
9. ✅ Number predicates, order and parts.
   - Functions: `rationalp`, `complex-rationalp`, `complex`, `realpart`,
     `imagpart`, `numerator`, `denominator`.
   - Axioms: trichotomy, positivity, integers (`0`, `1`, `x + 1`), lowest
     terms, the axioms about `i`, and completions; also the two axioms about
     kinds of numbers (`axiomDisjointComplexRationalpAndRationalp`,
     `axiomIntegerImpliesRational`). The order and integer axioms that call
     nothing beyond sub-step 8 stay here, so that sub-step 8 keeps a clear
     scope.
10. ✅ Characters and strings.
    - Functions: `characterp`, `stringp`, `char-code`, `code-char`, `coerce`,
      `character-listp`, `make-character-list`, and `atom` (the definition of
      `make-character-list` calls `atom`).
    - Inside `coerce`, the target can be compared directly with the symbol
      `COMMON-LISP::LIST`. Quoted strings evaluate through `constString`.
    - The `coerce` axioms that mention the quoted symbol `LIST` (`symList`)
      wait until sub-step 12.
11. ✅ The package environment and well-formedness: the package design,
    reviewed at a **checkpoint** before any proof (D27), its definitions, and
    the evaluator change.
    - **One** package environment (`PackageEnv`, in `Packages.lean`) that
      governs interning, `pkg-imports`, `pkg-witness` and well-formedness
      alike. The 5 built-in packages (`COMMON-LISP`, `KEYWORD`, `ACL2`,
      `ACL2-INPUT-CHANNEL`, `ACL2-OUTPUT-CHANNEL`) are fixed by Kestrel's
      axioms and looked up first. The others come from a table of the books'
      `defpkg`s, and every other non-empty package name imports nothing.
    - The conditions V1–V4 on an environment (`PackageEnv.ImportsOk`,
      `PackageEnv.Valid`): imported symbols are canonical; no package imports
      two symbols with the same name; no package imports a symbol named
      `ACL2-PKG-WITNESS`; declared package names are non-empty, distinct and
      not built-in.
    - The well-formedness predicate `WellFormed env` (D6, D27): true home
      package, non-empty package name; numbers, characters, strings and pairs
      of well-formed values are well-formed.
    - The evaluator takes the environment as a parameter next to `world`;
      the built-in functions are still looked up first, so worlds
      cannot override the package functions (D11).
    - `#guard` checks: `ACL2::CAR` is rejected; `T`, `NIL`,
      `COMMON-LISP::CAR` and the witness symbols are accepted.
12. ✅ Symbols and packages.
    - Functions: `symbolp`, `symbol-name`, `symbol-package-name`,
      `intern-in-package-of-symbol`, `pkg-imports`, `pkg-witness`, and the
      list functions their axioms use: `symbol-listp`,
      `no-duplicatesp-equal`, `member-symbol-name`, and `member-equal`
      (the definition of `no-duplicatesp-equal` calls it).
    - The finite check behind `Valid`: only the built-in and declared
      packages import anything, so `Valid` follows from the built-in packages
      and a check of the declared rows.
    - The built-in package facts, proved once and reused for every
      environment: V1–V3 for the 5 built-in packages, including the
      distinctness of the 973 names imported into `ACL2`. That proof checks
      a sorted copy, made by a merge sort written by structural recursion,
      and proves once, by induction, that this sort gives a permutation.
    - Non-vacuity: `T`, `NIL`, the `COMMON-LISP` symbols, the witness
      symbols, and all numbers, characters and strings are well-formed;
      `ACL2::CAR` is not; the assignment giving every variable `NIL` is
      well-formed. With a too-strict predicate, truth in the model would
      become vacuous; these lemmas check that it is not.
    - General lemmas for quoted values, in the style of `evalTerm_nat`:
      quoted strings (`Term.string`) and quoted lists (`Term.list`) evaluate
      to the values they stand for. They are needed because the quoted list
      of 973 symbols in `axiomAcl2Package` is far too large to evaluate by
      computation.
    - The lemma that a quoted symbol, Kestrel's `Term.symbol s`, evaluates to
      `.symbol s` when `s` is well-formed. After this, `T` and `NIL` evaluate
      as expected.
    - Preservation of well-formedness: under `Valid env`, the four constants
      are well-formed, and every built-in function and the `NIL` default
      preserve `WellFormed env`.
    - Axioms: symbols and packages, plus the `coerce` axioms that mention
      `LIST`, stated for every valid environment and `WellFormed env` (D16).
12a. ✅ Pilot: one recursive book function (no soundness needed).
    Done as a Lean pilot: `zp` and `make-list-ac`
    (`ACL2Examples/Pilot.lean`, `docs/PILOT.md`, D33). Check 1 of
    `PILOT.md`, section 7, which compares the recorded translation with ACL2's
    stored bodies, was done in Step 4.
    - A small ACL2 function whose recursive argument decreases arithmetically
      (for example, a countdown on `n - 1`), so that termination is not
      structural.
    - Audit trail: the ACL2 source event, its translated form, the exact
      Kestrel formula, and the pinned Kestrel revision.
    - A Lean meaning with an explicit termination measure, proved directly in
      Lean. Record what would need to be extracted from ACL2 to automate this,
      and check whether getting termination from ACL2's measure theorem
      through soundness would be circular (it is circular if the theorem's
      context contains the definition being built).
    - Proofs: the exact defining formula is true in the model, and the
      dictionary entry preserves well-formedness.
    - Out of scope: mutual recursion, `encapsulate`, `defchoose` and
      `defun-sk`.
    - Success: Lean checks the exact defining equation from the recorded ACL2
      event, and the Lean meaning adds no axiom of its own.
13. ✅ Logic, types and pairs.
    - Axioms: `T ≠ NIL`, `EQUAL`, `IF`, `NOT`, `IMPLIES`, `IFF`, `BOOLEANP`.
    - Axioms: "these functions return `T` or `NIL`", and the disjointness of
      the five kinds of values.
    - Axioms about pairs: `axiomConspCons`, `axiomCarCdrElim`,
      `axiomCdrCons`, `axiomCompletionOfCar`, `axiomCompletionOfCdr`.
14. ✅ The remaining recursive functions.
    - `len`, `length`, `acl2-count`, `integer-abs`, `posp`,
      and any others left, each defined recursively in Lean with its defining
      axiom proved true.
    - Targeted termination lemmas: start with the recursion patterns that the
      pilot and the first target book actually use, and prove that
      `acl2-count` decreases in each, for example `(zp n)` with `(1- n)` and
      `(consp x)` with `(cdr x)`.
      - The option of a simpler Lean measure stays open, as with the pilot's
        `natMeasure`.
      - The pilot's arithmetic pattern (`Pilot.natMeasure_decreases`) is the
        first test case.
15. ✅ Ordinals, bad atoms, and closing the step.
    - The ordinal functions (`o-p`, `o<`, `o-first-expt`, `o-first-coeff`,
      `o-rst`, `o-finp`). The well-foundedness of `o<` stays in Step 3, since
      only the induction rule needs it.
    - `bad-atom`, and `bad-atom<=` returning `NIL` (D7).
    - Preservation of well-formedness: proved for every built-in function and
      for the default result, and **required** of worlds as a
      hypothesis.
      - Constants: `wellFormed_evalConst`; built-ins:
        `Builtin.dictionary_preserves`; built-ins, books (as a hypothesis) and
        the `NIL` default together: `preservesWellFormed`; evaluation:
        `evalTerm_wellFormedIn` (all in `WellFormedness.lean`).
      - Instantiation in the concrete model: `trueInModel_subst_wellFormed`
        (`ACL2Model/Axioms.lean`).
    - ✅ **M3:** two theorems, "every formula in `formulaAxioms` is true in the
      model" and "every term in `termAxioms`, as `t ≠ NIL`, is true in the
      model". These are what the built-in axiom rules of `IsTheorem` use
      (`Provability.lean`), so Step 3 can use them directly. Done:
      `trueInModel_formulaAxioms` and `trueInModel_termAxioms`
      (`ACL2Model/Axioms.lean`), for every valid environment, `WellFormed env`,
      and every world.

Tracking: a coverage table in `docs/` lists all 129 axioms with their status
and the sub-step that proves them. It is a planning aid, updated at each
sub-step; M3 itself is the two theorems.

### Step 3: soundness ✅

Status: done. Every inference rule of `IsTheorem` preserves truth in the model,
and the soundness theorem `trueInModel_of_isTheorem` holds (M4, M5;
`ACL2Model/Soundness.lean`).

- ✅ Instantiation is sound by `trueInModel_subst` (`Truth.lean`, sub-step 5),
  assuming the constants and function interpretations preserve
  well-formedness. For the concrete model, Step 2 discharged the hypotheses
  about the constants, the built-in functions and the `NIL` default, in every
  valid environment: `trueInModel_subst_wellFormed` (`ACL2Model/Axioms.lean`).
  That the world preserves well-formedness stays a hypothesis; it is
  proved for each world (as `pilotWorld_preserves` is for the
  pilot).
- ✅ One proof per remaining inference rule of `IsTheorem`: from axioms,
  built-in axioms, propositional, expansion, contraction, associativity, cut,
  equality for functions (`Soundness.lean`, `sound_…`; M4).
- ✅ The induction rule (`sound_induction`, `Soundness.lean`), using the
  well-foundedness of `O<` on valid ordinals
  (`Builtin.oLessThan_wellFounded`, `OrdinalWF.lean`, D43, D44).
- ✅ The soundness theorem: if `IsTheorem Φ φ` and every formula of `Φ` is true
  in the model, then `φ` is true in the model (`trueInModel_of_isTheorem`,
  `Soundness.lean`, D45), for every valid environment, with `WellFormed env`,
  and every world that preserves well-formedness.
- ✅ The model is an instance of ACL2Lean's general semantics: validity in
  `wellFormedKStruct` is truth in the model, and the soundness theorem also
  follows from ACL2Lean's `soundness_of_models`, which checks the soundness of
  the inference rules a second time (`ACL2Model/ACL2Lean/Instance.lean`, D49,
  `docs/ACL2LEAN.md`).

### Step 4: the first full import

The first theorem to go through every layer:
`len-of-make-list-ac`, from the book `kestrel/lists-light/make-list-ac`.

```lisp
(equal (len (make-list-ac n val acc))
       (+ (nfix n) (len acc)))
```

Kestrel suggested starting with the collections `lists-light` and
`arithmetic-light`. This book is small, needs no other book, and defines no
function of its own: `make-list-ac`, `zp` and `nfix` come with ACL2. The pilot
already has the first two.

Imported books go in a separate library, `ACL2Books/` (D52, D55). The pilot
stays as it is, and what we need from it is copied.

This book is done completely, in four parts, as the example for the others. After
Parts 1 to 3 we trust one claim, that ACL2 proved the theorem. Part 4 would remove
it.

**Part 1: from ACL2 to Lean** (`Formulas.lean`).
- ✅ Access to ACL2: version 8.7, installed with Homebrew. It proves the three
  theorems of the book, and its stored definitions of `zp` and `make-list-ac`
  are the ones that the pilot recorded (check 1 of `PILOT.md`, section 7).
- ✅ One script for all books, `scripts/extract_book.py`. It runs ACL2 on a book,
  saves ACL2's answers, and writes the Lean file with the formulas.
- ✅ The audit trail: the book, ACL2's stored (translated) form of the theorem and
  of the definitions, the Kestrel formula `φ` and the context `Φ`.
- ✅ The Layer 0 axiom `IsTheorem Φ φ`, where `Φ` has the definitions of `zp`,
  `nfix` and `make-list-ac`. Why this `Φ` is enough is in `IMPORTS.md`. Step 4a
  added two more definitions, for the other theorems of the book.
- ✅ The check of the axioms (D53) also covers `ACL2Books/`. It accepts there only
  axioms of the form `IsTheorem Φ φ`, in the files that the script writes.

**Part 2: the theorem about ACL2 values** (`Theorems.lean`).
- ✅ Lean meanings for `zp`, `nfix` and `make-list-ac`, supplied to the dictionary.
  - **Scope of D8:** D8 (define from meaning) applies to built-in
    functions. For the others, the translated body is transcribed. The
    proof that the meaning satisfies the exact Kestrel defining equation
    checks the transcription (D33).
- ✅ The dictionary preserves well-formedness. The lines that this takes are the
  cost of the filter (D54), measured below.
- ✅ Every formula in `Φ` is true in the model, in every environment.
- ✅ The Layer 2 theorem, through soundness: `len_of_make_list_ac_value`. Its
  hypotheses are a valid environment and well-formed `val` and `acc`.
- ✅ Audit with `#print axioms`: the only axiom used is the Layer 0 claim (besides
  Lean's standard axioms).

**What the filter cost in Part 2,** in lines of Lean that are not empty and not
comments:

| | What | Lines |
| --- | --- | --- |
| a | preservation: `zp` 3, `nfix` 3, `make-list-ac` 12 | 18 |
| b | the dictionary preserves well-formedness | 13 |
| c | the assignment of the variables is well-formed | 5 |
| c | a second version of the theorem, without the hypothesis on `n` | 14 |
| c | other lines that state or pass on a hypothesis of the filter | 7 |
| d | **not a cost of the filter:** termination of `make-list-ac` | 33 |

- The four files have 216 such lines, with the checks.
- The 14 lines are not a recurring cost. They were a choice about the statement:
  without them, the theorem would also ask for a well-formed `n`.
- So part of the cost is per theorem, and not only per function: the assignment, and
  the hypotheses that are passed on. This part looks mechanical.
- Part 3 adds the encodings of Lean's types and the link to `List.replicate`, which
  also belong to d.

**Part 3: the theorem about Lean's own types** (`Corollaries.lean`).
People should be able to use it in other projects, so its statement does not
mention ACL2:

```lean
theorem len_of_make_list_ac {α : Type u} (n : Nat) (v : α) (l : List α) :
    (List.replicate n v ++ l).length = n + l.length
```

- ✅ The translation of a `Nat` and of a list into ACL2 values, in
  `ACL2Model/LeanTypes/`: `Value.ofNat` and `Value.ofListWith`. The one for lists
  takes the translation of an element as an input.
- ✅ One lemma per function, saying what it does on translated values:
  `make-list-ac` is `List.replicate n v ++ l`, `len` is `List.length`, `nfix`
  changes nothing on a `Nat`, and `BINARY-+` is addition. Later books reuse them.
- ✅ The theorem, derived from the one of Part 2. Length does not depend on the
  elements, so each element can be translated to `NIL`, and the theorem holds for
  every type `α`. Theorems about the elements themselves will need a translation
  that keeps different elements different.
- ✅ The same audit with `#print axioms`, now part of the build. Lean can prove this
  theorem directly, so the audit shows that it really comes from ACL2.

**The size of Part 3,** in the same kind of lines as above:

| What | Lines |
| --- | --- |
| shared: `Nat.lean` 18, `List.lean` 32 | 50 |
| shared: lemmas added for `zp` 6, `nfix` 4, `make-list-ac` 16 | 26 |
| **all shared, for later books too** | **76** |
| only for this theorem: `Corollaries.lean` | 23 |

- The theorem and its proof take 13 of the 23 lines. The rest is the start and the end
  of the file, the check of its axioms, and an example.
- None of this is a cost of the filter, except 5 lines of `List.lean` and 2 of
  `Nat.lean` about well-formedness, and one line in the proof of the theorem.

**Part 4: a proof in Kestrel's proof system** (`Derivation.lean`).
A proof of the same statement `IsTheorem Φ φ`, which replaces the Layer 0 axiom.
Parts 2 and 3 do not change. This is the hardest part, because Kestrel's package
has the rules but no proofs written with them. It needs, in this order:
- ☐ every propositional tautology has a proof in the system;
- ☐ equals can be replaced by equals inside a term or a formula;
- ☐ the facts of arithmetic that the proof uses, such as: if `n` is a positive
  integer, then `n - 1` is a natural number;
- ☐ the proof itself, by induction on `n`, following ACL2's proof;
- ☐ the audit: the theorems of Parts 2 and 3 use only Lean's standard axioms.

Doing this by hand is for this one theorem. The other imports keep their axioms.

### Step 4a: the next imports

- ✅ **The other two theorems of `make-list-ac`.** What they cost is below.
  - `true-listp-of-make-list-ac-type` needs `true-listp`, whose stored definition
    calls `EQ`. Both are now in `ACL2Books/ACL2Functions/`. It has no version about
    Lean's types, since every Lean list ends properly.
  - `character-listp-of-make-list-ac` needs no new function. Its version about Lean's
    types, `character_listp_of_make_list_ac`, holds for any property of the elements:
    an element with the property is translated to a character, and any other to `NIL`.
  - The three theorems share one context `Φ`, with five definitions (D55).
- ✅ **A map of the imported theorems,** `THEOREMS.md`, written by a script (D55).
- ✅ **Shorter preservation proofs** (D54):
  - `Dictionary.ofTable` builds a dictionary from a table of `(symbol, arity, meaning)`
    entries, and `dictionaryPreserves_ofTable` proves it creates no junk if each entry
    doesn't. The built-in dictionary and the book's `world` both use it.
  - Three new `simp` lemmas go through the branches of `if` and `NOT`; `CAR`, `CDR` and
    ACL2's `IF` are now `simp` lemmas too. So a preservation proof is one line:
    `by simp [f]`, or `by fun_induction f … <;> simp_all` for a recursive function.
    Don't give `simp_all` the recursive function itself: it unfolds it forever.
  - Lines of the book and its functions: 818 → 795. The model gained 29 lines, once.
- ✅ **`finalcdr`, from the same collection:** its four theorems, in
  `ACL2Books/ListsLight/Finalcdr/`. What they cost is below. After it, look again at D54.
  - The script asked for seven definitions: `finalcdr`, `zp`, `eq`, `true-listp`,
    `endp`, `binary-append` and `nthcdr`. `endp` was new to the plan: `binary-append`
    calls it.
  - `finalcdr` is defined by the book, so its Lean meaning is in the book's folder (D55).
    The other new ones, `endp`, `binary-append` and `nthcdr`, are in
    `ACL2Books/ACL2Functions/`.
  - Two theorems have a version about Lean's lists: `nthcdr_of_len_same`, with
    `List.drop`, and `equal_of_append_same_arg1`. The other two are about the end of a
    list, and every Lean list ends in `NIL`.
  - Every element is translated to `NIL`. Different lists of the same length then have
    the same translation. This does not matter: the only direction of
    `l = l ++ m ↔ m = []` that would need different translations is the case `m = []`.
- ✅ **`evens-and-odds`, from the same collection:** its 13 theorems, in
  `ACL2Books/ListsLight/EvensAndOdds/`. It is the first book that loads other books.
  What it cost is below.
  - The script now finds the books that a book loads, and has ACL2 certify fresh copies
    of all 17 in a temporary folder, the loaded books first (`IMPORTS.md`, "Books that
    load other books").
  - The script asked for four definitions: `evens`, `endp`, `odds` and
    `intersection-equal`. The new ones come with ACL2, so they are in
    `ACL2Books/ACL2Functions/` (D55).
  - ACL2's proofs of four theorems used rules about `subsetp-equal`, `true-list-fix` and
    `true-listp`, which are not in `Φ`. `IMPORTS.md` gives our own argument from `Φ` for
    them, so `Φ` stays at four definitions.
  - `not-member-equal-of-odds-when-not-member-equal` is about `evens`: in Kestrel's
    book, its statement is a copy of the one before. It is imported as ACL2 stores it.
  - Ten theorems have a version about Lean's lists, with Lean's own `evens` and `odds`,
    defined in the book's folder. Among them, `l.Nodup → (evens l).Disjoint (odds l)`.
  - Each element is translated to the position of its first occurrence in a list that
    contains all the elements in question. So different elements have different
    translations, which `Nodup` and membership need.
- ☐ **Follow ACL2's own proof (D57).** Import the helper theorems that ACL2's proofs
  used, each from its own book, put them in `Φ` with the definitions they need, and have
  the script check that every rule in ACL2's log is in `Φ` or built in. Each theorem
  gets its own context, in ACL2's order of events. Then check all 13 theorems of
  `evens-and-odds` again by this rule. This needs the next item: a helper theorem is
  proved true with its own book's dictionary.
  - ✅ The saved report of the rules (`acl2-runes.txt`, checked again in CI without
    ACL2) and the dependency checker, report only (`dependencies.txt`), on all three
    books.
  - ☐ The 18 assumed imports are pending re-audit under D57. None is without reported
    opaque dependencies: each has an opaque step. Class 3 is not decided yet.
    `evens-of-cddr` and `len-of-finalcdr-2` are derived (next item), so they need no
    re-audit.
- ☐ **Derived imports (D58).** Rebuild a derivation in Kestrel's proof system from the
  trace of ACL2's proof, and have Lean check it, so that the theorem needs no axiom.
  - ✅ `evens-of-cddr` is derived: `scripts/derive_proof.py` writes
    `Derivations/EvensOfCddr.lean` from `acl2-trace-evens-of-cddr.sexp`, with the
    library `ACL2Model/Derivation.lean`. Baseline: 2918 applications of Kestrel's
    rules, checked by `Checks/Derivations.lean`; the derivation builds in about 1.1 s,
    the library in about 1.2 s. Where its route differs from ACL2's: `IMPORTS.md`.
  - ✅ A survey of all 20 imports: each proof traced by replay, and the script run on the
    trace (`IMPORTS.md`, "Which imports can be derived"). 2 can be derived; for each of
    the other 18, the table says where the script stops and what the proof also needs.
  - ✅ Type prescriptions with no hypothesis, of the form `p` or `(NOT p)`, decide the
    test of an `IF`; and a proof with no case split. This derives `len-of-finalcdr-2`.
    Baseline: 640 applications of Kestrel's rules; the derivation builds in about 0.9 s.
  - ☐ Make the trace in the certification run, from `extract_book.py`, instead of by a
    replay made by hand.
  - ☐ Handle the shapes of proof that the script does not handle yet (`IMPORTS.md`,
    "Derived imports"):
    - ☐ rewriting inside one branch of an `IF` whose test is not decided;
    - ☐ a case split inside a term whose two branches become equal;
    - ☐ a split on more than one test, or nested splits;
    - ☐ congruence for a function of more than 3 arguments;
    - ☐ a rule with more than one hypothesis;
    - ☐ preprocessing that changes the goal, most often into a clause of several
      literals (`IMPLIES`, `IFF`, simple definitions): the first stop in 11 of the 18;
    - ☐ type prescriptions with a hypothesis, or of another form (such as
      `TRUE-LISTP`'s);
    - ☐ helper theorems, from a loaded book or from the same book: the only thing beyond
      the previous item that `not-member-equal-of-odds-when-not-member-equal` needs.
  - ☐ Induction, in 14 of the 18 assumed proofs: record ACL2's scheme in the trace, make
    the measure facts premises proved true in the model, and turn Kestrel's base and step
    premises into ACL2's clauses (`IMPORTS.md`, "What induction would need").
  - ☐ The opaque steps (class 3): ACL2's type reasoning (12 of the 18), tau (6), linear
    arithmetic (2), destructor elimination (1). Not decided yet.
- ☐ **Dictionary agreement,** before combining results of different books
  (from the pilot's findings, `PILOT.md`, section 8). For a fixed package
  environment, prove that evaluation and truth are unchanged when two
  dictionaries agree on the `(symbol, arity)` pairs that a term or formula calls.
  - Apply it to each formula in `Φ` as well as to the conclusion, so that
    results proved with one dictionary carry over to a larger one.
  - A change of package environment needs a separate argument (D27).
- ☐ **One exact version of ACL2 for all imports,** agreed with Kestrel (D55).
- ☐ Before broad automation, import a theorem from a book that declares a package.

**What the filter cost for the other two theorems of `make-list-ac`,** in the same
categories as in Step 4, Part 2. These are the lines that were added:

| | What | Lines |
| --- | --- | --- |
| a | preservation: `eq` 2, `true-listp` 4 | 6 |
| b | the dictionary preserves well-formedness: 3 for each new function | 6 |
| c | the assignment of the variables is well-formed, for `N`, `X`, `AC` | 5 |
| c | no hypothesis on `n`: one lemma for the three theorems | 12 |
| c | no hypothesis on `n`: using the lemma, 2 in each theorem | 4 |
| c | other lines that state or pass on a hypothesis of the filter, 3 in each theorem | 6 |
| d | **not a cost of the filter:** termination | 0 |

- This is 39 lines. The lemma also made the proof of the first theorem 10 lines
  shorter, so the filter takes 29 lines more than before.
- `true-listp-of-make-list-ac-type` has the same variables as the first theorem, so it
  reuses that assignment. The other one uses different names, and needs its own.
- The termination of `true-listp` needs no proof: the test `CONSP` is written as a
  pattern, and Lean sees that the list gets shorter.
- The version about Lean's types has 4 more lines for the filter: the translated
  elements are well-formed.

**What `finalcdr` cost,** in lines of Lean that are not empty and not comments. This is
the measurement that D54 asks for. The new functions return parts of their inputs, so,
unlike `zp` or `eq`, they keep junk that is already there. Their preservation lemmas
therefore need a hypothesis.

Per new function:

| Function | Meaning | Termination | Preservation | Lemmas on Lean's lists | Checks |
| --- | --- | --- | --- | --- | --- |
| `finalcdr` | 4 | 0 | 3 | 5 | 5 |
| `endp` | 2 | 0 | 2 | 0 | 4 |
| `binary-append` | 4 | 0 | 3 | 5 | 9 |
| `nthcdr` | 4 | 8 | 3 | 15 | 13 |

- The termination of `nthcdr` is the measure of `make-list-ac`, with a 6-line lemma
  because `'-1` is on the other side of `+`. (Since then, both use `ACL2-COUNT`, as
  D38 asks, and the lemmas for `ZP` are shared, in `Zp.lean`.) The other three test for a pair with a
  pattern, and need no proof.
- In `Theorems.lean`, each function also has 3 or 4 lines for evaluating a call, and 5
  to 8 lines for the proof that its definition is true. These are not costs of the
  filter.

Per theorem, in `Theorems.lean`: `finalcdr-iff` 15 lines, `len-of-finalcdr-2` 14,
`nthcdr-of-len-same` 14, `equal-of-append-same-arg1` 17. That includes the 4 lines of
each `trueInModel_…` theorem.

The cost of the filter, in the same categories as for `make-list-ac`:

| | What | Lines |
| --- | --- | --- |
| a | preservation: `finalcdr` 3, `endp` 2, `binary-append` 3, `nthcdr` 3 | 11 |
| b | the dictionary preserves well-formedness: 3 for the book, 1 for each of the 7 functions | 10 |
| c | the assignment of the variables is well-formed | 4 |
| c | in each theorem: the hypothesis, passing it on, and passing on `world_preserves`, 3 lines | 12 |
| c | the versions about Lean's types: the translated lists are well-formed | 4 |
| | **total** | **41** |

- The book and its new functions have 335 lines written by hand, so the filter is about
  12% of them. Without the 39 lines of checks it is 41 of 296, about 14%.
  `Formulas.lean`, written by the script, has 73 more.
- Per new function, the filter costs about 4 lines: 3 for preservation and 1 in the
  dictionary. Per theorem it costs 3 lines, and per book 7.
- The three functions that return parts of their inputs cost no more than the others,
  because of the shorter proofs: each preservation proof is one line.
- What is not counted in lines: every variable needs the hypothesis that it is
  well-formed, also where the theorem holds without it. The four theorems of this book
  are true for every value, but the axioms are about well-formed values only. No variable
  here could lose its hypothesis as `n` did in `make-list-ac`, because a list can contain
  any value.

**What `evens-and-odds` cost,** counted as for `finalcdr`.

Per new function:

| Function | Meaning | Termination | Preservation | Checks |
| --- | --- | --- | --- | --- |
| `evens` | 4 | 9 | 3 | 12 |
| `odds` | 2 | 0 | 3 | 8 |
| `intersection-equal` | 6 | 0 | 3 | 17 |

- The termination of `evens` uses `ACL2-COUNT`, as D38 asks: 5 lines, and a 4-line lemma
  that the `CDR` of any value has no larger count. That lemma covers the second `CDR`,
  which may be of an atom. `intersection-equal` tests for a pair with a pattern, and
  needs no proof.
- In `Theorems.lean`, each function also has 3 or 4 lines for evaluating a call, and 5
  to 8 lines for the proof that its definition is true. These are not costs of the
  filter.
- `Lists.lean`, 125 lines, has Lean's `evens` and `odds`, the translation by position,
  and the lemmas that ACL2's functions match Lean's on translated lists.

Per theorem, in `Theorems.lean`, with the 4 to 7 lines of its `trueInModel_…` theorem:
15 lines for most theorems; 18 for `cons-of-odds`; 19 for each of the two
`intersection-equal-when-…`; 20 for each of `not-member-equal-of-…` and
`not-intersection-equal-of-evens-and-odds-…`; 28 for
`not-intersection-equal-when-…`, whose `IF` and long names take more lines.

The cost of the filter, in the same categories as before:

| | What | Lines |
| --- | --- | --- |
| a | preservation: `evens` 3, `odds` 3, `intersection-equal` 3 | 9 |
| b | the dictionary preserves well-formedness: 3 for the book, 1 for each of the 4 functions | 7 |
| c | the assignment of the variables is well-formed | 7 |
| c | in each of the 13 theorems: the hypothesis, passing it on, and passing on `world_preserves`, 3 lines | 39 |
| c | the versions about Lean's types: the translated elements are well-formed, 7 in `Lists.lean` and 11 in `Corollaries.lean` | 18 |
| | **total** | **80** |

- The book and its new functions have 656 lines written by hand, so the filter is about
  12% of them. Without the 60 lines of checks it is 80 of 596, about 13%.
  `Formulas.lean`, written by the script, has 113 more.
- As for `finalcdr`: about 4 lines per new function, 3 per theorem and 7 per book. The
  versions about Lean's types cost more here, because each one builds its own
  translation.
- The assignment is now a list of variables and values, because the variables differ
  from theorem to theorem. Its proof of well-formedness is 3 lines longer.
- What is not counted in lines: every variable needs the hypothesis that it is
  well-formed. The element `a` in the two `not-member-equal-…` theorems keeps it too.

What the loaded books cost:

| What | Cost |
| --- | --- |
| `scripts/extract_book.py`, lines that are not empty and not comments | 345 → 490 |
| run time of the script with ACL2, 17 books | about 3 to 4 s |
| run time for a book that loads no other book | about 0.4 s |
| books certified for this book | 17 |
| Lean lines | 0: the loaded books are `local`, and nothing of them is imported |

### Step 5: automation

- ☐ Extend the script of Step 4 to extract all of a book's definitions and
  theorems, and to handle books that need other books.
- ☐ Convert them mechanically into Kestrel terms and formulas.
- ☐ Keep the audit trail of Step 4 for every imported theorem: source,
  ACL2's internal form, `φ` and `Φ`.
- ☐ Generate the Layer 0 axioms, the Layer 2 theorems and their proofs.
- ☐ Run on the books in dependency order.
- ☐ The importer rejects any formula that calls a `(symbol, arity)` with no
  meaning, built-in or from a book, unless the function is deliberately
  modeled as unconstrained. Otherwise the `NIL` default would hide a missing
  function or a wrong package.
- ☐ Before importing numeric specifications: a compact encoding of quoted
  natural numbers (for example binary, built from `BINARY-+` and
  `BINARY-*`), with a proof of what it evaluates to, since Kestrel's
  `Term.nat n` has about `n` additions. This should be agreed with Kestrel,
  since it changes the shape of extracted formulas.
- ☐ When combining theorems from books with different package environments:
  reuse the `IsTheorem Φ φ` claim and re-establish that `Φ` holds in the
  larger environment (D27, question 3), rather than scanning formulas for
  package names, since a formula can call `pkg-imports` on a variable.

### Step 6: Layer 3 for a core

The connection to Lean's own types goes in `ACL2Model/LeanTypes/` (D52).
Part 3 of Step 4 is the first piece of it.

- ☐ "Agrees" lemmas for the arithmetic and list functions that users need,
  on `Nat`, `Int`, `Rat` and lists.
- ☐ Typed versions of the theorems that a first target specification needs.
- ☐ Possibly a transfer tactic, so typed versions can be produced on demand.
- Each typed encoding needs a lemma that it is well-formed (for example
  `.number q 0`), so that typed theorems can be derived from Layer 2.
- Note: lists as cons lists ending in `NIL` need extra conditions in their
  bridge lemmas, because ACL2's `CAR` is `NIL` both for the empty list and for
  a list whose first element is `NIL`.

### Step 6a: compare our corollaries with acl2Ax's statements (planned experiment)

**Why.** The generic theorem about ACL2 values follows from the ACL2 theorem. Its corollary
about Lean's types does not: someone has to choose the types, the Lean functions and the
hypotheses. Lean checks that a corollary is true, but not that it is the statement a Lean
user would want. [acl2Ax](https://github.com/Beneficial-AI-Foundation/acl2Ax) makes the same
choices in its own way: a language model reads the book and writes statements about Lean's
types, following written conventions, and takes them as axioms.

**The idea.** Take one book through both projects. Then try to prove acl2Ax's statements
from our generic theorems.

    ACL2 book ─┬─ our pipeline ─→ generic theorems ─→ our corollaries
               │                         │                  ↕ compare
               │                         └─ prove? ─→ acl2Ax's statements
               └─ acl2Ax ───────────────────────────────────↑

**The books.**

- ☐ First `make-list-ac`, then `evens-and-odds`. We already have their corollaries, written
  without seeing acl2Ax's version. acl2Ax has not translated them, so its skill has to run
  on them, without access to our corollaries.
- ☐ Then `arithmetic/sumlist`, which acl2Ax has already translated. It has one function and
  two theorems, loads no other book, and is about rational numbers, which our books do not
  cover yet. We write our corollaries before comparing.

**For each statement of acl2Ax:**

- ☐ Give a Lean definition for each function that acl2Ax leaves without a body (`opaque`).
  Nothing can be proved about such a function beyond its type. Prove that the definition
  agrees with our function on ACL2 values.
- ☐ Try to prove the statement from our generic theorem. The proof must use that theorem:
  many of these statements can also be proved directly in Lean, which would not test the
  pipeline.
- ☐ Record the result:

| Result | What it tells us |
| --- | --- |
| Proved, and the same as our corollary | two independent readings of the theorem agree |
| Proved, but different from ours | which types and hypotheses are more useful; perhaps we adopt theirs |
| Proved, but says nothing | the types already make it true, or it is of the form `p ↔ p` |
| False | acl2Ax changed the meaning, for example by losing a hypothesis |
| Not proved, and no counterexample | a lemma about Lean's types is missing, or the theorem does not reach that far |

**What we would get.** Conventions for choosing corollaries, perhaps a way to propose them
automatically (acl2Ax writes the statement, we prove it), and proofs that could replace some
of acl2Ax's axioms.

**What it does not show.** That a statement is the *right* one. A proof shows that it
follows, and agreement shows that two readings coincide. Whether it is useful still needs a
person to judge.

- Example of a statement that says nothing: acl2Ax's version of `consp-of-assoc-equal` has the
  same proposition on both sides of `↔`, so it is true for any function. In ACL2, the theorem
  separates a pair from any other value that is not `NIL`; the chosen Lean types lose that
  difference.
- Example of a choice to compare: `sumlist-append` has no hypotheses in ACL2, so it covers all
  ACL2 values. acl2Ax states it for `List Rat`.
- The proofs would still depend on "ACL2 proved the theorem", through our import axioms.

## Milestones

| | Milestone | Shows that |
| --- | --- | --- |
| M1 ✅ | Two built-in axioms proved true in the model (end of Step 1, sub-step 6) | the model and the evaluator fit Kestrel's logic |
| M2 ✅ | A built-in axiom turned into a plain Lean theorem on `ℚ` (sub-step 7) | the bridge from `Value` to Lean types works (without Layer 0 or soundness). M2 proves nothing new about `ℚ`, since truth in the model is checked with Lean's own arithmetic (here `Rat.add_comm`); it shows that the route from a Kestrel axiom to a plain Lean theorem works. The step from `IsTheorem` to truth is tested later, by the first imported book theorem. |
| M3 ✅ | All built-in axioms true in the model (end of Step 2, sub-step 15): one theorem over `formulaAxioms` and one over `termAxioms` | the model is a model of ACL2's built-in theory |
| M4 ✅ | Soundness lemmas for every inference rule except induction | each of those rules preserves truth; not yet a usable soundness theorem, since Kestrel's `IsTheorem` includes induction |
| M5 ✅ | The soundness theorem, complete | every formula provable from a context that is true in the model is itself true, under the model's environment and dictionary hypotheses |
| M6 ✅ | First full import (Step 4): `len-of-make-list-ac` ends as a theorem on `Nat` and `List` whose only axiom is its Layer 0 claim (Parts 1 to 3) | the whole pipeline works on a real book theorem |
| M7 | Automated pipeline on the first books in dependency order (Step 5) | the approach scales |
| M8 | Layer 3 for a first target specification (Step 6) | others can use the results in their own Lean work |
