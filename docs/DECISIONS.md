# Design Decisions for the ACL2 Model

One short entry per decision: what we chose, the alternatives, and why.
References: [PDL] is Kaufmann and Moore, "A Precise Description of the ACL2
Logic".

## D1. Our files live beside Kestrel's, in a separate module tree

- **Chosen:** all our files go under `ACL2LogicalSemantics/Model/`, with the root
  module `ACL2LogicalSemantics/Model.lean`, in the namespace `ACL2.Model`. We do
  not edit any of Kestrel's files.
- **Consequence:** `ACL2LogicalSemantics.lean` does not import our root module,
  so a plain `lake build` does not build it. Build it with
  `lake build ACL2LogicalSemantics.Model`.
- **Alternatives:** add `import ACL2LogicalSemantics.Model` to
  `ACL2LogicalSemantics.lean`, or add a second `lean_lib` to `lakefile.toml`.
- **Why:** pulling Kestrel's updates (`git pull upstream master`) then never
  conflicts with our work. If Kestrel accepts this work, adding that one import
  line is their call.
- *No longer holds since D50:* the model is now a separate project with Kestrel's
  repository as a Lake dependency; the paths above are the old ones.

## D2. File headers

- **Chosen:** Kestrel's header layout, with "Copyright (C) 2026 Beneficial AI
  Foundation" and the same 3-clause BSD license, but no author line.
- **Alternatives:** copy Kestrel's copyright line; add an author line, as
  Kestrel's files do; or use no header.
- **Why:** the copyright line should name the organization the work belongs
  to. Individual contributors are not named in the files. The same license as
  Kestrel's keeps a later contribution simple.

## D3. One well-formed representation per ACL2 object

- **Chosen:** every ACL2 object has exactly one *well-formed* representation as
  a `Value`. Lean's `=` on well-formed values is then ACL2's `equal`.
- **Alternatives:** allow several representations, and define `equal` as an
  equivalence relation.
- **Why:** equality formulas, reflexivity, `axiomEqualityForEqual` and the
  equality axiom schema for functions then hold by Lean's own equality, with no
  separate proofs.

## D4. Numbers are one pair of rationals

- **Chosen:** `Value.number (realPart imagPart : Rat)` for all ACL2 numbers. A
  rational `r` is `number r 0`, matching `(complex r 0) = r` in ACL2.
  `rationalp` means `imagPart = 0`, `complex-rationalp` means `imagPart ≠ 0`,
  and `integerp` means `imagPart = 0` and `realPart.den = 1`. Lean's `Rat` is
  always in lowest terms, so D3 holds.
- **Alternatives:** separate `rational` and `complex` constructors, with a proof
  of `im ≠ 0` stored in the value; separate `integer`, `rational` and `complex`
  constructors, which gives several representations for the same number.
- **Why:** one representation per number, and one case per function.

## D5. Characters are bytes, and strings are lists of bytes

- **Chosen:** `Value.character (code : UInt8)` and
  `Value.string (chars : List UInt8)`.
- **Alternatives:** Lean's `Char` and `String`, which are Unicode and so have
  more characters than ACL2's 256 (this would break axiom 49, `char-code` below
  256); `Fin 256`, which is equivalent to `UInt8`; `ByteArray`, which is faster
  to run but harder to prove things about.
- **Why:** this matches Kestrel's `Symbol`, whose names are `List UInt8`, so
  `symbol-name` returns the name field unchanged.
- **`code-char`** follows Kestrel's axiom 79 (PDL axiom 79); see D26. Lean's
  `Char.ofNat` would be wrong outside 0–255.

## D6. Symbols reuse Kestrel's `Symbol`; well-formedness is a separate predicate

- **Chosen:** `Value.symbol (sym : ACL2.Logic.Symbol)`, where `sym.pack` is the
  symbol's home package. `nil` and `t` are the symbols `COMMON-LISP::NIL` and
  `COMMON-LISP::T`, not separate constructors. This keeps packages, which
  a symbol given by its name only would lose.
- **Problem:** some values are not real ACL2 symbols, for example
  `.symbol ⟨"ACL2", "CAR"⟩` (`CAR` is imported into `ACL2` from `COMMON-LISP`).
  On such a value, `axiomInternInPackageOfSymbolSymbolName` and
  `axiomInternInPackageOfSymbolIsIdentity` disagree, so the model must exclude
  it.
- **Plan (defined later):** a predicate "the value is well-formed", with the
  package import table as a parameter. A symbol `⟨pack, name⟩` is well-formed
  when:
  - (a) `pack` is its true home package: `name` is not among the names
    imported into `pack`;
  - (b) `pack` is not the empty string;
  - (c) every non-empty package name counts as an existing package, with no
    imports unless the table declares some. This is needed because
    `axiomSymbolPackageNamePkgWitnessName` gives a witness symbol for every
    non-empty string.

  Each `defpkg` in a book extends the import table.
- **Alternatives:**
  - store a proof of canonicity inside the `symbol` constructor. `Value` would
    then depend on the import table, which grows as books are loaded;
  - a subtype `{ v : Value // WellFormed v }` as the model's domain. This is
    the same idea as the predicate, packaged so that every dictionary function
    carries its proof of preserving well-formedness. It remains an option for
    the evaluator contract below;
  - a smart constructor `mkSymbol pack name` that resolves imports. This is a
    convenience on top of the predicate, not a replacement, since the raw
    constructor still exists;
  - a quotient that identifies `⟨"ACL2", "CAR"⟩` with
    `⟨"COMMON-LISP", "CAR"⟩`. Rejected: quotients are hard to compute and prove
    with in Lean, and Lean's `=` would no longer be ACL2's `equal` directly.
- **Why:** `Value` stays simple and fixed. Only the well-formedness predicate
  depends on the table.

## D7. No bad atoms

- **Chosen:** `Value` has no constructor for bad atoms. `(bad-atom x)` is always
  `NIL`, and `bad-atom<=` always returns `NIL`. `axiomBooleanpBadAtomLeq` still
  holds, and the antisymmetry, transitivity and totality axioms hold because
  their hypotheses are never met.
- **Alternative:** a constructor `badAtom (n : Nat)`, with `bad-atom<=` as `≤`
  on `n`.
- **Why:** the model is for soundness (what ACL2 proves is true in the model),
  not completeness. A model without bad atoms is still a model of the axioms,
  so every ACL2 theorem holds in it. Some statements true in the model, such as
  "there are no bad atoms", are not ACL2 theorems; we never need that direction.

## D8. Built-in functions are defined directly on values

- **Chosen:** each built-in, such as `natp` or `implies`, is a Lean function
  written from what it means on values, not a transcription of its defining
  axiom in Kestrel's `Axioms.lean`. The functions live in `ACL2.Model.Builtin` and are
  named after Kestrel's `call...` abbreviations (`callLessThan` becomes
  `Builtin.lessThan`). `IF` is `Builtin.«if»`, because `if` is a Lean keyword.
- **Alternative:** define, for example, `natp x` as
  `if (integerp x) (not (< x 0)) nil`, copying the axiom.
- **Why:** proving the axioms in sub-step 6 is then a real check that the
  definitions are right, not a restatement.

## D9. `<` is a single lexicographic comparison

- **Chosen:** `Builtin.lessThan` treats non-numbers as 0 and compares
  (real part, imaginary part) lexicographically.
- **Alternative:** follow the two branches of `axiomCompletionOfLessThan`
  literally (the order on rationals, then the lexicographic order otherwise).
- **Why:** on rationals the imaginary parts are both 0, so the two branches
  agree. This is to be proved when we check that axiom.
- **Checked in sub-step 9** (`trueInModel_axiomCompletionOfLessThan`). The
  axiom's rational branch is `(< x y)` itself, so it says nothing about
  rationals; the order on rationals is fixed by other axioms (trichotomy,
  positivity, `axiomLessThanOnOthers`), also proved in sub-step 9. Its other
  branch compares the real and imaginary parts of `x` and `y`, with
  non-numbers replaced by 0, lexicographically, and that is exactly the
  definition of `Builtin.lessThan`. So the single comparison satisfies the
  axiom on every pair of values.

## D10. The dictionary is indexed by symbol and arity

- **Chosen:** `Dictionary := Symbol → Nat → Option (List Value → Value)`.
  `dict f n` is the meaning of `f` applied to `n` arguments, or `none`. The
  function receives its arguments as a list, which `applyFunction` always
  passes with length `n`.
- **Alternatives:** `Symbol → List Value → Value`, where the arity is only
  implicit in the length of the list; or `Symbol → (n : Nat) → (Vector Value n →
  Value)`, which states the length in the type but needs a length proof at every
  call.
- **Why:** Kestrel treats the same symbol at different arities as independent
  functions (`Syntax.lean`), so the arity is part of the key. `Option` keeps
  "no meaning yet" visible, separately from any value.

## D11. Built-in functions are fixed; other functions come from a parameter

- **Chosen:** `applyFunction world f args` looks up `Builtin.dictionary` first,
  then the parameter `world`, and returns `NIL` if neither gives a meaning. A
  dictionary cannot change a built-in function. Book functions are supplied
  through `world` (Step 4 onward), and their defining equations in `Φ` will
  have to be proved true.
- **Alternatives:** one dictionary that holds the built-ins too, which a book
  could then overwrite by mistake; or treating undefined functions as
  arbitrary, quantifying over all their meanings.
- **Why:** built-ins keep their meanings in every model. `NIL` is a total,
  well-formed default. Soundness does not depend on the default, because
  Kestrel's rules hold for any meaning of a function symbol. Since `TrueInModel`
  takes `world` as a parameter, a statement can still quantify over all
  dictionaries when that is wanted.
- **Consequence:** quoted numbers are built with function calls, so they
  depend on which built-ins exist. Since sub-step 7, `BINARY-+` is built in, and
  quoted natural numbers evaluate correctly (`Term.nat 2` is `.number 2 0`).
  Since sub-step 8, `UNARY--`, `BINARY-*` and `UNARY-/` are built in too, so
  quoted negative integers (`(UNARY-- 1)`) and fractions
  (`(BINARY-* 1 (UNARY-/ 2))`) evaluate correctly, whatever the world
  . Since sub-step 9, `COMPLEX` is built in too, so quoted complex
  numbers (`(COMPLEX 1 (UNARY-- 2))` for `1 - 2i`) evaluate correctly, and every
  quoted number evaluates to the number it stands for. Since sub-step 10,
  `CODE-CHAR` and `COERCE` are built in, so quoted characters (`(CODE-CHAR n)`)
  and quoted strings (`(COERCE (LIST …) STRING)`, with the constant `string`)
  evaluate to the character and the string they stand for. Since sub-step 12,
  `INTERN-IN-PACKAGE-OF-SYMBOL` and `PKG-WITNESS` are built in, so quoted
  symbols (`(INTERN-IN-PACKAGE-OF-SYMBOL "name" (PKG-WITNESS "pack"))`)
  evaluate too, resolving the name through the package environment. A
  canonical symbol evaluates to itself, so `T`, `NIL`, `STRING` and `LIST`
  evaluate as expected. In a valid environment, an imported name resolves to
  its home symbol: the quoted `ACL2::CAR` evaluates to `COMMON-LISP::CAR`. An
  empty package name instead falls back to the `ACL2` package through
  `PKG-WITNESS`, so the result is not a canonical form of the original pair.
  `#guard` checks in `Evaluation.lean` record this.

## D12. Evaluation by mutual structural recursion, in our own namespace

- **Chosen:** `evalTerm` and `evalTerms` (for argument lists) are mutually
  recursive, like Kestrel's `Term.decEq` and `Term.decEqList`. The names are
  `ACL2.Model.evalTerm`, `ACL2.Model.Holds`, and so on.
- **Alternatives:** `args.map` with well-founded recursion; or the names
  `ACL2.Logic.Term.eval` and `ACL2.Logic.Formula.holds`, which would allow dot
  notation (`t.eval`).
- **Why:** structural recursion gives definitional unfolding, so the
  built-in call lemmas are proved by `rfl`. Adding names to Kestrel's
  namespaces could clash with names Kestrel adds later.

## D13. The values of the four constants

- **Chosen:** `zero` is `.number 0 0`, `one` is `.number 1 0`, `nil` is the
  symbol `COMMON-LISP::NIL`, and `string` is the symbol `COMMON-LISP::STRING`.
- **Check:** for `string`, Kestrel's `axiomStringSymbol` says
  `constString = symString`, and `symString` is the quoted symbol
  `lispSym "STRING"`. For `nil`, `axiomNilSymbol` says `constNil = symNil`.
  These match [PDL:T2], where the constants are `'nil` and `'string`.

## D14. Well-formedness is preserved by a theorem, not by a subtype

- **Chosen:** values, built-ins and evaluation work on plain `Value`. The
  well-formedness predicate is a parameter, until Step 2 defines it.
  `TrueInModel wellFormed world φ` quantifies over well-formed assignments only.
  The theorem `evalTerm_wellFormed` shows that evaluation gives well-formed
  results when the constants, the assignment and the dictionary
  (`PreservesWellFormed`) preserve well-formedness. `substAssignment_wellFormed`
  extends this to the assignments produced by substitution.
- **Alternative:** a subtype `{ v : Value // WellFormed v }` as the domain, so
  that every function carries its proof of preservation.
- **Why:** with a subtype, every value would carry a proof, built-ins could not
  be defined or checked with `#guard` without proofs, and Layer 2 statements
  would be about the subtype rather than `Value`. With the theorem, each
  function's preservation is proved once (Step 2). The obligation cannot be
  forgotten: without `PreservesWellFormed`, the instantiation rule cannot be
  proved sound. `trueInModel_subst` checks that this is enough.
- **Sub-step 11:** the model's predicate is `WellFormed env` (D27);
  `TrueInModel` and `PreservesWellFormed` also take the package environment.
- *Superseded in part by D46:* `TrueInModel` no longer takes a predicate; it
  uses `WellFormed env`. Preservation is still proved on plain `Value`, and the
  preservation lemmas still take any predicate.

## D15. Truth, and three separate notions

- **Chosen:**
  - An assignment is a total function `Symbol → Value`, unlike Kestrel's
    substitutions (`Finmap`).
  - `Holds world a φ` is truth under one assignment.
  - `TrueInModel wellFormed world φ` is truth under every well-formed
    assignment. *Since D46:* `TrueInModel env world φ`, with `WellFormed env`.
- **The three notions, each with its own lemmas:**
  - Formula equality `.eq t1 t2` is Lean's `=` on values (`holds_eq`).
  - ACL2's `EQUAL` is a function returning `T` or `NIL`
    (`Builtin.equal_eq_t`, `Builtin.equal_eq_nil`).
  - A term counts as true when its value is not `NIL` (`Value.IsNonNil`,
    `holds_neq_constNil` for term axioms).
  - `Value.isNonNil_equal` links the last two: `(EQUAL x y)` counts as true
    exactly when `x = y`.
- **Why:** total assignments make "for every assignment" simple to state, and a
  substitution only changes finitely many variables anyway
  (`substAssignment`). Keeping the three notions apart avoids silently treating
  `(EQUAL x y)`, a term, as `x = y`, a formula.

## D16. How built-in axioms are stated as true in the model

- **Chosen:** each built-in axiom gets one theorem in the folder
  `ACL2Model/Axioms/` (one file per topic since D51), named `trueInModel_<axiom>`,
  about Kestrel's own definition (no restatement):
  - a formula axiom `φ` as `TrueInModel wellFormed world φ`;
  - a term axiom `t` as `TrueInModel wellFormed world (.neq t constNil)`,
    the formula that Kestrel's `fromBuiltinTermAxiom` rule makes provable.

  *Since D46,* there is no predicate parameter: the forms are
  `TrueInModel env world φ` and `TrueInModel env world (.neq t constNil)`, and
  "for every predicate" below now reads "in every environment". The naming,
  the use of Kestrel's own definitions and the term-axiom form are unchanged.

  So far, `axiomNatpDef`, `axiomCarCons`, `axiomCommutativityOfPlus` and
  `axiomCompletionOfPlus` are proved for every `wellFormed` and every `world`. This generality is not claimed for later axioms: those
  about symbols and packages in particular will need the real well-formedness
  predicate (Step 2), which excludes non-canonical symbols such as `ACL2::CAR`
  (D6).
- **Alternatives:** state them only for the concrete well-formedness predicate
  of Step 2; or state term axioms as `IsNonNil (evalTerm …)` directly.
- **Why:** where an axiom holds for every predicate, that general form is
  stronger, so the Step 2 version follows by instantiation. Using the same formula as `fromBuiltinTermAxiom` means the
  soundness proof for that rule (Step 3) can use these theorems unchanged.
- **Results (sub-step 6):** `trueInModel_axiomNatpDef` and
  `trueInModel_axiomCarCons` are proved. `#print axioms` lists only `propext`,
  `Classical.choice` and `Quot.sound`. No definition in `Builtin.lean` needed to
  change.
- **Results (sub-step 7, part 2):** `trueInModel_axiomCommutativityOfPlus` and
  `trueInModel_axiomCompletionOfPlus` are proved, with the same axioms. No
  definition needed to change. The first uses Lean's commutativity of `+` on
  `Rat`, since checking an axiom in the model means checking it with Lean's
  mathematics.
- **Results (sub-step 8, part 2):** the 13 axioms of sub-step 8 are proved,
  for every well-formedness predicate and every dictionary, with the same
  axioms. No definition needed to change.
- **Results (sub-step 9, part 2):** the 13 axioms about order, integers and
  kinds of numbers are proved, for every well-formedness predicate and every
  dictionary, with the same axioms. No definition needed to change.
- **Results (sub-step 9, part 3):** the 15 axioms about complex numbers,
  numerators and denominators are proved, in the same form and with the same
  axioms. No definition needed to change.
- **Results (sub-step 10, part 2):** the 10 axioms about characters and
  strings are proved, in the same form and with the same axioms. No
  definition needed to change.
- **Sub-step 12 onward (D27):** the axioms about symbols and packages are
  stated for every environment `env` with `Valid env`, for the predicate
  `WellFormed env`, and for every `world`, rather than for every predicate.
  The reason: some of them are false on non-canonical symbols. For example,
  `axiomInternInPackageOfSymbolSymbolName` fails for `ACL2::CAR` (D6), so no
  form "for every predicate" can hold. The earlier axioms stay in their
  general form, which gives the `WellFormed env` form by instantiation.
- **Where (sub-step 12, part 4):** the axioms of sub-step 12 are proved in a
  separate file, `ACL2Model/Axioms/Symbols.lean`, which imports `Quoted.lean` and
  `WellFormedness.lean`. `Axioms/Numbers.lean` and `Axioms/Characters.lean` do
  not import them, so their proofs are not affected by their simp lemmas (D31).
- **Results (sub-step 12, part 4):** the first 15 axioms of sub-step 12 are
  proved, with the same axioms. No definition needed to change. None of the 15
  proofs uses `Valid env` or well-formedness: they would hold for every
  environment and every predicate, but they are stated uniformly (D31).
- **Results (sub-step 12, part 5):** the last 15 axioms of sub-step 12 are
  proved, with the same axioms, so all 30 are done. No definition needed to
  change. Two proofs use the extra hypotheses (D32):
  `axiomNoDuplicatespEqPkgImports` uses `Valid env` (V2), and
  `axiomInternInPackageOfSymbolSymbolName` uses `WellFormed env` of `X`.
- **Results (sub-step 13, part 2):** the 18 axioms about logic, types and
  pairs are proved in `ACL2Model/Axioms/Logic.lean`, in the sub-step 12 form and
  with the same axioms. No definition needed to change, and none of the 18
  proofs uses `Valid env` or well-formedness (D35).
- **Results (sub-step 14, part 2):** the 6 axioms about lengths and counts are
  proved in `ACL2Model/Axioms/Counts.lean`, in the same form and with the same
  axioms. No definition needed to change, and none of the 6 proofs uses
  `Valid env` or well-formedness (D37).
- **Results (sub-step 15, part 2):** the last 11 axioms (ordinals and bad
  atoms) are proved in `ACL2Model/Axioms/Ordinals.lean`, in the same form and with
  the same axioms, so all 120 built-in axioms (129 since D47) are now proved. No definition
  needed to change, and none of the 11 proofs uses `Valid env` or
  well-formedness (D40).

## D17. Proof note: Mathlib's lemmas on `Rat` need Mathlib's instances

- **Observation:** in sub-steps 6 and 7, Mathlib's general lemmas such as
  `not_lt` and `add_zero` did not apply to `Rat`. *Corrected in sub-step 8:*
  the first explanation (core's `≤` is equal to Mathlib's but not
  syntactically) was wrong. The real cause is that Kestrel's modules import
  only `Mathlib.Data.Finmap`, `Mathlib.Data.Finset.Basic` and
  `Mathlib.Data.String.Defs`, which do not provide Mathlib's structures on
  `ℚ` (`#synth LinearOrder Rat` fails there). Without them, a lemma stated for
  any `LinearOrder` cannot be used for `Rat` at all.
- **Chosen:** in sub-steps 6 and 7, core lemmas stated for `Rat` directly
  (`Rat.not_lt`, `Rat.add_comm`, `Rat.add_zero`, `Rat.zero_add`). Since
  sub-step 8, `Axioms/Numbers.lean` imports Mathlib tactics (D22), which bring
  Mathlib's structures on `ℚ`; its general lemmas then apply, and the core
  ones are needed only where we chose them (`Rat.add_comm`).
- **Alternative:** convert between the two instances explicitly.
- **Why:** this kept the definitions unchanged in both cases.

## D18. `BINARY-+` adds the number parts, with non-numbers as 0

- **Chosen:** `Builtin.binaryPlus x y` adds the (real part, imaginary part)
  pairs given by `numberParts`, which treats a non-number as 0.
- **Alternative:** follow the four branches of `axiomCompletionOfPlus`
  literally (both numbers: sum; only `x`: `x`; only `y`: `y`; neither: 0).
- **Why:** treating non-numbers as 0 and then adding gives the same result in
  all four branches (`x + 0 = x`, `0 + 0 = 0`), with a single formula. Proving
  `axiomCompletionOfPlus` (sub-step 7) checks this. The result is always in the
  one representation of D4: Lean's `Rat` sums are exact and in lowest terms, and
  imaginary parts that cancel give imaginary part 0.

## D19. The encoding of Lean rationals

- **Chosen:** `Value.ofRat q := .number q 0`, in `ACL2Model/LeanTypes/Rational.lean`, with
  the lemmas `Value.ofRat_injective`, `Value.ofRat_inj` and
  `Builtin.binaryPlus_ofRat` (`BINARY-+` on encodings is the encoding of the
  sum). The name follows `Value.ofBool`.
- **`EQUAL` on encodings:** no separate lemma. `Builtin.equal_eq_t` together
  with `Value.ofRat_inj` gives "`(EQUAL (ofRat p) (ofRat q))` is `T` exactly when
  `p = q`", which covers the plan's item. The typed theorem in part 4 goes
  through `Value.isNonNil_equal` rather than through `T`, so a corollary would
  not make it clearer.
- **Alternatives:** an encoding of all of `ℚ` through quoted numerals
  (`Term.rat`); or a name such as `encodeRat`.
- **Why:** `.number q 0` is the one representation of a rational (D4), so the
  encoding is injective by construction. `binaryPlus_ofRat` uses only
  `0 + 0 = 0`, not commutativity, so part 4 does not use Lean's commutativity
  of `+` directly.
- **Plan for part 4:** use the assignment that gives `X` and `Y` the encodings
  of arbitrary rationals `x` and `y`, not Kestrel's quoted numerals. Quoted
  negative and fractional numbers do not evaluate yet (D11), but assignments
  reach every rational. The well-formedness predicate can be "every value"
  (`fun _ => True`), since the axiom is proved for every predicate (D16).
- **Part 4, as done:** the assignment `ratAssignmentXY x y` gives Kestrel's
  variables `varX` and `varY` (`ACL2::X`, `ACL2::Y`) the values `ofRat x` and
  `ofRat y`, and every other variable `NIL`. The general lemma
  `Rat.add_comm_of_trueInModel` takes any well-formedness predicate under which
  every `Value.ofRat q` and `NIL` are well-formed; only the final theorem
  `Rat.add_comm_from_model` applies it to `fun _ => True`. Reason: for book
  theorems, truth in the model will come from soundness, which holds only for
  the real predicate of Step 2, so the typed derivation will need exactly these
  well-formedness hypotheses (see also the Step 6 note in PLAN.md).
  *Since D46:* the predicate is `WellFormed env`, and the lemma discharges
  these hypotheses itself (`wellFormed_number`, `wellFormed_nil`), so it takes
  only `env`, `world` and the truth of the axiom.
- **Where:** the typed theorems are in `LeanTypes/Rational.lean`, which therefore
  imports `Axioms/Numbers.lean`. *Alternative:* a separate file for typed
  theorems; deferred until there are more of them (Layer 3).

## D20. The arithmetic operations of sub-step 8

- **Chosen:** in `Builtin.lean`, each defined from what it means (D8), with
  non-numbers treated as 0 through `numberParts`, as in `binaryPlus` (D18):
  - `unaryMinus`: both parts negated;
  - `binaryTimes`: complex multiplication,
    `(a + b i) (c + d i) = (a c - b d) + (a d + b c) i`;
  - `unarySlash`: `(a - b i) / (a² + b²)`, and 0 when both parts are 0;
  - `fix`: the argument if it is a number, otherwise 0.
- **`(/ 0)` is an explicit case.** Lean's `Rat` division by 0 also gives 0, so
  the formula alone would give `(/ 0) = 0`. We still write the case out, so the
  definition states ACL2's rule instead of relying on a Lean convention that
  happens to agree. `axiomCompletionOfUnarySlash` checks it.
- **Alternatives:** `fix` through `numberParts` (`.number re im` from the parts)
  is equal on every value, but returning the argument is closer to the manual.
- **Name in Lean doc comments:** `UNARY- /`, with a space, as Kestrel writes
  it, since `-/` would end the comment.

## D21. The coverage table of the built-in axioms

- **Chosen:** `docs/AXIOMS.md` lists the axioms (120 at the time, 129 since D47) in Kestrel's order, with
  kind, calls, quoted symbols and strings, planned sub-step and status. The
  calls and quoted values were computed by a throwaway Lean script that
  expands each axiom and recognizes Kestrel's patterns for quoted symbols
  (`INTERN-IN-PACKAGE-OF-SYMBOL` of a string and a `PKG-WITNESS`) and quoted
  strings (`COERCE` of a list of `CODE-CHAR`s and the constant `string`). The
  script is not part of the repository.
- **Rule for the sub-step:** the plan's grouping by topic, but never earlier
  than every function called and every quoted value used allows. Four
  placements depart from the first version of the plan and are now part of
  PLAN.md; the table lists them at the end.
- **Checked on the way:** Kestrel calls `CODE-CHAR` and `COERCE` in the `ACL2`
  package, and its `commonLispSymbolNames` (973 names) leaves them out. This
  matches ACL2: `axioms.lisp` excludes `abs`, `code-char`, `coerce`, `expt`
  and `signum` from `*common-lisp-symbols-from-main-lisp-package*`.
- **Alternatives:** a table written by hand (error-prone at 120 rows); or a
  Lean file that checks the table (more machinery than a planning aid needs).

## D22. Mathlib tactics in the proofs of axioms

- **Chosen:** `Axioms/Numbers.lean` imports `Mathlib.Tactic.Ring` and
  `Mathlib.Tactic.Linarith`. Each algebraic
  axiom reduces to two identities on `ℚ` (real and imaginary parts), which
  `ring` proves; `nlinarith` proves that `a² + b² = 0` forces `a = b = 0`.
- **How the reduction works:** the lemmas `Builtin.binaryPlus_eq`,
  `Builtin.unaryMinus_eq`, `Builtin.binaryTimes_eq` and `Builtin.unarySlash_eq`
  state each operation as "the number whose parts are …", computed from
  `numberParts` of the arguments. `unarySlash_eq` is one formula for every
  value: at 0 it divides by 0, which is 0 in Lean, as the explicit case of
  `unarySlash` gives (D20).
- **Consequences:** these imports also bring Mathlib's structures on `ℚ`
  (D17). Two older proofs changed: the integer case of `axiomNatpDef` is now
  closed by `simp` alone, and some simp arguments (`Rat.add_zero`,
  `Rat.zero_add`) became unnecessary and were removed. Our build still has no
  warnings from our own files, apart from Mathlib's notice about the module
  system, which Kestrel's files get too.
- **Alternatives:** proving each identity by hand with core lemmas (long and
  fragile); or importing all of Mathlib (slower builds, no benefit now).
- **Not used:** `field_simp` left the one division step of
  `axiomInverseOfTimes` in a form it did not close; `ring` and `div_self`
  close it instead, so `Mathlib.Tactic.FieldSimp` is not imported.

## D23. Number predicates and parts (sub-step 9)

- **Chosen:** in `Builtin.lean`, each defined from what it means (D8):
  - `rationalp`: `T` for a number with imaginary part 0;
    `complexRationalp`: `T` for a number with imaginary part not 0;
  - `complex x y`: `.number` of the two arguments, each counting as 0 if it is
    not rational (helper `rationalOrZero`). By D4, `(complex x 0)` is `x` when
    `x` is rational, and 0 otherwise, with no special case in the definition;
  - `realpart`, `imagpart`: the parts from `numberParts`, so 0 for a
    non-number;
  - `numerator`, `denominator`: `Rat.num` and `Rat.den` of a rational, and 0
    and 1 for a value that is not rational. Lean's `Rat` is always in lowest
    terms with a positive denominator, so `2/4` gives 1 and 2.
- **Alternatives:** `complex` with an explicit case for imaginary part 0
  (unnecessary under D4); `numerator` and `denominator` computed with a gcd
  (unnecessary, since `Rat` is normalized).
- **Name:** `rationalOrZero` is our helper, not an ACL2 function, and is not in
  the built-in table.

## D24. Proving term axioms through ACL2 truth lemmas

- **Chosen:** `Truth.lean` has `simp` lemmas that turn "this value counts as
  true" into an ordinary statement, one per built-in function used as a
  condition: `Value.isNonNil_if`, `Value.isNonNil_not`,
  `Value.isNonNil_implies`, `Value.isNonNil_lessThan` (the lexicographic
  comparison of the parts), next to the existing `Value.isNonNil_equal`. Also
  `Value.ofBool_true`, `Value.ofBool_false`, `Value.isNonNil_t`,
  `Value.not_isNonNil_nil`, and `Value.t_ne_nil` is now a `simp` lemma.
  Part 3 added `Value.isNonNil_rationalp` and `Value.isNonNil_integerp`
  ("`v` is `.number re 0`", with `re.den = 1` for an integer), which let a
  hypothesis such as "`(INTEGERP N)` counts as true" be unpacked into the
  number it names, without a case split on every variable. A term
  axiom then becomes a statement about rationals, proved by cases on the kind
  of each value, `linarith`, or a split on signs.
- **Local tactic macros in `Axioms/Numbers.lean`:** `simp_numbers` (the `simp` set for
  the number predicates and arithmetic) and `sign_cases q` (split on `q < 0`,
  `q = 0`, `0 < q`, giving `simp` the facts that decide each comparison with 0).
  Part 3 added `simp_parts`, the same for the number parts, and sub-step 10
  added, in `Axioms/Characters.lean`, `simp_chars` and `simp_char_values` (the
  latter also unfolds `IF`, `NOT`, `EQUAL` and `<`, for axioms that compare
  values). All are
  `local`, so files that import these two do not get these tactic names;
  if a later file needs them, they move to a shared file then.
  `Axioms/Symbols.lean` (sub-step 12) has its own local macro, `simp_symbols`,
  `Axioms/Logic.lean` (sub-step 13) has `simp_logic`, and
  `Axioms/Ordinals.lean` (sub-step 15) has `simp_ordinals`.
- **`Term.let`:** Kestrel's `LET` is substitution (`Term.subst`), which is
  defined by well-founded recursion and is irreducible, so `rfl` and `decide`
  cannot compute it. `axiomCompletionOfLessThan_eq` states the axiom with its
  `LET` expanded and proves it with `simp` and the equation lemmas of
  `Term.subst`. The alternative, going through `evalTerm_subst` inside the
  proof, would mix substitution into every later step.
- **Consequences:** making `Value.t_ne_nil` a `simp` lemma left no older proof
  broken. No new Mathlib import was needed (D22): `linarith` suffices, with
  `mul_pos` and `mul_self_nonneg` for products, and `Rat.den_eq_one_iff` and
  `Rat.den_intCast` for `axiomIntegerStep`.
- **Alternatives:** unfolding `IF`, `NOT` and `IMPLIES` into nested `if`s on
  values (tried first; the goals mixed values and `if`s and were hard to
  close); or a decision procedure for the lexicographic order (more machinery
  than nine cases need).

## D25. Lowest terms come from Lean's `Rat`

- **Chosen:** `axiomLowestTerms` (a positive integer that divides both the
  numerator and the denominator of a rational is 1) is proved from the lemma
  `Rat.eq_one_of_dvd_num_den` in `Axioms/Numbers.lean`. Its proof: integers in the
  model are rationals with denominator 1, so they are Lean integers
  (`Rat.den_eq_one_iff`); the two equations then hold between integers; so
  `|n|` divides both `|num|` and `den`, hence their gcd; that gcd is 1 because
  every `Rat` is stored in lowest terms (`Rat.reduced`); and `n > 0`.
- **Why it is not a definition choice:** `numerator` and `denominator` are
  `Rat.num` and `Rat.den` (D23), so the axiom holds because of how Lean
  represents rationals, not because of anything we chose.
- **Alternative:** computing a gcd inside `numerator` and `denominator`, and
  proving the axiom from that computation (longer, and redundant with
  `Rat.reduced`).

## D26. Characters and strings, and the first recursive functions (sub-step 10)

- **Chosen:** in `Builtin.lean`, each defined from what it means (D8):
  - `atom`, `characterp`, `stringp`: by the kind of value;
  - `charCode`: the code as a number, 0 for a non-character;
  - `codeChar`: the character with that code for an integer from 0 to 255,
    and the character 0 otherwise (Kestrel's axiom 79);
  - `coerce x y`: if `y` is the symbol `COMMON-LISP::LIST` (compared directly,
    as `listSymbol`), the list of characters of a string, or `NIL` for a
    non-string; otherwise the string of the codes of
    `(MAKE-CHARACTER-LIST x)`. This is `axiomCompletionOfCoerce` read as a
    definition. A consequence that ACL2 shares: `(coerce "abc" 'STRING)` is
    `""`, since a string is an atom and `MAKE-CHARACTER-LIST` of an atom is
    `NIL`.
  - helpers `characterCodes` and `listOfCharacters` (not ACL2 functions, not in
    the built-in table) convert between lists of characters and byte lists.
- **Recursive functions:** `characterListp` and `makeCharacterList` (and the
  helpers) use **structural recursion on pairs**: `match` on the value, with
  the recursive call on the `cdr` of a `.cons`. Lean accepts this without a
  termination proof, computes it (so `#guard` works), and generates equation
  lemmas. Each defining axiom unfolds the function by one step, so it is
  proved by cases on the value, without induction. *Confirmed in part 2:*
  `axiomCharacterListpDef` and `axiomMakeCharacterListDef` are proved by
  splitting on "pair whose `car` is a character", "other pair" and "not a
  pair"; in each case `simp` unfolds both sides with Lean's equation lemmas
  and the recursive call appears on both sides unchanged. Sub-step 14 follows
  the same pattern for `len`, `acl2-count` and the others.
- **Quoted naturals in proofs:** `evalTerm_nat` (in `Evaluation.lean`, since
  it is a general fact about evaluation that sub-step 14 and typed theorems on
  ℕ will also need) states that `Term.nat n` evaluates to `n`, proved by
  induction on `n`; its last step uses `exact_mod_cast` and `omega` instead of
  `ring`, so `Evaluation.lean` needs no Mathlib tactic import. `rfl` cannot
  prove it for a number such as 256: the `#guard` checks evaluate compiled
  code, but `rfl` would have to reduce 255 additions of Lean rationals inside
  the logic, where `Rat` addition does not reduce.
- **Alternatives for recursion:** well-founded recursion on a size measure
  (needed only if a recursive call is not on a direct component, as for some
  ordinal functions later); or defining the functions on Lean lists after a
  conversion from `Value` (loses the behaviour on lists that do not end in
  `NIL`, which the axioms fix).
- **The quoted symbol `LIST`:** `coerce` compares its second argument with the
  value `.symbol COMMON-LISP::LIST`; it does not evaluate Kestrel's `symList`
  term, which needs the package functions of sub-step 12.

## D27. The package environment and well-formedness (sub-step 11)

*Points marked "Clarified" were added after the first version of this design.*

ACL2's own "Essay on Symbols and Packages" (`axioms.lisp`, next to the
`PKG-WITNESS` axioms) describes the setting this design follows: a symbol is
a pair of strings, name and package name, where the package name is not `""`;
some pairs are not symbols because of imports (there is no symbol named `CAR`
whose package name is `"ACL2"`); a package exists for every string except
`""`; and no package may import a symbol named `ACL2-PKG-WITNESS`.

Only two of the six package functions depend on the environment:
`INTERN-IN-PACKAGE-OF-SYMBOL` and `PKG-IMPORTS`. The well-formedness predicate
depends on it too.

### 1. The package environment

The environment gives, for each package name (a list of bytes, like
Kestrel's `Symbol.pack`), the list of symbols that package imports.

- **Option A: a function** `PackageEnv := List UInt8 → List Symbol`, with a
  condition requiring the 5 built-in packages to have Kestrel's imports.
  - Pro: abstract and simple to state.
  - Con: the 5 package axioms then need a hypothesis on the environment. A
    function cannot be printed or compared, so `#guard` checks need a concrete
    environment anyway.
- **Option B (chosen): a finite table of the packages declared by
  books**, with the built-in packages looked up first:
  ```lean
  structure PackageEnv where
    declared : List (List UInt8 × List Symbol)   -- (package name, imports)

  def PackageEnv.imports (env : PackageEnv) (pack : List UInt8) : List Symbol :=
    match builtinImports pack with      -- the 5 packages of Kestrel's axioms
    | some syms => syms
    | none => (env.declared.lookup pack).getD []
  ```
  `builtinImports` gives `ACL2` the 973 symbols of Kestrel's
  `commonLispSymbolsFromMainLispPackage`, and `[]` to `COMMON-LISP`, `KEYWORD`,
  `ACL2-INPUT-CHANNEL` and `ACL2-OUTPUT-CHANNEL`. Every other name gets the
  table's imports if a book declares it, and `[]` otherwise (D6 (c)).
  - Pro: the 5 built-in packages are fixed by construction, as built-in
    functions are in D11, so `axiomAcl2Package` and the other four hold for
    every environment, with no hypothesis. The table is computable, so
    `#guard` checks work. A `defpkg` adds one entry.
  - Con: a concrete representation.
- **Option C:** Kestrel's `Finmap` instead of a list of pairs. Rejected: it is
  a quotient, harder to compute with, and gains nothing here.

A single `env : PackageEnv` is passed to the evaluator (question 5). The
built-in functions, `PKG-IMPORTS`, `INTERN-IN-PACKAGE-OF-SYMBOL` and
`WellFormed env` all read `env.imports`, so one environment governs all four.

### 2. Conditions on an environment

`PackageEnv.Valid env` would be the conjunction of four conditions. Writing
`names L` for the names of the symbols in `L`:

- **V1. Imported symbols are canonical:** for every package `P` and every
  `s` in `env.imports P`, `s` is well-formed: `s.pack ≠ []` and
  `s.name ∉ names (env.imports s.pack)`.
  *Needed* so that `INTERN-IN-PACKAGE-OF-SYMBOL` and `PKG-IMPORTS` return
  well-formed values (D14). Without it, a book could import `ACL2::CAR`, which
  would make the axioms clash as in D6. V1 also implies that `s.pack ≠ P`,
  because otherwise `s.name` would be imported into its own home package.
- **V2. No two imports of a package share a name:** `names (env.imports P)`
  has no duplicates.
  *Needed* for `axiomNoDuplicatespEqPkgImports`, which requires distinct
  symbols. V2 is ACL2's stronger rule: `defpkg` rejects two imports with the
  same name. It also makes "the import named `n`" unique, which simplifies the
  intern proofs.
- **V3. No package imports a symbol named `ACL2-PKG-WITNESS`.**
  *Needed* so that `P::ACL2-PKG-WITNESS` is well-formed for every non-empty
  `P`. `axiomSymbolPackageNamePkgWitnessName` requires the witness of `P` to
  have home package `P`. ACL2 imposes the same rule (the Essay above).
- **V4. Declared package names are non-empty, distinct, and not built-in.**
  *Needed* so that lookup by package name is unambiguous and no book can
  shadow a built-in package. Built-ins are looked up first anyway, and `""`
  is never consulted for a well-formed symbol. So V4 is hygiene that matches
  ACL2, which forbids these `defpkg`s, rather than something the axioms need.

*Clarified: how `Valid` is checked.* V1–V3 quantify over every package name,
but only finitely many names have imports. `env.imports P` is the built-in
list when `P` is one of the 5 built-in names, the row's list when `P` is
declared, and `[]` otherwise, and `[]` satisfies V1–V3 trivially. So `Valid`
reduces to:

- **the built-in part:** V1–V3 for the 5 built-in packages. These lists do not
  depend on the table, except that V1 looks up the home package of each
  imported symbol, which is `COMMON-LISP`, itself built in. This part is proved
  **once**, in sub-step 12, and reused for every book environment;
- **the declared part:** V1–V3 for each row of the table, and V4 for its
  names. For a book this is a small finite check by `decide`.

A lemma in sub-step 12 states this reduction, so `Valid env` follows from the
built-in theorem and a check of the rows.

**The 5 built-in packages satisfy them,** and this does not depend on the
table:

- **V1.** The `ACL2` package imports `COMMON-LISP` symbols, and `COMMON-LISP`
  imports nothing, so each imported symbol is canonical. The other four
  packages import nothing.
- **V3.** `ACL2-PKG-WITNESS` is not among the 973 names (checked by script).
- **V2.** The 973 names are distinct (checked by script: 973 names, 973
  distinct). *Proof risk for sub-step 12:* proving this distinctness in the
  kernel compares about 470,000 pairs of byte lists. Kestrel already notes that
  per-name proofs over this list are too slow. A timing test of
  `decide +kernel` on `List.Nodup` did not finish in more than 30 minutes and
  was stopped. `native_decide` is excluded, because it adds an axiom.

  *Clarified: the route.* Inside the proof, compute a sorted copy with
  `List.mergeSort`, check by `decide` that adjacent names are strictly
  increasing (about 970 comparisons, after the sort's own 10,000 or so), and
  transfer "no duplicates" back through the library theorem that `mergeSort`
  gives a permutation. The permutation itself is not checked by computation.
  The sorted copy exists only in the proof: `PKG-IMPORTS` keeps Kestrel's
  original order, because `axiomAcl2Package` compares the actual list.

### 3. Books and `defpkg`

Kestrel's logic has no `defpkg`. In ACL2, `(defpkg "P" imports)` adds a fact
equivalent to `(EQUAL (PKG-IMPORTS "P") 'imports)`.

- **Chosen:** a book's packages enter as formulas in its context `Φ`, one
  term formula `(EQUAL (PKG-IMPORTS "P") '(…)) ≠ NIL` per `defpkg` (of the
  book and of the books it includes), like the defining equations of its
  functions (D11). The environment is a parameter, and for a given book we
  choose the environment whose table lists exactly those `defpkg`s.
- **Step 3 (soundness)** is stated for every valid environment and every
  dictionary that preserves well-formedness: if `IsTheorem Φ φ` and every
  formula of `Φ` is true in the model for `env`, then `φ` is too. The built-in
  axioms must hold for every valid environment. That is exactly what sub-step
  12 proves, so soundness never needs to know about books.
- *Clarified: book functions.* `Valid env` does not stop a book function from
  returning a non-canonical symbol such as `ACL2::CAR`. So soundness takes, as
  a hypothesis, that the world preserves `WellFormed env`. Sub-step
  12 proves preservation for the built-ins and for the `NIL` default, and
  combines it with that hypothesis to get preservation for the whole
  evaluator (D14). Step 4 proves the hypothesis for each book's functions.
- *Clarified: environments of books.* A book's environment is built from its
  ACL2 world: for each `defpkg`, the exact, ordered import list of its
  `PKG-IMPORTS` equation. This includes packages declared before
  certification (the portcullis), when there are any. Truth does not carry
  over automatically from a smaller environment to a larger one: adding a
  package changes `PKG-IMPORTS` and can change which symbols are canonical.
  When theorems from different books are combined, soundness is applied again
  in the larger environment. The Layer 0 claim `IsTheorem Φ φ` does not depend
  on the environment, so nothing is lost.
- **Step 4 (a book)** then:
  - builds the book's table;
  - checks `Valid` by `decide`, which is cheap for small import lists;
  - discharges each `defpkg` formula of `Φ` with one general lemma: "if the
    table declares `P` with imports `L`, then `(PKG-IMPORTS "P")` evaluates to
    the quoted `L`". The lemma uses V1 and the quoted-symbol lemma.

  The first import (M6) uses no `defpkg`, so its table is empty.
- **Alternative:** turn `defpkg` into an extension principle on `IsTheorem`.
  Rejected, because it would change Kestrel's proof system.

### 4. The well-formedness predicate

```lean
def WellFormed (env : PackageEnv) : Value → Prop
  | .symbol s   => s.pack ≠ [] ∧ s.name ∉ (env.imports s.pack).map Symbol.name
  | .cons x y   => WellFormed env x ∧ WellFormed env y
  | _           => True      -- numbers, characters, strings
```

The predicate would be computed by a `Bool` function, so that `#guard` and
`decide` work, and stated as a `Prop`.

**Not too strict.** These values are well-formed for every environment, with
no need for `Valid`:

- `T`, `NIL`, `STRING`, `LIST`, and every `COMMON-LISP` symbol, because
  `COMMON-LISP` imports nothing;
- `ACL2::ACL2-PKG-WITNESS`, by the built-in check for V3;
- every number, character and string.

Under `Valid`, `P::ACL2-PKG-WITNESS` is well-formed for every non-empty `P`
(V3). Every canonical symbol (non-empty home package, name not imported) is
accepted, because that is the definition.

**Not too loose.**

- `ACL2::CAR` is rejected for every environment, because `CAR` is among the
  names `ACL2` imports.
- Every accepted symbol is a real ACL2 symbol in the sense of the Essay:
  exactly the pairs of a name and a non-empty package that the imports do not
  exclude.
- The model's symbols therefore match ACL2's one for one, which keeps D3's
  "one well-formed representation per ACL2 object".

**Non-vacuity lemma (sub-step 12):** the assignment that gives every variable
`NIL` is well-formed, so `TrueInModel (WellFormed env) …` is never true just
because no assignment qualifies.

With symbols given by their names only, `ACL2::CAR` and `COMMON-LISP::CAR`
could not be told apart, nor packages compared. We keep packages (D6) and
exclude non-canonical pairs with this predicate.

### 5. How the evaluator receives the environment

The package functions are built-ins and must stay fixed (D11): a world
must not be able to change `INTERN-IN-PACKAGE-OF-SYMBOL`.

- **Option (a), chosen:** add `env : PackageEnv` as a parameter next to
  `world`:
  - `applyFunction env world f args` looks up `Builtin.dictionary env f n`
    first, as now;
  - `evalTerm env world a t`, `Holds env world a φ`;
  - `TrueInModel wellFormed env world φ`.

  `wellFormed` stays a general parameter (D14); the real model is
  `TrueInModel (WellFormed env) env world φ`.
- **Option (b):** bundle `env` and `world` into one structure. This needs
  about as many edits, and mixes two roles: the environment is used *by* the
  built-ins, while the dictionary comes *after* them.
- **Option (c):** supply the two environment-dependent functions through
  `world`. Rejected: it breaks D11, and every theorem would need a hypothesis
  that `world` interprets them correctly.

**Estimated change for option (a).** The name `world` occurs about 300
times: about 100 in `Evaluation.lean`, 25 in `Truth.lean`, 170 in the axiom
proofs (now `Axioms/Numbers.lean` and `Axioms/Characters.lean`, and
`axiomCarCons` in `Axioms/Logic.lean`) and 4 in `LeanTypes/Rational.lean`.
Almost all edits are mechanical:

- `evalTerm world a` becomes `evalTerm env world a`;
- every theorem gains a binder `(env : PackageEnv)`, often through the
  existing `variable` lines.

No built-in used so far reads `env`, so the proof bodies should not change.
The `rfl` lemmas stay `rfl`. The only other edits are explicit applications
whose arguments shift, such as `evalTerm_nat world a 256`.

**Yes, every existing theorem simply becomes "for every environment".** None
of them needs `Valid`, because the functions of sub-steps 1–10 ignore the
environment.

### 6. The six package functions

| Function | Definition | Uses `env` |
|---|---|---|
| `SYMBOLP x` | `T` for a symbol, else `NIL` | no |
| `SYMBOL-NAME x` | the name as a string; `""` for a non-symbol | no |
| `SYMBOL-PACKAGE-NAME x` | the home package as a string; `""` for a non-symbol | no |
| `PKG-WITNESS p` | `p::ACL2-PKG-WITNESS` if `p` is a non-empty string, else `ACL2::ACL2-PKG-WITNESS` | no |
| `PKG-IMPORTS p` | the list of `env.imports p` if `p` is a string, else `NIL` | yes |
| `INTERN-IN-PACKAGE-OF-SYMBOL x y` | if `x` is a string `n` and `y` a symbol with home package `P`: the first import of `P` named `n` if there is one, else `P::n`; otherwise `NIL` | yes |

**Informal check of Kestrel's axioms,** for well-formed values and a valid
environment. Throughout, a symbol with home package `P` has package name `P`.

- **Witness axioms (46, 47, 83).** The name is always `ACL2-PKG-WITNESS`. The
  package is `p` when `p` is a non-empty string, and `"ACL2"` otherwise. The
  result is a symbol, and V3 makes it well-formed.
- **Types (50, 51).** The name and package name are always strings. Intern
  always returns a symbol for a string and a symbol, and `NIL` (a symbol)
  otherwise.
- **The two axioms that clash on `ACL2::CAR` (D6):**
  - *`axiomInternInPackageOfSymbolSymbolName` (62).* Let `x = P::n` be
    well-formed and `y` have package `P`. Since `n` is not imported into `P`,
    interning `n` in `P` gives `P::n = x`. ✓
  - *`axiomInternInPackageOfSymbolIsIdentity`.* If `n` is imported into `P`,
    intern returns the first import named `n`. That is exactly the `CAR` of
    `(MEMBER-SYMBOL-NAME n (PKG-IMPORTS P))`. ✓
  - For the non-canonical `ACL2::CAR`, the first axiom would require
    `ACL2::CAR`, while the second gives `COMMON-LISP::CAR`. Excluding
    `ACL2::CAR` from well-formed values removes the clash. Both axioms
    quantify only over well-formed assignments, and every value computed from
    them is well-formed.
- **Intern results.**
  - *`axiomSymbolNameInternInPackageOfSymbol` (63).* The result's name is
    `n` in both branches. ✓
  - *`axiomSymbolPackageNameInternInPackageOfSymbol`.* If `n` is not
    imported, the result is `P::n`, with package `P`. ✓
- **Package imports.**
  - *The 5 package axioms.* They hold by construction (Option B), given the
    quoted-symbol lemma for the 973 quoted symbols.
  - *`axiomSymbolListpPkgImports`.* `PKG-IMPORTS` always gives a list of
    symbols. ✓
  - *`axiomNoDuplicatespEqPkgImports`.* V2 gives distinct names, hence
    distinct symbols. ✓
  - *`axiomCompletionOfPkgImports`.* `NIL` for a non-string. ✓
- **Completions (74, 77, 78).** These follow directly from the definitions.
  ✓
- **Quoted symbols (48, 49 and every `Term.symbol s`).**
  - `Term.symbol s` is `(INTERN-IN-PACKAGE-OF-SYMBOL "name" (PKG-WITNESS
    "pack"))`.
  - For a well-formed `s`, the witness has package `s.pack`, which is
    non-empty, and `s.name` is not imported into it. So the result is `s`.
  - This gives `constNil = symNil` and `constString = symString` (D13).

### 7. What sub-step 12 will have to prove

1. **The definitions,** as in this proposal (part 2 of sub-step 11), and the
   `#guard` checks.
2. **Facts about the built-in packages:** V1–V4 hold for the built-in part of
   every environment. These include the distinctness of the 973 names (see the
   proof risk under question 2).
3. **Non-vacuity:**
   - `T`, `NIL`, every `COMMON-LISP` symbol, `ACL2::ACL2-PKG-WITNESS`, and
     every number, character and string are well-formed;
   - under `Valid`, every `P::ACL2-PKG-WITNESS` with `P` non-empty is
     well-formed;
   - the all-`NIL` assignment is well-formed;
   - `ACL2::CAR` is not well-formed.
4. **Preservation (D14):** under `Valid env`, the four constants are
   well-formed, and `Builtin.dictionary env` preserves `WellFormed env`. That
   is one lemma per built-in function, all easy except
   `INTERN-IN-PACKAGE-OF-SYMBOL` and `PKG-IMPORTS`, which need V1.
   This discharges the hypotheses of `trueInModel_subst` for the real
   model.
5. **Quoted values, as general lemmas in the style of `evalTerm_nat`:**
   - *Clarified:* `Term.string codes` evaluates to `.string codes`, and
     `Term.list ts` evaluates to the list of the values of `ts`;
   - the quoted-symbol lemma: `Term.symbol s` evaluates to `.symbol s` when
     `s` is well-formed;
   - a corollary for quoted lists of symbols.

   *Risk (clarified):* `axiomAcl2Package` compares `(PKG-IMPORTS "ACL2")`
   with a quoted list of 973 symbols, each built from quoted strings,
   characters and numbers. Evaluating that term by computation (`rfl` or
   `decide`) would be far too slow, as the quoted 256 already was in sub-step
   10. The proof must go through these general lemmas, by rewriting, and
   never compute the quoted list.
6. **The 30 axioms of sub-step 12** in `docs/AXIOMS.md`, each stated for
   every `env` with `Valid env`, for `WellFormed env`, and for every `world`.
   This differs from D16's "every `wellFormed`" form, because these axioms are
   false for non-canonical symbols.
7. **The `defpkg` lemma** of question 3 can wait for Step 4.

### Implementation (part 2)

- **`ACL2Model/Packages.lean`** (new):
  - `asciiBytes`, `witnessName`;
  - `builtinPackages`, the 5 built-in packages;
  - `PackageEnv` (the table `declared`), `PackageEnv.empty`,
    `PackageEnv.imports`, `PackageEnv.importNames`;
  - `PackageEnv.Canonical`, `WellFormed`;
  - `PackageEnv.ImportsOk` (V1–V3 for one list of imports) and
    `PackageEnv.Valid` (V1–V3 for every package name, plus V4).
- **`WellFormed` is a `Prop` with a `Decidable` instance,** instead of the
  `Bool` function plus `Prop` that question 4 mentioned. Its equations unfold
  directly to `∧` and `≠` in proofs, and `#guard` and `decide` still compute
  it. The same holds for `Canonical` and `ImportsOk`.
- **`Valid` is not decidable as stated,** because V1–V3 quantify over every
  package name. The reduction to the built-in packages and the declared rows
  (question 2) is the lemma that will make it checkable (sub-step 12).
  `ImportsOk` is decidable, and the `#guard` checks compute it for the
  built-in packages and for a sample table.
- **The evaluator** follows option (a):
  - `Builtin.table env` and `Builtin.dictionary env`;
  - `applyFunction env world`, `evalTerm env world`, `evalTerms env world`;
  - `Holds env world`, `TrueInModel wellFormed env world`,
    `PreservesWellFormed wellFormed env world`, `substAssignment env world`.

  The table ignores `env` until sub-step 12 adds the two functions that read
  it.
- **What changed in existing code:**
  - The edits were mechanical: an `env` argument after each of these names, and
    `(env : PackageEnv)` before each `(world : Dictionary)` binder.
  - Signatures longer than 100 characters were wrapped.
  - The `#guard` checks in `Evaluation.lean` now pass `.empty`.
  - `Rat.add_comm_from_model` passes `.empty` and one more `_` to
    `trueInModel_axiomCommutativityOfPlus`.
  - No proof body changed: every `rfl` lemma and every axiom proof builds as
    before.
- **Timing of the distinctness route** (question 2):
  - The route as planned gets stuck. `decide +kernel` cannot reduce
    `List.mergeSort`, because it is defined by well-founded recursion, which
    the kernel does not unfold (as with `Term.subst`, D24).
  - A merge sort written by structural recursion (with fuel), followed by the
    adjacent-names check, is proved by `decide +kernel` in about 12 seconds.
  - Sub-step 12 therefore uses that sort and proves once, by induction, that
    it gives a permutation, in place of the library theorem about
    `List.mergeSort`. The sort still exists only in the proof.

## D28. Symbol, package and list functions (sub-step 12)

- **Chosen:** the six functions of D27, question 6:
  - `symbolp` returns `T` for a symbol and `NIL` otherwise;
  - `symbolName` and `symbolPackageName` return `""` for a non-symbol;
  - `pkgWitness` returns `p::ACL2-PKG-WITNESS` for a non-empty string `p`,
    and `ACL2::ACL2-PKG-WITNESS` otherwise;
  - `pkgImports env` returns the list of `env.imports p`, in order, for a
    string `p`, and `NIL` otherwise;
  - `internInPackageOfSymbol env` returns the first import of the home
    package with that name, or `P::name`, and `NIL` unless its arguments are
    a string and a symbol.

  Only the last two take `env`. `Builtin.table env` passes it to them, so they
  are still looked up before the world (D11).
- **The four list functions,** `memberSymbolName`, `symbolListp`, `memberEqual`
  and `noDuplicatespEqual`, are recursive in the style of D26: structural
  recursion on pairs, one case per branch of Kestrel's defining axiom.
  `noDuplicatespEqual` tests `memberEqual` as its axiom does. The others are
  written from what they mean (D8). `memberSymbolName` and `memberEqual`
  return the tail of the list starting at the match.
- **Symbols and arities** follow Kestrel's `call…` abbreviations. The packages
  are `COMMON-LISP` for `SYMBOLP` and `SYMBOL-NAME`, and `ACL2` for the other
  eight, including `INTERN-IN-PACKAGE-OF-SYMBOL` and `SYMBOL-PACKAGE-NAME`.
  The `rfl` proofs of the 10 `evalTerm_call…` lemmas check this.

## D29. Foundations of well-formedness (sub-step 12, part 2)

- **Files:**
  - `PackageFacts.lean` holds the facts about the built-in packages and the
    check behind `Valid`;
  - `WellFormedness.lean` holds non-vacuity and preservation.

  Both are separate from the axiom proofs (`Axioms/`), so the slow distinctness proof is
  built once and not again when the axiom proofs change.
- **The check behind `Valid`:** `PackageEnv.DeclaredOk env` is decidable. It
  requires V1–V3 for each declared row, and V4 for the declared names.
  `PackageEnv.valid_of_declaredOk` proves that it implies `Valid`, through
  `PackageEnv.importsOk_builtin`, which states V1–V3 for the 5 built-in
  packages in every environment. A name that is neither built-in nor declared
  imports nothing, so V1–V3 hold for it trivially. `PackageEnv.empty_valid`
  follows by `decide`, so valid environments exist.
  `PackageEnv.demo_valid` checks a sample environment that declares `DEMO`,
  importing `ACL2::FOO`. Its `decide` exceeds Lean's default recursion limit
  and passes with `set_option maxRecDepth 4096 in`, scoped to the
  declaration. Book environments (Step 4) may need the same scoped option for
  this check.
- **The 973 distinct names (`commonLispNames_nodup`):**
  - The proof sorts a copy of the names with a merge sort written by
    structural recursion with fuel (`Bytes.sort`).
  - It proves once, by induction, that the sort gives a permutation
    (`Bytes.sort_perm`), and that an increasing list has no duplicates
    (`Bytes.nodup_of_increasing`, through the irreflexivity and transitivity
    of the byte order `Bytes.lt`).
  - The sorted copy is checked to be increasing by `decide +kernel`. With
    too little fuel the result would still be a permutation, just not sorted,
    and the check would fail, so the fuel needs no proof.
  - Compiling `PackageFacts.lean` takes about 21 seconds: about 13 for the
    distinctness check and about 8 for V3 on the 973 names.
- **Non-vacuity:** these are well-formed in every environment:
  - `T`, `NIL`, every `COMMON-LISP` symbol (`wellFormed_lispSym`);
  - the `ACL2` witness symbol;
  - all numbers, characters and strings;
  - the four constants (`wellFormed_evalConst`);
  - the all-`NIL` assignment.

  Under `Valid`, the witness of every non-empty package is well-formed.
  `not_wellFormed_acl2Car` shows that `ACL2::CAR` is rejected.
- **Preservation:** `DictionaryPreserves` states that a dictionary's meanings
  give well-formed results on well-formed arguments of the right number.
  - `Builtin.dictionary_preserves` covers all 42 built-ins under `Valid`, one
    case per table entry, through `argsPreserve_unary`, `argsPreserve_binary`
    and `argsPreserve_ternary`.
  - Only `PKG-WITNESS` (V3), `PKG-IMPORTS` (V1) and
    `INTERN-IN-PACKAGE-OF-SYMBOL` (V1, and a non-empty home package for a new
    symbol) need `Valid`. `IF`, `CONS`, `CAR`, `CDR`, `MEMBER-EQUAL` and
    `MEMBER-SYMBOL-NAME` need well-formed arguments. Every other built-in gives
    a well-formed result whatever its arguments.
  - `preservesWellFormed` combines this with the hypothesis on the world
     (D27, question 3) and the `NIL` default.
  - `evalTerm_wellFormedIn` then discharges the contract of D14 for the real
    model.

## D30. Quoted values (sub-step 12, part 3)

- **Chosen:** a new file `Quoted.lean` with one lemma per kind of quoted value,
  each for every environment, dictionary and assignment:
  - `evalTerm_char`: `Term.char c` evaluates to `.character c`;
  - `evalTerm_list`: `Term.list ts` evaluates to `Value.ofList` of the values
    of `ts`;
  - `evalTerm_string`: `Term.string codes` evaluates to `.string codes`;
  - `evalTerm_symbol`: `Term.symbol sym` evaluates to `.symbol sym` when `sym`
    is canonical.

  `Value.ofList` is the ACL2 list of a Lean list of values, and
  `Builtin.listOfCharacters` and `Builtin.listOfSymbols` are rewritten to it.
- **The quoted-symbol lemma needs only `env.Canonical sym`, not `Valid env`.**
  The witness of the non-empty package `sym.pack` is in that package, and
  `sym.name` is not imported into it, so interning finds `sym` itself.
- **Corollaries:**
  - `T`, `NIL`, `STRING` and `LIST` evaluate as expected in every
    environment;
  - the constants `nil` and `string` have the same values as the quoted
    `NIL` and `STRING` (D13);
  - `evalTerm_list_symbols` covers a quoted list of canonical symbols.
    `evalTerm_commonLispSymbols` applies it to the 973 symbols of
    `axiomAcl2Package`, whose term matches it exactly (checked by `rfl`).
    These rewrite the list in one step, never computing it, and the file
    compiles in a few seconds.
- **Alternative:** evaluating quoted values by `rfl` or `decide`. Rejected:
  already the quoted 256 could not be computed (D26), let alone 973 quoted
  symbols.

## D31. The first 15 axioms of sub-step 12 (part 4)

- **Statement:** each theorem takes `(env : PackageEnv) (hValid : env.Valid)
  (world : Dictionary)` and proves `TrueInModel (WellFormed env) env world …`.
  - Lean adds a section `variable` to a theorem only when the theorem uses it.
    So the file uses `include` to make `Valid env` part of every statement.
  - The linter for included but unused section variables is turned off in
    this file, with a comment saying why.
- **The four list definitions** follow D26: a case split on the list (a pair
  with a matching first element, another pair, or not a pair), and no
  induction. The test on the first element is split with `by_cases` before
  `simp`. Splitting after `simp` failed for `MEMBER-SYMBOL-NAME`, because the
  decidability instance no longer matched the rewritten condition.
- **The four `COERCE` axioms** use the quoted `LIST` from part 3 and three
  lemmas about characters:
  - `makeCharacterList_idem`: `MAKE-CHARACTER-LIST` twice is once;
  - `listOfCharacters_characterCodes`: a character list made into a string
    and back is unchanged;
  - `characterListp_listOfCharacters`.
- **The witness axioms and the completions** follow from the definitions by a
  case split on the argument. The quoted strings `""`, `"ACL2"` and
  `"ACL2-PKG-WITNESS"` are rewritten with `evalTerm_string`, never computed.
- **Local macro:** `simp_symbols`, the simp set for these functions (D24).

## D32. The last 15 axioms of sub-step 12 (part 5)

- **Statement:** as in D31, for every `env` with `Valid env`, for
  `WellFormed env`, and for every `world`, in `ACL2Model/Axioms/Symbols.lean`.
- **Which hypotheses are really used:**
  - `axiomNoDuplicatespEqPkgImports` uses `Valid env`: V2 says the names a
    package imports are distinct. Without it, a declared package could
    import the same symbol twice.
  - `axiomInternInPackageOfSymbolSymbolName` uses `WellFormed env` of the
    value of `X` (see below).
  - The other 13 hold for every environment and every predicate. The five
    package axioms hold in every environment because the built-in packages
    are looked up before the declared ones (D27).
- **The `ACL2::CAR` clash (D6).** On `X = ACL2::CAR` and `Y = ACL2::FOO`,
  axiom 62 (`axiomInternInPackageOfSymbolSymbolName`) says interning `"CAR"`
  in `ACL2` gives `ACL2::CAR`, while `axiomInternInPackageOfSymbolIsIdentity`
  says it gives `COMMON-LISP::CAR`, the imported symbol. In the model:
  - `IsIdentity` holds for every value. Interning returns the first import
    with the name, and `MEMBER-SYMBOL-NAME` on the imports finds the same
    one. No hypothesis is needed.
  - Axiom 62 holds because `X` is well-formed:
    - when `Y` is a symbol in the package of `X`, the name of `X` is not
      imported there (canonicity), so interning finds `X` itself
      (`internInPackageOfSymbol_canonical`, part 3);
    - when `Y` is not a symbol, its package name is `""`, so the hypothesis
      says the package of `X` is `""`, which well-formedness excludes.

    `ACL2::CAR` is not well-formed, so no assignment can give it to `X`.
- **Helper lemmas** relate the ACL2 list functions on
  `Builtin.listOfSymbols` (the result of `PKG-IMPORTS`) to the `List.find?`
  search inside `INTERN-IN-PACKAGE-OF-SYMBOL`:
  - `MEMBER-SYMBOL-NAME` is `NIL` when the search finds nothing, and
    otherwise a list starting with the symbol found;
  - interning gives the package's own symbol or the symbol found;
  - `SYMBOL-LISTP` of a list of symbols is `T`, and so is
    `NO-DUPLICATESP-EQUAL` when the names are distinct.

  The proofs of the intern axioms split on the result of that search.
- **`axiomAcl2Package`** is proved by rewriting both sides to the same list:
  the left with `PackageEnv.imports_acl2` and `listOfSymbols_eq`, the right
  with `evalTerm_commonLispSymbols` (D30). The list of 973 symbols is never
  computed; the file still checks in a few seconds.
- **`evalTerm_stringAscii`:** a quoted ASCII string evaluates to the string of
  its `asciiBytes`, which is how the package names appear in `PackageEnv`.
- **No new macro.**

## D33. The recursive-function pilot (sub-step 12a)

The audit trail and the reasoning are in `PILOT.md`.

- **Functions:** `zp` and `make-list-ac`, from ACL2's `axioms.lisp` at
  commit `eb75fbad`. Both are `ACL2::` symbols, with arities 1 and 3.
- **Form of a definition in Kestrel's logic:** `.eq (call f formals) body`,
  the form of Kestrel's `axiomNatpDef`. The body is the ACL2-translated
  body, mapped term by term to Kestrel's syntax. A quoted number other than
  0 and 1 becomes `Term.int`/`Term.rat`, as in Kestrel's own axioms, so
  `'-1` becomes `(UNARY-- 1)`.
  - Alternative: a term axiom `(EQUAL …) ≠ NIL`, which is equivalent in the
    model (D15).
- **Lean meanings of book functions are transcribed from the translated
  body,** with `IF` as Lean's lazy `if c = .nil then … else …`. This
  differs from D8, which applies to built-ins:
  - for a book function, the definition is the specification, and
    transcription is what an importer would do;
  - the proof of the exact formula checks the transcription.
- **Termination is proved in Lean,** with an explicit measure derived from
  ACL2's (`acl2-count`, restricted to where the recursion happens).
  - It is not taken from ACL2's measure proof through soundness. That would
    make the Lean meaning depend on a Layer 0 axiom, and it would need
    `acl2-count` and the ordinal functions first.
  - For functions from ACL2's own sources, a standard build skips that
    proof anyway.
- **Pilot dictionary:** `pilotWorld`, with `ZP`/1 and `MAKE-LIST-AC`/3.
- **Two separate checks behind each extracted formula** (PILOT.md, section 7):
  1. ACL2's stored body (`(body 'f nil (w state))`) matches the recorded
     translation. *Done in Step 4,* with ACL2 8.7.
  2. Lean proves that the quoting rule gives each constant its intended
     value (`evalTerm_int`, `evalTerm_rat`, `evalTerm_complex`).

  Check 2 cannot catch a misread value; only check 1 can.
- **Implementation (part 2):** `ACL2Examples/Pilot.lean`, in the namespace
  `ACL2.Model.Pilot`; findings in PILOT.md, section 8.
  - `makeListAc` uses well-founded recursion with
    `termination_by natMeasure n`. Proofs unfold it with its equation lemma
    and use the induction principle Lean generates for it (`makeListAc.induct`).
  - The three quoted-number lemmas were added to `Quoted.lean`. No other
    existing model file changed.
  - **Proof note:** core Lean's `grind` closes field arithmetic on `Rat`
    (such as `p · (q / (q · q)) = p / q`) without importing Mathlib's
    tactics. So `Quoted.lean` and `Pilot.lean` need no new imports (compare
    D22). Core's `Rat.num_divInt_den` and `Rat.divInt_eq_div` replace
    Mathlib's `Rat.num_div_den`.

## D34. `IFF` and `BOOLEANP` (sub-step 13, part 1)

- **Definitions** (D8, from what they mean, not copied from the axioms):
  - `iff p q`: `T` if both arguments are `NIL` or both are not, otherwise
    `NIL` (`Value.ofBool ((p = .nil) ↔ (q = .nil))`);
  - `booleanp x`: `T` if `x` is exactly the symbol `COMMON-LISP::T` or
    `COMMON-LISP::NIL`, otherwise `NIL`.
- **Symbols:** `ACL2::IFF` with 2 arguments and `ACL2::BOOLEANP` with 1,
  as in Kestrel's `callIff` and `callBooleanp`.
- **Where:** the two entries are appended at the end of the built-in
  table. Then the existing cases of `Builtin.table_preserves` stay in place,
  and only two cases are added. Both functions always return `T` or `NIL`,
  so they preserve well-formedness by `wellFormed_ofBool`.
- **`BOOLEANP` compares the exact symbol, package included.** `ACL2::T` is
  not `T`, so `BOOLEANP` of it is `NIL`. `ACL2::T` is not well-formed (`T`
  is imported into `ACL2`), so this case cannot arise under a well-formed
  assignment. The checks include it to show the comparison.
- **No existing definition changed.**

## D35. The axioms of logic, types and pairs (sub-step 13, part 2)

- **Where:** `ACL2Model/Axioms/Logic.lean`, which imports `Truth.lean`,
  `Quoted.lean` and `WellFormedness.lean`, like `Axioms/Symbols.lean` (D31).
- **Statement:** as in D16 and D31, for every `env` with `Valid env`, for
  `WellFormed env`, and for every `world`. The 11 formula axioms are stated
  as Kestrel's formulas themselves, and the 7 term axioms as `t ≠ NIL`.
- **No proof uses `Valid env` or well-formedness.** All 18 would hold for
  every environment, every predicate and every dictionary; they are stated
  uniformly. The reason: these axioms only mention functions whose meaning
  does not depend on the package environment, and none of them is false on
  a non-canonical symbol.
- **Equality:** `axiomReflexivity` and `axiomEqualityForEqual` hold because
  `=` in a Kestrel formula is Lean's equality on `Value` (D3, D15). They are
  reflexivity and transitivity of that equality.
- **Quoted `T`:** evaluated with `evalTerm_symT` from `Quoted.lean`, never
  computed.
- **Proof approach:**
  - definition axioms (`NOT`, `IMPLIES`, `IFF`, `BOOLEANP`): split on
    whether each argument is `NIL` (or `T`), then unfold;
  - type and pair axioms: split on the kind of the value of `X`, then the
    local macro `simp_logic` unfolds the recognizers.
- **Helper lemmas:** `Builtin.booleanp_ofBool`, `booleanp_t`, `booleanp_nil`
  and `booleanp_lessThan` (`BOOLEANP` of a `T`-or-`NIL` result is `T`). For
  the `axiomBooleanp…` axioms (one axiom, `axiomBooleanValuedFunctions`, before
  D47), `simp_logic` does not unfold `BOOLEANP`, so
  that these lemmas apply before `<` is unfolded.
- **No definition changed.**

## D36. `POSP`, `LEN`, `LENGTH`, `INTEGER-ABS` and `ACL2-COUNT` (sub-step 14, part 1)

- **Definitions** (D8, from what they mean, not copied from the axioms):
  - `posp x`: `T` for a positive integer, otherwise `NIL`;
  - `len x`: the number of pairs along the `CDR`s of `x`, so the final `CDR`
    is not counted, whatever it is;
  - `length x`: the number of characters of a string, and `len x` for any
    other value;
  - `integerAbs x`: the absolute value of an integer, and 0 for any other
    value (including fractions and complex numbers);
  - `acl2Count x`: one more than the counts of the two parts of a pair; for
    a rational, its absolute value if it is an integer, and otherwise the
    absolute value of its numerator plus its denominator; one more than the
    counts of the two parts of a complex number; the number of characters of
    a string; and 0 for characters and symbols.
- **Symbols:** `COMMON-LISP::LENGTH`, and `ACL2::` for `POSP`, `LEN`,
  `INTEGER-ABS` and `ACL2-COUNT`, as in Kestrel's `call…` abbreviations. The
  five entries are appended at the end of the built-in table (D34).
- **A natural number inside, a value outside.** `LEN` and `ACL2-COUNT` are
  defined through `lenNat` and `acl2CountNat : Value → Nat`, and return
  `.number n 0`. The counts are then natural numbers by construction, which
  is what the termination lemmas of part 3 need, and `axiomAcl2CountType`
  follows directly.
- **Recursion is structural on pairs (D26).** For a complex number, the
  axiom calls `ACL2-COUNT` on its real and imaginary parts. Those are new
  values, not parts of the argument, so structural recursion cannot make
  that call. Both parts are rationals, whose count is `rationalCount`, so the
  complex case is computed directly as
  `1 + rationalCount re + rationalCount im`. Part 2 proves that this agrees
  with the axiom's recursive form.
  - *Alternative:* well-founded recursion with a measure that ranks numbers
    below pairs. Rejected: the kernel cannot unfold it (as for `Term.subst`,
    D24), so proofs would need equation lemmas everywhere, for no gain.
- **Lowest terms come from Lean's `Rat`** (D25): `rationalCount` uses
  `q.num` and `q.den` directly.
- **No existing definition changed.**

## D37. The axioms of lengths and counts (sub-step 14, part 2)

- **Where:** `ACL2Model/Axioms/Counts.lean`, which imports `Truth.lean`,
  `Quoted.lean` and `WellFormedness.lean`, like `Axioms/Logic.lean` (D35).
- **Statement:** as in D16, D31 and D35. The five definition axioms are
  formulas; `axiomAcl2CountType` is a term, stated as `t ≠ NIL`.
- **No proof uses `Valid env` or well-formedness.** None of these functions
  reads the package environment, and none of the axioms is false on a
  non-canonical symbol.
- **The quoted `LIST`** in `axiomLengthDef` is evaluated with
  `evalTerm_symList` from `Quoted.lean`, never computed.
- **How the direct count matches `axiomAcl2CountDef`.** The axiom tests, in
  order, `CONSP`, `RATIONALP`, `INTEGERP`, `COMPLEX-RATIONALP`, `STRINGP`.
  The proof splits on the kind of value and, for a number, on whether its
  imaginary part is 0 and whether its denominator is 1. In each case exactly
  one branch of the nested `IF`s is taken:
  - a pair: `1 + count(car) + count(cdr)`, the same recursive call as
    `acl2CountNat`; only the grouping of the additions differs;
  - an integer (`im = 0`, `den = 1`): `INTEGER-ABS` of `re`. Since `re` is
    its own numerator (`Rat.eq_num_of_den_eq_one`), this is `|num re|`,
    which is `rationalCount re` (`Rat.natAbs_cast`);
  - another rational (`im = 0`, `den ≠ 1`): `INTEGER-ABS` of
    `(NUMERATOR x)`, which is the integer `num re`, plus `(DENOMINATOR x)`,
    which is `den re`. This is `|num re| + den re`, again `rationalCount re`.
    Lowest terms come from Lean's `Rat` (D25), so the numerator and
    denominator the axiom uses are the ones `rationalCount` uses;
  - a complex number (`im ≠ 0`): `1 + count(realpart) + count(imagpart)`.
    `REALPART` and `IMAGPART` give the rationals `re` and `im`, whose counts
    are `rationalCount re` and `rationalCount im` by the rational cases
    above (unfolding `acl2CountNat` on `.number re 0` gives exactly that).
    So the recursive call of the axiom and the direct computation agree;
  - a string: `LENGTH`, its number of characters;
  - a character or a symbol: 0.
- **Helper lemmas:** `Rat.eq_num_of_den_eq_one`, `Rat.natAbs_cast`,
  `Builtin.binaryPlus_number`, `Builtin.integerAbs_intCast` and
  `Builtin.lenNat_listOfCharacters`.
  `Builtin.binaryPlus_number` is a global `@[simp]` lemma, so every later
  `simp` call in a file that imports `Axioms/Counts.lean` will use it: `BINARY-+`
  of two numbers is rewritten to the number with the summed parts.
- **Core lemmas instead of Mathlib:** `simp` here does not know
  `x + 0 = x` on `Rat` without Mathlib's instances (D17), so the proofs pass
  core's `Rat.add_zero` and `Rat.add_assoc`. No Mathlib import was added.
- **No local macro** was needed; no definition changed.

## D38. Termination lemmas (sub-step 14, part 3)

- **Where:** `ACL2Model/Termination.lean`, which imports `Axioms/Counts.lean`.
- **What:** `ACL2-COUNT` decreases in the two recursion patterns used so far:
  - `Builtin.acl2CountNat_decreases_of_pos`: if `(INTEGERP N)` and
    `(< 0 N)` are true, which is exactly when `(ZP N)` is `NIL`, then
    `(BINARY-+ '-1 N)`, ACL2's translation of `(1- N)`, has a smaller count;
  - `Builtin.acl2CountNat_car_lt` and `acl2CountNat_cdr_lt`: if `(CONSP X)`
    is true, `(CAR X)` and `(CDR X)` have smaller counts.
- **Stated on natural numbers:** on `Builtin.acl2CountNat`, which
  `Builtin.acl2Count` returns as `.number n 0` (D36). Lean's
  `termination_by` needs a natural number (or another well-founded order),
  so a Lean definition can use `acl2CountNat` directly as its measure.
- **Hypotheses through built-ins, not through `ZP`.** `ZP` is a book
  function (the pilot's), not a built-in, so the general lemma states its
  hypothesis with `INTEGERP` and `<`. A book function's `decreasing_by`
  derives these two facts from its own test, as the pilot already does.
- **The pilot's `natMeasure` could be replaced by `acl2CountNat`.** A
  scratch check, not committed, defined `MAKE-LIST-AC` with
  `termination_by Builtin.acl2CountNat n` and a two-line `decreasing_by`
  using `acl2CountNat_decreases_of_pos`. Lean accepted it, and its result
  was proved equal to the pilot's `makeListAc` on every argument, with only
  the standard axioms. The two measures agree on non-negative integers,
  where the recursion happens.
  - *Decision:* the pilot stays as it is. It is a committed record of the
    pilot (12a), and changing it would change that record for no gain in
    what it proves. For new book functions, `acl2CountNat` is the default
    measure when ACL2's measure is `(ACL2-COUNT x)`, because it is ACL2's
    own measure and its decrease lemmas are proved once. A simpler Lean
    measure stays allowed where it is easier (PLAN.md, sub-step 14).
  - *Since then:* the books' `MAKE-LIST-AC` had first copied the pilot's
    `natMeasure`. It now uses `acl2CountNat`, like `NTHCDR`, with the lemmas
    for `ZP` in `ACL2Books/ACL2Functions/Zp.lean`.
- **Scope:** only these two patterns. Other patterns, and measures other
  than `ACL2-COUNT`, are added when a target book needs them.

## D39. Ordinals and bad atoms (sub-step 15, part 1)

- **Definitions** (D8). ACL2's ordinals below ε₀ are in Cantor normal form:
  a natural number is a finite ordinal, and `ω^e₁·c₁ + … + ω^eₙ·cₙ + k` is
  the list `((e₁ . c₁) … (eₙ . cₙ) . k)`.
  - `oFinp x`: `T` for any non-pair. It does not check that the value is a
    valid ordinal: a non-pair is a valid (finite) ordinal only if `O-P` also
    accepts it, which requires a natural number;
  - `oFirstExpt x`: the `CAR` of the `CAR` of a pair (`NIL` if the `CAR` is
    not a pair), and 0 for a non-pair;
  - `oFirstCoeff x`: the `CDR` of the `CAR` of a pair (`NIL` if the `CAR` is
    not a pair), and `x` itself for a non-pair;
  - `oRst x`: the `CDR` of a pair, `NIL` otherwise;
  - `oLessThan x y`, on every value: a non-pair is below every pair and
    compares with `<` to other non-pairs; a pair is never below a non-pair;
    two pairs compare by first exponent (`O<`), then first coefficient
    (`<`), then rest (`O<`). On valid ordinals this is the order of Cantor
    normal forms;
  - `oP x`: a non-pair is a valid ordinal when it is a natural number; a
    pair when its `CAR` is a pair `(e . c)` with `e` a valid ordinal other
    than 0, `c` a positive integer, the rest a valid ordinal, and the first
    exponent of the rest `O<` `e`. The result is that last comparison, so
    `T` or `NIL`;
- **Terms.** A *non-pair* is what `O-FINP` accepts; a *valid ordinal* is
  what `O-P` accepts. They differ: `NIL`, −1 and 1/2 are non-pairs but not
  valid ordinals. Well-foundedness in Step 3 is about valid ordinals.
  - `badAtom x` and `badAtomLeq x y`: always `NIL` (D7).
- **For ordinals, ACL2's definition is their meaning.** The comparison of
  Cantor normal forms *is* the recursive definition, so the definitions
  follow ACL2's shape. Part 2 still checks them against the exact formulas.
- **Symbols:** all eight are in `ACL2`; `O<` and `BAD-ATOM<=` take 2
  arguments, the others 1. The entries are appended at the end of the table
  (D34).
- **`O<` and `O-P` use structural recursion** on the first argument. Lean
  compiles `O<` through `Value.brecOn`, so the kernel unfolds it, and `rfl`
  checks on small ordinals work. The recursive calls are on the first
  exponent (a part of a part of `x`) and on the rest (a part of `x`).
  - *One corner:* when `x` is a pair whose `CAR` is not a pair, its first
    exponent is `NIL`, which is not a part of `x`. `NIL` is not a valid
    ordinal, but it is a non-pair, and `O<` treats it like any non-pair. So
    that case calls the non-recursive helper `oLessThanFinite NIL …`, which
    is what `O<` gives for any non-pair first argument. Part 2 proves that
    this agrees with the axiom.
  - *Alternative:* well-founded recursion on `acl2CountNat`. Not needed,
    since structural recursion is accepted.
- **Well-foundedness of `O<` is not part of this sub-step.** It stays in
  Step 3.
- **Preservation:** `oFinp`, `badAtom` and `badAtomLeq` return `T` or `NIL`;
  `oFirstExpt`, `oFirstCoeff` and `oRst` return a part of a well-formed
  argument, `NIL` or 0; `O<` returns `T` or `NIL` (`wellFormed_oLessThan`,
  proved by functional induction); `O-P` returns `NATP`, `NIL` or `O<`.
- **No existing definition changed.**

## D40. The axioms of ordinals and bad atoms (sub-step 15, part 2)

- **Where:** `ACL2Model/Axioms/Ordinals.lean`, which imports `Truth.lean`,
  `Quoted.lean` and `WellFormedness.lean`, like `Axioms/Symbols.lean` (D31).
- **Statement:** as in D16 and D31. The seven definition axioms are formulas;
  the four `BAD-ATOM<=` axioms are terms, stated as `t ≠ NIL`.
- **No proof uses `Valid env` or well-formedness.** None of these functions
  reads the package environment, and no axiom here is false on a
  non-canonical symbol.
- **How `oLessThanFinite NIL …` matches the axiom's recursive call.** When
  the first exponents of two pairs differ, the axiom calls
  `(O< (O-FIRST-EXPT X) (O-FIRST-EXPT Y))`. If the `CAR` of `X` is a pair
  `(e . c)`, the first exponent is `e` and the definition makes the same
  call. If it is not a pair, the first exponent of `X` is `NIL`, and the
  axiom's call is `O<` of the non-pair `NIL`. For a non-pair first argument,
  the definition of `O<` is `oLessThanFinite`
  (`Builtin.oLessThan_of_not_cons`), so the axiom's call equals the
  definition's `oLessThanFinite NIL …`. `Builtin.oLessThan_cons_cons` states
  this one-step equation for two pairs, in the axiom's form.
- **`BAD-ATOM` and the model with no bad atoms (D7).** `axiomBadAtomDef`
  says `(BAD-ATOM X)` is `NOT` of "`X` is a pair, a number, a symbol, a
  character or a string". Every value of the model is one of these five
  kinds, so that `OR` is never `NIL` and its `NOT` is always `NIL`, which is
  what `badAtom` returns. Antisymmetry, transitivity and totality are
  implications whose hypotheses include `(BAD-ATOM X)` or a `BAD-ATOM<=`
  that is `NIL`, so they hold vacuously. `axiomBooleanpBadAtomLeq` holds
  because `BAD-ATOM<=` returns `NIL`, which is a Boolean. A model with no bad
  atoms is enough for soundness (D7).
- **Helper lemmas:** `Value.nil_ne_t` (the converse of `Value.t_ne_nil`,
  `@[simp]`), `Builtin.oLessThan_of_not_cons`,
  `Builtin.oLessThan_cons_of_not_cons` and `Builtin.oLessThan_cons_cons`.
  `Value.nil_ne_t` is a global `@[simp]` lemma, so every later `simp` call
  in a file that imports `Axioms/Ordinals.lean` will use it, as D37 says for
  `Builtin.binaryPlus_number`.
- **Local macro:** `simp_ordinals` (D24).
- **No definition changed.**

## D41. Milestone M3 and closing Step 2 (sub-step 15, part 3)

- **Where:** `ACL2Model/Axioms.lean`, which imports the files that prove
  axioms, in `ACL2Model/Axioms/` (`Numbers.lean`, `Characters.lean`,
  `Symbols.lean`, `Logic.lean`, `Counts.lean`, `Ordinals.lean`; D51).
- **Statement**, in the exact form of the two built-in axiom rules of
  `IsTheorem`, for every `env` with `Valid env` and every `world`:
  - `trueInModel_formulaAxioms`: `∀ φ ∈ formulaAxioms, TrueInModel
    (WellFormed env) env world φ` (rule `fromBuiltinFormulaAxiom`);
  - `trueInModel_termAxioms`: `∀ t ∈ termAxioms, TrueInModel
    (WellFormed env) env world (.neq t constNil)` (rule
    `fromBuiltinTermAxiom`).
- **Proof:** `simp only` with `Finset.mem_insert`, `Finset.mem_singleton`,
  `forall_eq_or_imp` and `forall_eq` turns each statement into a
  conjunction with one conjunct per member, in the order of Kestrel's set.
  The conjunction is then given member by member by the existing theorems:
  the 55 proved up to sub-step 10, stated for every predicate, applied to
  `WellFormed env`; the other 65 applied to `env`, `hValid` and `world`.
  No axiom is restated and no decision procedure is used; each file
  compiles in about 2 seconds.
  - *Alternative:* case analysis on membership (`rcases` with 33 and 87
    alternatives). Rejected as longer and slower.
  - The list of 120 proof terms was generated by a script from Kestrel's two
    sets and checked against the theorems: every axiom has exactly one
    theorem, and the build would fail if one were missing or in the wrong
    place.
- **Preservation of well-formedness, checked:** constants
  (`wellFormed_evalConst`), every built-in (`Builtin.dictionary_preserves`),
  and the `NIL` default together with the world as a hypothesis
  (`preservesWellFormed`), all in `WellFormedness.lean`. The only missing
  piece was a corollary that discharges these hypotheses of
  `trueInModel_subst` for the concrete model: `trueInModel_subst_wellFormed`,
  added to `ACL2Model/Axioms.lean`. Its one remaining hypothesis is that the world
   preserves well-formedness, which is proved per book (as
  `pilotWorld_preserves` is for the pilot).
- **Step 2 is done:** all 120 built-in axioms (129 since D47) are true in the model.

## D42. Soundness of the rules other than induction (Step 3, part 1)

- **Where:** `ACL2Model/Soundness.lean`, which imports `ACL2Model/Axioms.lean`. One
  lemma `sound_<rule>` per rule of `IsTheorem` except `induction` (M4).
- **Statement:** each lemma says "if the premises are true in the model, so
  is the conclusion", with truth meaning `TrueInModel (WellFormed env) env
  world`. They are stated uniformly for a valid environment `env` and a world
  with `DictionaryPreserves (WellFormed env) world`, the
  hypotheses of the soundness theorem of part 4.
- **Which hypotheses are used:**
  - `Valid env`: `fromBuiltinFormulaAxiom` and `fromBuiltinTermAxiom` (through
    M3), and `instantiation`;
  - the world's preservation: `instantiation` only, because the
    substituted terms must evaluate to well-formed values (D14);
  - none: `fromAxiom` (its hypothesis is that every formula of `Φ` is true),
    the five propositional rules, and `equalityFunc`.
- **Propositional rules** hold one assignment at a time, because `Holds`
  reads `not` and `or` as Lean's `¬` and `∨`. `cut` is the only one with
  content: under one assignment, either `φ1` holds, and then `¬φ1 ∨ φ3`
  gives `φ3`, or it does not, and then `φ1 ∨ φ2` gives `φ2`. `propositional`
  uses excluded middle (`Classical.em`), as classical logic does.
- **`equalityFunc` for every symbol and arity.** Evaluating `(f X1 … Xn)`
  applies `applyFunction env world f` to the list of the values of the
  arguments, whatever `f` and `n` are. `applyFunction` picks one meaning for
  the pair `(f, n)`: a built-in function, a book function, or the `NIL`
  default. If `Xi` and `Yi` have the same value for each `i`, both calls
  pass the same list to the same meaning, so they give the same value. No
  property of the meaning is needed, so the lemma covers built-ins, book
  functions and the `NIL` default at once.

## D43. Well-foundedness of `O<` (Step 3, part 2)

### Why a restricted domain is needed

`O<` is **not** well-founded on all values. On non-pairs it is `<`, so
`-1, -2, -3, …` is an infinite descending chain: `(O< -2 -1)`,
`(O< -3 -2)`, …. Well-foundedness holds only on the values that `O-P`
accepts, the *valid ordinals*. So the statement is about that domain:

```lean
/-- The values that `O-P` accepts. -/
def OrdinalValue : Type := {v : Value // (Builtin.oP v).IsNonNil}

theorem Builtin.oLessThan_wellFounded :
    WellFounded (fun x y : OrdinalValue => (Builtin.oLessThan x.1 y.1).IsNonNil)
```

This is the one statement part 3 consumes, through `WellFounded.induction`.
It does not mention the package environment, well-formedness or books:
`O-P` and `O<` read none of them.

### How the induction rule reaches that domain

The premise `inductionOrdinal m` is `.neq (callOP m) constNil`. Being true in
the model means: for every well-formed assignment `a`,
`(Builtin.oP (evalTerm env world a m)).IsNonNil` (by `holds_neq_constNil`
and `evalTerm_callOP`). So `⟨evalTerm env world a m, _⟩ : OrdinalValue` for
**every** well-formed `a`.

The induction uses this at two assignments: `a` itself, and the substituted
assignment `a' = substAssignment env world a σ` of a measure premise.
`a'` is well-formed by `evalTerm_wellFormedIn` (needs `Valid env` and the
world's preservation), so the value of `m` under `a'` is in the
domain too. By `evalTerm_subst`, the value of `m.subst σ` under `a` is the
value of `m` under `a'`. The measure premise then says, when `q` holds under
`a`, that `(O< m(a') m(a))` is true: a step down in the well-founded
relation. Every piece exists already (`evalTerm_subst`, `holds_subst`,
`substAssignment`, `evalTerm_wellFormedIn`); part 3 adds nothing to them.

### Chosen route: Mathlib's `ONote`

Mathlib has two candidates.

- `Ordinal` (`Mathlib.SetTheory.Ordinal`): the ordinals themselves. A map
  into `Ordinal` would need us to prove the Cantor-normal-form comparisons
  ourselves.
- `ONote` (`Mathlib.SetTheory.Ordinal.Notation`): ordinal notations below
  ε₀, `ONote.zero | ONote.oadd e n a` standing for `ω^e·n + a` with
  `n : ℕ+`, a normal-form predicate `ONote.NF`, the order
  `x < y ↔ repr x < repr y` (with `repr : ONote → Ordinal`), and its
  well-foundedness (`InvImage.wf repr Ordinal.lt_wf`). It is ACL2's
  representation almost exactly, and it already proves the three
  comparisons `O<` makes, as `oadd_lt_oadd_1/2/3`.

**Recommendation: `ONote`.** It needs only about 10 more Mathlib files than
`Ordinal` alone, and it does the Cantor-normal-form work for us.

### The map

`Value.toONote : Value → ONote`, by structural recursion, on ACL2's form
`((e₁ . c₁) … (eₙ . cₙ) . k)`:

- a pair whose `CAR` is a pair `(e . c)`, with rest `r`:
  `ONote.oadd (toONote e) (Nat.toPNat' (c as a natural number)) (toONote r)`;
- a non-pair `k`: `ONote.ofNat` of `k` as a natural number (the numerator of
  a rational with imaginary part 0, cut at 0; 0 for anything else);
- a pair whose `CAR` is not a pair: `0`.

On invalid values the map is arbitrary; nothing about them is used.
`Nat.toPNat'` is the identity on positive numbers, which is all valid
coefficients are.

### What is proved, case by case

One statement, proved by structural recursion on `x` (as a recursive
theorem, so that the recursive calls can go to parts of parts of `x`):

1. *Normal form:* if `(O-P x)`, then `(toONote x).NF`.
2. *Monotonicity:* for every `y`, if `(O-P x)`, `(O-P y)` and `(O< x y)` are
   true, then `toONote x < toONote y`.

Monotonicity follows the cases of `O<`:

| Case of `O<` | Mathlib lemma | `O-P` condition used |
|---|---|---|
| two non-pairs `k < l` | `ONote.lt_def`, `repr_ofNat`, `Nat.cast_lt` | both are natural numbers |
| non-pair `k`, pair `ω^e·n + a` | `natCast_lt_omega0`, `Ordinal.left_le_opow` (`ω ≤ ω^repr e` when `0 < repr e`), `omega0_le_oadd` | the first exponent is not 0, so `0 < repr (toONote e)` (`oadd_pos`, or `repr_ofNat` for `e ≥ 1`) |
| pair, non-pair | none: `O<` is `NIL` | — |
| different first exponents | recursion on the exponents, then `oadd_lt_oadd_1` | normal form of `x` (part 1) |
| same exponent, different coefficients | `oadd_lt_oadd_2` (`<` on `ℕ+`) | coefficients are positive integers, so `toPNat'` keeps their order; normal form of `x` |
| same exponent and coefficient | recursion on the rests, then `oadd_lt_oadd_3` | the rests are valid ordinals |

Normal form (part 1) uses the other conditions of `O-P`:
- the first exponent and the rest are valid ordinals (recursion);
- *decreasing exponents:* `(O< (O-FIRST-EXPT r) e)`. If the rest `r` is a
  pair with exponent `e'`, monotonicity on `e'` (a part of `x`) gives
  `repr e' < repr e`, and `ONote.NF.below_of_lt` gives the bound `NF.oadd`
  needs;
- *natural-number tail:* if `r` is a non-pair, it is a natural number `k`,
  `repr (ofNat k) = k < ω ≤ ω^repr e` (the exponent is not 0), and
  `ONote.NF.below_of_lt'` gives the bound.

Then `Builtin.oLessThan_wellFounded` is
`Subrelation.wf` of `InvImage.wf (toONote ∘ Subtype.val)` of `ONote`'s
well-founded order.

### What we deliberately do not prove

- The converse (`toONote x < toONote y` implies `(O< x y)`), injectivity of
  the map, and that every `ONote` in normal form comes from a value.
- Anything about `O<` on invalid ordinals (where it is not well-founded).

Soundness needs only that `O<` cannot descend forever *among valid
ordinals*, and the ordinal premise of the induction rule guarantees that
every value of `m` it meets is valid. The one direction above is exactly
what turns an infinite `O<`-descent into an infinite `<`-descent in `ONote`,
which cannot exist.

### Cost, and the alternative

- **Build cost of the chosen route.** Only 653 of the 1,367 Mathlib
  files `ONote` depends on are built in this checkout, so the first build
  compiles about 714 more Mathlib files, once (or they can be downloaded with
  Mathlib's `lake exe cache get`, which needs network access). Later builds
  are not affected. Every new clone pays the same cost once.
- *Alternative:* a self-contained proof of well-foundedness, with no new
  Mathlib import: accessibility of every valid ordinal by nested induction on
  exponents and coefficients (the classical proof for notations below ε₀).
  No build cost, but several hundred lines of new proof doing what
  Mathlib's `ONote` already does. Rejected unless the build cost is a
  problem.
- No `native_decide` is needed on either route.

## D44. Well-foundedness of `O<` and the induction rule (Step 3, part 3)

### Well-foundedness, as designed in D43

`OrdinalWF.lean` is the only file that imports Mathlib's ordinals
(`Mathlib.SetTheory.Ordinal.Notation`). The Mathlib files came from Mathlib's
cache (`lake exe cache get`), so the build compiled no Mathlib file.

- `Builtin.oP_cases`: a valid ordinal is a natural number, or a pair
  `((e . c) . r)` meeting the conditions of `O-P`.
  `Builtin.isNonNil_natp` and `Builtin.isNonNil_posp` describe `NATP` and
  `POSP` as natural numbers.
- `Value.toONote`, as in D43, with `Value.natPart`. Natural numbers map to
  `ONote.ofNat`, written explicitly: `ONote` has no `NatCast` instance.
- `Value.toONote_spec`: normal form and monotonicity together, by strong
  induction on `sizeOf x` (a recursion on a natural-number bound), so that
  the proof can use the induction hypothesis on the first exponent of the
  rest, a part of a part of `x`. `Value.nf_toONote` and `Value.toONote_lt`
  state the two halves.
- `Value.repr_toONote_pos`: a valid ordinal other than 0 stands for an
  ordinal above 0; and `Ordinal.natCast_lt_omega0_opow` (in our namespace):
  a natural number is below `ω ^ b` when `b > 0`.
- `Builtin.oLessThan_wellFounded`, on `OrdinalValue`, by `Subrelation.wf` and
  `InvImage.wf` of `wellFounded_lt` on `Ordinal` (through `ONote.repr`).

The coefficient case is split with `by_cases` rather than `split_ifs`:
`simp` would rewrite `Nat.toPNat'` into an `if`, which `split_ifs` then
splits as well.

### The induction rule

`sound_induction` (`Soundness.lean`) takes the four premises of the rule as
truths in the model and concludes `.neq p constNil`. Part 4 will connect it
to `IsTheorem`.

- The claim proved by well-founded induction on `v : OrdinalValue`: every
  well-formed assignment under which `m` has the value `v` makes `p` true.
  The induction hypothesis is quantified over every well-formed assignment
  whose value of `m` is `O<` below `v`.
- Base case (no test holds): the base formula.
- Step case (the `i`-th test holds): for each `σ` of the step, the
  substituted assignment `a'` is well-formed (`substAssignment_wellFormed`),
  the ordinal premise at `a'` makes `m(a')` a valid ordinal, and the measure
  premise for `(qᵢ, σ)`, with `evalTerm_subst`, makes it `O<` below `m(a)`.
  The induction hypothesis then gives `p` under `a'`, which is `p/σ` under
  `a`. The step formula gives `p`.
- Hypotheses used: `Valid env` and the preservation of well-formedness by
  `world`, only for the substituted assignments.
- New helper, the only piece that did not already exist:
  `isNonNil_evalTerm_and`, `(AND t₁ … tₙ)` counts as true exactly when every
  `tᵢ` does. `evalTerm_subst`, `holds_subst` and `substAssignment_wellFormed`
  were used as they are.

## D45. The soundness theorem (Step 3, part 4; M5)

`trueInModel_of_isTheorem` (`Soundness.lean`):

```lean
theorem trueInModel_of_isTheorem (env : PackageEnv) (hValid : env.Valid)
    (world : Dictionary) (hWorld : DictionaryPreserves (WellFormed env) world)
    (Φ : Finset Formula) (hΦ : ∀ ψ ∈ Φ, TrueInModel (WellFormed env) env world ψ)
    (φ : Formula) (h : IsTheorem Φ φ) :
    TrueInModel (WellFormed env) env world φ
```

- All hypotheses are explicit arguments, outside the section of the `sound_…`
  lemmas, so that the statement shows them: a valid environment, the
  predicate `WellFormed env`, a world that preserves
  well-formedness, and the truth of every formula of `Φ`.
- Proof: induction on the derivation `h`, one case per rule of `IsTheorem`,
  each closed by its `sound_…` lemma applied to the induction hypotheses.
  For the induction rule, the induction hypotheses on the base, the steps,
  the ordinal condition and the measures are exactly the premises that
  `sound_induction` takes.
- Layer 2 uses it as follows: for a book theorem `IsTheorem Φ φ` (Layer 0), a
  valid environment for the book, its dictionary with a proof of
  preservation, and proofs that the formulas of `Φ` (the book's definitions
  and earlier theorems) are true, it gives that `φ` is true in the model.
- What the theorem does not give: completeness (D7), and anything for an
  environment that is not valid or a dictionary that does not preserve
  well-formedness. Combining books with different environments needs a
  separate argument (D27, and the PLAN.md item on combining books).
- *Since D46,* the statement reads `TrueInModel env world …`, with no
  predicate argument; the hypotheses are otherwise unchanged.

## D46. Truth in the model is fixed to `WellFormed env` (cleanup before Step 4)

- **Chosen:** `TrueInModel` drops its predicate parameter:
  `TrueInModel env world φ := ∀ a, (∀ x, WellFormed env (a x)) → Holds env world a φ`.
  `trueInModel_subst` is specialized to `WellFormed env` in the same way.
- **Supersedes:** only the parameter choice of D14, and the forms
  `TrueInModel wellFormed …` and "for every predicate" in D15, D16 and D19.
  D14's decision to prove preservation on plain `Value`, rather than with a
  subtype, still applies.
- **Stays generic:** `PreservesWellFormed`, `evalTerm_wellFormed`,
  `substAssignment_wellFormed`, `DictionaryPreserves`, `ArgsPreserve` and
  `dictionaryPreserves_none` still take any predicate: their proofs work for
  every predicate, and only their uses fix it to `WellFormed env`.
- **Alternative:** keep the parameter. Rejected: since sub-step 12 every main
  result uses `WellFormed env`, and the only other use was `fun _ => True` in
  `Rat.add_comm_from_model`. Two notions of "well-formed" were confusing.
- **What changed:**
  - The 55 axiom theorems proved up to sub-step 10 (`Axioms/Numbers.lean`,
    `Axioms/Characters.lean` and `axiomCarCons`) now take `env` and `world` only.
    Their proofs start with `intro a _` and never use well-formedness, so they
    hold in every environment, valid or not.
  - `Rat.add_comm_of_trueInModel` no longer takes a predicate or hypotheses
    about it: the assignment `ratAssignmentXY x y` is well-formed in every
    environment, by `wellFormed_number` and `wellFormed_nil`.
    `LeanTypes/Rational.lean` now imports `WellFormedness.lean` for these two lemmas.
    `Rat.add_comm_from_model` uses the empty environment and dictionary.
  - Everywhere else, the argument `(WellFormed env)` was removed.
- No proof idea changed.

## D47. Sync with Kestrel's `130d6c3` (2026-12-16)

- **What Kestrel changed** between `cc36d7b` and `130d6c3`:
  - `Provable` is now `IsTheorem`, with the same eleven rules.
  - `axiomBooleanValuedFunctions` is split into nine axioms, `axiomBooleanp…`,
    one per function.
  - `axiomStringpSymbolNameAndPackageName` is split into
    `axiomStringpSymbolName` and `axiomStringpSymbolPackageName`.
  - `axiomStringpCoerce` is now `axiomStringpCoerceToString`.
  - New files: signatures (arity tables), well-formedness of terms and formulas,
    and histories (sequences of events). Our model does not use them yet.
- **What changed here:** the same renames, also in our soundness theorem, now
  `trueInModel_of_isTheorem`; eleven short proofs replace the two proofs of the
  split axioms. There are now 129 axioms: 33 formula axioms and 96 term axioms.
- **No definition of the model changed.**
- Earlier entries use the new names, except where they describe the split.
- **Two notions of "well-formed".** Kestrel's `Term.WellFormed` and
  `Formula.WellFormed` say that calls match a signature. Our `WellFormed env`
  is about values: every symbol is under its home package. They are unrelated.

## D48. The dictionary of book functions is called `world` (2026-12-16)

- **Chosen:** the parameter that gives the Lean meanings of the functions
  defined in books is now `world : Dictionary` (before: `books`), and its
  preservation hypothesis is `hWorld`. The type keeps its name, `Dictionary`.
- **Why:** it is close to ACL2's own term for what is known at a given
  point. The name is provisional.
- **Difference from ACL2's world:** ACL2's logical world also records
  theorems, packages and more. Ours holds only the meanings of functions;
  packages are in `env`. Kestrel's formalization uses "history" for the
  sequence of events.
- "Book" still means an ACL2 book, as in "book function" and "book theorem".
- Earlier entries use the new name. No definition or proof changed otherwise.

## D49. The model as an instance of ACL2Lean's general semantics (2026-12-16)

- **Chosen:** copy ACL2Lean's general semantics (`Soundness/Semantics.lean`)
  and its soundness of the inference rules (`Soundness/Rules.lean`), at commit
  `2d41c5e`, with its `LICENSE`, into `ACL2Model/ACL2Lean/`, and prove in
  `ACL2Model/ACL2Lean/Instance.lean` that our model is an instance of it.
  Details, changes and update procedure: `docs/ACL2LEAN.md`.
- **Why copy rather than depend:** ACL2Lean pins Kestrel at `3a742f7`, while we
  are at `130d6c3`, and its Kestrel package has the same name as ours, `acl2`,
  so Lake cannot use both. The copy is two files, changed only where Kestrel's
  names changed (`Provable` is now `IsTheorem`, and three rule names).
  *Since D50,* our package is `acl2-model`, but it requires Kestrel's package
  `acl2` at `130d6c3`, so the clash with ACL2Lean's `acl2` at `3a742f7` remains.
- **Location:** `ACL2Model/ACL2Lean/`, with ACL2Lean's own license and a header in
  each copied file (source, commit, copyright, changes). The copies keep their
  namespace `ACL2.Soundness`; our instance is in `ACL2.Model`. They are
  imported only by `ACL2Model.lean`.
- **The two instances:**
  - `toKStruct env world`, on all values: ACL2Lean's evaluation and truth are
    ours.
  - `wellFormedKStruct hValid hWorld`, on well-formed values only: validity
    there is truth in our model (`valid_wellFormedKStruct_iff`). Only this one
    satisfies the hypotheses of `soundness_of_models`: on all values, a
    variable could be `ACL2::CAR`, where package axioms fail (D6, D32).
- **The cross-check:** `trueInModel_of_isTheorem_via_kStruct` has the
  statement of `trueInModel_of_isTheorem` and is proved through
  `soundness_of_models`. The soundness of the inference rules comes from
  ACL2Lean's proof, independently of our `sound_…` lemmas. The truth of the
  129 built-in axioms and the well-foundedness of `O<` come from our own
  proofs in both cases, so those are not checked twice.
  `trueInModel_of_isTheorem` stays the main theorem.
- **Not claimed:** that our model equals ACL2Lean's own ACL2 model
  (`ourStruct`, with its `symFull` reading); that is another instance, not
  compared here.
- **Alternatives:**
  - *A Lake dependency on ACL2Lean.* Rejected for now: the two Kestrel
    revisions and the shared package name `acl2` conflict.
  - *Our own version of `KStruct`.* Rejected: the point is to be an instance
    of ACL2Lean's notion, not of a copy we redefine.
  - *Waiting for ACL2Lean to update to our Kestrel revision.* Rejected: it
    would block this check, and the copy is small. Once ACL2Lean is on the
    same Kestrel revision, a dependency can replace the copy.
- **Results:** everything builds; all new theorems depend only on `propext`,
  `Classical.choice` and `Quot.sound`. No definition or theorem of the model
  changed.

## D50. The model is a separate project, with Kestrel's as a dependency

- **Chosen:** the model moves to its own repository, `acl2-model-lean`, with
  Kestrel's `acl2-in-lean` as a Lake dependency (package `acl2`, pinned to
  `130d6c3`). It was moved from our earlier private repository, a copy of
  Kestrel's, at its commit `c05ec16`; no definition, statement or proof
  changed.
- **Why a separate project:** our work no longer needs to sit inside a copy of
  Kestrel's repository. A dependency keeps their code out of ours, makes the
  Kestrel revision explicit in `lakefile.toml`, and replaces merging their
  updates by changing one line (the update procedure is in PLAN.md, "Where the
  work lives").
- **Why the modules were renamed** from `ACL2LogicalSemantics.Model…` to
  `ACL2Model…`: Lake looks up a module by its first component, and
  `ACL2LogicalSemantics` belongs to Kestrel's package, so our modules could not
  keep that prefix in another package. The namespace `ACL2.Model` and all
  theorem names stay the same.
- **Layout:** `ACL2Model.lean`, `ACL2Model/` (including `ACL2Model/ACL2Lean/`,
  D49), `docs/`, `LICENSE` and `LICENSES.md`.
- **Supersedes:** D1 (our files beside Kestrel's, in the same repository).
- **Alternatives:** stay inside a copy of Kestrel's repository (D1), which
  mixes the two works and needs merges for each update; or keep Kestrel's code
  as a Git submodule, which Lake handles less directly than a dependency.

## D51. One folder for the axiom proofs, one file per topic (2026-12-16)

- **Chosen:** the proofs of the 129 built-in axioms are in `ACL2Model/Axioms/`,
  and `ACL2Model/Axioms.lean` collects them into the two theorems of D41.

  | File | Axioms | Before |
  | --- | --- | --- |
  | `Axioms.lean` | all 129, collected | `AllAxioms.lean` |
  | `Axioms/Numbers.lean` | 44 | `Axioms.lean` |
  | `Axioms/Characters.lean` | 10 | `Axioms.lean` |
  | `Axioms/Logic.lean` | 27 | `LogicAxioms.lean`; `axiomCarCons` from `Axioms.lean` |
  | `Axioms/Counts.lean` | 6 | `CountAxioms.lean` |
  | `Axioms/Ordinals.lean` | 11 | `OrdinalAxioms.lean` |
  | `Axioms/Symbols.lean` | 31 | `SymbolAxioms.lean` |

- **Why:** the old names were unclear. `Axioms.lean` held only 55 of the 129
  axioms, mostly about numbers, and `AllAxioms.lean` collected them all. Now
  `Axioms.lean` really means all the axioms.
- **Two forms of statement remain.** The axioms of `Numbers.lean` and
  `Characters.lean`, and `axiomCarCons`, take only `env` and `world` (D46); the
  others also take `env.Valid` (D16). In `Logic.lean`, which includes that
  hypothesis in every theorem, `omit _hValid in` keeps it out of
  `trueInModel_axiomCarCons`.
- **Shared lemma:** `Rat.natCast_num_toNat` is used by `Characters.lean` and
  `OrdinalWF.lean`. It is in `Numbers.lean`, because it is a fact about
  rational numbers, and both files import `Numbers.lean`.
- **Imports:** other modules import the file they use: `LeanTypes/Rational.lean`
  imports `Numbers.lean`, `OrdinalWF.lean` imports `Numbers.lean` and
  `Ordinals.lean`, and `Termination.lean` imports `Counts.lean`. `Soundness.lean` and
  `ACL2Lean/Instance.lean` use all the axioms, so they import `Axioms.lean`.
- **Older decisions** use the new file names.
- **Alternative:** keep one flat folder and only rename the files. Rejected: a
  folder shows which files belong together.
- No theorem name, statement or proof changed.

## D52. Where examples, Lean types and imported books go (2026-12-16)

- **Chosen:**
  - examples go in `ACL2Model/Examples/`. The pilot (D33) moves there, from
    `ACL2Model/Pilot.lean` to `ACL2Model/Examples/Pilot.lean`. *Changed later:* they
    are now in a separate library, `ACL2Examples/` (D56);
  - the connection between ACL2 values and Lean's own types goes in
    `ACL2Model/LeanTypes/`: encoding a Lean value as an ACL2 value, and lemmas
    saying that the operations agree (Layer 3 of PLAN.md). `Rational.lean` (D19)
    moves there, from `ACL2Model/Rational.lean` to
    `ACL2Model/LeanTypes/Rational.lean`. Files for `Nat`, `Int` and lists are
    added when an import needs them;
  - imported ACL2 books will go in a separate library, `ACL2Books/`, next to
    `ACL2Model/`. Its details are decided in Step 4. *Done:* see D55.
- **Why a folder for examples:** the pilot is an example, not part of the
  model. `ACL2Model.lean` still imports it, so `lake build` keeps checking it.
- **Why a folder for Lean types:** `Rational.lean` ends with a small example,
  but it is more than an example: its encoding and lemmas are for later use.
- **Why a separate library for books:** each imported theorem brings a trusted
  axiom ("ACL2 proved this"). Keeping the books apart keeps `ACL2Model/` free
  of such axioms.
- The namespaces stay the same, and no theorem name, statement or proof
  changed.

## D53. Automatic checks on GitHub (2026-12-16)

- **Chosen:** `.github/workflows/build.yml` runs on every push to `master`, on
  every pull request, and by hand. It checks that:
  - `lake build` succeeds, with the pinned versions of Lean, Mathlib and
    Kestrel's package;
  - no theorem or definition of our modules is an axiom, or uses an axiom other
    than `propext`, `Classical.choice` and `Quot.sound` (`Checks/Axioms.lean`).
    *Extended for the imported books:* see D55.
- **Why the check of the axioms is separate from the build:** the build also
  succeeds when a proof contains `sorry` (only a warning) or when a new `axiom`
  is added (no warning). The check is a separate file, outside the library,
  because it has to read the finished model and is not part of it.
- **Limit:** both see only the modules that `ACL2Model.lean`, `ACL2Books.lean` and
  `ACL2Examples.lean` import, so a new file must be added to one of them.
- **Safety:** the workflow can only read the repository and uses no secrets, and
  each action is pinned to a full commit id.
- **Alternative:** the `axiom-audit` option of `leanprover/lean-action`. Not
  used: it downloads one more tool, and it selects theorems by namespace, while
  our check selects them by module and runs the same way locally.

## D54. Keep the filter `WellFormed` (2026-12-16)

- **The question:** `Value` also contains symbols that do not exist in ACL2, such
  as `ACL2::CAR`. The filter `WellFormed env` excludes them, and appears as a
  hypothesis. With a dependent type `Value P`, where `P` is a valid package table,
  they could not be written at all.
- **Chosen:** keep the filter for the first imports. Where it makes statements
  cleaner, use the subtype `{v : Value // WellFormed env v}`, as the connection to
  ACL2Lean does (D49), or Lean's own types.
- **The alternative works.** A prototype is on the branch `dependent-values`, in
  `Prototype/`. It proves three axioms and a recursive function. The hypotheses
  about validity and well-formedness disappear, and book functions need no
  preservation proof. Soundness was not tried.
- **Why not now:**
  - the cost of the filter is mostly per imported function: one preservation proof,
    and its place in the proof about the dictionary. The two collections we start
    with have about 86 functions (a rough count);
  - there is also a smaller cost per theorem, about 12 lines in the first import:
    the values of the variables have to be well-formed. The collections have about
    2,300 theorems (a rough count), but this work looks the same each time, so it can
    probably be automated. The measurements are in PLAN.md, Step 4, Part 2;
  - the dependent type means reworking about 8,300 lines that are already proved;
  - it would not remove the questions about packages. A symbol can stop existing
    when a book declares a new package, whichever design we use.
- **When to look again:** after the first two books (Steps 4 and 4a), with the
  measured number of lines. Switching then costs little more than now.
- **Also considered:** a structure that holds a value and its proof, with
  `by decide` as the default proof. Not used: the existing subtype does the same and
  keeps Lean's lemmas and notation. The default proof works only for concrete
  values, and not for all of them (`ACL2::FOO` needs `by decide +kernel`).
  - If a statement about ACL2 values needs a shorter form, we will name the subtype:
    `abbrev GoodValue (env : PackageEnv) := {v : Value // WellFormed env v}`.
  - Building the model itself on such a type would not remove the preservation
    proofs. It would move them into the definitions.
- **First, make the proofs shorter:** automate the routine parts of the preservation
  proofs before changing the design (Step 4a in PLAN.md).

## D55. How books are imported (2026-12-16)

- **The formulas come from ACL2, not from us.** ACL2 expands macros before it
  stores a theorem or a definition, and the stored form is the one we need. A hand
  translation can be wrong without Lean noticing.
- **One script for all books,** `scripts/extract_book.py`. Each book has a small
  list of what to extract. The script saves ACL2's answers as they are, so that
  anyone can compare them with the Lean file it writes.
- **Full symbol names.** The script makes ACL2 print every package name, such as
  `COMMON-LISP::CAR`, so that no package has to be guessed.
- **Layout:** one folder per book, for example `ACL2Books/ListsLight/MakeListAc/`.
  The meanings of functions that come with ACL2 itself, such as `zp`, go in
  `ACL2Books/ACL2Functions/`, because many books use them. A function that a book
  defines stays in the folder of that book.
- **The version of ACL2 matters.** The first import uses ACL2 8.7, from Homebrew.
  Kestrel's formalization follows the newer version on GitHub. In 8.7, the package
  `ACL2` also imports `ABS`, `CODE-CHAR`, `COERCE`, `EXPT` and `SIGNUM` from
  `COMMON-LISP` (978 symbols instead of 973), so these five have another home
  package there. The first theorem and its definitions use none of them, and the
  script stops if it meets one.
- **One context `Φ` per book,** shared by its theorems. It has the definitions that they
  need together and that are not built in. The reasons, for each theorem, are in
  `IMPORTS.md`.
  - When another theorem of the book is added, `Φ` can grow, and then the axioms of the
    earlier theorems change too. This is safe: a larger `Φ` makes them weaker
    (`IsTheorem.mono`), and every formula of `Φ` is proved true in the model.
  - Why not one `Φ` per theorem: they could still share the dictionary and the proofs of
    the definitions, but these would have to be put together separately for each theorem.
    With one `Φ` this is done once, and there is one context to inspect.
- **A theorem must come from its book.** The script stops if ACL2 already knows the
  theorem before it loads the book. Definitions may come from ACL2 itself, as here.
- **The trusted axioms are checked in two ways,** locally and on GitHub:
  - `Checks/Axioms.lean` accepts an axiom in `ACL2Books/` only in a module
    `ACL2Books.….Formulas`, and only if its type is written as `IsTheorem Φ φ`. It
    prints the accepted ones. The rule for `ACL2Model/` is the same as before (D53);
  - GitHub writes every `Formulas.lean` again from the saved answers, and fails if
    anything differs, including `Φ` and the axiom. This needs no ACL2, so it does not
    check that the saved answers are really ACL2's. For that, run the script.
- **The theorem about ACL2 values** (`Theorems.lean`):
  - each book has its own dictionary, `world`, with only the functions it needs;
  - a variable that can be any value gets no hypothesis if the theorem does not need
    it. `len_of_make_list_ac_value` has none on `n`: a value that is not an integer
    gives the same results as `NIL`. `val` and `acc` keep theirs, because the axiom is
    about well-formed values;
  - the truth of the formulas of `Φ` is stated without `env.Valid`, as in D46,
    because the proofs do not use it.
- **The translation of a list** is `Value.ofListWith f l`, where `f` translates one
  element. It is defined from `Value.ofList` (`Quoted.lean`), which takes a list of
  values, so there is only one way to write a list as an ACL2 value. The shorter name
  was already taken.
- **Names of imported theorems:**
  - the Lean name is ACL2's name, with hyphens replaced by underscores:
    `len-of-make-list-ac` becomes `len_of_make_list_ac`. Names with symbols, such as
    `remove-nth-when->=`, are to be decided when we import the first one;
  - the version about ACL2 values gets the suffix `_value`;
  - the plain name goes to the most general version about Lean's types. A version for
    a specific type gets the type as a suffix: `_nat`, `_int`, `_rat`, `_string`. If no
    version is more general than the others, all of them get a suffix. Such a version
    is added only if the general one does not cover it;
  - a consequence that is not a theorem of the ACL2 book gets a normal Lean name, and
    its docstring names the imported theorem it follows from.
- **Showing that a theorem comes from ACL2.** A statement about Lean's types does not
  show it. So the docstring gives the ACL2 theorem, and `#print axioms` under
  `#guard_msgs` follows the theorem: the build fails if its axioms change.
- **A map of the imported theorems,** `THEOREMS.md`, is written by
  `scripts/write_theorems.lean`. A version about Lean's types is listed under an ACL2
  theorem only if its proof uses the axiom of that theorem, which Lean records. If there
  is no such version, the docstring of the `_value` theorem has to say why. GitHub writes
  the map again, and fails if it differs.

## D56. The examples are a separate library (2026-12-16)

- **Chosen:** examples go in `ACL2Examples/`, next to `ACL2Model/` and `ACL2Books/`.
  The pilot (D33) moves there from `ACL2Model/Examples/`. This changes D52.
- **Why:** the pilot is not part of the model, but whoever imported `ACL2Model` also
  got the pilot.
- **Still checked:** `lake build` builds it, and `Checks/Axioms.lean` checks it with the
  same rule as the model: only Lean's three standard axioms.
- **Why not with the books:** the pilot imports nothing from an ACL2 book and has no
  trusted axiom.
- The namespace stays `ACL2.Model.Pilot`, and no theorem name, statement or proof
  changed.

## D57. Always follow ACL2's own proof (2026-12-18, revised the same day)

- **Follow ACL2's route when choosing the facts in `Φ`.** The context of an imported
  theorem holds the facts that ACL2's proof of it named, in the exact form that ACL2
  used:
  - definitions, as the formula of their `:DEFINITION` rune, which can differ from
    Kestrel's form of a built-in definition;
  - helper theorems, from a loaded book or from earlier in the same book;
  - ACL2's own facts: theorems from ACL2's source (such as `DEFAULT-CAR`), type
    prescriptions, and the measure facts of induction.
- **For each identified fact, prove in Lean that it holds in the model used for the
  import.** This is what the soundness theorem asks of `Φ`; a derivation in Kestrel's
  system is not needed. The proof is either direct, with no axiom, or the truth theorem
  of an imported helper, which rests on the helper's own axiom. In the second case, its
  hypotheses are checked against the model of the import, in particular its dictionary.
- **Never an argument of our own instead of ACL2's.** We do not look for another proof
  that fits a different `Φ`.
- **One context per theorem, in ACL2's order of events.** A helper is imported before the
  theorems that use it, from its own context, and its Lean result is reused wherever it
  is needed. A context shared by a whole book could contain a theorem that is itself
  proved from that context, which would justify the theorem by itself. This changes
  D55's "one context `Φ` per book".
- **The evidence is ACL2's report,** saved with the import: the runes and the `:use` and
  `:by` facts of each event, from `certify-book` with `:write-event-data t`. A script
  sorts every dependency into one of three classes:
  1. an exact match: a formula of `Φ` after translation, one of Kestrel's built-in axioms
     (compared as formulas, not by name), or a theorem imported earlier;
  2. a named ACL2 fact, as above, which goes into `Φ` and is proved true in Lean;
  3. an opaque step: ACL2's built-in reasoning about types (the "fake" type-set rune),
     linear arithmetic, evaluation on constants, tau, and other reasoning that the report
     does not name. An empty list of rules does not show that no fact was used.
- **Open: how to treat opaque steps.** No ACL2 setting names the facts they use. Until
  this is decided, an import with an opaque step is blocked. The survey of 2026-12-18
  found such steps in all 13 theorems of evens-and-odds. The decision waits for the
  checker's report on the three imported books, and for an attempt to find one theorem
  with no opaque step.
- **The imports done before this decision** (make-list-ac, finalcdr, evens-and-odds) are
  pending a re-audit by this rule.
- **Why:** Lean never checks the axiom `IsTheorem Φ φ`. Its evidence should be the same
  for every theorem, and mechanical: ACL2's own proof, using only the facts in `Φ` and
  Kestrel's built-in axioms. A proof of our own, found by hand, is evidence of another
  kind, and a reader can fairly see it as cutting corners.
- **The axiom check** then expects, for each theorem, its own axiom plus the axioms of
  the helper theorems it depends on.
- **Cost:** one more axiom for each helper theorem; a Lean proof of truth for each named
  ACL2 fact; and a lemma that truth does not change between dictionaries that agree on
  the functions a formula calls.

## D58. Derived and assumed imports (2026-12-21)

- **Two kinds of import.**
  - *Assumed:* `Formulas.lean` has the axiom `isTheorem_X : IsTheorem Φ φ`, written by
    `extract_book.py`. The evidence is that ACL2 certified the book. Lean never checks
    that a derivation exists.
  - *Derived:* `isTheorem_X` is a theorem. `scripts/derive_proof.py` rebuilds a derivation
    in Kestrel's proof system from ACL2's trace of its proof, and Lean's kernel checks it.
    No axiom says "ACL2 proved this".
- **What each kind trusts.**
  - Both trust that the formula `φ` is a faithful translation of ACL2's theorem, and that
    the Lean meanings of the book's functions (`world`) are the right ones. (Their
    definitions are checked against ACL2's, but the final theorem is only as useful as
    its statement.)
  - An assumed import also trusts that `φ` is provable from `Φ` in Kestrel's system: ACL2
    and the import's route are part of what we trust.
  - A derived import does not trust ACL2, the trace or the script for the theorem's
    validity: Lean checks the generated derivation, and the truth of its premises in our
    model, like any `Φ`. The saved trace only records how we rebuilt the proof from a
    replay in ACL2. Whether that route is exactly ACL2's is a separate question: a wrong
    trace could still lead to a valid derivation of the same formula.
- **Derived is the goal.** An import stays assumed only while the script cannot rebuild
  its proof. `IMPORTS.md` lists the shapes of proof it does not handle yet.
- **How it is done.** `book.txt` marks the theorem `theorem NAME derived`. Then:
  - `extract_book.py` writes the theorem's formula but no axiom;
  - the book's folder keeps the trace, `acl2-trace-<theorem>.sexp`, written by
    `scripts/trace_proof.lisp`;
  - `derive_proof.py` writes `Derivations/<Theorem>.lean` from the trace, `acl2-runes.txt`
    and `dependencies.txt`. Python only proposes each step (the rule, the substitution,
    the premises); the lemmas it uses are in `ACL2Model/Derivation.lean`, and none is
    about a particular book;
  - `Theorems.lean` proves each premise true in the model, and gets the theorem about
    ACL2 values by soundness, as before.
  - CI writes the derivations again and compares them, and `Checks/Derivations.lean`
    compares the size of each with its recorded baseline. `Checks/Axioms.lean` checks that
    the derived results use only Lean's standard axioms.
- **Its own context.** The derivation's context, `ΦAudit`, holds exactly the premises its
  proof used, with the formulas ACL2 states (D57's one context per theorem). It is not the
  book's `Φ`, which the assumed theorems of the book keep. Evaluations on constants, which
  D57 counts as opaque steps, become premises too; Lean proves each one by computing it.
  So for a derived theorem, D57's open question about opaque steps does not arise: every
  step that the derivation needs is either rebuilt from the trace or the import fails.
- **Names.** The derivation keeps the name of the axiom it replaces, `isTheorem_X`, so the
  rest of the book does not change; its type names the new context.
- **The first ones:** `evens-of-cddr`, 2918 applications of Kestrel's rules, and
  `len-of-finalcdr-2`, 640. The second has a type prescription among its premises, a
  named ACL2 fact (class 2): like an evaluation, it is a premise, and Lean proves it true
  in the model.
- **Why:** an axiom says "trust ACL2 and this translation"; a derivation that Lean checks
  removes ACL2 from what we trust, and is evidence of the same kind for every theorem.

## D59. The connection with ACL2Lean's own model (2026-12-23)

- **Chosen:** translate our values into ACL2Lean's (`Value.toSExpr`), and prove that its
  interpreter and our Lean functions give the same results. The steps and the results are
  in `docs/ACL2LEAN-PLAN.md`.
- **ACL2Lean is a Lake dependency,** at commit `2d41c5e`, the one of the two copied files
  (D49). D49 did not depend on it because the two projects use different versions of
  Kestrel's library, and Lake keeps only one: ours. That is a problem for ACL2Lean's
  library `Soundness`, which does not build with our version. Its interpreter does not use
  Kestrel's library, so it is not affected. We import only modules of its library
  `ACL2Lean`.
- **Why not copy the interpreter:** it is about 3,700 lines, against two files in D49.
- **Where the code is:** the general part is in `ACL2Model/ACL2Lean/`, next to the
  instance of D49. The part about the books is in `ACL2Books/ACL2Lean/`, because the model
  does not import the books. Nothing else in the model uses these files.
- **The interpreter gets its definitions from our formulas** (`worldOf`), the ones in
  `Formulas.lean` and Kestrel's axioms. They are not written a second time.
- **From our values to theirs, and only well-formed ones:** ACL2Lean's type has values that
  correspond to none of ours. For example, it has both `ACL2::CAR` and `COMMON-LISP::CAR`,
  which are one symbol in ACL2. Ours has both too, but `WellFormed` excludes the first.

## Requirements for later sub-steps

- **Evaluator contract (sub-step 5 onward).** Evaluation must preserve
  well-formedness: if the variables have well-formed values, so does the
  result. Checking the assignments is not enough, because the instantiation rule
  substitutes terms for variables, so evaluated terms become the new
  assignments. *Decided in sub-step 5:* a preservation theorem (D14). Step 2 must
  prove `PreservesWellFormed` and well-formedness of the constants for the real
  predicate. *Done in sub-step 12:* `preservesWellFormed` and
  `wellFormed_evalConst` (D29). *Used in sub-step 15:*
  `trueInModel_subst_wellFormed` (D41).
- **Later lemma.** A quoted symbol, Kestrel's `Term.symbol s`, evaluates to
  `.symbol s` when `s` is well-formed. *Done in sub-step 12:* `evalTerm_symbol` (D30).
- **Sub-step 6.** Prove `axiomNatpDef` and `axiomCarCons` exactly as Kestrel
  states them, without restating the axioms. `axiomNatpDef` is a formula
  equality (`.eq`), proved with `holds_eq`. `axiomCarCons` is a term axiom,
  standing for the formula `(EQUAL (CAR (CONS X Y)) X) ≠ NIL`, proved through
  ACL2's `EQUAL` with `holds_neq_constNil` and `Value.isNonNil_equal`.

## Summary of the `Value` design (sub-step 3)

The type:

```lean
inductive Value where
  | number (realPart : Rat) (imagPart : Rat)  -- all ACL2 numbers (D4)
  | character (code : UInt8)                  -- the 256 ACL2 characters (D5)
  | string (chars : List UInt8)               -- ACL2 strings (D5)
  | symbol (sym : ACL2.Logic.Symbol)          -- ACL2 symbols, incl. NIL and T (D6)
  | cons (car : Value) (cdr : Value)          -- pairs
deriving DecidableEq
```

- **Principle (D3):** one well-formed representation per ACL2 object, so Lean's
  `=` is ACL2's `equal` on well-formed values.
- **Well-formedness (D6):** kept outside the type. A symbol is well-formed when
  it is stored under its true home package and that package name is non-empty;
  every non-empty package name exists. The import table is a parameter, defined
  later. Values like `⟨"ACL2", "CAR"⟩` are excluded because two of Kestrel's
  built-in axioms would contradict each other on them.
- **No bad atoms (D7):** `bad-atom` and `bad-atom<=` always return `NIL`.
- **Soundness, not completeness:** every formula provable from axioms that are
  true in the model (for a valid package environment and a world that
  preserves well-formedness) is itself true in it, which is all Layers 1 and 2
  need. The converse fails, for example "there
  are no bad atoms" is true in the model but not an ACL2 theorem, and is not
  needed.
- **Carried forward:** evaluation must preserve well-formedness (sub-step 5);
  quoted symbols evaluate correctly for well-formed symbols (later lemma); the
  first axioms are proved exactly as Kestrel states them (sub-step 6).
