# Pilot: one recursive book function (sub-step 12a)

The pilot carries one real recursive ACL2 definition from its source to a
Lean meaning that provably satisfies its exact Kestrel formula, and records
what that takes. Part 1 (this audit trail and the design) has no Lean code;
part 2 adds `ACL2Model/Examples/Pilot.lean` and the findings.

## 1. The functions

- **`make-list-ac`**. `(make-list-ac n val ac)` puts `n` copies
  of `val` in front of `ac`.
  - It recurses on `(1- n)`, so termination is arithmetic, not structural.
  - It calls `zp`, which is not a Kestrel built-in. So the pilot also covers
    a non-recursive book function that it depends on.
  - It is small, in logic mode, and widely used (`make-list` expands to it).
- **`zp`**: `T` unless its argument is a positive integer.

Both are in scope: no mutual recursion, `encapsulate`, `defchoose` or
`defun-sk`. Recursion on `cdr` would be
structural, and functions with explicit `:measure`s on ordinals need
`o<`, which comes in sub-step 15.

## 2. The ACL2 source events

**Where from:** ACL2's public repository, `https://github.com/acl2/acl2`,
commit `eb75fbad80372fe0822cc7c2733744579213e2d2` (2026-12-11), file
`axioms.lisp`. Both events are in the logic (`#+acl2-loop-only`) part of
the source.

`axioms.lisp`, lines 3804–3809:

```lisp
(defun zp (x)
  (declare (xargs :mode :logic
                  :guard (and (integerp x) (<= 0 x))))
  (if (integerp x)
      (<= x 0)
    t))
```

`axioms.lisp`, lines 21322–21326:

```lisp
(defun make-list-ac (n val ac)
  (declare (xargs :guard (and (integerp n)
                              (>= n 0))))
  (cond ((zp n) ac)
        (t (make-list-ac (1- n) val (cons val ac)))))
```

The guards play no role in the logic: they don't change the definitional
axiom. `zp` also has a raw Lisp definition (`#-acl2-loop-only`,
`(int= x 0)`), which is only for execution and is not part of the logic.

**Packages.** Both events are read in the `ACL2` package. None of `ZP`,
`MAKE-LIST-AC`, `N`, `VAL`, `AC` and `X` is among the 973 symbols that
`ACL2` imports from `COMMON-LISP` (checked against Kestrel's
`CommonLispSymbols.lean`). So all of them are `ACL2::` symbols.

## 3. The translated forms (derived by hand, later confirmed by ACL2)

This was done without an ACL2 installation: the macros were expanded by hand
from their definitions in the same `axioms.lisp`. ACL2 8.7 has since confirmed
both results (section 7).

### `zp`

1. `(<= x 0)`. The macro `<=` (line 3767) is
   `(list 'not (list '< y x))`, so this becomes `(not (< 0 x))`.
2. `t` and `0` in a term are constants. Translation quotes them: `'T` and
   `'0`. (Translation also uppercases symbols.)

Translated body:

```lisp
(IF (INTEGERP X) (NOT (< '0 X)) 'T)
```

### `make-list-ac`

1. `(cond ((zp n) ac) (t ...))`. The macro `cond` (line 2427) calls
   `cond-macro` (line 2400):
   - first clause `((zp n) ac)`: its test is not `t`, and it has a
     second element, so it becomes `(if (zp n) ac <rest>)`;
   - `<rest>` is the clause `(t ...)`: its test is `t` and it is the last
     clause, so it becomes its second element, the recursive call itself.

   Result: `(if (zp n) ac (make-list-ac (1- n) val (cons val ac)))`.
2. `(1- n)`. The macro `1-` (line 4893) is `(list '- x 1)`, giving
   `(- n 1)`.
3. `(- n 1)`. The macro `-` (line 2215), in its two-argument case with a
   numeric constant `y`, folds the constant: it computes `(unary-- 1)`,
   which is `-1`, and puts it first. The result is `(binary-+ -1 n)`. Its
   comment says so: "(- x 1) expands to (binary-+ -1 x)".
4. `-1` is quoted: `'-1`.

Translated body:

```lisp
(IF (ZP N) AC (MAKE-LIST-AC (BINARY-+ '-1 N) VAL (CONS VAL AC)))
```

**Caveat:** this is a reading of the macros by hand. Check 1 in section 7 compares
it with the body ACL2 stores. An automated extractor must take the
translated body from ACL2 itself, never re-derive it.

## 4. The Kestrel formulas

Kestrel's logic has no `defun`, so there is no rule saying what formula a
definition adds. We use the form of Kestrel's own definition axioms, such
as `axiomNatpDef`:

```lean
def axiomNatpDef : Formula :=
  .eq (callNatp varX) (Term.and [callIntegerp varX, .leq constZero varX])
```

That is, `.eq (call f formals) body`, with each formal as a variable and the
body written with Kestrel's abbreviations.

The pilot formulas, with two new call abbreviations (in our file, not
Kestrel's):

```lean
def callZp (t : Term) : Term :=
  .call (acl2Sym "ZP") [t]

def callMakeListAc (t1 t2 t3 : Term) : Term :=
  .call (acl2Sym "MAKE-LIST-AC") [t1, t2, t3]

def zpDef : Formula :=
  .eq (callZp varX)
      (callIf (callIntegerp varX)
              (callNot (callLessThan constZero varX))
              symT)

def makeListAcDef : Formula :=
  .eq (callMakeListAc varN (varName "VAL") (varName "AC"))
      (callIf (callZp varN)
              (varName "AC")
              (callMakeListAc (callBinaryPlus (Term.int (-1)) varN)
                              (varName "VAL")
                              (callCons (varName "VAL") (varName "AC"))))
```

**How the translated form maps to these formulas.** Each rule is part of
the extraction we will have to trust:

| Translated form | Kestrel term | Note |
|---|---|---|
| variable `X` | `varName "X"` (`varX`, `varN` when Kestrel names it) | Kestrel's variables are `ACL2::` symbols |
| call `(f a1 … an)` | `.call f [a1, …, an]` (`callIf`, `callZp`, …) | symbol with its package, arity = number of arguments |
| `'0`, `'1` | `constZero`, `constOne` | Kestrel's constants |
| other quoted numbers, e.g. `'-1` | `Term.int (-1)`, i.e. `(UNARY-- 1)` | Kestrel has no constant for `-1`. Its own axioms write `Term.int (-1)` (e.g. `axiomIntegerStep`). |
| `'T`, `'NIL` and other quoted symbols | `symT`, `Term.symbol …` | `constNil` is the constant `nil`; we use `symT` because the source has `'T` |
| `(defun f formals body)` | `.eq (call f formals) body` | a formula equality, as `axiomNatpDef` |

Two consequences:
- **The Kestrel formula is not literally the translated term.** The
  quoted `'-1` becomes the term `(UNARY-- '1)`. The model evaluates both to
  `-1`, but an extractor must apply the same quoting rule as Kestrel.
- **Abbreviations don't matter.** `callNot (callLessThan constZero varX)` is
  the same `Term` as Kestrel's `.leq varX constZero`, since abbreviations
  are definitions. Part 2 checks this with `rfl`.

The alternative form, a term axiom `(EQUAL (ZP X) body) ≠ NIL`, is
equivalent in the model (D15), but `.eq` matches Kestrel's definition
axioms.

**Pinned Kestrel revision:** `cc36d7b` when the pilot was done; rechecked by
rebuilding at `130d6c3`, the revision now in PLAN.md (D47).

## 5. The Lean design

### Meanings by transcription

Each Lean meaning is transcribed from the translated body, with these
rules:
- a call of a built-in becomes the Lean built-in (`Builtin.integerp`, …);
- a call of a pilot function becomes its Lean meaning (not a dictionary
  lookup);
- a quoted constant becomes its value;
- `(IF c a b)` becomes `if c = .nil then b else a`. This is the definition
  of `Builtin.«if»`, but Lean evaluates only the chosen branch, and the
  branch can use the hypothesis `c = .nil` or `c ≠ .nil`. Recursion needs
  both properties.

```lean
def zp (x : Value) : Value :=
  if Builtin.integerp x = .nil then .t
  else Builtin.not (Builtin.lessThan (.number 0 0) x)

def makeListAc (n val ac : Value) : Value :=
  if h : zp n = .nil then
    makeListAc (Builtin.binaryPlus (.number (-1) 0) n) val (.cons val ac)
  else ac
termination_by natMeasure n
decreasing_by …  -- see below
```

This is a change from D8 for book functions. For a built-in, the axiom is
a specification, and defining the function independently tests it. For a
book function, the defining equation is the definition. Transcription is
what an importer would do, and the proof then checks the transcription
against the exact formula.

### The termination measure

- `natMeasure n` is `re.num.toNat` when `n` is a rational `.number re 0`,
  and `0` otherwise. On non-negative integers it equals ACL2's
  `(acl2-count n)`, which is `n`. That is the only place where it has to
  decrease.
- **Why Lean accepts it:** the recursive call happens only when
  `zp n = NIL`, that is when `n` is an integer `k > 0`. Then the argument
  `(BINARY-+ -1 n)` is the integer `k - 1 ≥ 0`, whose measure `k - 1` is
  less than `k`. The `decreasing_by` proof shows exactly this, from the
  hypothesis `h`.
- Lean compiles this as well-founded recursion. `#guard` runs compiled code,
  so it can still compute results, e.g. `(make-list-ac 3 'A NIL)`. But the
  kernel does not unfold well-founded definitions (as with `List.mergeSort`,
  D27), so proofs use Lean's equation lemma, `makeListAc.eq_1` or
  `unfold`, never `rfl` or `decide`.
- The alternative is structural recursion on a natural number, through a
  helper that repeats `cons` `k` times. Lean would then need no measure,
  but the definition would no longer mirror the ACL2 body, and the
  defining formula would need an extra lemma. We chose the measure, which is
  closer to what an importer would generate.

### The world

```lean
def pilotWorld : Dictionary := fun f arity =>
  if f = acl2Sym "ZP" ∧ arity = 1 then some (unary zp)
  else if f = acl2Sym "MAKE-LIST-AC" ∧ arity = 3 then some (ternary makeListAc)
  else none
```

- `ACL2::ZP` with 1 argument and `ACL2::MAKE-LIST-AC` with 3 arguments.
- Neither is a built-in, so the built-in table never shadows them (D11).

## 6. The termination question

### The measure conjecture

`make-list-ac` declares no `:measure`. ACL2 then guesses
`(acl2-count n)`, using the formal that the test `(zp n)` controls and that
the recursive call changes. Under ACL2's definitional principle ([PDL],
with today's ordinal functions in place of the paper's `e0-ordinalp` and
`e0-ord-<`), admitting the definition requires:

```lisp
(O-P (ACL2-COUNT N))

(IMPLIES (NOT (ZP N))
         (O< (ACL2-COUNT (BINARY-+ '-1 N))
             (ACL2-COUNT N)))
```

(This is a reconstruction. The guessed measure and the exact form should
be confirmed in ACL2, e.g. with `:pe make-list-ac`, which shows the
justification.)

**Functions it mentions:** `O-P`, `O<`, `ACL2-COUNT`, `ZP`, `BINARY-+`,
`NOT`, `IMPLIES`. Through their definitions it also needs `O-FINP`,
`O-FIRST-EXPT`, `O-FIRST-COEFF`, `O-RST`, `REALPART`, `IMAGPART`,
`NUMERATOR`, `DENOMINATOR`, `CHAR-CODE`, `LENGTH` and others.
`ACL2-COUNT` is in sub-step 14 and the ordinal functions in sub-step 15.

### Is getting termination from ACL2's proof circular?

**Not literally:**
- the conjecture does not mention `MAKE-LIST-AC`;
- it is proved in the world just before the `defun`, which contains `zp`
  but not the definition of `make-list-ac`.

So its context `Φ` does not contain the definition being built.

**But it isn't usable as it stands, for four reasons:**
1. **Lean needs termination when the `def` is made,** before the dictionary
   exists. Soundness speaks about a model, and our model needs the
   dictionary. Using the ACL2 proof would mean:
   - applying soundness in a smaller model without `make-list-ac`;
   - a lemma that truth of a formula depends only on the dictionary
     entries of the symbols it calls;
   - well-foundedness of `O<` on the model's ordinals;
   - and building the function by well-founded recursion on that relation.
2. **It would add an axiom.** The step "the conjecture is true" would come
   from a Layer 0 axiom `IsTheorem Φ conjecture`. The Lean meaning would then
   depend on that axiom, which breaks the pilot's success condition.
3. **It needs sub-steps 14 and 15** (`acl2-count`, `o<`, `o-p`) first.
4. **ACL2 may not have proved it.** ACL2 builds `axioms.lisp` in two passes
   with proofs skipped (`interface-raw.lisp`, comment near line 9838: pass 1
   uses `ld-skip-proofsp` `'initialize-acl2`, "skipping proofs"; pass 2
   defaults to `'include-book`). Only a special build (`make proofs`, or
   `pass-2-ld-skip-proofsp nil`) proves its way through the sources. So in a
   standard ACL2 there may be no proof of this conjecture to extract. That
   matters for any function from ACL2's own sources, unlike functions from
   certified books.

**Recommendation:** prove termination directly in Lean, with a measure
derived from ACL2's (here `acl2-count` restricted to the integers, where
the recursion happens). Use ACL2's measure as a hint for the importer, not
as a trusted fact. Part 2 tests this.

## 7. What the audit trail claims, and the two checks behind it

**The claim:** ACL2 admitted the source events (sections 2 and 3), and the
Kestrel formulas of section 4 faithfully represent their definitional
axioms in the recorded context:
- ACL2's `axioms.lisp` at commit `eb75fbad`;
- the `ACL2` package with its 973 imports;
- Kestrel at `cc36d7b` (rechecked at `130d6c3`, D47).

The claim rests on two separate checks. Neither can replace the other.

1. **ACL2's stored body matches the recorded translation.**
   - **How:** in ACL2, `(body 'acl2::zp nil (w state))` and
     `(body 'acl2::make-list-ac nil (w state))` return the translated
     bodies ACL2 actually stores. Compare them with section 3.
   - **What it catches:** a misread source or a wrong macro expansion, for
     example `-1` read as `1`, or the branches of `cond` swapped.
   - **Status: done (2026-12-16), with ACL2 8.7.** Both stored bodies are the
     ones in section 3. The source of the two functions is the same in 8.7 and
     in the newer version on GitHub.
2. **Lean proves that each encoded constant has the intended value.**
   - **How:** the lemmas `evalTerm_int`, `evalTerm_rat` and
     `evalTerm_complex` in `Quoted.lean` (part 2). For example,
     `Term.int (-1)` evaluates to `-1`.
   - **What it proves:** the quoting rule itself, from a value to a
     Kestrel term, is correct for every value.
   - **What it cannot catch:** a wrong value given to the rule. If the
     source were misread as `'1`, Lean would faithfully prove facts about
     `Term.int 1`. Only check 1 catches that.

The proofs of part 2 then show that the Lean meanings satisfy these exact
formulas. That is a fact about the formulas as recorded, so checks 1 and 2
are what connect it to ACL2.

## 8. Findings (part 2)

**Result.** In `ACL2Model/Examples/Pilot.lean`, Lean checks the exact formulas of
section 4 (`zpDef`, `makeListAcDef`):
- they are true for every valid environment, for `WellFormed env`, and for
  the dictionary `pilotWorld`;
- the dictionary preserves well-formedness (`pilotWorld_preserves`);
- every definition and theorem depends only on `propext`,
  `Classical.choice` and `Quot.sound`, including `makeListAc`, so the
  Lean meanings add no axiom of their own.

The existing model files did not change. `Quoted.lean` gained three
lemmas, `evalTerm_int`, `evalTerm_rat` and `evalTerm_complex` (check 2 of
section 7), and `ACL2Model.lean` gained one import.

### What worked as planned

- **Book functions plug in.** Calls of `ZP` and `MAKE-LIST-AC` go to the
  world, and their `evalTerm_call…` lemmas hold by `rfl`. That
  includes the search of the built-in table, which finds nothing.
- **The defining formulas are short proofs:**
  - `zpDef`: unfold the calls, then `rfl`. The transcription is the body
    with `IF` unfolded.
  - `makeListAcDef`: unfold the calls, rewrite the quoted `-1` with
    `evalTerm_int`, unfold `makeListAc` once by its equation lemma, and
    split on `(zp n)`.
- **Preservation** follows by the induction principle that Lean generates
  for the definition (`makeListAc.induct`).
- **Computation still works:** 22 `#guard` checks, including the cases
  where `n` is 0, a negative number, a fraction, a complex number, a
  non-number or a small positive integer, and calls through `evalTerm`.
  No proof needed computation.

### What was harder than expected

- **The termination proof was the only real hand work,** about 30 lines.
  Its idea is simple: `zp n` is `NIL` only for an integer `k > 0`, and then
  `n - 1` is `k - 1`. The work was all in moving between `Nat`, `Int` and
  `Rat`:
  - `simp` turned `↑(k - 1)` back into `↑k - 1` before the numerator lemma
    could fire, so the two measures had to be computed with explicit
    rewrites;
  - core Lean's `Rat` lemmas were needed again (`Rat.add_zero`, D17);
  - Mathlib's `Rat.num_div_den` is not available without new imports, so
    we used core's `Rat.num_divInt_den` and `Rat.divInt_eq_div`.
- **The quoted-number lemmas** had the same cast problems. `grind`, which
  is in core Lean, closed the field arithmetic (`p · (q / (q · q)) = p / q`)
  without any Mathlib import.

### Mechanical (could be automated) versus hand work

| Step | Kind |
|---|---|
| `call…` abbreviations and variables, from name, package and arity | mechanical |
| Kestrel formula from the translated body (table in section 4) | mechanical |
| Lean meaning, transcribed from the translated body | mechanical, apart from the measure |
| Dictionary entry and `evalTerm_call…` lemma (`rfl`) | mechanical |
| Proof of the defining formula | mechanical: one fixed tactic pattern |
| Preservation of well-formedness | mechanical: induction on the definition, plus well-formedness of the built-ins |
| `#guard` checks | mechanical, but the expected values must come from ACL2 |
| **Termination measure and its decrease proof** | **hand work** |

### What would have to be extracted from ACL2

For each event, in dependency order:
- the function symbol with its package, and its formals with their
  packages;
- the translated body, from `(body 'f nil (w state))`;
- the measure, from the `justification` property
  (`(getpropc 'f 'justification nil (w state))`), as a hint for the Lean
  measure;
- the defun-mode, which must be `:logic`;
- the context: the ACL2 commit, the package environment (its `defpkg`s),
  and the events the function depends on.

Check 1 of section 7 was done later, with ACL2 8.7.

### The circularity question

Answered as in section 6:
- ACL2's measure conjecture is not literally circular, because its context
  does not contain the definition of `make-list-ac`;
- but using it would make the Lean meaning depend on a Layer 0 axiom, and
  it would need `acl2-count` and the ordinals first;
- and for functions from ACL2's own sources it may not even have been
  proved.

The pilot shows that this route isn't needed: Lean proved termination
directly, and `#print axioms` confirms the meaning adds nothing.

### What this changed in PLAN.md

The pilot led to four changes, now part of the plan:

1. **Dictionary extension (before Step 4).** Each formula here is proved for
   one dictionary, `pilotWorld`. When books are combined, the dictionary
   grows. A lemma is needed: the truth of a formula depends only on the
   dictionary entries of the `(symbol, arity)` pairs it calls. Theorems
   proved with a smaller dictionary then carry over to a larger one that
   agrees on those entries. *Moved later to Step 4a:* the first book does not
   need it.
2. **Termination lemmas for common ACL2 idioms (sub-step 14).** With
   `acl2-count` in the model, add lemmas that it decreases in the usual
   recursion patterns: `(zp n)` with `(1- n)`, `(endp x)` or `(consp x)`
   with `(cdr x)`, and `car`/`cdr` on a pair. The pilot's
   `natMeasure_decreases` is the first one. An importer could then
   discharge `decreasing_by` automatically in the common cases, and leave
   only unusual measures as hand work.
3. **An ACL2 installation for extraction (before Step 4).** Check 1 needs
   it, and so does extracting translated bodies and measures. Re-derived
   bodies, like section 3, should not be used.
4. **Scope of D8.** D8 ("define from meaning") applies to built-ins. Book
   functions are transcribed from their translated bodies (D33).
