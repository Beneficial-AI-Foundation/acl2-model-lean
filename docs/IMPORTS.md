# Imported theorems: what we trust, and why

Each theorem in `ACL2Books/` rests on one axiom, `IsTheorem Φ φ`, unless it is *derived*:
then Lean checks a derivation of it, and no axiom is needed (D58, and "Derived imports"
below). For each assumed theorem, this file says why we propose this context `Φ`. The
assumed theorems of one book share their `Φ`. How books are imported is in D55 of
`DECISIONS.md`.

**Derived so far: `evens-of-cddr` and `len-of-finalcdr-2`.** The other 18 imports are
assumed; "Which imports can be derived" below says why each one still is.

**We always follow ACL2's own proof (D57).** `Φ` holds the definitions and the helper
theorems that ACL2's proof used, never an argument of our own instead. The sections of
`evens-and-odds` below describe the import before D57, with arguments on paper for some
theorems; all 13 theorems are to be checked again by ACL2's route.

**Pending re-audit under D57: every assumed import,** the 3 theorems of `make-list-ac`,
3 of the 4 of `finalcdr` and 12 of the 13 of `evens-and-odds` (18 in all). Their sections
below were written before D57. `evens-of-cddr` and `len-of-finalcdr-2` are derived, so they
need no re-audit.
For each book, `acl2-runes.txt` saves the rules that ACL2's proofs used, and
`dependencies.txt` sorts each one into three classes: an exact match (a formula of `Φ`,
a Kestrel axiom, or a theorem imported earlier), a named ACL2 fact, or an opaque step.
The report does not count reasoning that ACL2 never names at all, such as its
propositional steps. No theorem is yet without reported opaque dependencies: each one has
at least one opaque step, in its own proof or in a helper's. The checker sees only what
ACL2 reports, so even a theorem without one would not have a complete proof on record.

**Books that load other books.** *This paragraph describes the import of
evens-and-odds as it was done before D57; under D57, the helper theorems that ACL2's
proofs used are imported too.* A book can load other books with `include-book`.
`evens-and-odds` loads all of its books with `local`: ACL2 uses the theorems of the loaded
books as rules while it checks the book, but they are not part of what the book exports,
and including the certified book does not load them. We import none of them in Lean: they
get no Lean file and no axiom. A non-local `include-book` would not change what we trust
either, since we import only the theorems listed in `book.txt`.

`scripts/extract_book.py` finds the loaded books, directly or not, from their
`include-book` forms, and lets ACL2 certify copies of all of them in a temporary folder,
the loaded books first, so that no old certificate is used. `acl2-output.txt` lists each
book that was certified, with the SHA-256 of its source. This is evidence that ACL2 proved
each theorem of the book. What we trust is still only `IsTheorem Φ φ`: that `φ` can be
derived in Kestrel's proof system from the definitions in `Φ` and the built-in axioms.
ACL2's proof log shows the rules it used, including rules from the loaded books; the log
does not give a derivation in Kestrel's system. For each theorem, the section below
explains how the facts it relies on follow from `Φ` and the built-in axioms, or lists
them as part of what we trust.

## Derived imports

A derived theorem (D58) rests on a derivation in Kestrel's proof system that Lean checks:
`Derivations/<Theorem>.lean` in the book's folder, written by `scripts/derive_proof.py`.

**What is trusted:** only that the formula `φ` translates ACL2's theorem faithfully, and
that `world` gives the book's functions their right meaning. ACL2, its trace and the
script are not trusted for the theorem's validity: Lean checks the generated derivation
and the truth of its premises in our model.

**The evidence:** the trace of ACL2's proof, `acl2-trace-<theorem>.sexp`, which
`scripts/trace_proof.lisp` writes. It records, for each step of the proof, the clause
before and after, the rules ACL2 cited, and every evaluation on constants, including those
that ACL2 does not record itself. The trace is not made by `extract_book.py` yet: it comes
from a replay of the theorem's event, made by hand (see the section of each derived
theorem). The saved trace records how we rebuilt the proof from that replay; CI checks
that the derivation is regenerated from it. Lean checks the derivation, so a wrong trace
cannot make a false theorem, but it could still lead to a valid derivation by a route
that is not exactly ACL2's.

**What the script handles.** A proof in which ACL2 rewrites the goal's one literal, and
then either the result is `'T`, or it splits the result on one test and closes each
clause. The rewrites use definitions, rules with at most one hypothesis, Kestrel's
built-in axioms (as terms or as formulas), evaluations on constants, and type
prescriptions with no hypothesis whose formula is `p` or `(NOT p)`. Such a prescription
decides the test `p` of an `IF`: `(NOT p)` gives `p = NIL` through `axiomNotDef` and
`axiomIfDefNotNil` (`ctx_nilOfNot` in `ACL2Model/Derivation.lean`).

**What the script does not handle yet.** It stops, rather than guessing, on these shapes
of proof:

1. rewriting inside one branch of an `IF` whose test is not decided, so that an equality
   holds only under that branch's hypothesis;
2. a case split inside a term whose two branches become equal, which is how ACL2's
   preprocessing closes a clause written as one `IF` term (see difference 1 of
   `evens-of-cddr`);
3. a proof that splits on more than one test, or splits again inside a branch;
4. congruence for a function of more than 3 arguments;
5. a rule with more than one hypothesis;
6. preprocessing that changes the goal, most often into a clause of several literals:
   `(IMPLIES h c)` becomes the clause `(NOT h) ∨ c`, and `IFF` and simple definitions such
   as `ODDS` are opened;
7. a type prescription with a hypothesis, or whose formula is not `p` or `(NOT p)`;
8. induction, ACL2's type reasoning (the fake rune), linear arithmetic, tau and
   destructor elimination;
9. a helper theorem: a rule proved in a loaded book or earlier in the same book.

It also stops on a test that is a constant other than `'T` or `NIL`. Shapes 1 to 7 need a
lemma in `ACL2Model/Derivation.lean` or a case in the script, not new evidence. Shapes 8
and 9 need more: what the trace records, a decision on the opaque steps (class 3), or the
helper's own import.

### Which imports can be derived

A survey of all 20 imports: each proof was traced again by replay (in scratch, as for
`evens-of-cddr`), and the script was run on the trace. "Where it stops" is the first step
that the script could not rebuild; "also needs" lists what ACL2's proof uses beyond it,
from ACL2's proof output and `dependencies.txt`. The size is the number of applications of
Kestrel's rules in the derivation, which `Checks/Derivations.lean` checks.

| Theorem | Import | Where the script stops | The proof also needs | Size |
| --- | --- | --- | --- | --- |
| `len-of-make-list-ac` | assumed | the goal's first rewrite: the rules do not give ACL2's result | induction, linear arithmetic, type reasoning, `FOLD-CONSTS-IN-+` (`SYNTAXP`) | |
| `true-listp-of-make-list-ac-type` | assumed | preprocessing (`IMPLIES`) | induction, type reasoning | |
| `character-listp-of-make-list-ac` | assumed | rewriting under an undecided `IF` (shape 1) | induction, type reasoning | |
| `finalcdr-iff` | assumed | preprocessing (`IFF`), then two clauses of two literals | induction | |
| `len-of-finalcdr-2` | **derived** | | | 640 |
| `nthcdr-of-len-same` | assumed | the first simplification leaves the goal unchanged | induction, type reasoning, `FOLD-CONSTS-IN-+` (`SYNTAXP`) | |
| `equal-of-append-same-arg1` | assumed | type reasoning in the goal's first rewrite | induction, tau | |
| `symbol-listp-of-evens` | assumed | induction first (an `:induct` hint) | 4 helpers | |
| `cons-of-evens` | assumed | the first simplification leaves the goal unchanged | induction, type reasoning | |
| `symbol-listp-of-odds` | assumed | preprocessing (`ODDS`), then tau closes the goal | tau, 1 helper | |
| `cons-of-odds` | assumed | preprocessing (`ODDS`) | several clauses, induction, linear arithmetic, type reasoning, tau, 1 helper of this book | |
| `intersection-equal-when-intersection-equal-of-evens` | assumed | preprocessing (`IMPLIES`) | induction, destructor elimination, type reasoning, 5 helpers | |
| `intersection-equal-when-intersection-equal-of-odds` | assumed | preprocessing (`ODDS`, `IMPLIES`) | tau, 3 helpers (1 of this book) | |
| `evens-of-cddr` | **derived** | | | 2918 |
| `not-intersection-equal-when-…-of-odds` | assumed | preprocessing (`IMPLIES`) | induction, type reasoning, tau, 4 helpers | |
| `not-member-equal-of-evens-when-not-member-equal` | assumed | preprocessing (`IMPLIES`) | induction, type reasoning, 4 helpers | |
| `not-intersection-equal-of-evens-and-odds-when-…` | assumed | preprocessing (`IMPLIES`) | induction, type reasoning, 4 helpers (1 of this book) | |
| `not-member-equal-of-odds-when-not-member-equal` | assumed | preprocessing (`IMPLIES`) | 1 helper of this book, with one hypothesis | |
| `no-duplicatesp-equal-of-evens` | assumed | induction first (an `:induct` hint) | type reasoning, 6 helpers (2 of this book) | |
| `no-duplicatesp-equal-of-odds` | assumed | preprocessing (`ODDS`), then tau closes the goal | tau | |

In short: 2 derived and 18 assumed. Induction is in 14 of the 18 proofs, ACL2's type
reasoning in 12, tau in 6 and helper theorems in 10; no proof needs only one of the
shapes 1 to 7. Without induction, three proofs end with tau (`symbol-listp-of-odds`,
`intersection-equal-when-intersection-equal-of-odds`, `no-duplicatesp-equal-of-odds`), and
one, `not-member-equal-of-odds-when-not-member-equal`, needs only preprocessing and one
helper of the same book, `not-member-equal-of-evens-when-not-member-equal`, which is itself
assumed. `len-of-finalcdr-2` was the one proof without induction that one new shape, type
prescriptions, unblocked.

### What induction would need

Kestrel's rule `IsTheorem.induction p qs σss m` proves `p` from four kinds of premise: the
base case `(IMPLIES (AND (NOT q₁) … (NOT qₖ)) p)`; one step `(IMPLIES (AND qᵢ p/σᵢ₁ …) p)`
for each recursive case; the ordinal condition `(O-P m)`; and the measure conditions
`(IMPLIES qᵢ (O< m/σᵢⱼ m))`. For an induction on `(EVENS L)`, for example: one case,
`q₁ = (CONSP L)`, `σ₁₁ = {L := (CDR (CDR L))}`, and `m = (ACL2-COUNT L)` (D38). Our
soundness theorem already covers this rule. The steps:

1. **The scheme.** The trace does not record which scheme ACL2 chose. `trace_proof.lisp`
   would also record it: the tests, the substitutions of the recursive calls, and the
   function whose `:INDUCTION` rune it is.
2. **The measure facts.** ACL2 proved `(O-P (ACL2-COUNT L))` and the measure conditions
   when it admitted the function, not in the theorem's proof: they are named ACL2 facts
   (class 2). They would be premises, each proved true in the model, where `O-P`, `O<` and
   `ACL2-COUNT` already have their meanings, with the lemmas of
   `ACL2Model/Termination.lean`.
3. **Clauses.** ACL2 states each case of the induction as a clause of several literals
   (`(CONSP L) ∨ p` for the base case). A lemma in `ACL2Model/Derivation.lean` would turn
   Kestrel's premise, an `IMPLIES` term, into that clause, with `axiomImpliesDef` and the
   definitions of `IF` and `NOT`.
4. **The cases themselves.** Each one is a whole simplification of a clause of several
   literals, so shape 6 is needed first.

None of the 14 proofs with induction needs only these: each also has ACL2's type reasoning,
tau, linear arithmetic or helper theorems, except `finalcdr-iff`, which needs induction,
shape 6, and type prescriptions whose formulas are not of the handled form.

## `len-of-make-list-ac`

**The book:** `kestrel/lists-light/make-list-ac`, certified with ACL2 8.7. ACL2's
answers are in `ACL2Books/ListsLight/MakeListAc/acl2-output.txt`.

**The theorem `φ`:**

```lisp
(EQUAL (LEN (MAKE-LIST-AC N VAL ACC)) (BINARY-+ (NFIX N) (LEN ACC)))
```

**The context `Φ`:** the definitions of `ZP`, `NFIX`, `MAKE-LIST-AC`, `EQ` and
`TRUE-LISTP`. It is shared by the three theorems of the book. This theorem needs only the
first three definitions.

### What exactly is assumed

The assumption is precisely `IsTheorem Φ φ`: in Kestrel's proof system, `φ` can be
derived from the formulas in `Φ`, Kestrel's built-in axioms and the inference
rules. ACL2's certification is **evidence** for this, not a proof of it. ACL2 does not
print a derivation in this proof system. It prints the names of the rules it used, and
some of its reasoning is built into its code. The rest of this section checks those
rules by hand.

`Φ` has what the three theorems of the book need together, so for one theorem it can have
more than is needed. This is safe, for two reasons:

- A larger `Φ` makes the assumption weaker, not stronger: what can be derived from fewer
  formulas can also be derived from more (Kestrel's `IsTheorem.mono`).
- A false formula in `Φ` would make the assumption useless, since everything could be
  derived from it. But we prove every formula of `Φ` true in the model
  (`trueInModel_Φ`), and soundness asks for this proof.

The price is one more such proof for each formula that is added.

### The rules that ACL2 used

This is the full list from ACL2's proof log, obtained by certifying the book.

| Rule in the log | Where it comes from |
| --- | --- |
| definitions of `MAKE-LIST-AC`, `NFIX` | `Φ` |
| `ZP-COMPOUND-RECOGNIZER`, and `ZP` computed on constants | the definition of `ZP` in `Φ`, see below |
| definitions of `FIX`, `LEN`, `NOT` | `axiomFixDef`, `axiomLenDef`, `axiomNotDef` |
| `ASSOCIATIVITY-OF-+`, `COMMUTATIVITY-OF-+`, `UNICITY-OF-0`, `CDR-CONS` | `axiomAssociativityOfPlus`, `axiomCommutativityOfPlus`, `axiomUnicityOf0`, `axiomCdrCons` |
| `COMMUTATIVITY-2-OF-+` | not an axiom; follows from associativity and commutativity |
| `FOLD-CONSTS-IN-+` and the definition of `SYNP` | associativity, see below |
| type prescription of `LEN` (the length is a natural number) | not an axiom; follows from `axiomLenDef` and `axiomIntegerStep`, by induction |
| `<`, `BINARY-+`, `INTEGERP`, `NOT` computed on constants | the axioms about numbers, and `axiomNotDef` |
| induction suggested by `MAKE-LIST-AC` | Kestrel's induction rule, see below |
| two "fake" rules, for linear arithmetic and for types | not formulas: ACL2's built-in reasoning about numbers, see below |

For the definitions and axioms in the third and fourth rows, Lean confirmed that ACL2's
stored form, translated by our script, is equal to Kestrel's axiom. So five entries are
**not** built-in axioms themselves, and need an argument: `COMMUTATIVITY-2-OF-+`, the
type of `LEN`, the induction, and the two kinds of built-in reasoning.

### `ZP` is used only through other rules

The log does not list the definition of `ZP`. It lists `ZP-COMPOUND-RECOGNIZER`:

```lisp
(EQUAL (ZP X)
       (IF (NOT (INTEGERP X)) (NOT (INTEGERP X)) (NOT (< '0 X))))
```

This follows from the defining equation, `(ZP X) = (IF (INTEGERP X) (NOT (< '0 X)) 'T)`:

- if `X` is an integer, both sides are `(NOT (< '0 X))`;
- if it is not, the left side is `T`, and so is `(NOT (INTEGERP X))`.

The value of `ZP` on a constant also follows from the equation, by computing
`INTEGERP`, `<` and `NOT`. So `ZP`'s definition has to be in `Φ`, and it is enough.

### `SYNP` is not needed

`FOLD-CONSTS-IN-+` is stored as an implication:

```lisp
(IMPLIES (IF (SYNP …) (SYNP …) 'NIL)
         (EQUAL (BINARY-+ X (BINARY-+ Y Z)) (BINARY-+ (BINARY-+ X Y) Z)))
```

The two `SYNP` hypotheses tell the prover when to use the rule: only if `X` and `Y` are
constants. In the logic, `SYNP` always returns `T`, so they say nothing. The conclusion
is associativity of `+`, read from right to left, and it holds without them. So a
derivation can use associativity directly, and `SYNP` does not have to be in `Φ`.

### The induction

Kestrel's rule needs a measure that gets smaller. ACL2's measure is `(ACL2-COUNT N)`.
The recursive call is made only when `(ZP N)` is `NIL`, so `N` is a positive integer, and
the count goes from `N` to `N - 1`. Its definition is built in (`axiomAcl2CountDef`,
`axiomIntegerAbsDef`), and so are those of `O-P` and `O<`.

Certifying the book does not check this again, because `MAKE-LIST-AC` comes with ACL2. As
a test, we gave ACL2 the same definition under another name, and it accepted it.

### The built-in reasoning about numbers

One fact here deserves attention: **there is no integer strictly between 0 and 1**. ACL2
has it in its code, and Kestrel's formalization does not have it as an axiom. The theorem
needs it. If `1/2` were an integer, `(MAKE-LIST-AC 1/2 VAL NIL)` would have one element,
but `(NFIX 1/2)` would be `1/2`.

It does follow from Kestrel's axioms. This is our argument on paper; neither Lean nor
ACL2 checked it. Call an integer that is not negative a natural number.

- *The sum of two naturals `a` and `b` is an integer.* `(ACL2-COUNT (CONS a b))` is
  `1 + a + b`, and a count is an integer (`axiomAcl2CountType`). Subtract 1
  (`axiomIntegerStep`).
- *If `x` is an integer and `0 < x < 1`, then `1 - x` is an integer.* It is the count of
  the negative integer `x - 1`.
- *So, for a natural `a ≥ x`, `a - x` is a natural:* it is `a + (1 - x) - 1`.
- *Claim: there are no integer `x` and naturals `a` and `k` with `0 < x < 1` and
  `1 = a + k·x`.* By induction. The measure is the ordinal `ω·x + a`, which ACL2 writes
  `((1 . x) . a)`: its exponent is 1, its coefficient `x` is a positive integer, and its
  tail `a` is a natural, as `axiomOPDef` requires. `O<` compares the coefficients first,
  and then the tails (`axiomOLessThanDef`).
  - If `a ≥ x`, take `a - x` and `k + 1`, with the same `x`. The coefficient stays the
    same, and the tail gets smaller.
  - If `0 < a < x`, take `a` as the new `x`, with `1` and `0` as the new `a` and `k`. The
    coefficient gets smaller.
  - If `a = 0`, then `1 = k·x`. Apply `axiomLowestTerms` twice, both times to the rational
    0. Its numerator is 0, because 0 is its numerator divided by its denominator, which
    is positive (`axiomRationalImplies1`, `axiomRationalImplies2`). The axiom says that a
    positive integer `N` is 1 if the numerator is `N·R` and the denominator is `N·Q`, for
    integers `R` and `Q`.
    - First, `N` is the denominator of 0, with `R = 0` and `Q = 1`. So the denominator
      is 1.
    - Then, `N` is `x`, with `R = 0` and `Q = k`, since the denominator is `1 = k·x`. So
      `x = 1`, which is impossible.
- With `a = 1` and `k = 0`, the claim says that there is no such `x`.

### The whole argument, in short

By induction on `N`, as above, with `ACC` replaced by `(CONS VAL ACC)`:

- If `(ZP N)` is true, `MAKE-LIST-AC` returns `ACC`, and `(NFIX N)` is 0. Then
  `0 + (LEN ACC)` is `(LEN ACC)`, because a length is a number.
- Otherwise `N` is an integer and at least 1, so `(NFIX N)` is `N` and `(NFIX (- N 1))` is
  `N - 1`. The induction hypothesis gives the length `(N - 1) + (1 + (LEN ACC))`, which is
  `N + (LEN ACC)`.

This uses only `Φ` and the built-in axioms. It is an outline, not a formal derivation. A
proof in Kestrel's system, which would replace the axiom, is Part 4 of Step 4 in
PLAN.md.

## `true-listp-of-make-list-ac-type`

**The book and the context `Φ`:** the same as above.

**The theorem `φ`:**

```lisp
(IMPLIES (TRUE-LISTP ACC) (TRUE-LISTP (MAKE-LIST-AC N VAL ACC)))
```

What is assumed, and what ACL2's certification says about it, is as in the first section.

### The rules that ACL2 used

This is the full list from ACL2's proof log for this theorem.

| Rule in the log | Where it comes from |
| --- | --- |
| definition of `MAKE-LIST-AC` | `Φ` |
| `ZP-COMPOUND-RECOGNIZER` | the definition of `ZP` in `Φ`, see the first section |
| type prescription of `MAKE-LIST-AC` (the result is a pair, or it is `AC`) | not an axiom; the argument below does not need it |
| induction suggested by `MAKE-LIST-AC` | Kestrel's induction rule, see the first section |
| a "fake" rule, for types | not a formula: ACL2's built-in reasoning about types, see below |

### The built-in reasoning about `TRUE-LISTP`

**The log does not list the definition of `TRUE-LISTP`.** ACL2 has this function in its
code, as a type: a value is a true list if it is `NIL`, or a pair whose `CDR` is a true
list. The theorem needs one consequence, which follows from the definition in `Φ`:

```lisp
(EQUAL (TRUE-LISTP (CONS VAL ACC)) (TRUE-LISTP ACC))
```

`(CONS VAL ACC)` is a pair (`axiomConspCons`), so the definition gives
`(TRUE-LISTP (CDR (CONS VAL ACC)))`, and this `CDR` is `ACC` (`axiomCdrCons`).

So the definition of `TRUE-LISTP` has to be in `Φ`, although the log does not show it. The
definition of `EQ` is in `Φ` because `TRUE-LISTP` calls `EQ`. The argument here does not
use it: it never looks at the end of the list.

### The whole argument, in short

By induction on `N`, as in the first section, with `ACC` replaced by `(CONS VAL ACC)`:

- If `(ZP N)` is true, `MAKE-LIST-AC` returns `ACC`, and there is nothing to prove.
- Otherwise it returns `(MAKE-LIST-AC (- N 1) VAL (CONS VAL ACC))`. If `ACC` is a true list,
  so is `(CONS VAL ACC)`, and the induction hypothesis gives the result.

**On paper, not checked by Lean:** this argument, and the two facts from the first section
that it uses. One is that `ZP-COMPOUND-RECOGNIZER` follows from the definition of `ZP`. The
other is that the induction is allowed. For this, `N - 1` must not be negative, so it also
needs that no integer lies strictly between 0 and 1. The theorem itself says nothing about
numbers; it needs this fact only through the induction.

## `character-listp-of-make-list-ac`

**The book and the context `Φ`:** the same as above.

**The theorem `φ`:** its variables are called `X` and `AC`, not `VAL` and `ACC`.

```lisp
(EQUAL (CHARACTER-LISTP (MAKE-LIST-AC N X AC))
       (IF (CHARACTER-LISTP AC)
           (IF (CHARACTERP X) (CHARACTERP X) (ZP N))
           'NIL))
```

What is assumed, and what ACL2's certification says about it, is as in the first section.

### The rules that ACL2 used

This is the full list from ACL2's proof log for this theorem.

| Rule in the log | Where it comes from |
| --- | --- |
| definition of `MAKE-LIST-AC` | `Φ` |
| `ZP-COMPOUND-RECOGNIZER` | the definition of `ZP` in `Φ`, see the first section |
| definition of `CHARACTER-LISTP` | `axiomCharacterListpDef`, written differently, see below |
| `CAR-CONS`, `CDR-CONS` | `axiomCarCons`, `axiomCdrCons` |
| type prescription of `CHARACTER-LISTP` (the value is `T` or `NIL`) | not an axiom; follows from `axiomCharacterListpDef`, see below |
| `EQUAL` computed on constants | `axiomEqualDefT`, `axiomEqualDefNil`, `axiomTIsNotNil` |
| induction suggested by `MAKE-LIST-AC` | Kestrel's induction rule, see the first section |
| a "fake" rule, for types | not a formula: ACL2's built-in reasoning about types, see below |

For `CAR-CONS` and `CDR-CONS`, Lean confirmed that ACL2's stored form, translated by our
script, is equal to Kestrel's axiom.

### `CHARACTER-LISTP` is written differently

ACL2 stores this definition with `ATOM`:

```lisp
(IF (ATOM L)
    (EQUAL L 'NIL)
    (IF (CHARACTERP (CAR L)) (CHARACTER-LISTP (CDR L)) 'NIL))
```

Kestrel's axiom tests `(CONSP L)` instead, with the two branches swapped. Kestrel's comment
on the axiom says so too. They say the same, because `(ATOM L)` is `(NOT (CONSP L))`
(`axiomAtomDef`, `axiomNotDef`).

### The values are `T` or `NIL`

The theorem is an equality, so it is not enough that both sides are true together: they
have to be the same value. This holds because each of these is always `T` or `NIL`:

- `(CHARACTERP X)`: `axiomBooleanpCharacterp`. ACL2 has this in its code.
- `(ZP N)`: by its definition, since `NOT` returns `T` or `NIL`.
- `(CHARACTER-LISTP L)`: by induction on the list. If `L` is not a pair, the value is that
  of an `EQUAL`. If it is, the value is `NIL` or the value for `(CDR L)`. The measure is
  `(ACL2-COUNT L)`, which is larger than the count of `(CDR L)` by 1 plus the count of
  `(CAR L)` (`axiomAcl2CountDef`), and counts are not negative (`axiomAcl2CountType`).

ACL2's reasoning about types also knows that `(CONS X AC)` is a pair (`axiomConspCons`).

### The whole argument, in short

From the definition, `(CHARACTER-LISTP (CONS X AC))` is `(CHARACTER-LISTP AC)` if `X` is a
character, and `NIL` if it is not. Then, by induction on `N`, as in the first section, with
`AC` replaced by `(CONS X AC)`:

- If `(ZP N)` is true, `MAKE-LIST-AC` returns `AC`. The right side is `T` if
  `(CHARACTER-LISTP AC)` is true, and `NIL` otherwise, so it is `(CHARACTER-LISTP AC)`.
- Otherwise, the induction hypothesis is about `(CONS X AC)` and `N - 1`.
  - If `X` is a character, it says that the left side is `(CHARACTER-LISTP AC)`, and so is
    the right side.
  - If `X` is not a character, it says that the left side is `NIL`. The right side is `NIL`
    too, since `(CHARACTERP X)` and `(ZP N)` are both `NIL`.

**On paper, not checked by Lean:** this argument, the two subsections before it, and the
same two facts from the first section as for `true-listp-of-make-list-ac-type`. Here too,
the theorem needs that no integer lies strictly between 0 and 1 only through the
induction.

## `finalcdr-iff`

**The book:** `kestrel/lists-light/finalcdr`, certified with ACL2 8.7. ACL2's answers are
in `ACL2Books/ListsLight/Finalcdr/acl2-output.txt`. The book defines `FINALCDR`, which
returns the atom at the end of a list, and proves four theorems about it.

**The theorem `φ`:**

```lisp
(IFF (FINALCDR X) (NOT (TRUE-LISTP X)))
```

**The context `Φ`:** the definitions of `FINALCDR`, `ZP`, `EQ`, `TRUE-LISTP`, `ENDP`,
`BINARY-APPEND` and `NTHCDR`. It is shared by the three assumed theorems of the book;
`len-of-finalcdr-2` is derived, from premises of its own. The script asked for exactly
these: each one is called by a theorem or by another definition in `Φ`.

What is assumed, and what ACL2's certification says about it, is as in the first section
of this file.

### The rules that ACL2 used

| Rule in the log | Where it comes from |
| --- | --- |
| definitions of `FINALCDR`, `TRUE-LISTP` | `Φ` |
| definition of `NOT` | `axiomNotDef` |
| definition of `IFF` | `axiomIffDef`, written differently, see below |
| `NOT` and `TRUE-LISTP` computed on constants | `axiomNotDef`, and the definitions of `TRUE-LISTP` and `EQ` in `Φ` with the axioms about `EQUAL` |
| type prescriptions of `FINALCDR` (the result is not a pair) and `TRUE-LISTP` (`T` or `NIL`) | not axioms; follow from the definitions in `Φ`, see below |
| induction suggested by `TRUE-LISTP` and `FINALCDR` | Kestrel's induction rule, on the `CDR` of `X`, see below |

### `IFF` is written differently

ACL2 stores `(IFF P Q)` as `(IF P (IF Q 'T 'NIL) (IF Q 'NIL 'T))`. Kestrel's axiom says
`(AND (IMPLIES P Q) (IMPLIES Q P))`. Both are `T` when `P` and `Q` are both `NIL` or both not
`NIL`, and `NIL` otherwise (`axiomImpliesDef`, `axiomIfDefNil`, `axiomIfDefNotNil`).

### Induction on a list

Every induction in this book is on the `CDR` of `X`: in the arguments for `finalcdr-iff`,
`nthcdr-of-len-same` and `equal-of-append-same-arg1`, and in the type prescription of
`FINALCDR`, which is all that `len-of-finalcdr-2` needs. The measure is
`(ACL2-COUNT X)`. For a pair it is 1 plus the counts of its `CAR` and its `CDR`
(`axiomAcl2CountDef`), and counts are not negative (`axiomAcl2CountType`), so the count of
the `CDR` is smaller. Unlike `MAKE-LIST-AC`, this needs no fact about integers between 0
and 1.

The same induction shows the two type prescriptions: `FINALCDR` stops at an atom, and
`TRUE-LISTP` ends with `EQ`, which is `EQUAL`, which returns `T` or `NIL`.

### The whole argument, in short

By induction on `X`:

- If `X` is not a pair, `(FINALCDR X)` is `X`, and `(TRUE-LISTP X)` is `(EQ X 'NIL)`. So
  `(FINALCDR X)` is not `NIL` exactly when `(TRUE-LISTP X)` is `NIL`.
- If `X` is a pair, both functions give the same as for `(CDR X)`, and the induction
  hypothesis gives the result.

Here the definition of `EQ` is used. **On paper, not checked by Lean:** this argument and
the two subsections before it.

## `len-of-finalcdr-2`

**Derived (D58):** `isTheorem_lenOfFinalcdr2` is a theorem, proved in
`ACL2Books/ListsLight/Finalcdr/Derivations/LenOfFinalcdr2.lean`. It uses no axiom of ours,
and neither does `len_of_finalcdr_2_value`. It has no version about Lean's own types.

**The theorem `φ`:** "what is left at the end of a list has length 0".

```lisp
(EQUAL (LEN (FINALCDR X)) '0)
```

**The premises (`LenOfFinalcdr2.ΦAudit`),** with the formulas ACL2 states, each proved
true in the model in `Theorems.lean`:

| Premise | From ACL2's proof |
| --- | --- |
| `typePrescriptionFinalcdr`: `(NOT (CONSP (FINALCDR X)))` | the rune `(:TYPE-PRESCRIPTION FINALCDR)`, which ACL2 proved when it admitted `FINALCDR` |
| `evaluation1`: `(EQUAL '0 '0) = 'T` | the rune `(:EXECUTABLE-COUNTERPART EQUAL)` |

The proof also used the definition of `LEN`, which is Kestrel's built-in axiom
`axiomLenDef`, so it is not a premise. Lean proves the type prescription true in the model
by induction along `finalcdr`.

**The route,** as ACL2's: one rewrite of the goal, with no case split. Open `LEN` on
`(FINALCDR X)`; the test `(CONSP (FINALCDR X))` is `NIL` by the type prescription, so the
`IF` gives `'0`; then `(EQUAL '0 '0)` is `'T`. The derivation has 640 applications of
Kestrel's rules.

**Where the derivation's route differs from ACL2's:** ACL2 decided the test with its type
reasoning: it computed the type of `(FINALCDR X)` from the prescription. The derivation
uses the prescription's formula: from `(NOT p) ≠ NIL` it gets `p = NIL`, with Kestrel's
`axiomNotDef` and `axiomIfDefNotNil`.

**How the trace was made.** By a replay, not by the certification run, with ACL2 8.7 on
SBCL. All the events of the book were run in order in one ACL2 session, after loading
`scripts/trace_proof.lisp`; its output was sent to a new file just before each theorem. The
book loads no other book. The same replay of `evens-and-odds` gives the saved trace of
`evens-of-cddr` byte for byte.

## `nthcdr-of-len-same`

**The book and the context `Φ`:** as for `finalcdr-iff`.

**The theorem `φ`:**

```lisp
(EQUAL (NTHCDR (LEN X) X) (FINALCDR X))
```

### The rules that ACL2 used

| Rule in the log | Where it comes from |
| --- | --- |
| definitions of `FINALCDR`, `NTHCDR` | `Φ` |
| `ZP-COMPOUND-RECOGNIZER`, and `ZP` computed on constants | the definition of `ZP` in `Φ`, see `len-of-make-list-ac` |
| definitions of `FIX`, `LEN` | `axiomFixDef`, `axiomLenDef` |
| `COMMUTATIVITY-OF-+`, `UNICITY-OF-0` | `axiomCommutativityOfPlus`, `axiomUnicityOf0` |
| `FOLD-CONSTS-IN-+` and the definition of `SYNP` | associativity, see `len-of-make-list-ac` |
| `BINARY-+` computed on constants | the axioms about numbers |
| type prescription of `LEN` (the length is a natural number) | not an axiom, see `len-of-make-list-ac` |
| induction suggested by `FINALCDR` and `LEN` | Kestrel's induction rule, see `finalcdr-iff` |
| a "fake" rule, for types | not a formula: ACL2's built-in reasoning about types, see below |

### The built-in reasoning about types

ACL2 uses it to see that `(ZP (+ 1 K))` is `NIL` when `K` is a length. This follows from
the definition of `ZP`: `1 + K` is an integer (`axiomIntegerStep`), and it is positive.
If `K` is 0, this is `axiom0LessThan1`. Otherwise `0 < K`, and `axiomPositive` says that
the sum of two positive numbers is positive.

### The whole argument, in short

By induction on `X`:

- If `X` is not a pair, its length is 0, `(ZP 0)` is `T`, and `NTHCDR` returns `X`, which
  is `(FINALCDR X)`.
- If `X` is a pair, its length is `1 + K`, where `K` is the length of `(CDR X)`. `ZP` is
  `NIL` for it, so `NTHCDR` goes on with `(1 + K) + -1` and `(CDR X)`. The sum is `K`, by
  the rules on `+` in the table. The induction hypothesis gives `(FINALCDR (CDR X))`, which
  is `(FINALCDR X)`.

**On paper, not checked by Lean:** this argument and the subsection before it.

## `equal-of-append-same-arg1`

**The book and the context `Φ`:** as for `finalcdr-iff`.

**The theorem `φ`:** ACL2's macro `APPEND` stands for `BINARY-APPEND`.

```lisp
(EQUAL (EQUAL X (BINARY-APPEND X Y)) (EQUAL Y (FINALCDR X)))
```

### The rules that ACL2 used

| Rule in the log | Where it comes from |
| --- | --- |
| definitions of `BINARY-APPEND`, `FINALCDR` | `Φ`; `ENDP` in the definition of `BINARY-APPEND` is in `Φ` too |
| definition of `NOT` | `axiomNotDef` |
| `CAR-CONS`, `CDR-CONS` | `axiomCarCons`, `axiomCdrCons` |
| `CONS-CAR-CDR` | not an axiom, see below |
| `EQUAL` computed on constants | `axiomEqualDefT`, `axiomEqualDefNil`, `axiomTIsNotNil` |
| the tau system | not a formula: ACL2's built-in reasoning, see below |
| induction suggested by `BINARY-APPEND` and `FINALCDR` | Kestrel's induction rule, see `finalcdr-iff` |
| a "fake" rule, for types | not a formula: ACL2's built-in reasoning about types, see below |

### `CONS-CAR-CDR`

ACL2 stores it as

```lisp
(EQUAL (CONS (CAR X) (CDR X)) (IF (CONSP X) X (CONS 'NIL 'NIL)))
```

For a pair, this is `axiomCarCdrElim`. Otherwise `CAR` and `CDR` are `NIL`
(`axiomCompletionOfCar`, `axiomCompletionOfCdr`).

### The built-in reasoning

The log lists two kinds of reasoning that are in ACL2's code: the reasoning about types,
and the tau system, which reasons about functions that test what kind of value something
is, such as `CONSP`. The log does not say which facts they gave, but this doesn't matter
here: the argument below is complete without them. About such functions, it uses only
that `CONSP` is true or false for each value, and that `(CONS A B)` is a pair
(`axiomConspCons`).

### The whole argument, in short

By induction on `X`:

- If `X` is not a pair, `(ENDP X)` is `T`, so `(BINARY-APPEND X Y)` is `Y`, and
  `(FINALCDR X)` is `X`. Both sides compare `X` and `Y`, in different orders, and `EQUAL`
  does not depend on the order.
- If `X` is a pair, it is `(CONS (CAR X) (CDR X))` (`CONS-CAR-CDR`), and
  `(BINARY-APPEND X Y)` is `(CONS (CAR X) (BINARY-APPEND (CDR X) Y))`. Two pairs are equal
  exactly when their `CAR`s and their `CDR`s are (`CAR-CONS`, `CDR-CONS`). So `X` equals
  `(BINARY-APPEND X Y)` exactly when `(CDR X)` equals `(BINARY-APPEND (CDR X) Y)`. The
  induction hypothesis gives `(EQUAL Y (FINALCDR (CDR X)))`, and `(FINALCDR (CDR X))` is
  `(FINALCDR X)`.

**On paper, not checked by Lean:** this argument and `CONS-CAR-CDR`.

## The book `kestrel/lists-light/evens-and-odds`

This introduction holds what the 13 sections after it share.

**The book:** `kestrel/lists-light/evens-and-odds`, certified with ACL2 8.7 together with
the 16 books that it loads (see "Books that load other books" at the top of this file).
ACL2's answers, and the list of the certified books with the SHA-256 of their sources, are
in `ACL2Books/ListsLight/EvensAndOdds/acl2-output.txt`. `EVENS`, `ODDS` and
`INTERSECTION-EQUAL` come with ACL2. The book proves 13 theorems about them.

**The context `Φ`:** the definitions of `EVENS`, `ENDP`, `ODDS` and `INTERSECTION-EQUAL`,
shared by the 13 theorems. The script asked for exactly these. `MEMBER-EQUAL`,
`NO-DUPLICATESP-EQUAL`, `SYMBOL-LISTP`, `LEN` and `<` are built in: Kestrel's axioms
define them.

### Two different claims

- **ACL2 proved the theorems of the book.** The evidence is the certification run: ACL2
  certified fresh copies of the book and of the books that it loads, and no older
  certificate was used.
- **Each theorem can be derived from this `Φ` and Kestrel's built-in axioms.** This is
  what the axiom `IsTheorem Φ φ` says, and the ACL2 run does not show it. ACL2's proofs
  used rules from the loaded books, and three of them are about functions that are neither
  in `Φ` nor built in: `SUBSETP-EQUAL`, `TRUE-LIST-FIX` and `TRUE-LISTP`. The four
  definitions and Kestrel's built-in axioms give no defining equations for these helper
  functions. But the axiom only says that *some* derivation from `Φ` exists, not that
  ACL2's does. So for each theorem we give an argument of our own that uses only `Φ` and
  the built-in axioms, and avoids the rules that rely on those equations. These paper
  arguments are what justify the narrower context `Φ`. For some theorems the argument is
  not ACL2's route, and their sections say so.

The Lean theorems still assume `IsTheorem Φ φ`. **On paper, not checked by Lean:** the
facts below, and every argument in the 13 sections of this book.

### Facts used by all the arguments

Each one is a short step from the axioms that it names. The facts hold for every value, so
the arguments cover lists that end in an atom other than `NIL`, such as `(1 2 . 3)`, and
not only proper lists.

- **F1. A pair is not `NIL`.** `(CONSP (CONS A B))` is `T` (`axiomConspCons`). `NIL` is a
  symbol (`axiomNilSymbol`), and a symbol is not a pair (`axiomDisjointness`), so
  `(CONSP 'NIL)` is `NIL`.
- **F2. `CAR` and `CDR`.** Of `(CONS A B)`, they are `A` and `B` (`axiomCarCons`,
  `axiomCdrCons`). Of an atom, they are `NIL` (`axiomCompletionOfCar`,
  `axiomCompletionOfCdr`).
- **F3. Opening the definitions.** `ENDP` is `ATOM` (`Φ`), and `(ATOM X)` is
  `(NOT (CONSP X))` (`axiomAtomDef`). With the axioms about `IF` and `NOT`, this gives:
  - for an atom `L`: `(EVENS L)` and `(INTERSECTION-EQUAL L Y)` are `NIL` (`Φ`),
    `(MEMBER-EQUAL B L)` is `NIL`, `(NO-DUPLICATESP-EQUAL L)` is `T`, and
    `(SYMBOL-LISTP L)` is `(EQUAL L 'NIL)`;
  - for a pair `L` whose `CAR` is `A` and whose `CDR` is `R`:
    - `(EVENS L)` is `(CONS A (EVENS (CDR R)))` (`Φ`);
    - `(INTERSECTION-EQUAL L Y)` is `(CONS A (INTERSECTION-EQUAL R Y))` if
      `(MEMBER-EQUAL A Y)` is not `NIL`, and `(INTERSECTION-EQUAL R Y)` otherwise (`Φ`);
    - `(MEMBER-EQUAL B L)` is `L` if `B` is `A`, and `(MEMBER-EQUAL B R)` otherwise;
    - `(NO-DUPLICATESP-EQUAL L)` is `NIL` if `(MEMBER-EQUAL A R)` is not `NIL`, and
      `(NO-DUPLICATESP-EQUAL R)` otherwise;
    - `(SYMBOL-LISTP L)` is not `NIL` exactly when neither `(SYMBOLP A)` nor
      `(SYMBOL-LISTP R)` is `NIL`;
  - `(ODDS L)` is `(EVENS (CDR L))` for every `L` (`Φ`).

  The facts about `MEMBER-EQUAL`, `NO-DUPLICATESP-EQUAL` and `SYMBOL-LISTP` come from
  `axiomMemberEqualDef`, `axiomNoDuplicatespEqualDef` and `axiomSymbolListpDef`. ACL2
  writes the first two with `ENDP`, and Kestrel with `ATOM`. They are the same by the
  definition of `ENDP` in `Φ`.
- **F4. Passing to the `CDR`.** If `(MEMBER-EQUAL B L)` is `NIL`, so is
  `(MEMBER-EQUAL B (CDR L))`. If `(NO-DUPLICATESP-EQUAL L)` is not `NIL`, neither is
  `(NO-DUPLICATESP-EQUAL (CDR L))`. If `(SYMBOL-LISTP L)` is not `NIL`, neither is
  `(SYMBOL-LISTP (CDR L))`. For a pair, this is F3. For an atom, `(CDR L)` is `NIL` (F2),
  and on `NIL` the three functions give `NIL`, `T` and `T` (F3, `axiomEqualDefT`).
- **F5. Induction along `EVENS`.** Several arguments prove a statement for an atom `L`, and
  for a pair `L` from the statement for `(CDDR L)`, that is, `(CDR (CDR L))`. This is
  Kestrel's induction rule, with the measure `(ACL2-COUNT L)`, which ACL2 used to admit
  `EVENS`. The count of a pair is 1 plus the counts of its `CAR` and its `CDR`
  (`axiomAcl2CountDef`), and counts are natural numbers (`axiomAcl2CountType`). So the
  count of `(CDR L)` is smaller than that of the pair `L`.
  - If `(CDR L)` is a pair too, the count of `(CDDR L)` is smaller again.
  - If `(CDR L)` is an atom, as in `(1)` or `(1 . 2)`, then `(CDDR L)` is `NIL` (F2). The
    count of `NIL` is 0, since it is a symbol, and not a pair, a number or a string
    (`axiomDisjointness`). And 0 is smaller than the count of the pair `L`, which is at
    least 1.

  Kestrel's induction rule asks two things of the measure: that `O-P` accepts the count of
  `L`, and that the count of `(CDDR L)` is `O<` that of `L`. A count is a natural number,
  so an atom (`axiomDisjointness`). For an atom, `O-FINP` is `T` (`axiomOFinpDef`), so `O-P`
  is `NATP`, which accepts a natural number (`axiomOPDef`, `axiomNatpDef`). And for two
  atoms, `O<` is `<` (`axiomOLessThanDef`). So the decrease above is what the rule asks for.

  Some arguments use induction on the `CDR` instead, as in `finalcdr-iff`.

### Rules that every section shares

These rules in the logs come with ACL2, and are built-in axioms of Kestrel's or follow at
once from them. The tables in the sections below do not repeat them.

| Rule in the log | Where it comes from |
| --- | --- |
| definition of `NOT` | `axiomNotDef` |
| `CAR-CONS`, `CDR-CONS` | `axiomCarCons`, `axiomCdrCons` |
| `DEFAULT-CAR`, `DEFAULT-CDR` | `axiomCompletionOfCar`, `axiomCompletionOfCdr` |
| `CAR-CDR-ELIM` | `axiomCarCdrElim` |
| definitions of `MEMBER-EQUAL`, `NO-DUPLICATESP-EQUAL`, `LEN` | `axiomMemberEqualDef`, `axiomNoDuplicatespEqualDef` (see F3), `axiomLenDef` |
| a function computed on constants, such as `(EVENS 'NIL)` | its definition, as in F3; for numbers, the axioms about numbers |
| induction suggested by `EVENS` | Kestrel's induction rule, see F5 |

### The built-in reasoning about types

Every log lists some of ACL2's reasoning about types, which is in its code: the "fake" rule
for types, the tau system, and type prescriptions, which record what kind of value a
function returns (for example, that `EVENS` returns `NIL` or a pair). The logs do not say
which facts these gave. The arguments do not use them. About the kinds of values, they use
only F1 to F5, and that `CONSP`, `NOT` and `EQUAL` return `T` or `NIL` (`axiomBooleanpConsp`,
`axiomNotDef`, `axiomEqualDefT`, `axiomEqualDefNil`). Where an argument needs more, such as
the type of `LEN`, its section says so.

## `symbol-listp-of-evens`

**The book and the context `Φ`:** see the introduction to the book.

**The theorem `φ`:**

```lisp
(IMPLIES (SYMBOL-LISTP L) (SYMBOL-LISTP (EVENS L)))
```

**Not ACL2's route:** ACL2's proof used a rule about `TRUE-LISTP`. Ours does not.

### The rules that ACL2 used

| Rule in the log | Where it comes from |
| --- | --- |
| definitions of `EVENS`, `ENDP` | `Φ` |
| `SYMBOL-LISTP-OF-CDR`, `SYMBOL-LISTP-OF-CONS`, `SYMBOLP-OF-CAR-WHEN-SYMBOL-LISTP-CHEAP`, from the loaded book `kestrel/typed-lists-light/symbol-listp` | follow from `axiomSymbolListpDef` (F3, F4) |
| `TRUE-LISTP-WHEN-SYMBOL-LISTP`, from the same book | about `TRUE-LISTP`, which is not in `Φ`; not needed |
| type prescription of `SYMBOL-LISTP` | not needed |

`TRUE-LISTP-WHEN-SYMBOL-LISTP` says that a list of symbols ends in `NIL`. ACL2 gives it to
its reasoning about types, which can then conclude, for example, that an atom accepted by
`SYMBOL-LISTP` is `NIL`. Our argument does not need this: `EVENS` of every atom is `NIL`,
whatever the atom is.

### The whole argument, in short

By induction along `EVENS` (F5):

- If `L` is an atom, `(EVENS L)` is `NIL`, and `(SYMBOL-LISTP 'NIL)` is `T` (F3).
- If `L` is a pair, with `CAR` `A` and `CDR` `R`, and `(SYMBOL-LISTP L)` is not `NIL`, then
  neither are `(SYMBOLP A)` and `(SYMBOL-LISTP R)` (F3). By F4 for `R`,
  `(SYMBOL-LISTP (CDR R))` is not `NIL`. This includes the case where `R` is an atom. The
  induction hypothesis then says that `(SYMBOL-LISTP (EVENS (CDR R)))` is not `NIL`.
  `(EVENS L)` is `(CONS A (EVENS (CDR R)))`, and by F3 and F2 it is accepted too.

A list that ends in an atom other than `NIL`, such as `(A B . 7)`, is not accepted by
`SYMBOL-LISTP`, because at its end `(EQUAL 7 'NIL)` is `NIL`. The argument does not need to
treat it apart: both cases hold for every value.

**On paper, not checked by Lean:** this argument.

## `symbol-listp-of-odds`

**The book and the context `Φ`:** see the introduction to the book.

**The theorem `φ`:**

```lisp
(IMPLIES (SYMBOL-LISTP L) (SYMBOL-LISTP (ODDS L)))
```

**Not ACL2's route:** ACL2's proof used the rule about `TRUE-LISTP` again. Ours does not.

### The rules that ACL2 used

| Rule in the log | Where it comes from |
| --- | --- |
| definition of `ODDS` | `Φ` |
| `TRUE-LISTP-WHEN-SYMBOL-LISTP`, from `kestrel/typed-lists-light/symbol-listp` | not needed, as for `symbol-listp-of-evens` |
| the tau system, type prescription of `SYMBOL-LISTP` | not needed |

The log names only the definition of `ODDS` and ACL2's reasoning about types, so the rest
of ACL2's proof was done by that reasoning.

### The whole argument, in short

`(ODDS L)` is `(EVENS (CDR L))` (F3). If `(SYMBOL-LISTP L)` is not `NIL`, neither is
`(SYMBOL-LISTP (CDR L))` (F4). Then `symbol-listp-of-evens`, for `(CDR L)`, gives the
result.

**On paper, not checked by Lean:** this argument, and the one for `symbol-listp-of-evens`
that it uses.

## `cons-of-evens`

**The book and the context `Φ`:** see the introduction to the book.

**The theorem `φ`:** "`(EVENS L)` is a pair exactly when `L` is".

```lisp
(EQUAL (CONSP (EVENS L)) (CONSP L))
```

### The rules that ACL2 used

| Rule in the log | Where it comes from |
| --- | --- |
| definitions of `EVENS`, `ENDP` | `Φ` |
| type prescription of `EVENS`, "fake" rule for types | not needed |

No rule from a loaded book.

### The whole argument, in short

ACL2 used induction, but none is needed:

- If `L` is an atom, `(EVENS L)` is `NIL` (F3), so both sides are `NIL` (F1).
- If `L` is a pair, `(EVENS L)` is a `CONS` (F3), so both sides are `T`
  (`axiomConspCons`, `axiomBooleanpConsp`).

**On paper, not checked by Lean:** this argument.

## `cons-of-odds`

**The book and the context `Φ`:** see the introduction to the book.

**The theorem `φ`:** "`(ODDS L)` is a pair exactly when `L` has at least two pairs". ACL2
stores `(<= 2 (LEN L))` as `(NOT (< (LEN L) 2))`.

```lisp
(EQUAL (CONSP (ODDS L)) (NOT (< (LEN L) '2)))
```

**Not ACL2's route:** ACL2 reasoned about `(LEN (CDR L))` being 0, with its built-in
linear arithmetic. Ours splits on pairs instead, and needs less about numbers.

### The rules that ACL2 used

| Rule in the log | Where it comes from |
| --- | --- |
| definition of `ODDS` | `Φ` |
| `CONS-OF-EVENS` | this book, derived in its section |
| `<`, `BINARY-+` computed on constants | the axioms about numbers |
| type prescription of `LEN` (the length is a natural number) | follows from `axiomLenDef` and `axiomIntegerStep`, by induction, as in `len-of-make-list-ac` |
| induction suggested by `LEN` | not needed |
| the tau system, "fake" rules for linear arithmetic and for types | not needed |

No rule from a loaded book.

### The whole argument, in short

`(CONSP (ODDS L))` is `(CONSP (EVENS (CDR L)))` (F3), which is `(CONSP (CDR L))` by
`cons-of-evens`. Three cases:

- `L` is an atom: `(CDR L)` is `NIL` (F2), so the left side is `NIL`. `(LEN L)` is 0,
  `(< 0 2)` is `T`, and the right side is `NIL`.
- `L` is a pair and `(CDR L)` an atom, as in `(1)` or `(1 . 2)`: the left side is `NIL`.
  `(LEN L)` is `1 + 0`, `(< 1 2)` is `T`, and the right side is `NIL`.
- `L` and `(CDR L)` are pairs: the left side is `T`. `(LEN L)` is `1 + (1 + N)`, where `N`
  is `(LEN (CDDR L))`, a natural number. By `axiomLessThanOnOthers`,
  `(< (+ 1 (+ 1 N)) 2)` is `(< (+ (+ 1 (+ 1 N)) (- 2)) 0)`, which is `(< N 0)` by the
  axioms of addition. That is `NIL`, so the right side is `T`.

The values `(< 0 2)` and `(< 1 2)` follow from `axiom0LessThan1` and `axiomPositive`.
Unlike `len-of-make-list-ac`, nothing here needs the fact that no integer lies strictly
between 0 and 1.

**On paper, not checked by Lean:** this argument, and the type of `LEN`.

## `intersection-equal-when-intersection-equal-of-evens`

**The book and the context `Φ`:** see the introduction to the book.

**The theorem `φ`:** "if `(EVENS L1)` has an element in common with `L2`, then so has
`L1`". `INTERSECTION-EQUAL` is not `NIL` exactly when its arguments have an element in
common.

```lisp
(IMPLIES (INTERSECTION-EQUAL (EVENS L1) L2) (INTERSECTION-EQUAL L1 L2))
```

**Not ACL2's route:** ACL2's proof used `SUBSETP-EQUAL` and `TRUE-LIST-FIX`. Ours does not.

### The rules that ACL2 used

| Rule in the log | Where it comes from |
| --- | --- |
| definitions of `EVENS`, `ENDP` | `Φ` |
| `INTERSECTION-EQUAL-WHEN-SUBSETP-EQUAL`, from the loaded book `kestrel/lists-light/intersection-equal`, with the definition of `SUBSETP-EQUAL` and `TRUE-LIST-FIX` computed on constants | about `SUBSETP-EQUAL` and `TRUE-LIST-FIX`, which are neither in `Φ` nor built in; not needed |
| `INTERSECTION-EQUAL-COMMUTATIVE-IFF`, `INTERSECTION-EQUAL-OF-CONS-ARG2-IFF`, `INTERSECTION-EQUAL-WHEN-MEMBER-EQUAL-OF-CAR-CHEAP`, `INTERSECTION-EQUAL-WHEN-NOT-INTERSECTION-EQUAL-OF-CDR-ARG2-IFF`, from the same book | not needed |
| type prescriptions of `EVENS`, `INTERSECTION-EQUAL`, `MEMBER-EQUAL`; "fake" rule for types | not needed |

**Why ACL2 needed them, and we do not.** ACL2's first step swapped the arguments, with
`INTERSECTION-EQUAL-COMMUTATIVE-IFF`: its log continues with
`(INTERSECTION-EQUAL L2 (EVENS L1))`. After that, `(EVENS L1)` is the second argument, which
`INTERSECTION-EQUAL` does not open, so ACL2 reasoned about it with rules about members and
subsets. Our argument keeps `L1` first, and opens `INTERSECTION-EQUAL` along it (F3).

### A lemma

**Lemma I.** If `(INTERSECTION-EQUAL (CDR X) Y)` is not `NIL`, neither is
`(INTERSECTION-EQUAL X Y)`. From the definition of `INTERSECTION-EQUAL` (F3):

- If `X` is a pair, with `CAR` `A`: if `(MEMBER-EQUAL A Y)` is not `NIL`, the result is a
  `CONS`, which is not `NIL` (F1). Otherwise the result is
  `(INTERSECTION-EQUAL (CDR X) Y)`, which is not `NIL` by the premise.
- If `X` is an atom, `(CDR X)` is `NIL` (F2), and `(INTERSECTION-EQUAL 'NIL Y)` is `NIL`
  (F3). So the premise is false, and there is nothing to prove.

### The whole argument, in short

By induction along `EVENS` on `L1` (F5):

- If `L1` is an atom, `(EVENS L1)` is `NIL`, and `(INTERSECTION-EQUAL 'NIL L2)` is `NIL`.
  So the premise is false.
- If `L1` is a pair, with `CAR` `A`, then `(EVENS L1)` is `(CONS A E)`, where `E` is
  `(EVENS (CDDR L1))` (F3).
  - If `(MEMBER-EQUAL A L2)` is not `NIL`: `A` is also the `CAR` of `L1`, so
    `(INTERSECTION-EQUAL L1 L2)` is a `CONS` (F3), which is not `NIL` (F1).
  - Otherwise `(INTERSECTION-EQUAL (CONS A E) L2)` is `(INTERSECTION-EQUAL E L2)` (F3, F2),
    which is not `NIL` by the premise. The induction hypothesis then says that
    `(INTERSECTION-EQUAL (CDDR L1) L2)` is not `NIL`. Lemma I for `(CDR L1)`, and then for
    `L1`, gives the result.

A list that ends in an atom is covered: if `(CDR L1)` is an atom, `(CDDR L1)` is `NIL`, `E`
is `NIL`, and the premise of the second case is false.

**On paper, not checked by Lean:** Lemma I and this argument.

## `intersection-equal-when-intersection-equal-of-odds`

**The book and the context `Φ`:** see the introduction to the book.

**The theorem `φ`:** "if `(ODDS L1)` has an element in common with `L2`, then so has
`L1`".

```lisp
(IMPLIES (INTERSECTION-EQUAL (ODDS L1) L2) (INTERSECTION-EQUAL L1 L2))
```

**Not ACL2's route:** as for the previous theorem, ACL2's proof used `SUBSETP-EQUAL` and
`TRUE-LIST-FIX`. Ours does not.

### The rules that ACL2 used

| Rule in the log | Where it comes from |
| --- | --- |
| definitions of `INTERSECTION-EQUAL`, `ODDS` | `Φ` |
| `INTERSECTION-EQUAL-WHEN-INTERSECTION-EQUAL-OF-EVENS` | this book, derived in its section |
| `INTERSECTION-EQUAL-WHEN-SUBSETP-EQUAL` with the definition of `SUBSETP-EQUAL`, `TRUE-LIST-FIX` computed on constants, `INTERSECTION-EQUAL-COMMUTATIVE-IFF`, from `kestrel/lists-light/intersection-equal` | not needed, as for the previous theorem |
| the tau system, type prescription of `INTERSECTION-EQUAL` | not needed |

### The whole argument, in short

`(ODDS L1)` is `(EVENS (CDR L1))` (F3). So by
`intersection-equal-when-intersection-equal-of-evens`, for `(CDR L1)`,
`(INTERSECTION-EQUAL (CDR L1) L2)` is not `NIL`. Lemma I of the previous section gives the
result.

**On paper, not checked by Lean:** this argument, and the previous section's.

## `evens-of-cddr`

**Derived (D58):** `isTheorem_evensOfCddr` is a theorem, proved in
`ACL2Books/ListsLight/EvensAndOdds/Derivations/EvensOfCddr.lean`. It uses no axiom of ours,
and neither do `evens_of_cddr_value` and the corollary `evens_of_cddr`.

**The theorem `φ`:** "dropping two elements of `X` drops one element of `(EVENS X)`".

```lisp
(EQUAL (EVENS (CDR (CDR X))) (CDR (EVENS X)))
```

**The premises (`EvensOfCddr.ΦAudit`),** with the formulas ACL2 states, each proved true
in the model in `Theorems.lean`:

| Premise | From ACL2's proof |
| --- | --- |
| `definitionEvens` | the rune `(:DEFINITION EVENS)` |
| `rewriteDefaultCdr` | the rune `(:REWRITE DEFAULT-CDR)`, a theorem of ACL2's source |
| `evaluation1`: `(CDR 'NIL) = 'NIL` | an evaluation; one of its two uses has no rune |
| `evaluation2`: `(EVENS 'NIL) = 'NIL` | the rune `(:EXECUTABLE-COUNTERPART EVENS)` |
| `evaluation3`: `(EQUAL 'NIL 'NIL) = 'T` | the rune `(:EXECUTABLE-COUNTERPART EQUAL)` |

The proof also used `CDR-CONS`, which is Kestrel's built-in axiom `axiomCdrCons`, so it is
not a premise.

**The route,** as ACL2's: rewrite the goal with the definition of `EVENS`; split on
`(CONSP X)`; in the branch where `X` is a pair, `CDR-CONS` and `EQUAL` on equal arguments
give `'T`; in the other, `DEFAULT-CDR` and the three evaluations give `'T`. The derivation
has 2918 applications of Kestrel's rules.

**Where the derivation's route differs from ACL2's:**

1. **The first branch.** ACL2 closed the clause `((NOT (CONSP X)) …)` by preprocessing: it
   wrote the clause as one `IF` term and simplified it to `'T`, with a case split inside the
   term. The derivation rewrites the clause's literal under the branch's hypothesis
   `(CONSP X) ≠ NIL` instead, with the same rules ACL2 cited.
2. **Clauses as formulas.** ACL2's clauses are lists of literals. The derivation writes a
   branch as the formula "`ψ`, or the branch's hypothesis is false". This encoding is the
   script's.
3. **`DEFAULT-CDR`'s hypothesis.** Its saved formula is the term
   `(IMPLIES (NOT (CONSP X)) (EQUAL (CDR X) 'NIL))`. To use it, the derivation opens
   `IMPLIES` with Kestrel's `axiomImpliesDef` and reduces the `IF` on `'T`, with congruence
   for `IF`. These are Kestrel's axioms, not rules that ACL2 reports; ACL2 uses the rule
   as a conditional rewrite.

**How the trace was made.** By a replay, not by the certification run, with ACL2 8.7 on
SBCL. The world was that of the book just before the event: its first 57 lines, with its
`local` `include-book` forms made non-local so that they stay loaded (they are in force at
this point of the certification too). Then `scripts/trace_proof.lisp` was loaded, and the
event was run as it is in the book:

```lisp
(defthmd evens-of-cddr
  (equal (evens (cddr x))
         (cdr (evens x)))
  :hints (("Goal" :in-theory (enable evens))))
```

The proof it traced cites the same rules as the certification run, which
`acl2-runes.txt` saves.

## `not-intersection-equal-when-not-intersection-equal-of-evens-and-intersection-equal-of-odds`

**The book and the context `Φ`:** see the introduction to the book.

**The theorem `φ`:** "if neither `(EVENS X)` nor `(ODDS X)` has an element in common with
`Y`, then neither has `X`". ACL2 stores the `AND` as an `IF`.

```lisp
(IMPLIES (IF (NOT (INTERSECTION-EQUAL (EVENS X) Y))
             (NOT (INTERSECTION-EQUAL (ODDS X) Y))
             'NIL)
         (NOT (INTERSECTION-EQUAL X Y)))
```

**Not ACL2's route:** ACL2's proof used rules from the loaded book about
`INTERSECTION-EQUAL`, among them commutativity. Ours uses none of them.

### The rules that ACL2 used

| Rule in the log | Where it comes from |
| --- | --- |
| definitions of `ENDP`, `EVENS`, `INTERSECTION-EQUAL`, `ODDS` | `Φ` |
| congruence `IFF-IMPLIES-EQUAL-NOT` (comes with ACL2) | follows from `axiomNotDef`: `NOT` gives the same for two values that are both `NIL` or both not |
| `MEMBER-EQUAL-OF-CONS-SAME`, from the loaded book `kestrel/lists-light/member-equal` | follows from `axiomMemberEqualDef` (F3) |
| `INTERSECTION-EQUAL-COMMUTATIVE-IFF`, `INTERSECTION-EQUAL-OF-CONS-ARG2-IFF`, `INTERSECTION-EQUAL-WHEN-MEMBER-EQUAL-AND-MEMBER-EQUAL`, from `kestrel/lists-light/intersection-equal` | not needed |
| induction suggested by `INTERSECTION-EQUAL` | Kestrel's induction rule, on the `CDR` of `X` |
| the tau system, type prescriptions, "fake" rule for types | not needed |

### The whole argument, in short

We show the same statement the other way round: if `(INTERSECTION-EQUAL X Y)` is not
`NIL`, then `(INTERSECTION-EQUAL (EVENS X) Y)` or `(INTERSECTION-EQUAL (ODDS X) Y)` is not
`NIL`. By induction on the `CDR` of `X`:

- If `X` is an atom, `(INTERSECTION-EQUAL X Y)` is `NIL` (F3), so the premise is false.
- If `X` is a pair, with `CAR` `A` and `CDR` `R`, then `(EVENS X)` is `(CONS A E)`, where
  `E` is `(EVENS (CDR R))`, and `(ODDS X)` is `(EVENS R)` (F3).
  - If `(MEMBER-EQUAL A Y)` is not `NIL`, then `(INTERSECTION-EQUAL (EVENS X) Y)` is a
    `CONS` (F3), which is not `NIL` (F1).
  - Otherwise `(INTERSECTION-EQUAL X Y)` is `(INTERSECTION-EQUAL R Y)`, which is therefore
    not `NIL`. By the induction hypothesis for `R`, either
    `(INTERSECTION-EQUAL (EVENS R) Y)` is not `NIL`, and `(EVENS R)` is `(ODDS X)`; or
    `(INTERSECTION-EQUAL (ODDS R) Y)` is not `NIL`, and `(ODDS R)` is `E`. In the second
    case, `(INTERSECTION-EQUAL (CONS A E) Y)` is `(INTERSECTION-EQUAL E Y)`, since `A` is
    not in `Y` (F3, F2). So `(INTERSECTION-EQUAL (EVENS X) Y)` is not `NIL`.

**On paper, not checked by Lean:** this argument.

## `not-member-equal-of-evens-when-not-member-equal`

**The book and the context `Φ`:** see the introduction to the book.

**The theorem `φ`:** "if `A` is not in `L`, it is not in `(EVENS L)`".

```lisp
(IMPLIES (NOT (MEMBER-EQUAL A L)) (NOT (MEMBER-EQUAL A (EVENS L))))
```

### The rules that ACL2 used

| Rule in the log | Where it comes from |
| --- | --- |
| definitions of `ENDP`, `EVENS` | `Φ` |
| `MEMBER-EQUAL-OF-CAR-SAME`, `MEMBER-EQUAL-OF-CONS-NON-CONSTANT`, `MEMBER-EQUAL-WHEN-NOT-CONSP-CHEAP`, `NOT-MEMBER-EQUAL-OF-CDR-WHEN-NOT-MEMBER-EQUAL`, from the loaded book `kestrel/lists-light/member-equal` | follow from `axiomMemberEqualDef` (F3, F4) |
| definition of `SYNP` | not needed, as in `len-of-make-list-ac`: it is in the hypothesis of `MEMBER-EQUAL-OF-CONS-NON-CONSTANT`, and its conclusion holds without it |
| "fake" rule for types | not needed |

Here our argument follows ACL2's route.

### The whole argument, in short

By induction along `EVENS` (F5):

- If `L` is an atom, `(EVENS L)` is `NIL`, and `(MEMBER-EQUAL A 'NIL)` is `NIL` (F3).
- If `L` is a pair, with `CAR` `B` and `CDR` `R`, and `(MEMBER-EQUAL A L)` is `NIL`, then
  `A` is not `B`, and `(MEMBER-EQUAL A R)` is `NIL` (F3). By F4 for `R`,
  `(MEMBER-EQUAL A (CDR R))` is `NIL`, and the induction hypothesis gives that
  `(MEMBER-EQUAL A (EVENS (CDR R)))` is `NIL`. `(EVENS L)` is
  `(CONS B (EVENS (CDR R)))`, and since `A` is not `B`, its `MEMBER-EQUAL` is the same
  (F3, F2).

**On paper, not checked by Lean:** this argument.

## `not-intersection-equal-of-evens-and-odds-when-no-duplicatesp-equal`

**The book and the context `Φ`:** see the introduction to the book.

**The theorem `φ`:** "if `L` has no duplicates, `(EVENS L)` and `(ODDS L)` have no element
in common".

```lisp
(IMPLIES (NO-DUPLICATESP-EQUAL L)
         (NOT (INTERSECTION-EQUAL (EVENS L) (ODDS L))))
```

**Not ACL2's route:** ACL2's proof used the commutativity of `INTERSECTION-EQUAL`, from a
loaded book. Ours proves both orders at once instead.

### The rules that ACL2 used

| Rule in the log | Where it comes from |
| --- | --- |
| definitions of `ENDP`, `EVENS`, `ODDS` | `Φ` |
| `NOT-MEMBER-EQUAL-OF-EVENS-WHEN-NOT-MEMBER-EQUAL` | this book, derived in its section |
| `NO-DUPLICATESP-EQUAL-WHEN-NOT-CONSP-CHEAP`, from the loaded book `kestrel/lists-light/no-duplicatesp-equal` | follows from `axiomNoDuplicatespEqualDef` (F3) |
| `INTERSECTION-EQUAL-COMMUTATIVE-IFF`, `INTERSECTION-EQUAL-WHEN-NOT-INTERSECTION-EQUAL-OF-CDR-ARG2-IFF`, from `kestrel/lists-light/intersection-equal` | not needed |
| induction suggested by `NO-DUPLICATESP-EQUAL` | Kestrel's induction rule, on the `CDR` of `L` |
| type prescriptions, "fake" rule for types | not needed |

### A lemma

**Lemma S.** If `(MEMBER-EQUAL A X)` and `(INTERSECTION-EQUAL X Z)` are `NIL`, so is
`(INTERSECTION-EQUAL X (CONS A Z))`. By induction on the `CDR` of `X`:

- If `X` is an atom, the result is `NIL` (F3).
- If `X` is a pair, with `CAR` `B` and `CDR` `R`: `A` is not `B`, and
  `(MEMBER-EQUAL A R)` is `NIL` (F3). Since `(INTERSECTION-EQUAL X Z)` is `NIL`, which is
  not a `CONS` (F1), `(MEMBER-EQUAL B Z)` is `NIL` and `(INTERSECTION-EQUAL R Z)` is `NIL`
  (F3). Then `(MEMBER-EQUAL B (CONS A Z))` is `(MEMBER-EQUAL B Z)`, which is `NIL`, so
  `(INTERSECTION-EQUAL X (CONS A Z))` is `(INTERSECTION-EQUAL R (CONS A Z))`, which is `NIL`
  by the induction hypothesis.

### The whole argument, in short

We show more: if `(NO-DUPLICATESP-EQUAL L)` is not `NIL`, then both
`(INTERSECTION-EQUAL (EVENS L) (ODDS L))` and `(INTERSECTION-EQUAL (ODDS L) (EVENS L))` are
`NIL`. By induction on the `CDR` of `L`:

- If `L` is an atom, `(EVENS L)` is `NIL`, and so is `(ODDS L)`, which is
  `(EVENS (CDR L))` with `(CDR L)` being `NIL` (F2, F3). Both results are `NIL` (F3).
- If `L` is a pair, with `CAR` `A` and `CDR` `R`: `(MEMBER-EQUAL A R)` is `NIL`, and
  `(NO-DUPLICATESP-EQUAL R)` is not `NIL` (F3). So the induction hypothesis holds for `R`.
  Also `(EVENS L)` is `(CONS A (ODDS R))`, since `(ODDS R)` is `(EVENS (CDR R))`, and
  `(ODDS L)` is `(EVENS R)` (F3). By `not-member-equal-of-evens-when-not-member-equal`,
  `(MEMBER-EQUAL A (EVENS R))` is `NIL`.
  - `(INTERSECTION-EQUAL (CONS A (ODDS R)) (EVENS R))` is
    `(INTERSECTION-EQUAL (ODDS R) (EVENS R))`, since `A` is not in `(EVENS R)` (F3, F2).
    That is `NIL` by the second half of the induction hypothesis.
  - `(INTERSECTION-EQUAL (EVENS R) (CONS A (ODDS R)))` is `NIL` by Lemma S, since `A` is
    not in `(EVENS R)`, and `(INTERSECTION-EQUAL (EVENS R) (ODDS R))` is `NIL` by the first
    half of the induction hypothesis.

**On paper, not checked by Lean:** Lemma S and this argument.

## `not-member-equal-of-odds-when-not-member-equal`

**The book and the context `Φ`:** see the introduction to the book.

**The theorem `φ`:** despite its name, it is about `EVENS`, not `ODDS`. In Kestrel's book its
statement is a copy of that of `not-member-equal-of-evens-when-not-member-equal`, and ACL2
stores it that way. We import it exactly as ACL2 stores it.

```lisp
(IMPLIES (NOT (MEMBER-EQUAL A L)) (NOT (MEMBER-EQUAL A (EVENS L))))
```

### The rules that ACL2 used

| Rule in the log | Where it comes from |
| --- | --- |
| `NOT-MEMBER-EQUAL-OF-EVENS-WHEN-NOT-MEMBER-EQUAL` | this book, derived in its section |

### The whole argument, in short

It is the same formula as `not-member-equal-of-evens-when-not-member-equal`, so the same
argument derives it.

**On paper, not checked by Lean:** that argument.

## `no-duplicatesp-equal-of-evens`

**The book and the context `Φ`:** see the introduction to the book.

**The theorem `φ`:** "if `L` has no duplicates, neither has `(EVENS L)`".

```lisp
(IMPLIES (NO-DUPLICATESP-EQUAL L) (NO-DUPLICATESP-EQUAL (EVENS L)))
```

### The rules that ACL2 used

| Rule in the log | Where it comes from |
| --- | --- |
| definitions of `ENDP`, `EVENS` | `Φ` |
| `CONS-OF-EVENS`, `NOT-MEMBER-EQUAL-OF-ODDS-WHEN-NOT-MEMBER-EQUAL` | this book, derived in their sections |
| `NO-DUPLICATESP-EQUAL-OF-CDR`, `NO-DUPLICATESP-EQUAL-OF-CONS-NO-SPLIT`, `NO-DUPLICATESP-EQUAL-WHEN-NO-DUPLICATESP-EQUAL-OF-CDR`, from the loaded book `kestrel/lists-light/no-duplicatesp-equal` | follow from `axiomNoDuplicatespEqualDef` (F3, F4) |
| `NOT-MEMBER-EQUAL-OF-CDR-WHEN-NOT-MEMBER-EQUAL`, from `kestrel/lists-light/member-equal` | follows from `axiomMemberEqualDef` (F4) |
| type prescriptions, "fake" rule for types | not needed |

Here our argument follows ACL2's route.

### The whole argument, in short

By induction along `EVENS` (F5):

- If `L` is an atom, `(EVENS L)` is `NIL`, and `(NO-DUPLICATESP-EQUAL 'NIL)` is `T` (F3).
- If `L` is a pair, with `CAR` `A` and `CDR` `R`, and `(NO-DUPLICATESP-EQUAL L)` is not
  `NIL`: then `(MEMBER-EQUAL A R)` is `NIL`, and `(NO-DUPLICATESP-EQUAL R)` is not `NIL`
  (F3). By F4 for `R`, `(MEMBER-EQUAL A (CDR R))` is `NIL`, and
  `(NO-DUPLICATESP-EQUAL (CDR R))` is not `NIL`. So:
  - by `not-member-equal-of-evens-when-not-member-equal`,
    `(MEMBER-EQUAL A (EVENS (CDR R)))` is `NIL`;
  - by the induction hypothesis, `(NO-DUPLICATESP-EQUAL (EVENS (CDR R)))` is not `NIL`.

  `(EVENS L)` is `(CONS A (EVENS (CDR R)))`, and by F3 and F2 these two facts say that it
  has no duplicates.

**On paper, not checked by Lean:** this argument.

## `no-duplicatesp-equal-of-odds`

**The book and the context `Φ`:** see the introduction to the book.

**The theorem `φ`:** "if `L` has no duplicates, neither has `(ODDS L)`".

```lisp
(IMPLIES (NO-DUPLICATESP-EQUAL L) (NO-DUPLICATESP-EQUAL (ODDS L)))
```

### The rules that ACL2 used

| Rule in the log | Where it comes from |
| --- | --- |
| definition of `ODDS` | `Φ` |
| the tau system, type prescription of `NO-DUPLICATESP-EQUAL` | not needed |

The log names only the definition of `ODDS` and ACL2's reasoning about types, so the rest
of ACL2's proof was done by that reasoning.

### The whole argument, in short

`(ODDS L)` is `(EVENS (CDR L))` (F3). If `(NO-DUPLICATESP-EQUAL L)` is not `NIL`, neither is
`(NO-DUPLICATESP-EQUAL (CDR L))` (F4). Then `no-duplicatesp-equal-of-evens`, for
`(CDR L)`, gives the result.

**On paper, not checked by Lean:** this argument, and the one for
`no-duplicatesp-equal-of-evens` that it uses.
