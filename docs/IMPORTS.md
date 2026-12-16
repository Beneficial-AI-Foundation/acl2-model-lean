# Imported theorems: what we trust, and why

Each theorem in `ACL2Books/` rests on one axiom, `IsTheorem Φ φ`. For each one, this
file says why we propose this context `Φ`. How books are imported is in D55 of
`DECISIONS.md`.

## `len-of-make-list-ac`

**The book:** `kestrel/lists-light/make-list-ac`, certified with ACL2 8.7. ACL2's
answers are in `ACL2Books/ListsLight/MakeListAc/acl2-output.txt`.

**The theorem `φ`:**

```lisp
(EQUAL (LEN (MAKE-LIST-AC N VAL ACC)) (BINARY-+ (NFIX N) (LEN ACC)))
```

**The context `Φ`:** the definitions of `ZP`, `NFIX` and `MAKE-LIST-AC`.

### What exactly is assumed

The assumption is precisely `IsTheorem Φ φ`: in Kestrel's proof system, `φ` can be
derived from the three formulas in `Φ`, Kestrel's built-in axioms and the inference
rules. ACL2's certification is **evidence** for this, not a proof of it. ACL2 does not
print a derivation in this proof system. It prints the names of the rules it used, and
some of its reasoning is built into its code. The rest of this section checks those
rules by hand.

A larger `Φ` would give a weaker assumption (Kestrel's `IsTheorem.mono`), but then we
would have to prove more formulas true in the model. So `Φ` has only what is needed.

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
