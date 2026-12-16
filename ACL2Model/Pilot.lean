/-
Copyright (C) 2026 Beneficial AI Foundation
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
-/

--------------------------------------------------------------------------------

import ACL2Model.Truth
import ACL2Model.Quoted
import ACL2Model.WellFormedness

--------------------------------------------------------------------------------

/-!
# Pilot: One Recursive Book Function

The pilot of sub-step 12a (`docs/PILOT.md`, D33):
the ACL2 functions `zp` and `make-list-ac` from ACL2's `axioms.lisp`.
They are not built-in, so they enter the model only
through a world, `Pilot.pilotWorld`.

- Their defining formulas are written in Kestrel's syntax,
  in the form of Kestrel's definition axioms such as `axiomNatpDef`
  (`PILOT.md`, section 4).
- Their Lean meanings are transcribed from the ACL2-translated bodies
  (`PILOT.md`, section 5), with `IF` as Lean's `if`.
- `make-list-ac` recurses on `n - 1`; Lean accepts it
  with the explicit measure `Pilot.natMeasure`.
- Both defining formulas are proved true in the model,
  and the dictionary preserves well-formedness.
-/

--------------------------------------------------------------------------------

namespace ACL2.Model.Pilot

open ACL2.Logic

--------------------------------------------------------------------------------

/-!
## The Defining Formulas

`PILOT.md`, section 4: the ACL2-translated bodies

- `(IF (INTEGERP X) (NOT (< '0 X)) 'T)` for `(zp x)`;
- `(IF (ZP N) AC (MAKE-LIST-AC (BINARY-+ '-1 N) VAL (CONS VAL AC)))`
  for `(make-list-ac n val ac)`;

written in Kestrel's syntax.
The quoted `'-1` is Kestrel's `Term.int (-1)`, that is `(UNARY-- 1)`.
-/

/-- A call of `ZP` on a term. -/
def callZp (t : Term) : Term :=
  .call (acl2Sym "ZP") [t]

/-- A call of `MAKE-LIST-AC` on three terms. -/
def callMakeListAc (t1 t2 t3 : Term) : Term :=
  .call (acl2Sym "MAKE-LIST-AC") [t1, t2, t3]

/-- The variable `VAL`. -/
def varVal : Term :=
  varName "VAL"

/-- The variable `AC`. -/
def varAc : Term :=
  varName "AC"

/-- The definition of `ZP`. -/
def zpDef : Formula :=
  .eq (callZp varX)
      (callIf (callIntegerp varX)
              (callNot (callLessThan constZero varX))
              symT)

/-- The definition of `MAKE-LIST-AC`. -/
def makeListAcDef : Formula :=
  .eq (callMakeListAc varN varVal varAc)
      (callIf (callZp varN)
              varAc
              (callMakeListAc (callBinaryPlus (Term.int (-1)) varN)
                              varVal
                              (callCons varVal varAc)))

/-- Abbreviations do not matter: `(NOT (< '0 X))` is Kestrel's `.leq varX constZero`. -/
example : zpDef = .eq (callZp varX) (callIf (callIntegerp varX) (.leq varX constZero) symT) :=
  rfl

--------------------------------------------------------------------------------

/-!
## The Lean Meanings

Each meaning is transcribed from the translated body:
a call of a built-in becomes the Lean built-in,
a call of a pilot function becomes its Lean meaning,
a quoted constant becomes its value,
and `(IF c a b)` becomes `if c = .nil then b else a`,
which is the definition of `Builtin.«if»`
but evaluates only the chosen branch.
-/

/-- `ZP`: `T` unless the argument is a positive integer. -/
def zp (x : Value) : Value :=
  if Builtin.integerp x = .nil then .t
  else Builtin.not (Builtin.lessThan (.number 0 0) x)

/--
The termination measure of `MAKE-LIST-AC`:
the numerator of a rational, as a natural number, and 0 otherwise.
On a non-negative integer `n` it is `n`, which is ACL2's `(acl2-count n)`;
that is where the recursion happens.
-/
def natMeasure (n : Value) : Nat :=
  match n with
  | .number re im => if im = 0 then re.num.toNat else 0
  | _ => 0

/-- When `ZP` is `NIL`, subtracting 1 decreases the measure. -/
theorem natMeasure_decreases (n : Value) (h : zp n = .nil) :
    natMeasure (Builtin.binaryPlus (.number (-1) 0) n) < natMeasure n := by
  -- `zp n` is `NIL` only for an integer `k > 0`; then `n - 1` is `k - 1`.
  have hInt : (Builtin.integerp n).IsNonNil := by
    intro hNil
    simp [zp, hNil] at h
  have hPos : (Builtin.lessThan (.number 0 0) n).IsNonNil := by
    intro hNil
    simp [zp, hNil, Builtin.not] at h
  obtain ⟨re, hDen, rfl⟩ := (Value.isNonNil_integerp n).mp hInt
  simp [Builtin.numberParts] at hPos
  have hRe : re = (re.num : Rat) := (Rat.ext rfl hDen.symm : (re.num : Rat) = re).symm
  have hNum : 0 < re.num := by
    rw [hRe] at hPos
    exact_mod_cast hPos
  have hMinus : (-1 + re) = ((re.num - 1 : Int) : Rat) := by
    conv_lhs => rw [hRe]
    push_cast
    grind
  have hAfter : natMeasure (Builtin.binaryPlus (.number (-1) 0) (.number re 0))
      = (re.num - 1).toNat := by
    simp only [Builtin.binaryPlus, Builtin.numberParts, natMeasure]
    rw [hMinus, Rat.num_intCast]
    simp [Rat.add_zero]
  have hBefore : natMeasure (.number re 0) = re.num.toNat := by
    simp [natMeasure]
  rw [hAfter, hBefore]
  omega

/-- `MAKE-LIST-AC`: `n` copies of `val` in front of `ac`. -/
def makeListAc (n val ac : Value) : Value :=
  if h : zp n = .nil then
    makeListAc (Builtin.binaryPlus (.number (-1) 0) n) val (.cons val ac)
  else ac
termination_by natMeasure n
decreasing_by exact natMeasure_decreases n h

/-- The world of the pilot: `ACL2::ZP`/1 and `ACL2::MAKE-LIST-AC`/3. -/
def pilotWorld : Dictionary := fun f arity =>
  if f = acl2Sym "ZP" ∧ arity = 1 then some (unary zp)
  else if f = acl2Sym "MAKE-LIST-AC" ∧ arity = 3 then some (ternary makeListAc)
  else none

--------------------------------------------------------------------------------

/-!
## Evaluating Calls

Neither symbol is in the built-in table, so a call goes to `pilotWorld`.
-/

theorem evalTerm_callZp (env : PackageEnv) (a : Assignment) (t : Term) :
    evalTerm env pilotWorld a (callZp t) = zp (evalTerm env pilotWorld a t) :=
  rfl

theorem evalTerm_callMakeListAc (env : PackageEnv) (a : Assignment) (t1 t2 t3 : Term) :
    evalTerm env pilotWorld a (callMakeListAc t1 t2 t3)
      = makeListAc (evalTerm env pilotWorld a t1) (evalTerm env pilotWorld a t2)
          (evalTerm env pilotWorld a t3) :=
  rfl

--------------------------------------------------------------------------------

/-!
## The Defining Formulas Are True

They are stated for every valid environment, for `WellFormed env`,
and for the pilot dictionary;
the proofs use neither validity nor well-formedness.
-/

theorem trueInModel_zpDef (env : PackageEnv) (_hValid : env.Valid) :
    TrueInModel env pilotWorld zpDef := by
  intro a _
  rw [zpDef, holds_eq]
  simp only [evalTerm_callZp, evalTerm_callIf, evalTerm_callIntegerp, evalTerm_callNot,
             evalTerm_callLessThan, evalTerm_constZero, evalTerm_symT]
  -- The transcription is the body, with `IF` unfolded.
  rfl

theorem trueInModel_makeListAcDef (env : PackageEnv) (_hValid : env.Valid) :
    TrueInModel env pilotWorld makeListAcDef := by
  intro a _
  rw [makeListAcDef, holds_eq]
  -- The quoted `-1` evaluates to `-1` by `evalTerm_int`.
  simp only [evalTerm_callMakeListAc, evalTerm_callIf, evalTerm_callZp,
             evalTerm_callBinaryPlus, evalTerm_int, evalTerm_callCons]
  generalize evalTerm env pilotWorld a varN = n
  -- One unfolding of the well-founded definition, by its equation lemma.
  conv_lhs => rw [makeListAc]
  by_cases h : zp n = .nil <;> simp [h, Builtin.«if», Builtin.cons]

--------------------------------------------------------------------------------

/-!
## Preservation of Well-Formedness
-/

theorem wellFormed_zp (env : PackageEnv) (x : Value) : WellFormed env (zp x) := by
  unfold zp
  split <;> simp [Builtin.not]

theorem wellFormed_makeListAc (env : PackageEnv) (n val ac : Value)
    (hVal : WellFormed env val) (hAc : WellFormed env ac) :
    WellFormed env (makeListAc n val ac) := by
  induction n, ac using makeListAc.induct val with
  | case1 n ac h ih =>
    rw [makeListAc]
    simp only [h, ↓reduceDIte]
    exact ih (by simp [hVal, hAc])
  | case2 n ac h =>
    rw [makeListAc]
    simp only [h, ↓reduceDIte]
    exact hAc

/-- The pilot dictionary preserves well-formedness, in every environment. -/
theorem pilotWorld_preserves (env : PackageEnv) :
    DictionaryPreserves (WellFormed env) pilotWorld := by
  intro f args g hg hArgs
  unfold pilotWorld at hg
  split at hg
  · obtain rfl := Option.some.inj hg
    exact wellFormed_zp env _
  · split at hg
    · obtain rfl := Option.some.inj hg
      exact wellFormed_makeListAc env _ _ _ (wellFormed_getD hArgs 1) (wellFormed_getD hArgs 2)
    · cases hg

--------------------------------------------------------------------------------

/-!
## Checks
-/

section Checks

private def three : Value := .number 3 0
private def tail : Value := .number 7 0

-- `ZP` is `NIL` only for a positive integer.
#guard zp (.number 0 0) == .t
#guard zp (.number (-1) 0) == .t
#guard zp (.number (1/2) 0) == .t
#guard zp (.number 1 1) == .t
#guard zp (.string (asciiBytes "ABC")) == .t
#guard zp .nil == .t
#guard zp (.number 1 0) == .nil
#guard zp three == .nil

-- `MAKE-LIST-AC` with `n` = 0, a negative number, a fraction, a complex number
-- and non-numbers: no copies.
#guard makeListAc (.number 0 0) .t tail == tail
#guard makeListAc (.number (-2) 0) .t tail == tail
#guard makeListAc (.number (5/2) 0) .t tail == tail
#guard makeListAc (.number 3 1) .t tail == tail
#guard makeListAc (.string (asciiBytes "3")) .t tail == tail
#guard makeListAc .nil .t tail == tail

-- A small positive `n`: `n` copies in front of `ac`.
#guard makeListAc (.number 1 0) .t tail == .cons .t tail
#guard makeListAc three .t tail == .cons .t (.cons .t (.cons .t tail))
#guard makeListAc three .t .nil == .cons .t (.cons .t (.cons .t .nil))

-- Neither symbol is built in, so calls go to the pilot dictionary.
#guard (Builtin.dictionary .empty (acl2Sym "ZP") 1).isNone
#guard (Builtin.dictionary .empty (acl2Sym "MAKE-LIST-AC") 3).isNone

-- Through evaluation of quoted arguments: `(MAKE-LIST-AC 2 'T NIL)` and `(ZP -1)`.
#guard evalTerm .empty pilotWorld (fun _ => .nil) (callMakeListAc (Term.nat 2) symT constNil)
  == .cons .t (.cons .t .nil)
#guard evalTerm .empty pilotWorld (fun _ => .nil) (callZp (Term.int (-1))) == .t

-- With the wrong arity, the call has no meaning and gives `NIL`.
#guard evalTerm .empty pilotWorld (fun _ => .nil) (.call (acl2Sym "ZP") [constOne, constOne])
  == .nil

end Checks

--------------------------------------------------------------------------------

end ACL2.Model.Pilot
