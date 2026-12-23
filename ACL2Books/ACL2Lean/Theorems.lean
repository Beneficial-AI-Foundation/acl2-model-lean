/-
Copyright (C) 2026 Beneficial AI Foundation
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
-/

--------------------------------------------------------------------------------

import ACL2Books.ACL2Lean.Functions
import ACL2Model.ACL2Lean.Terms

--------------------------------------------------------------------------------

/-!
# The Theorems of the Books Are True for ACL2Lean's Interpreter

The theorems that we brought from ACL2 are true in our model. This file carries them to
ACL2Lean's model. For example, `LEN-OF-MAKE-LIST-AC` (`MakeListAc.lenOfMakeListAc`): for
all well-formed values of our model, translated into ACL2Lean's, the interpreter runs
ACL2's statement of the theorem, with enough steps, and gives a value other than `NIL`.
ACL2Lean also has values that are not such a translation. The theorems say nothing about
those.

The proof runs nothing. The theorem is true in our model, and each function in its
statement agrees with the interpreter (`Functions.lean`), so the statement has the same
value on both sides (`runs_term`).

These theorems depend on the same axioms as the ones they come from (`docs/IMPORTS.md`).

Three theorems of the book `evens-and-odds` are missing: the ones about
`NO-DUPLICATESP-EQUAL`. We have not given the interpreter a definition of that function,
nor proved that the two sides agree on it. Adding Kestrel's definition is not enough: it
writes the symbol `T` with calls of `INTERN-IN-PACKAGE-OF-SYMBOL` and `PKG-WITNESS`, and
the interpreter has neither.
-/

--------------------------------------------------------------------------------

namespace ACL2.Books.ACL2Lean

open ACL2.Logic (lispSym acl2Sym)
open ACL2.Model ACL2.Books.ACL2Functions

--------------------------------------------------------------------------------

/-!
## Functions Shared by the Books
-/

/-- The functions of our model that the statements use, with their number of arguments. -/
def sharedCalls : List (Logic.Symbol × Nat) :=
  [(lispSym "IF", 3),
   (lispSym "EQUAL", 2),
   (lispSym "NOT", 1),
   (acl2Sym "IMPLIES", 2),
   (acl2Sym "IFF", 2),
   (lispSym "CONS", 2),
   (lispSym "CAR", 1),
   (lispSym "CDR", 1),
   (lispSym "CONSP", 1),
   (lispSym "ATOM", 1),
   (lispSym "SYMBOLP", 1),
   (lispSym "CHARACTERP", 1),
   (lispSym "INTEGERP", 1),
   (acl2Sym "LEN", 1),
   (acl2Sym "BINARY-+", 2),
   (acl2Sym "UNARY--", 1),
   (lispSym "<", 2),
   (acl2Sym "MEMBER-EQUAL", 2),
   (acl2Sym "CHARACTER-LISTP", 1),
   (acl2Sym "SYMBOL-LISTP", 1)]

theorem agrees_shared (env : PackageEnv) (world : Dictionary) :
    ∀ call ∈ sharedCalls, Agrees env world interpreterWorld call.1 call.2 := by
  have hw := noBuiltinDefined_interpreterWorld
  simp only [sharedCalls, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  exact ⟨agrees_ternary (computes_if _) fun _ _ _ => rfl,
    agrees_binary (fun _ _ hx hy => computes_equal hw env hx hy) fun _ _ => rfl,
    agrees_unary (fun x _ => computes_not hw x) fun _ => rfl,
    agrees_binary (fun x y _ _ => computes_implies hw x y) fun _ _ => rfl,
    agrees_binary (fun x y _ _ => computes_iff hw x y) fun _ _ => rfl,
    agrees_binary (fun x y _ _ => computes_cons hw x y) fun _ _ => rfl,
    agrees_unary (fun x _ => computes_car hw x) fun _ => rfl,
    agrees_unary (fun x _ => computes_cdr hw x) fun _ => rfl,
    agrees_unary (fun x _ => computes_consp hw x) fun _ => rfl,
    agrees_unary (fun x _ => computes_atom hw x) fun _ => rfl,
    agrees_unary (fun x _ => computes_symbolp hw x) fun _ => rfl,
    agrees_unary (fun x _ => computes_characterp hw x) fun _ => rfl,
    agrees_unary (fun x _ => computes_integerp hw x) fun _ => rfl,
    agrees_unary (fun x _ => computes_len hw x) fun _ => rfl,
    agrees_binary (fun x y _ _ => computes_binaryPlus hw x y) fun _ _ => rfl,
    agrees_unary (fun x _ => computes_unaryMinus hw x) fun _ => rfl,
    agrees_binary (fun x y _ _ => computes_lessThan hw x y) fun _ _ => rfl,
    agrees_binary (fun _ _ hx hy => computes_memberEqual env hx hy) fun _ _ => rfl,
    agrees_unary (fun _ hx => computes_characterListp env hx) fun _ => rfl,
    agrees_unary (fun _ hx => computes_symbolListp env hx) fun _ => rfl⟩

--------------------------------------------------------------------------------

/-!
## The Book `make-list-ac`
-/

namespace MakeListAc

open ListsLight.MakeListAc

/-- The functions of the book's world, with their number of arguments. -/
def calls : List (Logic.Symbol × Nat) :=
  [(acl2Sym "ZP", 1),
   (acl2Sym "NFIX", 1),
   (acl2Sym "MAKE-LIST-AC", 3),
   (lispSym "EQ", 2),
   (acl2Sym "TRUE-LISTP", 1)]

theorem agrees_calls (env : PackageEnv) :
    ∀ call ∈ calls, Agrees env world interpreterWorld call.1 call.2 := by
  have hw := noBuiltinDefined_interpreterWorld
  simp only [calls, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  exact ⟨agrees_unary (fun x _ => computes_zp hw x) fun _ => rfl,
    agrees_unary (fun x _ => computes_nfix hw x) fun _ => rfl,
    agrees_ternary computes_makeListAc fun _ _ _ => rfl,
    agrees_binary (fun _ _ hx hy => computes_eq env hx hy) fun _ _ => rfl,
    agrees_unary (fun x _ => computes_trueListp hw x) fun _ => rfl⟩

/-- Carry a theorem of the book to the interpreter. The names are checked by computation. -/
theorem trueInInterpreter {env : PackageEnv} (hValid : env.Valid) {t : Logic.Term}
    (h : TrueInModel env world (.neq t Logic.constNil)) (hNames : GoodNames (varsOf t))
    (hCalls : ∀ call ∈ callsOf t, call ∈ sharedCalls ++ calls) :
    TrueInInterpreter env interpreterWorld t :=
  trueInInterpreter_of_trueInModel hValid (world_preserves env) hNames
    (fun call hCall => (List.mem_append.mp (hCalls call hCall)).elim
      (agrees_shared env world call) (agrees_calls env call)) h

theorem lenOfMakeListAc (env : PackageEnv) (hValid : env.Valid) :
    TrueInInterpreter env interpreterWorld
      ListsLight.MakeListAc.lenOfMakeListAc :=
  trueInInterpreter hValid (trueInModel_lenOfMakeListAc env hValid)
    (by decide +kernel) (by decide +kernel)

theorem trueListpOfMakeListAcType (env : PackageEnv) (hValid : env.Valid) :
    TrueInInterpreter env interpreterWorld
      ListsLight.MakeListAc.trueListpOfMakeListAcType :=
  trueInInterpreter hValid (trueInModel_trueListpOfMakeListAcType env hValid)
    (by decide +kernel) (by decide +kernel)

theorem characterListpOfMakeListAc (env : PackageEnv) (hValid : env.Valid) :
    TrueInInterpreter env interpreterWorld
      ListsLight.MakeListAc.characterListpOfMakeListAc :=
  trueInInterpreter hValid (trueInModel_characterListpOfMakeListAc env hValid)
    (by decide +kernel) (by decide +kernel)

end MakeListAc

--------------------------------------------------------------------------------

/-!
## The Book `finalcdr`
-/

namespace Finalcdr

open ListsLight.Finalcdr

/-- The functions of the book's world, with their number of arguments. -/
def calls : List (Logic.Symbol × Nat) :=
  [(acl2Sym "FINALCDR", 1),
   (acl2Sym "ZP", 1),
   (lispSym "EQ", 2),
   (acl2Sym "TRUE-LISTP", 1),
   (lispSym "ENDP", 1),
   (acl2Sym "BINARY-APPEND", 2),
   (lispSym "NTHCDR", 2)]

theorem agrees_calls (env : PackageEnv) :
    ∀ call ∈ calls, Agrees env world interpreterWorld call.1 call.2 := by
  have hw := noBuiltinDefined_interpreterWorld
  simp only [calls, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  exact ⟨agrees_unary (fun x _ => computes_finalcdr x) fun _ => rfl,
    agrees_unary (fun x _ => computes_zp hw x) fun _ => rfl,
    agrees_binary (fun _ _ hx hy => computes_eq env hx hy) fun _ _ => rfl,
    agrees_unary (fun x _ => computes_trueListp hw x) fun _ => rfl,
    agrees_unary (fun x _ => computes_endp hw x) fun _ => rfl,
    agrees_binary (fun x y _ _ => computes_binaryAppend x y) fun _ _ => rfl,
    agrees_binary (fun x y _ _ => computes_nthcdr x y) fun _ _ => rfl⟩

/-- Carry a theorem of the book to the interpreter. The names are checked by computation. -/
theorem trueInInterpreter {env : PackageEnv} (hValid : env.Valid) {t : Logic.Term}
    (h : TrueInModel env world (.neq t Logic.constNil)) (hNames : GoodNames (varsOf t))
    (hCalls : ∀ call ∈ callsOf t, call ∈ sharedCalls ++ calls) :
    TrueInInterpreter env interpreterWorld t :=
  trueInInterpreter_of_trueInModel hValid (world_preserves env) hNames
    (fun call hCall => (List.mem_append.mp (hCalls call hCall)).elim
      (agrees_shared env world call) (agrees_calls env call)) h

theorem finalcdrIff (env : PackageEnv) (hValid : env.Valid) :
    TrueInInterpreter env interpreterWorld
      ListsLight.Finalcdr.finalcdrIff :=
  trueInInterpreter hValid (trueInModel_finalcdrIff env hValid)
    (by decide +kernel) (by decide +kernel)

theorem lenOfFinalcdr2 (env : PackageEnv) (hValid : env.Valid) :
    TrueInInterpreter env interpreterWorld
      ListsLight.Finalcdr.lenOfFinalcdr2 :=
  trueInInterpreter hValid (trueInModel_lenOfFinalcdr2 env hValid)
    (by decide +kernel) (by decide +kernel)

theorem nthcdrOfLenSame (env : PackageEnv) (hValid : env.Valid) :
    TrueInInterpreter env interpreterWorld
      ListsLight.Finalcdr.nthcdrOfLenSame :=
  trueInInterpreter hValid (trueInModel_nthcdrOfLenSame env hValid)
    (by decide +kernel) (by decide +kernel)

theorem equalOfAppendSameArg1 (env : PackageEnv) (hValid : env.Valid) :
    TrueInInterpreter env interpreterWorld
      ListsLight.Finalcdr.equalOfAppendSameArg1 :=
  trueInInterpreter hValid (trueInModel_equalOfAppendSameArg1 env hValid)
    (by decide +kernel) (by decide +kernel)

end Finalcdr

--------------------------------------------------------------------------------

/-!
## The Book `evens-and-odds`
-/

namespace EvensAndOdds

open ListsLight.EvensAndOdds

/-- The functions of the book's world, with their number of arguments. -/
def calls : List (Logic.Symbol × Nat) :=
  [(acl2Sym "EVENS", 1),
   (lispSym "ENDP", 1),
   (acl2Sym "ODDS", 1),
   (acl2Sym "INTERSECTION-EQUAL", 2)]

theorem agrees_calls (env : PackageEnv) :
    ∀ call ∈ calls, Agrees env world interpreterWorld call.1 call.2 := by
  have hw := noBuiltinDefined_interpreterWorld
  simp only [calls, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  exact ⟨agrees_unary (fun x _ => computes_evens x) fun _ => rfl,
    agrees_unary (fun x _ => computes_endp hw x) fun _ => rfl,
    agrees_unary (fun x _ => computes_odds x) fun _ => rfl,
    agrees_binary (fun _ _ hx hy => computes_intersectionEqual env hx hy) fun _ _ => rfl⟩

/-- Carry a theorem of the book to the interpreter. The names are checked by computation. -/
theorem trueInInterpreter {env : PackageEnv} (hValid : env.Valid) {t : Logic.Term}
    (h : TrueInModel env world (.neq t Logic.constNil)) (hNames : GoodNames (varsOf t))
    (hCalls : ∀ call ∈ callsOf t, call ∈ sharedCalls ++ calls) :
    TrueInInterpreter env interpreterWorld t :=
  trueInInterpreter_of_trueInModel hValid (world_preserves env) hNames
    (fun call hCall => (List.mem_append.mp (hCalls call hCall)).elim
      (agrees_shared env world call) (agrees_calls env call)) h

theorem symbolListpOfEvens (env : PackageEnv) (hValid : env.Valid) :
    TrueInInterpreter env interpreterWorld
      ListsLight.EvensAndOdds.symbolListpOfEvens :=
  trueInInterpreter hValid (trueInModel_symbolListpOfEvens env hValid)
    (by decide +kernel) (by decide +kernel)

theorem symbolListpOfOdds (env : PackageEnv) (hValid : env.Valid) :
    TrueInInterpreter env interpreterWorld
      ListsLight.EvensAndOdds.symbolListpOfOdds :=
  trueInInterpreter hValid (trueInModel_symbolListpOfOdds env hValid)
    (by decide +kernel) (by decide +kernel)

theorem consOfEvens (env : PackageEnv) (hValid : env.Valid) :
    TrueInInterpreter env interpreterWorld
      ListsLight.EvensAndOdds.consOfEvens :=
  trueInInterpreter hValid (trueInModel_consOfEvens env hValid)
    (by decide +kernel) (by decide +kernel)

theorem consOfOdds (env : PackageEnv) (hValid : env.Valid) :
    TrueInInterpreter env interpreterWorld
      ListsLight.EvensAndOdds.consOfOdds :=
  trueInInterpreter hValid (trueInModel_consOfOdds env hValid)
    (by decide +kernel) (by decide +kernel)

theorem intersectionEqualWhenIntersectionEqualOfEvens (env : PackageEnv) (hValid : env.Valid) :
    TrueInInterpreter env interpreterWorld
      ListsLight.EvensAndOdds.intersectionEqualWhenIntersectionEqualOfEvens :=
  trueInInterpreter hValid (trueInModel_intersectionEqualWhenIntersectionEqualOfEvens env hValid)
    (by decide +kernel) (by decide +kernel)

theorem intersectionEqualWhenIntersectionEqualOfOdds (env : PackageEnv) (hValid : env.Valid) :
    TrueInInterpreter env interpreterWorld
      ListsLight.EvensAndOdds.intersectionEqualWhenIntersectionEqualOfOdds :=
  trueInInterpreter hValid (trueInModel_intersectionEqualWhenIntersectionEqualOfOdds env hValid)
    (by decide +kernel) (by decide +kernel)

theorem notIntersectionEqualWhenNotIntersectionEqualOfEvensAndIntersectionEqualOfOdds (env : PackageEnv) (hValid : env.Valid) :
    TrueInInterpreter env interpreterWorld
      ListsLight.EvensAndOdds.notIntersectionEqualWhenNotIntersectionEqualOfEvensAndIntersectionEqualOfOdds :=
  trueInInterpreter hValid (trueInModel_notIntersectionEqualWhenNotIntersectionEqualOfEvensAndIntersectionEqualOfOdds env hValid)
    (by decide +kernel) (by decide +kernel)

theorem evensOfCddr (env : PackageEnv) (hValid : env.Valid) :
    TrueInInterpreter env interpreterWorld
      ListsLight.EvensAndOdds.evensOfCddr :=
  trueInInterpreter hValid (trueInModel_evensOfCddr env hValid)
    (by decide +kernel) (by decide +kernel)

theorem notMemberEqualOfEvensWhenNotMemberEqual (env : PackageEnv) (hValid : env.Valid) :
    TrueInInterpreter env interpreterWorld
      ListsLight.EvensAndOdds.notMemberEqualOfEvensWhenNotMemberEqual :=
  trueInInterpreter hValid (trueInModel_notMemberEqualOfEvensWhenNotMemberEqual env hValid)
    (by decide +kernel) (by decide +kernel)

theorem notMemberEqualOfOddsWhenNotMemberEqual (env : PackageEnv) (hValid : env.Valid) :
    TrueInInterpreter env interpreterWorld
      ListsLight.EvensAndOdds.notMemberEqualOfOddsWhenNotMemberEqual :=
  trueInInterpreter hValid (trueInModel_notMemberEqualOfOddsWhenNotMemberEqual env hValid)
    (by decide +kernel) (by decide +kernel)

end EvensAndOdds

--------------------------------------------------------------------------------

end ACL2.Books.ACL2Lean
