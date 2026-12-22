/-
Copyright (C) 2026 Beneficial AI Foundation
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
-/

--------------------------------------------------------------------------------

import ACL2LogicalSemantics.Logic

--------------------------------------------------------------------------------

/-!
# Derived Rules of Kestrel's Proof System

Kestrel's `IsTheorem` has a few basic rules (cut, expansion, instantiation, …) and no
derived ones. This file proves the derived rules that a derivation rebuilt from an ACL2
proof needs (D58). `scripts/derive_proof.py` writes such derivations with these lemmas,
and Lean checks them; nothing here is about a particular book.

Most rules work in a *context*: `.or C ψ` says that `ψ` holds or `C` does. In a case split
on whether a term `c` is `NIL`, each branch is proved in the context that negates its
hypothesis, and `split` joins the two branches. For example, the branch where `c ≠ NIL`
proves `.or (.eq c constNil) ψ`.

The steps, in order:

1. Substitutions: computing an instance of a formula, which the instantiation rule needs.
2. Propositional rules: commutativity, and modus ponens and its relatives in a context.
3. Instances of Kestrel's built-in axioms and of its equality schema.
4. Equality in a context: symmetry, transitivity, congruence, the definitions of `IF`.
-/

--------------------------------------------------------------------------------

namespace ACL2.Model.Derivation

open ACL2.Logic

--------------------------------------------------------------------------------

/-!
## Substitutions

The instantiation rule gives `φ.subst σ`, and Lean has to compute this formula. `simp`
does it, with the lemmas below: a variable is looked up in `σ`, and a quoted constant has
no variables. Without `subst_symT`, `simp` would unfold `'T` into its characters.
-/

/-- A substitution from a list of pairs. -/
def sub (l : List (Symbol × Term)) : Subst :=
  l.foldr (fun p m => m.insert p.1 p.2) ∅

theorem lookup_insert_ite (m : Subst) (x y : Symbol) (t : Term) :
    (m.insert x t).lookup y = if y = x then some t else m.lookup y := by
  split_ifs with h
  · subst h
    exact Finmap.lookup_insert m
  · exact Finmap.lookup_insert_of_ne m h

theorem subst_nat (σ : Subst) : ∀ n, (Term.nat n).subst σ = Term.nat n
  | 0 => by simp [Term.nat, Term.subst]
  | 1 => by simp [Term.nat, Term.subst]
  | n + 2 => by
    rw [show Term.nat (n + 2) = callBinaryPlus constOne (Term.nat (n + 1)) by
      simp [Term.nat, Term.add]]
    simp [callBinaryPlus, Term.subst, subst_nat σ (n + 1)]

theorem subst_chars (σ : Subst) (cs : List UInt8) :
    (Term.list (cs.map Term.char)).subst σ = Term.list (cs.map Term.char) := by
  induction cs with
  | nil => simp [Term.list, Term.subst]
  | cons c cs ih =>
    simp only [List.map, Term.list, callCons, Term.char, callCodeChar, Term.subst,
      subst_nat] at ih ⊢
    rw [ih]

theorem subst_symbol (σ : Subst) (s : Symbol) : (Term.symbol s).subst σ = Term.symbol s := by
  simp only [Term.symbol, callInternInPackageOfSymbol, callPkgWitness, Term.string, callCoerce,
    Term.subst, List.map_cons, List.map_nil, subst_chars]

theorem subst_symT (σ : Subst) : symT.subst σ = symT :=
  subst_symbol σ _

/-- The variables of the equality schema for 1 to 3 arguments. -/
theorem range1 : (1...=1).toList = [1] := by simp
theorem range2 : (1...=2).toList = [1, 2] := by simp
theorem range3 : (1...=3).toList = [1, 2, 3] := by simp [Std.Rcc.toList_eq_toList_rco]

/-- Proves `φ.subst σ = ψ`, once the definitions of `φ` and `ψ` are unfolded. -/
macro "instance_simp" : tactic => `(tactic|
  simp +decide [sub, lookup_insert_ite, Formula.subst, Term.subst, Formula.imp, Formula.neq,
    Formula.impList, axiomSchemaEqualityForFunctions, varX, varY, varZ, varP, varQ, varName,
    varNameNum, callEqual, callIf, callNot, callImplies, callCar, callCdr, callCons,
    callConsp, subst_symT, Term.add, callBinaryPlus])

/-- Proves that a formula is in a `Finset` literal, by finding it there. -/
macro "member_simp" : tactic => `(tactic|
  simp only [formulaAxioms, termAxioms, Finset.mem_insert, Finset.mem_singleton, true_or,
    or_true])

--------------------------------------------------------------------------------

/-!
## Propositional Rules
-/

section Propositional

variable {Φ : Finset Formula}

/-- `A ∨ B` gives `B ∨ A`. -/
theorem comm {A B : Formula} (h : IsTheorem Φ (.or A B)) : IsTheorem Φ (.or B A) :=
  .cut A B A h (.propositional A)

/-- `(C ∨ Q) ∨ C` gives `C ∨ Q`. -/
theorem absorb {C Q : Formula} (h : IsTheorem Φ (.or (.or C Q) C)) : IsTheorem Φ (.or C Q) :=
  .contraction _ (.cut C (.or C Q) (.or C Q) (comm h)
    (comm (.associativity _ _ _ (comm (.associativity _ _ _
      (.expansion Q _ (.propositional C)))))))

/-- A theorem holds in any context. -/
theorem lift (C : Formula) {ψ : Formula} (h : IsTheorem Φ ψ) : IsTheorem Φ (.or C ψ) :=
  .expansion C ψ h

/-- Modus ponens in a context: `C ∨ P` and `C ∨ (¬P ∨ Q)` give `C ∨ Q`. -/
theorem ctx_mp {C P Q : Formula} (h1 : IsTheorem Φ (.or C P))
    (h2 : IsTheorem Φ (.or C (.or (.not P) Q))) : IsTheorem Φ (.or C Q) :=
  absorb (.associativity _ _ _ (.cut P C (.or Q C) (comm h1)
    (comm (.associativity _ _ _ (comm (.associativity _ _ _ h2))))))

/-- Disjunctive syllogism in a context: `C ∨ (A ∨ B)` and `C ∨ ¬B` give `C ∨ A`. -/
theorem ctx_dsyll {C A B : Formula} (h1 : IsTheorem Φ (.or C (.or A B)))
    (h2 : IsTheorem Φ (.or C (.not B))) : IsTheorem Φ (.or C A) :=
  absorb (.cut B (.or C A) C (comm (.associativity _ _ _ h1)) (comm h2))

/-- Double negation in a context: `C ∨ ¬¬A` gives `C ∨ A`. -/
theorem ctx_dne {C A : Formula} (h : IsTheorem Φ (.or C (.not (.not A)))) :
    IsTheorem Φ (.or C A) :=
  comm (.cut (.not A) A C (.propositional A) (comm h))

/-- Instantiation, with the instance computed: `φ` and `φ.subst σ = ψ` give `ψ`. -/
theorem of_instance {φ ψ : Formula} (σ : Subst) (h : IsTheorem Φ φ) (e : φ.subst σ = ψ) :
    IsTheorem Φ ψ :=
  e ▸ .instantiation φ σ h

/-- A case split on `c = NIL`: a proof for each branch, in the context that negates it. -/
theorem split {c : Term} {ψ : Formula} (h1 : IsTheorem Φ (.or (.eq c constNil) ψ))
    (h2 : IsTheorem Φ (.or (.not (.eq c constNil)) ψ)) : IsTheorem Φ ψ :=
  .contraction ψ (.cut _ ψ ψ h1 h2)

/-- A proof in every context is a proof: take the formula itself as the context. -/
theorem of_anyContext {ψ : Formula} (h : ∀ C, IsTheorem Φ (.or C ψ)) : IsTheorem Φ ψ :=
  .contraction ψ (h ψ)

/-- The hypothesis `c ≠ NIL` of a branch, in its context. -/
theorem hyp_notNil (c : Term) :
    IsTheorem Φ (.or (.eq c constNil) (.not (.eq c constNil))) :=
  comm (.propositional _)

/-- The hypothesis `c = NIL` of a branch, in its context. -/
theorem hyp_nil (c : Term) :
    IsTheorem Φ (.or (.not (.eq c constNil)) (.eq c constNil)) :=
  .propositional _

end Propositional

--------------------------------------------------------------------------------

/-!
## Instances of Kestrel's Axioms

Each lemma instantiates one built-in axiom, or the equality schema, with any terms.
-/

section Instances

variable {Φ : Finset Formula}

/-- A built-in formula axiom is a theorem. -/
macro "builtin" ax:ident : term => `(.fromBuiltinFormulaAxiom $ax (by member_simp))

theorem inst_refl (t : Term) : IsTheorem Φ (.eq t t) :=
  of_instance (sub [(acl2Sym "X", t)]) (builtin axiomReflexivity)
    (by unfold axiomReflexivity; instance_simp)

/-- `x1 = y1`, `x2 = y2` and `x1 = x2` give `y1 = y2`. -/
theorem inst_equalityForEqual (x1 y1 x2 y2 : Term) :
    IsTheorem Φ (.or (.not (.eq x1 y1)) (.or (.not (.eq x2 y2))
      (.or (.not (.eq x1 x2)) (.eq y1 y2)))) :=
  of_instance
    (sub [(acl2Sym "X1", x1), (acl2Sym "Y1", y1), (acl2Sym "X2", x2), (acl2Sym "Y2", y2)])
    (builtin axiomEqualityForEqual)
    (by unfold axiomEqualityForEqual varX1 varY1 varX2 varY2; instance_simp)

/-- `x = y` gives `(EQUAL x y) = 'T`. -/
theorem inst_equalDefT (x y : Term) :
    IsTheorem Φ (.or (.not (.eq x y)) (.eq (callEqual x y) symT)) :=
  of_instance (sub [(acl2Sym "X", x), (acl2Sym "Y", y)]) (builtin axiomEqualDefT)
    (by unfold axiomEqualDefT; instance_simp)

/-- `x ≠ y` gives `(EQUAL x y) = NIL`. -/
theorem inst_equalDefNil (x y : Term) :
    IsTheorem Φ (.or (.not (.not (.eq x y))) (.eq (callEqual x y) constNil)) :=
  of_instance (sub [(acl2Sym "X", x), (acl2Sym "Y", y)]) (builtin axiomEqualDefNil)
    (by unfold axiomEqualDefNil; instance_simp)

/-- `x = NIL` gives `(IF x y z) = z`. -/
theorem inst_ifDefNil (x y z : Term) :
    IsTheorem Φ (.or (.not (.eq x constNil)) (.eq (callIf x y z) z)) :=
  of_instance (sub [(acl2Sym "X", x), (acl2Sym "Y", y), (acl2Sym "Z", z)])
    (builtin axiomIfDefNil) (by unfold axiomIfDefNil; instance_simp)

/-- `x ≠ NIL` gives `(IF x y z) = y`. -/
theorem inst_ifDefNotNil (x y z : Term) :
    IsTheorem Φ (.or (.not (.not (.eq x constNil))) (.eq (callIf x y z) y)) :=
  of_instance (sub [(acl2Sym "X", x), (acl2Sym "Y", y), (acl2Sym "Z", z)])
    (builtin axiomIfDefNotNil) (by unfold axiomIfDefNotNil; instance_simp)

/-- `(NOT p) = (IF p NIL 'T)`. -/
theorem inst_notDef (p : Term) :
    IsTheorem Φ (.eq (callNot p) (callIf p constNil symT)) :=
  of_instance (sub [(acl2Sym "P", p)]) (builtin axiomNotDef)
    (by unfold axiomNotDef; instance_simp)

/-- `(IMPLIES p q) = (IF p (IF q 'T NIL) 'T)`. -/
theorem inst_impliesDef (p q : Term) :
    IsTheorem Φ (.eq (callImplies p q) (callIf p (callIf q symT constNil) symT)) :=
  of_instance (sub [(acl2Sym "P", p), (acl2Sym "Q", q)]) (builtin axiomImpliesDef)
    (by unfold axiomImpliesDef; instance_simp)

/-- `'T ≠ NIL`. -/
theorem tIsNotNil : IsTheorem Φ (.not (.eq symT constNil)) :=
  builtin axiomTIsNotNil

/-- Equal arguments give equal calls, for 1 argument. -/
theorem inst_congr1 (f : Symbol) (a b : Term) :
    IsTheorem Φ (.or (.not (.eq a b)) (.eq (.call f [a]) (.call f [b]))) :=
  of_instance (sub [(acl2Sym "X1", a), (acl2Sym "Y1", b)]) (.equalityFunc f 1)
    (by simp only [axiomSchemaEqualityForFunctions, range1]; instance_simp)

/-- Equal arguments give equal calls, for 2 arguments. -/
theorem inst_congr2 (f : Symbol) (a1 a2 b1 b2 : Term) :
    IsTheorem Φ (.or (.not (.eq a1 b1)) (.or (.not (.eq a2 b2))
      (.eq (.call f [a1, a2]) (.call f [b1, b2])))) :=
  of_instance
    (sub [(acl2Sym "X1", a1), (acl2Sym "Y1", b1), (acl2Sym "X2", a2), (acl2Sym "Y2", b2)])
    (.equalityFunc f 2)
    (by simp only [axiomSchemaEqualityForFunctions, range2]; instance_simp)

/-- Equal arguments give equal calls, for 3 arguments. -/
theorem inst_congr3 (f : Symbol) (a1 a2 a3 b1 b2 b3 : Term) :
    IsTheorem Φ (.or (.not (.eq a1 b1)) (.or (.not (.eq a2 b2)) (.or (.not (.eq a3 b3))
      (.eq (.call f [a1, a2, a3]) (.call f [b1, b2, b3]))))) :=
  of_instance
    (sub [(acl2Sym "X1", a1), (acl2Sym "Y1", b1), (acl2Sym "X2", a2), (acl2Sym "Y2", b2),
          (acl2Sym "X3", a3), (acl2Sym "Y3", b3)])
    (.equalityFunc f 3)
    (by simp only [axiomSchemaEqualityForFunctions, range3]; instance_simp)

end Instances

--------------------------------------------------------------------------------

/-!
## Equality in a Context
-/

section Equality

variable {Φ : Finset Formula} {C : Formula}

theorem ctx_refl (C : Formula) (a : Term) : IsTheorem Φ (.or C (.eq a a)) :=
  lift C (inst_refl a)

theorem ctx_symm {a b : Term} (h : IsTheorem Φ (.or C (.eq a b))) :
    IsTheorem Φ (.or C (.eq b a)) :=
  ctx_mp (ctx_refl C a) (ctx_mp (ctx_refl C a)
    (ctx_mp h (lift C (inst_equalityForEqual a b a a))))

theorem ctx_trans {a b c : Term} (h1 : IsTheorem Φ (.or C (.eq a b)))
    (h2 : IsTheorem Φ (.or C (.eq b c))) : IsTheorem Φ (.or C (.eq a c)) :=
  ctx_mp (ctx_refl C b) (ctx_mp h2 (ctx_mp (ctx_symm h1)
    (lift C (inst_equalityForEqual b a b c))))

theorem ctx_congr1 (f : Symbol) {a b : Term} (h : IsTheorem Φ (.or C (.eq a b))) :
    IsTheorem Φ (.or C (.eq (.call f [a]) (.call f [b]))) :=
  ctx_mp h (lift C (inst_congr1 f a b))

theorem ctx_congr2 (f : Symbol) {a1 a2 b1 b2 : Term} (h1 : IsTheorem Φ (.or C (.eq a1 b1)))
    (h2 : IsTheorem Φ (.or C (.eq a2 b2))) :
    IsTheorem Φ (.or C (.eq (.call f [a1, a2]) (.call f [b1, b2]))) :=
  ctx_mp h2 (ctx_mp h1 (lift C (inst_congr2 f a1 a2 b1 b2)))

theorem ctx_congr3 (f : Symbol) {a1 a2 a3 b1 b2 b3 : Term}
    (h1 : IsTheorem Φ (.or C (.eq a1 b1))) (h2 : IsTheorem Φ (.or C (.eq a2 b2)))
    (h3 : IsTheorem Φ (.or C (.eq a3 b3))) :
    IsTheorem Φ (.or C (.eq (.call f [a1, a2, a3]) (.call f [b1, b2, b3]))) :=
  ctx_mp h3 (ctx_mp h2 (ctx_mp h1 (lift C (inst_congr3 f a1 a2 a3 b1 b2 b3))))

/-- The term `(EQUAL l r)` is not `NIL`: this gives the formula `l = r`. -/
theorem ctx_ofTerm {l r : Term}
    (h : IsTheorem Φ (.or C (.not (.eq (callEqual l r) constNil)))) :
    IsTheorem Φ (.or C (.eq l r)) :=
  ctx_dne (ctx_dsyll (lift C (inst_equalDefNil l r)) h)

/-- `g = v` and `v ≠ NIL` give `g ≠ NIL`. -/
theorem ctx_neNil {g v : Term} (h : IsTheorem Φ (.or C (.eq g v)))
    (hv : IsTheorem Φ (.or C (.not (.eq v constNil)))) :
    IsTheorem Φ (.or C (.not (.eq g constNil))) :=
  ctx_dsyll (ctx_mp (ctx_refl C constNil)
    (ctx_mp h (lift C (inst_equalityForEqual g v constNil constNil)))) hv

theorem ctx_ifNotNil {x : Term} (y z : Term)
    (hx : IsTheorem Φ (.or C (.not (.eq x constNil)))) :
    IsTheorem Φ (.or C (.eq (callIf x y z) y)) :=
  ctx_mp hx (lift C (inst_ifDefNotNil x y z))

theorem ctx_ifNil {x : Term} (y z : Term) (hx : IsTheorem Φ (.or C (.eq x constNil))) :
    IsTheorem Φ (.or C (.eq (callIf x y z) z)) :=
  ctx_mp hx (lift C (inst_ifDefNil x y z))

/--
`(NOT p) ≠ NIL` gives `p = NIL`: if `p` were not `NIL`, `(NOT p)`, which is
`(IF p NIL 'T)`, would be `NIL`.
-/
theorem ctx_nilOfNot {p : Term}
    (h : IsTheorem Φ (.or C (.not (.eq (callNot p) constNil)))) :
    IsTheorem Φ (.or C (.eq p constNil)) :=
  have opened := ctx_trans (lift _ (inst_notDef (Φ := Φ) p))
    (inst_ifDefNotNil p constNil symT)
  ctx_dne (comm (.cut _ _ _ (comm opened) (comm h)))

/-- `(EQUAL a a) = 'T`. -/
theorem ctx_equalSame (C : Formula) (a : Term) :
    IsTheorem Φ (.or C (.eq (callEqual a a) symT)) :=
  ctx_mp (ctx_refl C a) (lift C (inst_equalDefT a a))

/--
A rule saved as the term `(IMPLIES h e)`: if `h = 'T`, then `e ≠ NIL`.
The steps open `IMPLIES` with its definition and reduce the `IF` on `'T`.
-/
theorem ctx_impliesHyp {h e : Term}
    (hr : IsTheorem Φ (.or C (.not (.eq (callImplies h e) constNil))))
    (hh : IsTheorem Φ (.or C (.eq h symT))) : IsTheorem Φ (.or C (.not (.eq e constNil))) :=
  have opened := lift C (inst_impliesDef (Φ := Φ) h e)
  have onT : IsTheorem Φ (.or C (.eq (callIf h (callIf e symT constNil) symT)
      (callIf symT (callIf e symT constNil) symT))) :=
    ctx_congr3 _ hh (ctx_refl C _) (ctx_refl C _)
  have reduced := ctx_ifNotNil (callIf e symT constNil) symT (lift C (tIsNotNil (Φ := Φ)))
  have notNil := ctx_neNil (ctx_symm (ctx_trans opened (ctx_trans onT reduced))) hr
  ctx_dsyll (lift C (inst_ifDefNil e symT constNil)) notNil

end Equality

--------------------------------------------------------------------------------

end ACL2.Model.Derivation
