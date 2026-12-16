/-
Copyright (C) 2026 Beneficial AI Foundation
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
-/

--------------------------------------------------------------------------------

import ACL2Model.Axioms.Numbers
import ACL2Model.Axioms.Characters
import ACL2Model.Axioms.Symbols
import ACL2Model.Axioms.Logic
import ACL2Model.Axioms.Counts
import ACL2Model.Axioms.Ordinals

--------------------------------------------------------------------------------

/-!
# All Built-in Axioms Are True in the Model

Milestone M3: every built-in axiom of `ACL2.Logic` is true in the model,
for every valid package environment, the well-formedness predicate `WellFormed env`,
and every world.

The two theorems are stated in the form of the two built-in axiom rules of `IsTheorem`:
`fromBuiltinFormulaAxiom` (a formula `φ ∈ formulaAxioms`) and
`fromBuiltinTermAxiom` (a term `t ∈ termAxioms`, as the formula `t ≠ NIL`),
so that the soundness proof of Step 3 can use them directly.
Each member is covered by its own theorem, in the order of Kestrel's sets (D41);
those theorems are in the folder `Axioms/`, one file per topic (D51).

The file also closes Step 2's preservation item:
`trueInModel_subst_wellFormed` is the soundness of instantiation in the concrete model,
with only the world's preservation of well-formedness left as a hypothesis.
-/

--------------------------------------------------------------------------------

namespace ACL2.Model

open ACL2.Logic

variable (env : PackageEnv) (hValid : env.Valid) (world : Dictionary)

include hValid

/-- Every built-in axiom expressed as a formula is true in the model. -/
theorem trueInModel_formulaAxioms :
    ∀ φ ∈ formulaAxioms, TrueInModel env world φ := by
  simp only [formulaAxioms, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
    forall_eq]
  exact ⟨trueInModel_axiomEqualityForEqual env hValid world,
    trueInModel_axiomReflexivity env hValid world,
    trueInModel_axiomTIsNotNil env hValid world,
    trueInModel_axiomEqualDefT env hValid world,
    trueInModel_axiomEqualDefNil env hValid world,
    trueInModel_axiomIfDefNil env hValid world,
    trueInModel_axiomIfDefNotNil env hValid world,
    trueInModel_axiomNotDef env hValid world,
    trueInModel_axiomImpliesDef env hValid world,
    trueInModel_axiomIffDef env hValid world,
    trueInModel_axiomBooleanpDef env hValid world,
    trueInModel_axiomAcl2NumberpDef env world,
    trueInModel_axiomFixDef env world,
    trueInModel_axiomCharacterListpDef env world,
    trueInModel_axiomMemberSymbolNameDef env hValid world,
    trueInModel_axiomAtomDef env world,
    trueInModel_axiomMakeCharacterListDef env world,
    trueInModel_axiomNatpDef env world,
    trueInModel_axiomPospDef env hValid world,
    trueInModel_axiomOFinpDef env hValid world,
    trueInModel_axiomOFirstExptDef env hValid world,
    trueInModel_axiomOFirstCoeffDef env hValid world,
    trueInModel_axiomORstDef env hValid world,
    trueInModel_axiomOLessThanDef env hValid world,
    trueInModel_axiomOPDef env hValid world,
    trueInModel_axiomLenDef env hValid world,
    trueInModel_axiomLengthDef env hValid world,
    trueInModel_axiomIntegerAbsDef env hValid world,
    trueInModel_axiomAcl2CountDef env hValid world,
    trueInModel_axiomSymbolListpDef env hValid world,
    trueInModel_axiomMemberEqualDef env hValid world,
    trueInModel_axiomNoDuplicatespEqualDef env hValid world,
    trueInModel_axiomBadAtomDef env hValid world⟩

/-- Every built-in axiom expressed as a term `t` is true in the model, as `t ≠ NIL`. -/
theorem trueInModel_termAxioms :
    ∀ t ∈ termAxioms, TrueInModel env world (.neq t constNil) := by
  simp only [termAxioms, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
    forall_eq]
  exact ⟨trueInModel_axiomBooleanpComplexRationalp env hValid world,
    trueInModel_axiomBooleanpRationalp env hValid world,
    trueInModel_axiomBooleanpIntegerp env hValid world,
    trueInModel_axiomBooleanpEqual env hValid world,
    trueInModel_axiomBooleanpConsp env hValid world,
    trueInModel_axiomBooleanpSymbolp env hValid world,
    trueInModel_axiomBooleanpStringp env hValid world,
    trueInModel_axiomBooleanpCharacterp env hValid world,
    trueInModel_axiomBooleanpLessThan env hValid world,
    trueInModel_axiomDisjointComplexRationalpAndRationalp env world,
    trueInModel_axiomIntegerImpliesRational env world,
    trueInModel_axiomDisjointness env hValid world,
    trueInModel_axiomClosure env world,
    trueInModel_axiomAssociativityOfPlus env world,
    trueInModel_axiomCommutativityOfPlus env world,
    trueInModel_axiomUnicityOf0 env world,
    trueInModel_axiomInverseOfPlus env world,
    trueInModel_axiomAssociativityOfTimes env world,
    trueInModel_axiomCommutativityOfTimes env world,
    trueInModel_axiomUnicityOf1 env world,
    trueInModel_axiomInverseOfTimes env world,
    trueInModel_axiomDistributivity env world,
    trueInModel_axiomLessThanOnOthers env world,
    trueInModel_axiomZero env world,
    trueInModel_axiomTrichotomy env world,
    trueInModel_axiomPositive env world,
    trueInModel_axiomRationalImplies1 env world,
    trueInModel_axiomRationalImplies2 env world,
    trueInModel_axiomComplexImplies1 env world,
    trueInModel_axiomComplexDefinition env world,
    trueInModel_axiomSquareOfI env world,
    trueInModel_axiomNonzeroImagpart env world,
    trueInModel_axiomRealpartImagpartElim env world,
    trueInModel_axiomRealpartComplex env world,
    trueInModel_axiomImagpartComplex env world,
    trueInModel_axiomNonnegativeProduct env world,
    trueInModel_axiomInteger0 env world,
    trueInModel_axiomInteger1 env world,
    trueInModel_axiom0LessThan1 env world,
    trueInModel_axiomIntegerStep env world,
    trueInModel_axiomLowestTerms env world,
    trueInModel_axiomConspCons env hValid world,
    trueInModel_axiomCarCdrElim env hValid world,
    trueInModel_axiomCarCons env world,
    trueInModel_axiomCdrCons env hValid world,
    trueInModel_axiomCharCodeType env world,
    trueInModel_axiomCodeCharType env world,
    trueInModel_axiomCodeCharCharCodeIsIdentity env world,
    trueInModel_axiomCharCodeCodeCharIsIdentity env world,
    trueInModel_axiomCoerceInverse1 env hValid world,
    trueInModel_axiomCoerceInverse2 env hValid world,
    trueInModel_axiomStringpCoerceToString env world,
    trueInModel_axiomCharacterListpCoerce env hValid world,
    trueInModel_axiomSymbolPackageNamePkgWitnessName env hValid world,
    trueInModel_axiomSymbolNamePkgWitness env hValid world,
    trueInModel_axiomNilSymbol env hValid world,
    trueInModel_axiomStringSymbol env hValid world,
    trueInModel_axiomStringpSymbolName env hValid world,
    trueInModel_axiomStringpSymbolPackageName env hValid world,
    trueInModel_axiomSymbolpInternInPackageOfSymbol env hValid world,
    trueInModel_axiomInternInPackageOfSymbolSymbolName env hValid world,
    trueInModel_axiomSymbolNameInternInPackageOfSymbol env hValid world,
    trueInModel_axiomLispPackage env hValid world,
    trueInModel_axiomKeywordPackage env hValid world,
    trueInModel_axiomAcl2Package env hValid world,
    trueInModel_axiomAcl2InputChannelPackage env hValid world,
    trueInModel_axiomAcl2OutputChannelPackage env hValid world,
    trueInModel_axiomSymbolPackageNameInternInPackageOfSymbol env hValid world,
    trueInModel_axiomInternInPackageOfSymbolIsIdentity env hValid world,
    trueInModel_axiomCompletionOfPlus env world,
    trueInModel_axiomCompletionOfTimes env world,
    trueInModel_axiomCompletionOfUnaryMinus env world,
    trueInModel_axiomCompletionOfUnarySlash env world,
    trueInModel_axiomCompletionOfLessThan env world,
    trueInModel_axiomCompletionOfCar env hValid world,
    trueInModel_axiomCompletionOfCdr env hValid world,
    trueInModel_axiomCompletionOfCharCode env world,
    trueInModel_axiomCompletionOfCodeChar env world,
    trueInModel_axiomCompletionOfComplex env world,
    trueInModel_axiomCompletionOfCoerce env hValid world,
    trueInModel_axiomCompletionOfDenominator env world,
    trueInModel_axiomCompletionOfImagpart env world,
    trueInModel_axiomCompletionOfInternInPackageOfSymbol env hValid world,
    trueInModel_axiomCompletionOfNumerator env world,
    trueInModel_axiomCompletionOfRealpart env world,
    trueInModel_axiomCompletionOfSymbolName env hValid world,
    trueInModel_axiomCompletionOfSymbolPackageName env hValid world,
    trueInModel_axiomAcl2CountType env hValid world,
    trueInModel_axiomCompletionOfPkgImports env hValid world,
    trueInModel_axiomSymbolListpPkgImports env hValid world,
    trueInModel_axiomNoDuplicatespEqPkgImports env hValid world,
    trueInModel_axiomSymbolpPkgWitness env hValid world,
    trueInModel_axiomBooleanpBadAtomLeq env hValid world,
    trueInModel_axiomBadAtomLeqAntisymmetric env hValid world,
    trueInModel_axiomBadAtomLeqTransitive env hValid world,
    trueInModel_axiomBadAtomLeqTotal env hValid world⟩

omit hValid in
/--
Instantiation is sound in the concrete model (D41):
`trueInModel_subst` with its hypotheses discharged.
The constants are well-formed (`wellFormed_evalConst`), and so are the results of
the built-in functions and of the `NIL` default (`preservesWellFormed`),
in a valid environment.
That the world preserves well-formedness stays a hypothesis.
-/
theorem trueInModel_subst_wellFormed (hValid : env.Valid)
    (hWorld : DictionaryPreserves (WellFormed env) world)
    (φ : Formula) (σ : Subst) (h : TrueInModel env world φ) :
    TrueInModel env world (φ.subst σ) :=
  trueInModel_subst env world (wellFormed_evalConst env)
    (preservesWellFormed hValid hWorld) φ σ h

end ACL2.Model
