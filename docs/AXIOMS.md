# Coverage of Kestrel's built-in axioms

This table lists all 129 built-in axioms of Kestrel's
`ACL2LogicalSemantics/Logic/Axioms.lean`: the 33 formula axioms of
`formulaAxioms` and the 96 term axioms of `termAxioms`, in Kestrel's order.
It is a planning aid for Step 2 of `PLAN.md`, updated at each sub-step;
milestone M3 itself is the two theorems of sub-step 15.

How the columns were computed:

- **Calls:** the function symbols that occur in the axiom, after Kestrel's
  abbreviations are expanded (for example `Term.and` becomes `IF`). Packages
  are left out. Quoted numbers are built from `BINARY-+` and `UNARY--` and
  stay in this column. A term axiom is proved as `t ≠ NIL` (D16), which needs
  no function.
- **Quoted:** quoted symbols and strings. They are shown by name instead of by
  the `INTERN-IN-PACKAGE-OF-SYMBOL`, `PKG-WITNESS`, `COERCE` and `CODE-CHAR`
  calls that build them. A quoted string needs sub-step 10, and a quoted
  symbol needs sub-step 12. Kestrel's constant `string` (the symbol `STRING`,
  as the second argument of `COERCE`) is a constant, not a quoted symbol.
- **Sub-step:** the sub-step of Step 2 planned for the axiom; `1` means
  proved in Step 1. It is never earlier than every function the axiom calls
  and every quoted value it uses allows.

The columns were computed by a throwaway Lean script that walks each axiom,
not copied by hand. The rows of the axioms that Kestrel split (D47) were
updated by hand.

| Sub-step | Axioms | Proved |
| --- | --- | --- |
| 1 | 4 | 4 |
| 8 | 13 | 13 |
| 9 | 28 | 28 |
| 10 | 10 | 10 |
| 12 | 31 | 31 |
| 13 | 26 | 26 |
| 14 | 6 | 6 |
| 15 | 11 | 11 |
| total | 129 | 129 |

## Formula axioms (`formulaAxioms`)

| # | Axiom | Calls | Quoted | Sub-step | Status | Note |
| --- | --- | --- | --- | --- | --- | --- |
| 1 | `axiomEqualityForEqual` |  |  | 13 | ✅ | calls no function |
| 2 | `axiomReflexivity` |  |  | 13 | ✅ | calls no function |
| 3 | `axiomTIsNotNil` |  | symbols `T` | 13 | ✅ |  |
| 4 | `axiomEqualDefT` | `EQUAL` | symbols `T` | 13 | ✅ |  |
| 5 | `axiomEqualDefNil` | `EQUAL` |  | 13 | ✅ |  |
| 6 | `axiomIfDefNil` | `IF` |  | 13 | ✅ |  |
| 7 | `axiomIfDefNotNil` | `IF` |  | 13 | ✅ |  |
| 8 | `axiomNotDef` | `IF`, `NOT` | symbols `T` | 13 | ✅ |  |
| 9 | `axiomImpliesDef` | `IMPLIES`, `IF` | symbols `T` | 13 | ✅ |  |
| 10 | `axiomIffDef` | `IFF`, `IMPLIES`, `IF` |  | 13 | ✅ |  |
| 11 | `axiomBooleanpDef` | `BOOLEANP`, `EQUAL`, `IF` | symbols `T` | 13 | ✅ |  |
| 12 | `axiomAcl2NumberpDef` | `ACL2-NUMBERP`, `COMPLEX-RATIONALP`, `IF`, `RATIONALP` |  | 9 | ✅ |  |
| 13 | `axiomFixDef` | `ACL2-NUMBERP`, `FIX`, `IF` |  | 8 | ✅ |  |
| 14 | `axiomCharacterListpDef` | `CHARACTER-LISTP`, `CAR`, `CDR`, `CHARACTERP`, `CONSP`, `EQUAL`, `IF` |  | 10 | ✅ |  |
| 15 | `axiomMemberSymbolNameDef` | `MEMBER-SYMBOL-NAME`, `CAR`, `CDR`, `CONSP`, `EQUAL`, `IF`, `NOT`, `SYMBOL-NAME` |  | 12 | ✅ |  |
| 16 | `axiomAtomDef` | `ATOM`, `CONSP`, `NOT` |  | 10 | ✅ |  |
| 17 | `axiomMakeCharacterListDef` | `CODE-CHAR`, `MAKE-CHARACTER-LIST`, `ATOM`, `CAR`, `CDR`, `CHARACTERP`, `CONS`, `IF` |  | 10 | ✅ |  |
| 18 | `axiomNatpDef` | `NATP`, `<`, `IF`, `INTEGERP`, `NOT` |  | 1 | ✅ |  |
| 19 | `axiomPospDef` | `POSP`, `<`, `IF`, `INTEGERP` |  | 14 | ✅ |  |
| 20 | `axiomOFinpDef` | `O-FINP`, `ATOM` |  | 15 | ✅ |  |
| 21 | `axiomOFirstExptDef` | `O-FINP`, `O-FIRST-EXPT`, `CAR`, `IF` |  | 15 | ✅ |  |
| 22 | `axiomOFirstCoeffDef` | `O-FINP`, `O-FIRST-COEFF`, `CAR`, `CDR`, `IF` |  | 15 | ✅ |  |
| 23 | `axiomORstDef` | `O-RST`, `CDR` |  | 15 | ✅ |  |
| 24 | `axiomOLessThanDef` | `O-FINP`, `O-FIRST-COEFF`, `O-FIRST-EXPT`, `O-RST`, `O<`, `<`, `EQUAL`, `IF`, `NOT` |  | 15 | ✅ |  |
| 25 | `axiomOPDef` | `NATP`, `O-FINP`, `O-FIRST-COEFF`, `O-FIRST-EXPT`, `O-P`, `O-RST`, `O<`, `POSP`, `CAR`, `CONSP`, `EQUAL`, `IF`, `NOT` |  | 15 | ✅ |  |
| 26 | `axiomLenDef` | `BINARY-+`, `LEN`, `CDR`, `CONSP`, `IF` |  | 14 | ✅ |  |
| 27 | `axiomLengthDef` | `COERCE`, `LEN`, `IF`, `LENGTH`, `STRINGP` | symbols `LIST` | 14 | ✅ |  |
| 28 | `axiomIntegerAbsDef` | `INTEGER-ABS`, `UNARY--`, `<`, `IF`, `INTEGERP` |  | 14 | ✅ |  |
| 29 | `axiomAcl2CountDef` | `ACL2-COUNT`, `BINARY-+`, `COMPLEX-RATIONALP`, `INTEGER-ABS`, `CAR`, `CDR`, `CONSP`, `DENOMINATOR`, `IF`, `IMAGPART`, `INTEGERP`, `LENGTH`, `NUMERATOR`, `RATIONALP`, `REALPART`, `STRINGP` |  | 14 | ✅ |  |
| 30 | `axiomSymbolListpDef` | `SYMBOL-LISTP`, `ATOM`, `CAR`, `CDR`, `EQUAL`, `IF`, `SYMBOLP` |  | 12 | ✅ |  |
| 31 | `axiomMemberEqualDef` | `MEMBER-EQUAL`, `ATOM`, `CAR`, `CDR`, `EQUAL`, `IF` |  | 12 | ✅ | moved from 14 (see note 2) |
| 32 | `axiomNoDuplicatespEqualDef` | `MEMBER-EQUAL`, `NO-DUPLICATESP-EQUAL`, `ATOM`, `CAR`, `CDR`, `IF` | symbols `T` | 12 | ✅ | calls `MEMBER-EQUAL` (see note 2) |
| 33 | `axiomBadAtomDef` | `ACL2-NUMBERP`, `BAD-ATOM`, `CHARACTERP`, `CONSP`, `IF`, `NOT`, `STRINGP`, `SYMBOLP` |  | 15 | ✅ |  |

## Term axioms (`termAxioms`)

| # | Axiom | Calls | Quoted | Sub-step | Status | Note |
| --- | --- | --- | --- | --- | --- | --- |
| 1 | `axiomBooleanpComplexRationalp` | `BOOLEANP`, `COMPLEX-RATIONALP` |  | 13 | ✅ |  |
| 2 | `axiomBooleanpRationalp` | `BOOLEANP`, `RATIONALP` |  | 13 | ✅ |  |
| 3 | `axiomBooleanpIntegerp` | `BOOLEANP`, `INTEGERP` |  | 13 | ✅ |  |
| 4 | `axiomBooleanpEqual` | `BOOLEANP`, `EQUAL` |  | 13 | ✅ |  |
| 5 | `axiomBooleanpConsp` | `BOOLEANP`, `CONSP` |  | 13 | ✅ |  |
| 6 | `axiomBooleanpSymbolp` | `BOOLEANP`, `SYMBOLP` |  | 13 | ✅ |  |
| 7 | `axiomBooleanpStringp` | `BOOLEANP`, `STRINGP` |  | 13 | ✅ |  |
| 8 | `axiomBooleanpCharacterp` | `BOOLEANP`, `CHARACTERP` |  | 13 | ✅ |  |
| 9 | `axiomBooleanpLessThan` | `BOOLEANP`, `<` |  | 13 | ✅ |  |
| 10 | `axiomDisjointComplexRationalpAndRationalp` | `COMPLEX-RATIONALP`, `IMPLIES`, `IF`, `NOT`, `RATIONALP` |  | 9 | ✅ | number types, not the five kinds (see note 3) |
| 11 | `axiomIntegerImpliesRational` | `IMPLIES`, `INTEGERP`, `RATIONALP` |  | 9 | ✅ | number types, not the five kinds (see note 3) |
| 12 | `axiomDisjointness` | `ACL2-NUMBERP`, `IMPLIES`, `CHARACTERP`, `CONSP`, `IF`, `NOT`, `STRINGP`, `SYMBOLP` |  | 13 | ✅ |  |
| 13 | `axiomClosure` | `ACL2-NUMBERP`, `BINARY-*`, `BINARY-+`, `UNARY--`, `UNARY-/`, `IF` |  | 8 | ✅ |  |
| 14 | `axiomAssociativityOfPlus` | `BINARY-+`, `EQUAL` |  | 8 | ✅ |  |
| 15 | `axiomCommutativityOfPlus` | `BINARY-+`, `EQUAL` |  | 1 | ✅ |  |
| 16 | `axiomUnicityOf0` | `BINARY-+`, `FIX`, `EQUAL` |  | 8 | ✅ |  |
| 17 | `axiomInverseOfPlus` | `BINARY-+`, `UNARY--`, `EQUAL` |  | 8 | ✅ |  |
| 18 | `axiomAssociativityOfTimes` | `BINARY-*`, `EQUAL` |  | 8 | ✅ |  |
| 19 | `axiomCommutativityOfTimes` | `BINARY-*`, `EQUAL` |  | 8 | ✅ |  |
| 20 | `axiomUnicityOf1` | `BINARY-*`, `FIX`, `EQUAL` |  | 8 | ✅ |  |
| 21 | `axiomInverseOfTimes` | `ACL2-NUMBERP`, `BINARY-*`, `IMPLIES`, `UNARY-/`, `EQUAL`, `IF`, `NOT` |  | 8 | ✅ |  |
| 22 | `axiomDistributivity` | `BINARY-*`, `BINARY-+`, `EQUAL` |  | 8 | ✅ |  |
| 23 | `axiomLessThanOnOthers` | `BINARY-+`, `UNARY--`, `<`, `EQUAL` |  | 9 | ✅ | calls nothing beyond sub-step 8 (see note 4) |
| 24 | `axiomZero` | `<`, `NOT` |  | 9 | ✅ | calls nothing beyond sub-step 8 (see note 4) |
| 25 | `axiomTrichotomy` | `ACL2-NUMBERP`, `IMPLIES`, `UNARY--`, `<`, `EQUAL`, `IF`, `NOT` |  | 9 | ✅ | calls nothing beyond sub-step 8 (see note 4) |
| 26 | `axiomPositive` | `BINARY-*`, `BINARY-+`, `IMPLIES`, `<`, `IF`, `RATIONALP` |  | 9 | ✅ |  |
| 27 | `axiomRationalImplies1` | `IMPLIES`, `<`, `DENOMINATOR`, `IF`, `INTEGERP`, `NUMERATOR`, `RATIONALP` |  | 9 | ✅ |  |
| 28 | `axiomRationalImplies2` | `BINARY-*`, `IMPLIES`, `UNARY-/`, `DENOMINATOR`, `EQUAL`, `NUMERATOR`, `RATIONALP` |  | 9 | ✅ |  |
| 29 | `axiomComplexImplies1` | `IF`, `IMAGPART`, `RATIONALP`, `REALPART` |  | 9 | ✅ |  |
| 30 | `axiomComplexDefinition` | `BINARY-*`, `BINARY-+`, `IMPLIES`, `COMPLEX`, `EQUAL`, `IF`, `RATIONALP` |  | 9 | ✅ |  |
| 31 | `axiomSquareOfI` | `BINARY-*`, `UNARY--`, `COMPLEX`, `EQUAL` |  | 9 | ✅ |  |
| 32 | `axiomNonzeroImagpart` | `COMPLEX-RATIONALP`, `IMPLIES`, `EQUAL`, `IMAGPART`, `NOT` |  | 9 | ✅ |  |
| 33 | `axiomRealpartImagpartElim` | `ACL2-NUMBERP`, `IMPLIES`, `COMPLEX`, `EQUAL`, `IMAGPART`, `REALPART` |  | 9 | ✅ |  |
| 34 | `axiomRealpartComplex` | `IMPLIES`, `COMPLEX`, `EQUAL`, `IF`, `RATIONALP`, `REALPART` |  | 9 | ✅ |  |
| 35 | `axiomImagpartComplex` | `IMPLIES`, `COMPLEX`, `EQUAL`, `IF`, `IMAGPART`, `RATIONALP` |  | 9 | ✅ |  |
| 36 | `axiomNonnegativeProduct` | `BINARY-*`, `IMPLIES`, `<`, `NOT`, `RATIONALP` |  | 9 | ✅ |  |
| 37 | `axiomInteger0` | `INTEGERP` |  | 9 | ✅ | calls nothing beyond sub-step 8 (see note 4) |
| 38 | `axiomInteger1` | `INTEGERP` |  | 9 | ✅ | calls nothing beyond sub-step 8 (see note 4) |
| 39 | `axiom0LessThan1` | `<` |  | 9 | ✅ | calls nothing beyond sub-step 8 (see note 4) |
| 40 | `axiomIntegerStep` | `BINARY-+`, `IMPLIES`, `UNARY--`, `IF`, `INTEGERP` |  | 9 | ✅ | calls nothing beyond sub-step 8 (see note 4) |
| 41 | `axiomLowestTerms` | `BINARY-*`, `IMPLIES`, `<`, `DENOMINATOR`, `EQUAL`, `IF`, `INTEGERP`, `NUMERATOR`, `RATIONALP` |  | 9 | ✅ |  |
| 42 | `axiomConspCons` | `CONS`, `CONSP` |  | 13 | ✅ | pairs (see note 1) |
| 43 | `axiomCarCdrElim` | `IMPLIES`, `CAR`, `CDR`, `CONS`, `CONSP`, `EQUAL` |  | 13 | ✅ | pairs (see note 1) |
| 44 | `axiomCarCons` | `CAR`, `CONS`, `EQUAL` |  | 1 | ✅ |  |
| 45 | `axiomCdrCons` | `CDR`, `CONS`, `EQUAL` |  | 13 | ✅ | pairs (see note 1) |
| 46 | `axiomCharCodeType` | `BINARY-+`, `<`, `CHAR-CODE`, `IF`, `INTEGERP`, `NOT` |  | 10 | ✅ |  |
| 47 | `axiomCodeCharType` | `CODE-CHAR`, `CHARACTERP` |  | 10 | ✅ |  |
| 48 | `axiomCodeCharCharCodeIsIdentity` | `CODE-CHAR`, `IMPLIES`, `CHAR-CODE`, `CHARACTERP`, `EQUAL` |  | 10 | ✅ |  |
| 49 | `axiomCharCodeCodeCharIsIdentity` | `BINARY-+`, `CODE-CHAR`, `IMPLIES`, `<`, `CHAR-CODE`, `EQUAL`, `IF`, `INTEGERP`, `NOT` |  | 10 | ✅ |  |
| 50 | `axiomCoerceInverse1` | `CHARACTER-LISTP`, `COERCE`, `IMPLIES`, `EQUAL` | symbols `LIST` | 12 | ✅ |  |
| 51 | `axiomCoerceInverse2` | `COERCE`, `IMPLIES`, `EQUAL`, `STRINGP` | symbols `LIST` | 12 | ✅ |  |
| 52 | `axiomStringpCoerceToString` | `COERCE`, `STRINGP` |  | 10 | ✅ |  |
| 53 | `axiomCharacterListpCoerce` | `CHARACTER-LISTP`, `COERCE` | symbols `LIST` | 12 | ✅ |  |
| 54 | `axiomSymbolPackageNamePkgWitnessName` | `PKG-WITNESS`, `SYMBOL-PACKAGE-NAME`, `EQUAL`, `IF`, `NOT`, `STRINGP` | strings `""`, `"ACL2"` | 12 | ✅ |  |
| 55 | `axiomSymbolNamePkgWitness` | `PKG-WITNESS`, `EQUAL`, `SYMBOL-NAME` | strings `"ACL2-PKG-WITNESS"` | 12 | ✅ |  |
| 56 | `axiomNilSymbol` | `EQUAL` | symbols `NIL` | 12 | ✅ |  |
| 57 | `axiomStringSymbol` | `EQUAL` | symbols `STRING` | 12 | ✅ |  |
| 58 | `axiomStringpSymbolName` | `STRINGP`, `SYMBOL-NAME` |  | 12 | ✅ |  |
| 59 | `axiomStringpSymbolPackageName` | `SYMBOL-PACKAGE-NAME`, `STRINGP` |  | 12 | ✅ |  |
| 60 | `axiomSymbolpInternInPackageOfSymbol` | `INTERN-IN-PACKAGE-OF-SYMBOL`, `SYMBOLP` |  | 12 | ✅ |  |
| 61 | `axiomInternInPackageOfSymbolSymbolName` | `IMPLIES`, `INTERN-IN-PACKAGE-OF-SYMBOL`, `SYMBOL-PACKAGE-NAME`, `EQUAL`, `IF`, `SYMBOL-NAME`, `SYMBOLP` |  | 12 | ✅ |  |
| 62 | `axiomSymbolNameInternInPackageOfSymbol` | `IMPLIES`, `INTERN-IN-PACKAGE-OF-SYMBOL`, `EQUAL`, `IF`, `STRINGP`, `SYMBOL-NAME`, `SYMBOLP` |  | 12 | ✅ |  |
| 63 | `axiomLispPackage` | `PKG-IMPORTS`, `EQUAL` | strings `"COMMON-LISP"` | 12 | ✅ |  |
| 64 | `axiomKeywordPackage` | `PKG-IMPORTS`, `EQUAL` | strings `"KEYWORD"` | 12 | ✅ |  |
| 65 | `axiomAcl2Package` | `PKG-IMPORTS`, `CONS`, `EQUAL` | the 973 symbols of `commonLispSymbolNames`; string `"ACL2"` | 12 | ✅ |  |
| 66 | `axiomAcl2InputChannelPackage` | `PKG-IMPORTS`, `EQUAL` | strings `"ACL2-INPUT-CHANNEL"` | 12 | ✅ |  |
| 67 | `axiomAcl2OutputChannelPackage` | `PKG-IMPORTS`, `EQUAL` | strings `"ACL2-OUTPUT-CHANNEL"` | 12 | ✅ |  |
| 68 | `axiomSymbolPackageNameInternInPackageOfSymbol` | `IMPLIES`, `INTERN-IN-PACKAGE-OF-SYMBOL`, `MEMBER-SYMBOL-NAME`, `PKG-IMPORTS`, `SYMBOL-PACKAGE-NAME`, `EQUAL`, `IF`, `NOT`, `STRINGP`, `SYMBOLP` |  | 12 | ✅ |  |
| 69 | `axiomInternInPackageOfSymbolIsIdentity` | `IMPLIES`, `INTERN-IN-PACKAGE-OF-SYMBOL`, `MEMBER-SYMBOL-NAME`, `PKG-IMPORTS`, `SYMBOL-PACKAGE-NAME`, `CAR`, `EQUAL`, `IF`, `STRINGP`, `SYMBOLP` |  | 12 | ✅ |  |
| 70 | `axiomCompletionOfPlus` | `ACL2-NUMBERP`, `BINARY-+`, `EQUAL`, `IF` |  | 1 | ✅ |  |
| 71 | `axiomCompletionOfTimes` | `ACL2-NUMBERP`, `BINARY-*`, `EQUAL`, `IF` |  | 8 | ✅ |  |
| 72 | `axiomCompletionOfUnaryMinus` | `ACL2-NUMBERP`, `UNARY--`, `EQUAL`, `IF` |  | 8 | ✅ |  |
| 73 | `axiomCompletionOfUnarySlash` | `ACL2-NUMBERP`, `UNARY-/`, `EQUAL`, `IF`, `NOT` |  | 8 | ✅ |  |
| 74 | `axiomCompletionOfLessThan` | `ACL2-NUMBERP`, `<`, `EQUAL`, `IF`, `IMAGPART`, `RATIONALP`, `REALPART` |  | 9 | ✅ |  |
| 75 | `axiomCompletionOfCar` | `CAR`, `CONSP`, `EQUAL`, `IF` |  | 13 | ✅ | pairs (see note 1) |
| 76 | `axiomCompletionOfCdr` | `CDR`, `CONSP`, `EQUAL`, `IF` |  | 13 | ✅ | pairs (see note 1) |
| 77 | `axiomCompletionOfCharCode` | `CHAR-CODE`, `CHARACTERP`, `EQUAL`, `IF` |  | 10 | ✅ |  |
| 78 | `axiomCompletionOfCodeChar` | `BINARY-+`, `CODE-CHAR`, `<`, `EQUAL`, `IF`, `INTEGERP`, `NOT` |  | 10 | ✅ |  |
| 79 | `axiomCompletionOfComplex` | `COMPLEX`, `EQUAL`, `IF`, `RATIONALP` |  | 9 | ✅ |  |
| 80 | `axiomCompletionOfCoerce` | `COERCE`, `MAKE-CHARACTER-LIST`, `EQUAL`, `IF`, `STRINGP` | symbols `LIST` | 12 | ✅ |  |
| 81 | `axiomCompletionOfDenominator` | `DENOMINATOR`, `EQUAL`, `IF`, `RATIONALP` |  | 9 | ✅ |  |
| 82 | `axiomCompletionOfImagpart` | `ACL2-NUMBERP`, `EQUAL`, `IF`, `IMAGPART` |  | 9 | ✅ |  |
| 83 | `axiomCompletionOfInternInPackageOfSymbol` | `INTERN-IN-PACKAGE-OF-SYMBOL`, `EQUAL`, `IF`, `STRINGP`, `SYMBOLP` |  | 12 | ✅ |  |
| 84 | `axiomCompletionOfNumerator` | `EQUAL`, `IF`, `NUMERATOR`, `RATIONALP` |  | 9 | ✅ |  |
| 85 | `axiomCompletionOfRealpart` | `ACL2-NUMBERP`, `EQUAL`, `IF`, `REALPART` |  | 9 | ✅ |  |
| 86 | `axiomCompletionOfSymbolName` | `EQUAL`, `IF`, `SYMBOL-NAME`, `SYMBOLP` |  | 12 | ✅ |  |
| 87 | `axiomCompletionOfSymbolPackageName` | `SYMBOL-PACKAGE-NAME`, `EQUAL`, `IF`, `SYMBOLP` |  | 12 | ✅ |  |
| 88 | `axiomAcl2CountType` | `ACL2-COUNT`, `<`, `IF`, `INTEGERP`, `NOT` |  | 14 | ✅ |  |
| 89 | `axiomCompletionOfPkgImports` | `PKG-IMPORTS`, `EQUAL`, `IF`, `STRINGP` |  | 12 | ✅ |  |
| 90 | `axiomSymbolListpPkgImports` | `PKG-IMPORTS`, `SYMBOL-LISTP` |  | 12 | ✅ |  |
| 91 | `axiomNoDuplicatespEqPkgImports` | `NO-DUPLICATESP-EQUAL`, `PKG-IMPORTS` |  | 12 | ✅ |  |
| 92 | `axiomSymbolpPkgWitness` | `PKG-WITNESS`, `SYMBOLP` |  | 12 | ✅ |  |
| 93 | `axiomBooleanpBadAtomLeq` | `BAD-ATOM<=`, `EQUAL`, `IF` | symbols `T` | 15 | ✅ |  |
| 94 | `axiomBadAtomLeqAntisymmetric` | `BAD-ATOM`, `BAD-ATOM<=`, `IMPLIES`, `EQUAL`, `IF` |  | 15 | ✅ |  |
| 95 | `axiomBadAtomLeqTransitive` | `BAD-ATOM`, `BAD-ATOM<=`, `IMPLIES`, `IF` |  | 15 | ✅ |  |
| 96 | `axiomBadAtomLeqTotal` | `BAD-ATOM`, `BAD-ATOM<=`, `IMPLIES`, `IF` |  | 15 | ✅ |  |

## Placement decisions

These placements were chosen when the table was first built, and are part of
PLAN.md.

1. **Pairs.** `axiomConspCons`, `axiomCarCdrElim`, `axiomCdrCons`,
   `axiomCompletionOfCar` and `axiomCompletionOfCdr` call only functions from
   Step 1. They are in sub-step 13, "Logic, types and pairs".
2. **`MEMBER-EQUAL`.** The definition of `NO-DUPLICATESP-EQUAL`
   (`axiomNoDuplicatespEqualDef`) calls `MEMBER-EQUAL`, so `member-equal` and
   `axiomMemberEqualDef` are in sub-step 12, not 14.
3. **Number types.** `axiomDisjointComplexRationalpAndRationalp` and
   `axiomIntegerImpliesRational` are about kinds of numbers, not the five
   kinds of values, so they are in sub-step 9, not 13.
4. **Order and integers.** `axiomLessThanOnOthers`, `axiomZero`,
   `axiomTrichotomy`, `axiom0LessThan1`, `axiomInteger0`, `axiomInteger1` and
   `axiomIntegerStep` call nothing beyond sub-step 8, but stay in sub-step 9,
   so that sub-step 8 keeps a clear scope.

Also: `axiomClosure` (sums, products, negations and reciprocals are numbers)
is in sub-step 8. `axiomEqualityForEqual` and `axiomReflexivity` call no
function and are in sub-step 13.
