/-
Copyright (C) 2026 Beneficial AI Foundation
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
-/

--------------------------------------------------------------------------------

import ACL2LogicalSemantics.Logic
import ACL2Model.Value
import ACL2Model.Packages
import ACL2Model.Builtin
import ACL2Model.Evaluation
import ACL2Model.Truth
import ACL2Model.Axioms.Numbers
import ACL2Model.Axioms.Characters
import ACL2Model.LeanTypes.Rational
import ACL2Model.LeanTypes.Nat
import ACL2Model.LeanTypes.List
import ACL2Model.PackageFacts
import ACL2Model.WellFormedness
import ACL2Model.Quoted
import ACL2Model.Axioms.Symbols
import ACL2Model.Axioms.Logic
import ACL2Model.Axioms.Counts
import ACL2Model.Termination
import ACL2Model.Axioms.Ordinals
import ACL2Model.Axioms
import ACL2Model.OrdinalWF
import ACL2Model.Soundness
import ACL2Model.ACL2Lean.Semantics
import ACL2Model.ACL2Lean.Rules
import ACL2Model.ACL2Lean.Instance
import ACL2Model.ACL2Lean.Terms
import ACL2Model.Derivation

--------------------------------------------------------------------------------

/-!
# A Model of the ACL2 Logic

This is a semantic model of the ACL2 logic
defined in `ACL2LogicalSemantics.Logic`.
The model consists of:

- A type of all the ACL2 values.

- Interpretations of ACL2 function symbols as functions on those values.

- A notion of truth of terms and formulas of the logic in the model.

We prove that all the built-in axioms are true in the model
(`Axioms.lean`), and that the logic is sound with respect to the model:
for a valid package environment and a world that preserves well-formedness,
every theorem of a set of axioms that are true in the model
is itself true in the model (`Soundness.lean`).
We also show that the model is an instance of
the general semantics of ACL2Lean (`ACL2Lean/Instance.lean`).

The next goal is to use the model to bring theorems proved in ACL2 into Lean;
see `docs/PLAN.md`. Design decisions are in `docs/DECISIONS.md`.

This follows the same references as `ACL2LogicalSemantics`,
in particular [PDL] for the paper
[A Precise Description of the ACL2 Logic][pdl-url]
by Matt Kaufmann and J Strother Moore.

[pdl-url]: https://www.cs.utexas.edu/~moore/publications/km97a.pdf
-/

--------------------------------------------------------------------------------

namespace ACL2.Model
