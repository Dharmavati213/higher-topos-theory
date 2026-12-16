module

import HigherToposTheory.Chapter4.RightMappingComparisonConsequences

/-!
Narrow-import witnesses for the consequences of HTT Proposition 2.2.4.1 without its hypothesis.
Run with `lake env lean -DwarningAsError=true tests/RightMappingComparisonConsequencesImports.lean`
after building the Book.

The module alone supplies Proposition 2.2.4.1 for every quasicategory, the first factor `f′` for
slice projections, Corollary 1.2.12.5, the H-initiality of strongly initial vertices of a
quasicategory, Example 1.2.12.7 for small categories, one direction of Proposition 2.2.5.8 and
step (3) of the proof of Theorem 2.2.5.1. This file is itself a module, so it sees only what the
module exports. The axiom audit lists each theorem credited in the ledger by this unit.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u

namespace RightMappingComparisonConsequencesImportTests
noncomputable section

example {S : SSet.{u}} [S.Quasicategory] (s t : S _⦋0⦌) :
    simplicialGeometricWeakEquivalences (rightMappingComparison s t) :=
  forall_simplicialGeometricWeakEquivalences_rightMappingComparison S s t

example {S : SSet.{u}} [S.Quasicategory] (s t : S _⦋0⦌) :
    simplicialGeometricWeakEquivalences
      (LeanFormalizations.Quasicategories.Straightening.fiberToStraightening
        coherentRealization coherentRealizationObjectsIso
        (LeanFormalizations.Quasicategories.Straightening.sliceProjection t) s) :=
  simplicialGeometricWeakEquivalences_fiberToStraightening_sliceProjection s t

example {S : SSet.{u}} [S.Quasicategory] (y : S _⦋0⦌) :
    SimplicialMap.IsHFinal y ↔ IsFinal S y :=
  SimplicialMap.isHFinal_iff_isFinal y

example {C : SSet.{u}} {y : C _⦋0⦌} (hy : IsFinal C y) : SimplicialMap.IsHFinal y :=
  SimplicialMap.isHFinal_of_isFinal hy

example {S : SSet.{u}} [S.Quasicategory] {x : S _⦋0⦌}
    (hx : LeanFormalizations.Quasicategories.IsInitial S x) : SimplicialMap.IsHInitial x :=
  SimplicialMap.isHInitial_of_isInitial hx

example {C : Type u} [Category.{u} C] (X : C) :
    SimplicialMap.IsHFinal (X := nerve C) (nerveEquiv.symm X) ↔ Nonempty (IsTerminal X) :=
  SimplicialMap.isHFinal_nerve_iff_nonempty_isTerminal_of_category X

example {C : Type u} [Category.{u} C] (X : C) :
    SimplicialMap.IsHInitial (X := nerve C) (nerveEquiv.symm X) ↔ Nonempty (IsInitial X) :=
  SimplicialMap.isHInitial_nerve_iff_nonempty_isInitial_of_category X

example {X Y : SSet.{u}} (f : X ⟶ Y) (hf : categoricalEquivalences f) :
    SimplicialMap.IsCategoricalEquivalence f :=
  SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences f hf

example {X Y : SSet.{u}} {p : X ⟶ Y} (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p) :
    SimplicialMap.IsCategoricalEquivalence p :=
  SimplicialMap.IsCategoricalEquivalence.of_rlp_monomorphisms hp

end

end RightMappingComparisonConsequencesImportTests

/-! ### Axiom audit -/

-- HTT Proposition 2.2.4.1.
#print axioms simplicialGeometricWeakEquivalences_rightMappingComparison
#print axioms forall_simplicialGeometricWeakEquivalences_rightMappingComparison
#print axioms necklaceStrictFibersContractible
-- HTT Corollary 1.2.12.5.
#print axioms SimplicialMap.isHFinal_of_isFinal
#print axioms SimplicialMap.isHFinal_iff_isFinal
-- HTT Example 1.2.12.7.
#print axioms SimplicialMap.isHFinal_nerve_iff_nonempty_isTerminal_of_category
#print axioms SimplicialMap.isHInitial_nerve_iff_nonempty_isInitial_of_category
#print axioms SimplicialMap.isHInitial_of_isInitial
-- Partial evidence for HTT Propositions 2.2.3.15 and 2.2.5.8 and Theorem 2.2.5.1.
#print axioms simplicialGeometricWeakEquivalences_fiberToStraightening_sliceProjection
#print axioms SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences
#print axioms SimplicialMap.IsCategoricalEquivalence.of_rlp_monomorphisms
