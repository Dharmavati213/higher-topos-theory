module

import HigherToposTheory

open CategoryTheory HomotopicalAlgebra HigherToposTheory
open LeanFormalizations.Quasicategories

universe u

/-- The restricted strict slice comparison is the nerve of the inclusion of the
bifibrant model slice followed by the comparison of the whole strict slice. -/
example {C : SmallSimplicialCategory.{u}} [ModelCategory (ForgetEnrichment SSet.{u} C)]
    (z : DerivedQuillenAdjunction.bifibrant C) :
    StrictOvercategory.bifibrantComparison z =
      simplicialNerveFunctor.map (StrictOvercategory.bifibrantSliceInclusion z) ≫
        StrictOvercategory.smallSimplicialComparison z :=
  rfl

/-- For a small simplicial model category, Lemma 6.1.3.13 gives the categorical
equivalence onto the Book overcategory. -/
example {C : SmallSimplicialCategory.{u}} [ModelCategory (ForgetEnrichment SSet.{u} C)]
    (M : SimplicialModelHomAxiom C) (z : DerivedQuillenAdjunction.bifibrant C) :
    SimplicialMap.IsCategoricalEquivalence (StrictOvercategory.bifibrantComparison z) ∧
      StrictOvercategory.bifibrantComparison z ≫
          (simplicialOvercategoryIsoShared
            (EnrichedOver.nervePoint (ForgetEnrichment.of SSet.{u} z))).hom =
        BifibrantSliceNerve.comparison z :=
  ⟨StrictOvercategory.isCategoricalEquivalence_bifibrantComparison M z,
    StrictOvercategory.bifibrantComparison_comp_isoShared z⟩

section ObjectUniverse

attribute [local instance] BifibrantSliceNerve.liftedModelCategory

/-- Objects in a larger universe than the mapping simplices. -/
example {D : Type (u + 1)} [Category.{u} D] [ModelCategory D] [EnrichedOrdinaryCategory SSet.{u} D]
    (hD : IsSimplicialModelCategory.{u} D) (z : D) (hz : IsCofibrant z ∧ IsFibrant z) :
    SimplicialMap.IsCategoricalEquivalence
      (StrictOvercategory.bifibrantComparison (BifibrantSliceNerve.liftedApex D z hz)) :=
  StrictOvercategory.isCategoricalEquivalence_bifibrantComparisonInObjectUniverse D hD z hz

end ObjectUniverse

example : List Lean.Name :=
  [``StrictOvercategory.bifibrantStrictSlice,
   ``StrictOvercategory.isCategoricalEquivalence_bifibrantComparison_iff]
