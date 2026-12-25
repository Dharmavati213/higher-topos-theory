module

import HigherToposTheory

open CategoryTheory SSet HigherToposTheory
open scoped Simplicial

universe u

-- Public API name-resolution checks for HTT Proposition 6.1.6.3
example : List Lean.Name :=
  [``arrowClassSlice,
    ``arrowClassFixedTargetSlice,
    ``arrowClassPullbackFiberIsoCore,
    ``arrowClassPresheaf,
    ``arrowClassPresheaf_classifies,
    ``ArrowClassPresheafRepresentedBy,
    ``ArrowClassPresheafRepresentedBy.isClassifyingObject,
    ``IsClassifyingObject.essentiallySmall_arrowClassSlice,
    ``IsClassifyingObject.preservesSmallLimits_arrowClassPresheaf,
    ``essentiallySmall_arrowClassSlice_iff_pullbackFiber,
    ``exists_geometricEquivalence_arrowClassFiber_value,
    ``essentiallySmall_arrowClassPresheaf_value_iff_fiber,
    ``essentiallySmall_arrowClassPresheaf_value_iff_slice,
    ``IsRepresentedPresheaf,
    ``PresentableRepresentabilityHypothesis,
    ``ArrowClassLocalityPreservesLimits,
    ``arrowTarget_isCartesianFibration_of_hasSmallUniversalColimits,
    ``preservesSmallLimits_arrowClassPresheaf_iff_of_classifies,
    ``exists_smallArrowClassPresheaf,
    ``preservesSmallLimits_of_comp_spacesValueUniverseLift,
    ``exists_classifyingObject_iff_preservesSmallLimits_and_essentiallySmall,
    ``exists_classifyingObject_iff_local_and_essentiallySmall,
    ``exists_classifyingObject_iff_rootLocal_and_essentiallySmall]

-- Exercise both local-class interfaces of HTT Proposition 6.1.6.3 through the Book root.
example {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsPresentableQuasicategory.{u, u + 1} X)
    (hU : HasSmallUniversalColimits.{u + 1, u} X)
    {S : Set ((Δ[1] : SSet.{u + 1}) ⟶ X)} (hS : IsPullbackStableArrowClass S)
    (hRep : PresentableRepresentabilityHypothesis X)
    (hLocal : ArrowClassLocalityPreservesLimits S) :
    ((∃ z, IsClassifyingObject S z) ↔
      LocalMorphismClasses.IsLocalMorphismClass.{u + 1, u} S ∧
        ∀ z : X _⦋0⦌, IsEssentiallySmallQuasicategory.{u} (arrowClassSlice S z : SSet.{u + 1})) ∧
    ((∃ z, IsClassifyingObject S z) ↔
      HigherToposTheory.IsLocalMorphismClass.{u + 1, u} S ∧
        ∀ z : X _⦋0⦌, IsEssentiallySmallQuasicategory.{u} (arrowClassSlice S z : SSet.{u + 1})) :=
  ⟨exists_classifyingObject_iff_local_and_essentiallySmall hX hU hS hRep hLocal,
    exists_classifyingObject_iff_rootLocal_and_essentiallySmall hX hU hS hRep hLocal⟩
