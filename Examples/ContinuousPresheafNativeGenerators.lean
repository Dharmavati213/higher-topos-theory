module

import HigherToposTheory.Chapter3.EnrichedModel.ContinuousPresheafNativeGenerators

/-! The bounded tests distinguish the image of the empty-to-point arrow. -/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty
open HigherToposTheory.EnrichedModel HigherToposTheory.PresentableUniverseCore
  HigherToposTheory.PresentableUniverseCartesian HigherToposTheory.PresentableUniverseCartesianColimits
open scoped HigherToposTheory.PresentableUniverseCartesian.EnlargedInstances

universe w u v

namespace HigherToposTheory.Examples.ContinuousPresheafNativeGenerators

attribute [local instance] enrichedCategory

variable {S : Type u} [Category.{w} S] [CartesianMonoidalCategory S] [SymmetricCategory S]
  [ModelCategory S] [(weakEquivalences S).IsMonoidal]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]

/-- An arrow that adds the first object cannot lie in the weak saturation
of the bounded native tests. Its old source has no object that could witness
essential surjectivity. -/
example (hS : IsExcellentModelCategory S)
    (ρ : Cardinal.{w}) [Fact ρ.IsRegular] [IsCardinalLocallyPresentable S ρ]
    (κ : Cardinal.{w}) [Fact κ.IsRegular] (hκ : ρ ≤ κ)
    (G : Bool → MorphismProperty S) (hG : ∀ b, Small.{w} (G b).toSet)
    (hleft : ∀ b (g : (G b).toSet), IsCardinalPresentable g.1.left κ)
    (hright : ∀ b (g : (G b).toSet), IsCardinalPresentable g.1.right κ)
    (hI : (G true).rlp = trivialFibrations S) (hJ : (G false).rlp = fibrations S) :
    let V := (isContinuous.{w, max (w + 1) v} S ρ).FullSubcategory
    let F := toContinuousPresheaves.{w, max (w + 1) v} S ρ
    let M := EnrichedCat.{max (w + 1) v, (max (w + 1) v) + 1, max (w + 1) v} V
    let L := changeBaseLift.{w, max (w + 1) v} F
    letI := hS.isLocallyPresentable
    letI := hS.enrichedModel
    letI := isLocallyPresentable_continuousPresheaves.{w, v} S ρ
    letI := (sharedSmallCore.{w, v} S ρ).imageModelStructure κ hκ G hG hleft hright hI hJ
    letI := imageModelStructure_weakEquivalences_isMonoidal ρ
      hS.weakEquivalences_isStableUnderFilteredColimits hS.preservesColimits_tensorLeft
      κ hκ G hG hleft hright hI hJ
    letI := preservesColimit_empty_tensorLeft.{w, v} S ρ hS.preservesColimits_tensorLeft
    letI := preservesColimit_empty_tensorRight.{w, v} S ρ hS.preservesColimits_tensorLeft
    ∀ (native : ModelCategory M)
      (_ : letI := native; cofibrations M = enrichedCofibrations V)
      (_ : letI := native; weakEquivalences M = enrichedWeakEquivalences V)
      (μ : Cardinal.{w}) [Fact μ.IsRegular] (_ : ρ ≤ μ)
      (H : MorphismProperty (EnrichedCat.{w, u, w} S)) (_ : Small.{w} H.toSet)
      (_ : H.rlp = fibrations (EnrichedCat.{w, u, w} S))
      (_ : ∀ a : H.toSet, IsCardinalPresentable a.val.left μ ∧ IsCardinalPresentable a.val.right μ),
      ¬ weakSaturation.{max (w + 1) v} (SharedSmallCore.imageGenerators.{w, max (w + 1) v} L H)
        (L.map (addObject S)) := by
  dsimp only
  intro native hC hW μ _ hμ H hH hHr hHp hSat
  let := hS.isLocallyPresentable
  let := hS.enrichedModel
  obtain ⟨_, hSatEq, _⟩ := hS.boundedNativeGenerators_continuousPresheaves.{w, u, v}
    ρ κ hκ G hG hleft hright hI hJ native hC hW μ hμ H hH hHr hHp
  have hOld := hS.reflects_nativeEnrichedTrivialCofibrations_continuousPresheaves.{w, v, u}
    ρ κ hκ G hG hleft hright hI hJ native hC hW (addObject S) (hSatEq.symm ▸ hSat)
  have hWeakOld : enrichedWeakEquivalences S (addObject S) :=
    hS.enrichedModel_weakEquivalences ▸ hOld.2
  obtain ⟨x, _⟩ := hWeakOld.2.mem_essImage
    (homotopyObject (homotopyBase S) (C := EnrichedModel.point S) PUnit.unit)
  exact PEmpty.elim (show PEmpty from x)

end HigherToposTheory.Examples.ContinuousPresheafNativeGenerators
