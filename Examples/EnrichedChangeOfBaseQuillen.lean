module

import HigherToposTheory.Chapter3.EnrichedModel.ChangeOfBaseQuillen
import HigherToposTheory.Chapter1.ProjectiveDiagramModel
import HigherToposTheory.Chapter1.SimplicialGeometricEnrichment
import HigherToposTheory.Chapter4.NerveHomotopyTheorems

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra MorphismProperty
open HigherToposTheory HigherToposTheory.EnrichedModel SSet
open HigherToposTheory.EnrichedModel.WalkingArrow (Obj)
open scoped Simplicial SSet.modelCategoryQuillen

attribute [local instance] enrichedCategory

namespace HigherToposTheoryExamples.EnrichedChangeOfBaseQuillen

noncomputable section

local instance : ModelCategory SSet.{0} := kanQuillenModelCategory

local instance : (weakEquivalences SSet.{0}).IsMonoidal :=
  inferInstanceAs simplicialGeometricWeakEquivalences.{0}.IsMonoidal

private def oppositeAdjunction : opFunctor.{0} ⊣ opFunctor.{0} :=
  opEquivalence.toAdjunction

private theorem oppositeIsQuillen : IsQuillenAdjunction oppositeAdjunction := by
  have hC ⦃X Y : SSet.{0}⦄ (f : X ⟶ Y) (hf : cofibrations SSet f) :
      cofibrations SSet (opFunctor.map f) := by
    rw [modelCategoryQuillen.cofibrations_eq] at hf ⊢
    let : opFunctor.{0}.IsEquivalence := opEquivalence.isEquivalence_functor
    exact (opFunctor.mono_map_iff_mono f).2 hf
  refine ⟨hC, fun _ _ f hf ↦ ?_⟩
  obtain ⟨hc, hw⟩ := (mem_trivialCofibrations_iff _).1 hf
  refine (mem_trivialCofibrations_iff _).2
    ⟨(cofibration_iff _).2 (hC _ (mem_cofibrations f)), (weakEquivalence_iff _).2 ?_⟩
  exact (simplicialGeometricWeakEquivalences_opFunctor_map_iff f).2 (mem_weakEquivalences f)

private theorem oppositeIsQuillenEquivalence : oppositeIsQuillen.WeakEquivalenceCriterion := by
  intro X Y _ _ f
  rw [Adjunction.homEquiv_counit]
  change WeakEquivalence f ↔ WeakEquivalence (opFunctor.map f ≫ oppositeAdjunction.counit.app Y)
  have hc : IsIso (oppositeAdjunction.counit.app Y) :=
    inferInstanceAs (IsIso (opEquivalence.counitIso.hom.app Y))
  have h₁ : WeakEquivalence (opFunctor.map f) ↔
      WeakEquivalence (opFunctor.map f ≫ oppositeAdjunction.counit.app Y) :=
    ⟨fun _ ↦ inferInstance, fun _ ↦
      weakEquivalence_of_postcomp (opFunctor.map f) (oppositeAdjunction.counit.app Y)⟩
  refine Iff.trans ?_ h₁
  rw [weakEquivalence_iff, weakEquivalence_iff]
  exact (simplicialGeometricWeakEquivalences_opFunctor_map_iff f).symm

private abbrev point := (Δ[0] : SSet.{0})
private abbrev interval := (Δ[1] : SSet.{0})

private def endpoint (k : Fin 2) : point ⟶ interval :=
  stdSimplex.map (SimplexCategory.δ k)

private theorem endpoints_ne : endpoint 0 ≠ endpoint 1 := by
  intro h
  have h' := stdSimplex.map_injective h
  have hv := congrArg (fun f : SimplexCategory.mk 0 ⟶ SimplexCategory.mk 1 ↦ f.toOrderHom 0) h'
  exact (by decide : (SimplexCategory.δ (0 : Fin 2)).toOrderHom 0 ≠
    (SimplexCategory.δ (1 : Fin 2)).toOrderHom 0) hv

-- Reversal changes the enriching simplicial sets and acts by the original map
-- on the forward hom. Its two endpoint inclusions are still distinguishable.
example :
    ((changeBase opFunctor).map (walkingArrowMap.{0,0,1} (endpoint 0))).map
      Obj.source Obj.target ≠
    ((changeBase opFunctor).map (walkingArrowMap.{0,0,1} (endpoint 1))).map
      Obj.source Obj.target := by
  change opFunctor.map (endpoint 0) ≠ opFunctor.map (endpoint 1)
  let : opFunctor.{0}.IsEquivalence := opEquivalence.isEquivalence_functor
  exact fun h ↦ endpoints_ne (opFunctor.map_injective h)

-- The lifted counit on this moving hom is the supplied reversal counit at the interval.
example : ((changeBaseAdjunction.{0,1,1,0} oppositeAdjunction).counit.app
    (walkingArrow.{0,0,1} interval)).map Obj.source Obj.target =
      oppositeAdjunction.counit.app interval := rfl

private theorem allCofibrant (X : SSet.{0}) : IsCofibrant X := by
  rw [isCofibrant_iff, cofibration_iff, modelCategoryQuillen.cofibrations_eq]
  infer_instance

section EnrichedModel

variable [ModelCategory (EnrichedCat.{0,1,0} SSet.{0})]
  {I : Type} {A B : I → SSet.{0}} {i : ∀ k, A k ⟶ B k}
  (hI : weakSaturation.{0} (ofHoms i) = cofibrations SSet.{0})
  (hC : cofibrations (EnrichedCat.{0,1,0} SSet.{0}) =
    weakSaturation.{0} (ofHoms (enrichedGenerator.{0,0,1} A B i)))
  (hW : weakEquivalences (EnrichedCat.{0,1,0} SSet.{0}) = enrichedWeakEquivalences SSet.{0})

-- Every A.3.2.4 model supplied with its two class equations gives the same
-- conclusion for the checked reversal adjunction on the Kan–Quillen base.
example :
    (changeBase_isQuillenAdjunction hI hI hC hC hW hW oppositeIsQuillen
      allCofibrant).WeakEquivalenceCriterion :=
  changeBase_quillenEquivalence hI hI hC hC hW hW oppositeIsQuillen
    allCofibrant oppositeIsQuillenEquivalence

end EnrichedModel
end
end HigherToposTheoryExamples.EnrichedChangeOfBaseQuillen
