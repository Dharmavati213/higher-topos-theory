import HigherToposTheory.Chapter1.SimplicialLocalizedVertices
import HigherToposTheory.Chapter2.OrdinalFirstFiberMate
import HigherToposTheory.Chapter2.RightMappingQuillenEquivalence
import LeanFormalizations.Quasicategories.KanPullbackCospans

/-! The Q-adjunction on the actual nonidentity edge and path projections of the walking
isomorphism. -/

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty SSet
open HigherToposTheory LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace RightMappingQuillenEquivalenceExamples

noncomputable section

local instance : coherentIso.{u}.KanComplex :=
  (SSet.modelCategoryQuillen.fibration_iff _).2
    (antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ coherentIso.rlp_terminal_from)

private abbrev walkEdge : (Δ[1] : SSet.{u}) ⟶ coherentIso.{u} :=
  SSet.yonedaEquiv.symm coherentIso.hom.edge

private theorem walkEdge_weak : simplicialGeometricWeakEquivalences walkEdge.{u} := by
  let source := SSet.stdSimplex.δ.{u} (1 : Fin 2)
  have hSource : simplicialGeometricWeakEquivalences source :=
    simplicialGeometricWeakEquivalences_stdSimplex _
  have hInclusion : simplicialGeometricWeakEquivalences coherentIso.sourceInclusion.{u} :=
    simplicialGeometricWeakEquivalences_of_isIso_toKanHomotopyCategory_map _
      (isIso_toKanHomotopyCategory_map_of_categoricalEquivalences
        coherentIso.categoricalEquivalence_sourceInclusion)
  have hFace : source ≫ walkEdge = coherentIso.sourceInclusion.{u} :=
    coherentIso.hom.δ_one_yonedaEquiv_symm.trans coherentIso.sourceInclusion_eq_const.symm
  change IsWeakHomotopyEquivalence (SSet.toTop.map walkEdge.{u}).hom
  have hSource' : IsWeakHomotopyEquivalence (SSet.toTop.map source).hom := hSource
  apply (hSource'.comp_right_iff _).1
  rw [← TopCat.hom_comp, ← Functor.map_comp, hFace]
  exact hInclusion

-- The nonconstant edge, evaluated after the actual maximum projection, has a
-- weak-equivalence transpose into the Q-singular walking isomorphism.
example : simplicialGeometricWeakEquivalences
    (coherentRightMappingAdjunction.homEquiv Δ[1] coherentIso.{u}
      (coherentRightMappingProjection.app Δ[1] ≫ walkEdge)) := by
  apply (coherentRightMappingAdjunction_geometricWeakEquivalence_iff _).1
  rw [Equiv.symm_apply_apply]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _
    (coherentRightMappingProjection_geometricWeakEquivalence _) walkEdge_weak

-- The product projection with the walking isomorphism as fiber still lifts
-- a two-dimensional horn after applying the actual right adjoint.
example :
    HasLiftingProperty (SSet.horn.{u} 2 1).ι
      ((rightMappingSingular coherentRealizationObjectsIso).map
        (pullback.snd (terminal.from coherentIso.{u}) (terminal.from coherentIso.{u}))) := by
  let p := pullback.snd (terminal.from coherentIso.{u}) (terminal.from coherentIso.{u})
  let : Fibration p := kanFibration_pullback_snd _ _
  let := fibration_rightMappingSingular_map p
  infer_instance

end

end RightMappingQuillenEquivalenceExamples
