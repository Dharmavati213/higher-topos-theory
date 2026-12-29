module

import HigherToposTheory.Chapter6.CartesianTransformations
import LeanFormalizations.Quasicategories.CartesianInverseEdges
import LeanFormalizations.Quasicategories.EquivalenceCoreUniversalProperty
import LeanFormalizations.Quasicategories.EquivalenceCoreInnerFibration
import all LeanFormalizations.Quasicategories.EquivalenceCoreIsoClasses
import LeanFormalizations.Quasicategories.CylinderMappingFiber

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory SSet
open LeanFormalizations.Quasicategories
  (arrowEndpoint curry_arrowEndpoint isCartesianEdge_of_invStruct
   kanComplex_coherentInterval leftCylinderEndpoint)
open scoped Simplicial

namespace HigherToposTheory.Examples

noncomputable section

private abbrev walk := coherentIso.{0}

private def walkEdge : (Δ[1] : SSet.{0}) ⟶ walk :=
  yonedaEquiv.symm coherentIso.hom.edge

private def identityArrows : walk ⟶ (ihom (Δ[1] : SSet.{0})).obj walk :=
  curry (snd Δ[1] walk)

private def walkCone : fatJoin (Δ[1] : SSet.{0}) Δ[0] ⟶ walk :=
  fatJoinComparison _ _ ≫ (simplicialJoinStdIso 1 0).hom ≫ stdSimplex.σ (1 : Fin 2) ≫ walkEdge

private theorem identitySquare_limit (e : (Δ[1] : SSet.{0}) ⟶ walk) :
    IsLimitDiagram (arrowCoherentSquare (e ≫ identityArrows)) := by
  let : walk.KanComplex := kanComplex_coherentInterval
  let : InnerFibration (arrowEndpoint walk 1) := arrowTarget_innerFibration
  refine (isCartesianEdge_arrowTarget_iff_isLimitDiagram _).1
    ((isCartesianEdge_iff_shared _ _).2 (isCartesianEdge_of_invStruct _ _ ?_))
  obtain ⟨i⟩ := edge_mem_equivalenceCore_iff.mp
    (range_le_equivalenceCore_of_kanComplex (𝟙 walk) (Opposite.op ⦋1⦌)
      ⟨SSet.yonedaEquiv e, rfl⟩)
  refine ⟨(i.map identityArrows).ofEq ?_⟩
  rw [SSet.yonedaEquiv_comp]
  rfl

/-- The base square of the transformation still lies over the nonidentity
edge of the walking isomorphism. -/
example :
    IsLimitDiagram (arrowCoherentSquare
      (fatJoinInl (Δ[1] : SSet.{0}) Δ[0] ≫ walkCone ≫ identityArrows)) ∧
    fatJoinInl Δ[1] Δ[0] ≫ walkCone ≫ identityArrows ≫ arrowEndpoint walk 1 =
      walkEdge := by
  let : walk.Quasicategory := by change (nerve WalkingIso).Quasicategory; infer_instance
  have h := (isCartesianTransformation_fatRightCone_iff (walkCone ≫ identityArrows)).2
    (fun x ↦ by simpa only [Category.assoc] using
      identitySquare_limit (fatConeRadialEdge x ≫ walkCone))
  refine ⟨h _, ?_⟩
  have hBase : fatJoinInl Δ[1] Δ[0] ≫ walkCone = walkEdge := by
    rw [walkCone, fatJoinInl_comparison_assoc]
    change simplicialJoinInl (Δ[1] : SSet.{0}) Δ[0] ≫
      (simplicialJoinStdIso 1 0).hom ≫
        stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) ≫ walkEdge = _
    rw [← Category.assoc, simplicialJoinStdIso_inl, ← Category.assoc, ← stdSimplex.map_comp]
    have hId : AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌ ≫ SimplexCategory.σ (1 : Fin 2) =
        𝟙 ⦋1⦌ := by decide
    rw [hId, CategoryTheory.Functor.map_id, Category.id_comp]
  rw [← Category.assoc (fatJoinInl Δ[1] Δ[0]) walkCone, hBase]
  rw [identityArrows, curry_arrowEndpoint, leftCylinderEndpoint, lift_snd, Category.comp_id]

end

end HigherToposTheory.Examples
