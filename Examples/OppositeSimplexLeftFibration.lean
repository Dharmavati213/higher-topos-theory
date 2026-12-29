module

import HigherToposTheory.Chapter2.CartesianFiberSequences
import HigherToposTheory.Chapter2.NerveSimplices
import HigherToposTheory.Chapter4.OppositeSimplexLeftFibration

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

namespace HigherToposTheory.OppositeSimplexLeftFibrationExamples

open CategoryOfSimplices

noncomputable section

universe u

private abbrev identityEdge : CategoryOfSimplices (Δ[1] : SSet.{u}) :=
  mk (𝟙 (Δ[1] : SSet.{u}))

private abbrev faceZero : ⦋0⦌ ⟶ ⦋1⦌ := SimplexCategory.δ (0 : Fin 2)

private abbrev restrictionLift :
    op identityEdge.{u} ⟶ op (restrictSimplex identityEdge.{u} faceZero) :=
  (restrictSimplexHom identityEdge.{u} faceZero).op

private abbrev projection :=
  nerveMap (oppositeProjection (Δ[1] : SSet.{u}))

-- The edge lifts the opposite of the first face inclusion.
example : NerveSimplices.edge restrictionLift.{u} ≫ projection.{u} =
    NerveSimplices.edge (AsSmall.up.map faceZero.op) :=
  (NerveSimplices.edge_map _ restrictionLift).trans
    (congrArg NerveSimplices.edge (oppositeProjection_map_restrictSimplexHom identityEdge faceZero))

-- Restriction along that face gives the last vertex of the identity simplex.
example : SSet.yonedaEquiv (restrictSimplex identityEdge.{u} faceZero).simplex =
    SSet.stdSimplex.obj₀Equiv.symm 1 := by
  change SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2) ≫ 𝟙 (Δ[1] : SSet.{u})) = _
  rw [Category.comp_id, SSet.stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_const]

private abbrev baseVertex : (nerve (AsSmall.{u} SimplexCategoryᵒᵖ)) _⦋0⦌ :=
  nerveEquiv.symm ⟨op ⦋0⦌⟩

private abbrev targetVertex :
    (nerve (CategoryOfSimplices (Δ[1] : SSet.{u}))ᵒᵖ) _⦋0⦌ :=
  nerveEquiv.symm (op (restrictSimplex identityEdge.{u} faceZero))

private theorem targetVertex_over :
    projection.{u}.app (op ⦋0⦌) targetVertex.{u} = baseVertex.{u} :=
  nerveMap_app_mk₀ _ _

-- The last endpoint of the lifted edge is represented by a vertex of the strict fiber
-- over the opposite ordinal [0].
example :
    (pullback.fst projection.{u} (SSet.const baseVertex.{u})).app (op ⦋0⦌)
      (strictFiberVertex projection targetVertex targetVertex_over) =
      SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2) ≫ NerveSimplices.edge restrictionLift.{u}) := by
  rw [strictFiberVertex_fst, NerveSimplices.edge_target]
  change targetVertex.{u} = SSet.yonedaEquiv (SSet.yonedaEquiv.symm targetVertex.{u})
  exact (Equiv.apply_symm_apply _ _).symm

end

end HigherToposTheory.OppositeSimplexLeftFibrationExamples
