module

import HigherToposTheory.Chapter5.EnrichedHomotopyAdjunction
import HigherToposTheory.Chapter5.AdjunctionMappingSpaceComposition
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import all LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
import all HigherToposTheory.Chapter1.OppositeEdgeHomotopies

open CategoryTheory HigherToposTheory MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst lift)
open LeanFormalizations.Quasicategories
  (rightMappingSpaceMap_id rightMappingSpacePostcompose toKanHomotopyCategory)
open scoped Simplicial

namespace EnrichedHomotopyAdjunctionExamples

noncomputable section

private abbrev I := (Δ[1] : SSet.{0})
private abbrev F := SimplicialMap.homotopyEnrichedFunctor (𝟙 I)
private abbrev v (i : Fin 2) := SimplicialMap.homotopyEnrichmentVertex I (stdSimplex.obj₀Equiv.symm i)

private def intervalUnit : AdjunctionUnitTransformation (𝟙 I) (𝟙 I) :=
  LeanFormalizations.Quasicategories.simplicialHomotopyOfCylinder (fst I I)
    (SSet.ι₀_fst I) ((SSet.ι₁_fst I).trans (Category.id_comp (𝟙 I)).symm)

private theorem intervalUnit_component (x : I _⦋0⦌) : intervalUnit.component x = Edge.id x := by
  apply Edge.ext
  apply SSet.yonedaEquiv.symm.injective
  rw [intervalUnit.component_yoneda]
  change lift (SSet.const x) (𝟙 I) ≫ fst I I = SSet.yonedaEquiv.symm (Edge.id x).edge
  rw [CartesianMonoidalCategory.lift_fst, Edge.id_edge, ← stdSimplex.σ_comp_yonedaEquiv_symm,
    SSet.yonedaEquiv_symm_zero, SSet.comp_const]

private theorem intervalUnit_isUnit : intervalUnit.IsUnit := by
  let : I.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  intro x y
  have he : opEdge (intervalUnit.component x) = Edge.id (SSet.opObjEquiv (X := I).symm x) := by
    rw [intervalUnit_component]
    exact opEdge_id x
  change IsIso (toKanHomotopyCategory.map
    (LeanFormalizations.Quasicategories.rightMappingSpaceMap (SSet.opFunctor.map (𝟙 I))
      (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x) ≫
      rightMappingSpacePostcompose (SSet.opObjEquiv.symm y) (opEdge (intervalUnit.component x))))
  have hm : LeanFormalizations.Quasicategories.rightMappingSpaceMap (SSet.opFunctor.map (𝟙 I))
      (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x) =
      𝟙 (LeanFormalizations.Quasicategories.rightMappingSpace (SSet.opObjEquiv.symm y)
        (SSet.opObjEquiv.symm x)) :=
    rightMappingSpaceMap_id (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x)
  rw [he, hm]
  let M := LeanFormalizations.Quasicategories.rightMappingSpace (X := I.op)
    (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x)
  change IsIso (toKanHomotopyCategory.map ((𝟙 M) ≫
    rightMappingSpacePostcompose (SSet.opObjEquiv.symm y) (Edge.id (SSet.opObjEquiv.symm x))))
  rw [Category.id_comp, rightMappingSpacePostcompose_id_in_homotopyCategory]
  infer_instance

/-- For the identity adjunction on the walking arrow, the enriched adjunction gives
an isomorphism on the Hom object from its first vertex to its last vertex. -/
example : ∃ w : HomotopyEnrichedAdjunction F F,
    (w.homIso (v 0) (v 1)).hom =
      F.map (F.obj (v 0)) (v 1) ≫ homotopyHomPrecompose (w.unit (v 0)) (F.obj (v 1)) := by
  have h := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation (𝟙 I) (𝟙 I)).2
    ⟨intervalUnit, intervalUnit_isUnit⟩
  obtain ⟨enriched⟩ := h.nonempty_homotopyEnrichedAdjunction
  exact ⟨enriched, enriched.homIso_hom (v 0) (v 1)⟩

end

end EnrichedHomotopyAdjunctionExamples
