module

import HigherToposTheory.Chapter3.SharpMappingFibration
import HigherToposTheory.Chapter2.LocallyCartesianFibrations

/-! Restriction of sharp diagrams on the edge to its two boundary vertices over a point. -/

open CategoryTheory HigherToposTheory HigherToposTheory.MarkedSSet SSet
open HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen

namespace SharpMappingFibrationExamples

private abbrev interval : SSet.{0} := Δ[1]

private abbrev overPoint (K : SSet.{0}) : MarkedSSetOver (Δ[0] : SSet.{0}) :=
  MarkedSSetOver.mk (flat.obj K) (SSet.stdSimplex.isTerminalObj₀.from K)

private def restriction : overPoint (∂Δ[1] : SSet.{0}) ⟶ overPoint interval :=
  Over.homMk (flat.map (boundary 1).ι)
    (MarkedSSet.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))

private theorem restriction_not_iso : ¬ IsIso restriction.left := by
  intro h
  have : IsIso (forget.map restriction.left) := inferInstance
  have : IsIso (boundary.{0} 1).ι := ‹IsIso (forget.map restriction.left)›
  let edge : interval _⦋1⦌ := SSet.stdSimplex.objMk .id
  have hr := IsIso.inv_hom_id (boundary.{0} 1).ι
  have he := ConcreteCategory.congr_hom (NatTrans.congr_app hr (Opposite.op ⦋1⦌)) edge
  change ((inv (boundary.{0} 1).ι).app (Opposite.op ⦋1⦌) edge).val = edge at he
  apply SSet.stdSimplex.notMem_boundary 1
  change edge ∈ (boundary.{0} 1).obj (Opposite.op ⦋1⦌)
  rw [← he]
  exact ((inv (boundary.{0} 1).ι).app (Opposite.op ⦋1⦌) edge).property

private abbrev projection : interval ⟶ (Δ[0] : SSet.{0}) :=
  SSet.stdSimplex.isTerminalObj₀.from interval

private theorem projection_cartesian : IsCartesianFibration projection :=
  isCartesianFibration_toPoint interval

example : ¬ IsIso restriction.left ∧ Fibration
    (sharpMapOverPrecomp restriction
      (MarkedSSetOver.mk (natural projection projection_cartesian) projection)) := by
  refine ⟨restriction_not_iso, fibration_sharpMapOverPrecomp_natural restriction ?_
    projection_cartesian⟩
  exact (cofibrations_iff _).2 (inferInstanceAs (Mono (boundary.{0} 1).ι))

end SharpMappingFibrationExamples
