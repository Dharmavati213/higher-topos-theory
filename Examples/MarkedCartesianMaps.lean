module

import HigherToposTheory.Chapter3.MarkedCartesianMaps
import LeanFormalizations.Quasicategories.CoherentCylinder

open CategoryTheory MonoidalCategory MorphismProperty SSet
open CartesianMonoidalCategory (fst lift snd)
open HigherToposTheory HigherToposTheory.MarkedSSet
open scoped Simplicial

namespace MarkedCartesianMapsExamples

private abbrev base := (Δ[2] : SSet.{0})
private abbrev walk := coherentIso.{0}
private noncomputable abbrev sourceMap : base ⊗ walk ⟶ base := fst _ _
private noncomputable abbrev targetMap : walk ⊗ base ⟶ base := snd _ _

private theorem sourceRight : IsRightFibration sourceMap := by
  intro n i hi
  exact coherentIso.rlp_cylinder_fst _ _ (monomorphisms.infer_property _)

private theorem sourceCartesian : IsCartesianFibration sourceMap :=
  ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1 sourceRight).1

private theorem targetCartesian : IsCartesianFibration targetMap := by
  change IsCartesianFibration (snd walk base)
  rw [← CartesianMonoidalCategory.braiding_inv_fst base walk]
  exact isCartesianFibration_comp (isCartesianFibration_of_isIso _) sourceCartesian

private noncomputable def exchange : Over.mk sourceMap ≅ Over.mk targetMap :=
  Over.isoMk (β_ base walk) (CartesianMonoidalCategory.braiding_hom_snd _ _)

private noncomputable def sourceEdge : (Δ[1] : SSet.{0}) ⟶ base ⊗ walk :=
  lift (stdSimplex.δ (0 : Fin 3)) (SSet.const coherentIso.x₀)

-- The braiding exchanges which coordinate is the base. It transports the naturally marked
-- edge over the standard face from vertex 1 to vertex 2 of the triangle.
example :
    ∃ i : MarkedSSetOver.mk (natural sourceMap sourceCartesian) sourceMap ≅
        MarkedSSetOver.mk (natural targetMap targetCartesian) targetMap,
      i.hom.left.hom = (β_ base walk).hom ∧
      i.inv.left.hom = (β_ base walk).inv ∧
      (naturalOverHomEquiv sourceCartesian targetCartesian i.hom).val = exchange.hom ∧
      sourceEdge ≫ i.hom.left.hom ∈ (natural targetMap targetCartesian).marked ∧
      sourceEdge ≫ i.hom.left.hom ≫ targetMap = stdSimplex.δ (0 : Fin 3) := by
  let i := naturalOverIso sourceCartesian targetCartesian exchange
  have hSource : sourceEdge ∈ (natural sourceMap sourceCartesian).marked :=
    ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1 sourceRight).2 sourceEdge
  refine ⟨i, rfl, rfl, Over.OverMorphism.ext rfl, i.hom.left.map_mem hSource, ?_⟩
  change sourceEdge ≫ (β_ base walk).hom ≫ targetMap = _
  rw [CartesianMonoidalCategory.braiding_hom_snd]
  exact CartesianMonoidalCategory.lift_fst _ _

end MarkedCartesianMapsExamples
