module

import HigherToposTheory.Chapter3.MarkedCartesianMaps
import HigherToposTheory.Chapter3.StrongInverseStrictFibers
import LeanFormalizations.Quasicategories.CoherentCylinder

open CategoryTheory Limits MonoidalCategory MorphismProperty SSet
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

private abbrev firstVertex : (Δ[0] : SSet.{0}) ⟶ base :=
  stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3)

-- On the fiber over vertex zero, the strict comparison exchanges the original
-- product coordinates and keeps the vertex coordinate.
example :
    let i := naturalOverIso sourceCartesian targetCartesian exchange
    let m := baseChangeMap (r := i.hom.left.hom) (congrArg MarkedSSet.Hom.hom (Over.w i.hom))
      firstVertex
    SimplicialMap.IsCategoricalEquivalence m ∧
      m ≫ pullback.fst targetMap firstVertex =
        pullback.fst sourceMap firstVertex ≫ (β_ base walk).hom ∧
      m ≫ pullback.snd targetMap firstVertex = pullback.snd sourceMap firstVertex := by
  let i := naturalOverIso sourceCartesian targetCartesian exchange
  have hX : StronglyHomotopic (i.hom ≫ i.inv) (𝟙 _) := by
    rw [i.hom_inv_id]
    have := quasicategory_flatMapOver_natural
      (MarkedSSetOver.mk (natural sourceMap sourceCartesian) sourceMap) sourceCartesian
    exact (stronglyHomotopic_iff_isomorphic_vertices _ _).2 ⟨Iso.refl _⟩
  have hY : StronglyHomotopic (i.inv ≫ i.hom) (𝟙 _) := by
    rw [i.inv_hom_id]
    have := quasicategory_flatMapOver_natural
      (MarkedSSetOver.mk (natural targetMap targetCartesian) targetMap) targetCartesian
    exact (stronglyHomotopic_iff_isomorphic_vertices _ _).2 ⟨Iso.refl _⟩
  exact ⟨isCategoricalEquivalence_vertexFiber_of_strongInverse firstVertex i.hom i.inv hX hY,
    baseChangeMap_fst _ _, baseChangeMap_snd _ _⟩

end MarkedCartesianMapsExamples
