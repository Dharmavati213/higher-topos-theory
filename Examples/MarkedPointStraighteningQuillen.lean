module

import HigherToposTheory.Chapter3.MarkedPointStraighteningQuillen

/-!
The maximum projection followed by the long face of the marked triangle has
a marked transpose. Applying the original counit to that transpose recovers
the long face, and its two endpoints remain distinct.
-/

open CategoryTheory SSet HigherToposTheory
open scoped Simplicial

namespace HigherToposTheory.MarkedPointStraighteningExamples

noncomputable section

universe u

private abbrev I : SSet.{u} := Δ[1]
private abbrev A := MarkedSSet.sharp.obj I
private abbrev D := MarkedSSet.sharp.obj (Δ[2] : SSet.{u})

private def longFace : A.{u} ⟶ D.{u} :=
  MarkedSSet.sharp.map (stdSimplex.δ (1 : Fin 3))

private def comparison : markedPointStraighteningFunctor.obj A.{u} ⟶ D.{u} :=
  markedPointStraighteningComparisonNat.app A ≫ longFace

private def transpose : A.{u} ⟶ markedPointUnstraighteningFunctor.obj D.{u} :=
  markedPointStraighteningAdjunction.homEquiv A D comparison

private def longMark : I.{u} ⟶ (markedPointStraighteningFunctor.obj A.{u}).obj :=
  liftJoinedEdge (𝟙 I) ≫ (eqToHom (markedPointStraighteningFunctor_obj A).symm).hom

private theorem longMark_projection :
    longMark.{u} ≫ (markedPointStraighteningComparisonNat.app A).hom = 𝟙 I := by
  let e : I.{u} ⟶ (markedPointStraightening A).obj := liftJoinedEdge (𝟙 I)
  let i := eqToHom (markedPointStraighteningFunctor_obj A)
  let p := markedPointStraighteningComparison A
  have h : (eqToHom (markedPointStraighteningFunctor_obj A).symm).hom ≫ i.hom = 𝟙 _ := by
    dsimp only [i]
    rw [← MarkedSSet.comp_hom, eqToHom_trans, eqToHom_refl, MarkedSSet.id_hom]
  rw [markedPointStraighteningComparisonNat_app, MarkedSSet.comp_hom]
  change (e ≫ (eqToHom (markedPointStraighteningFunctor_obj A).symm).hom) ≫ i.hom ≫ p.hom = 𝟙 I
  rw [Category.assoc, ← Category.assoc _ _ p.hom, h, Category.id_comp]
  exact liftJoinedEdge_comparison A (𝟙 I)

private def recovered : I.{u} ⟶ D.{u}.obj :=
  longMark ≫
    (markedPointStraighteningFunctor.map transpose ≫
      markedPointStraighteningAdjunction.counit.app D).hom

private theorem recovered_eq : recovered.{u} = stdSimplex.δ (1 : Fin 3) := by
  have h : markedPointStraighteningFunctor.map transpose ≫
      markedPointStraighteningAdjunction.counit.app D = comparison.{u} :=
    (markedPointStraighteningAdjunction.homEquiv_counit A D transpose).symm.trans
      ((markedPointStraighteningAdjunction.homEquiv A D).symm_apply_apply comparison)
  unfold recovered
  rw [h, comparison, MarkedSSet.comp_hom, ← Category.assoc, longMark_projection, Category.id_comp]
  rfl

example :
    transpose.{u}.hom ∈ (markedPointUnstraighteningFunctor.obj D.{u}).marked ∧
      recovered.{u} = stdSimplex.δ (1 : Fin 3) ∧
      stdSimplex.δ (0 : Fin 2) ≫ recovered.{u} ≠ stdSimplex.δ (1 : Fin 2) ≫ recovered.{u} := by
  refine ⟨?_, recovered_eq, ?_⟩
  · have h := transpose.{u}.map_mem (e := 𝟙 I) (Set.mem_univ _)
    simpa only [Category.id_comp] using h
  · rw [recovered_eq]
    intro hEnds
    have hh := congrArg (fun g ↦ (SSet.yonedaEquiv g : (Δ[2] : SSet.{u}) _⦋0⦌) 0) hEnds
    exact absurd hh (by decide)

end

end HigherToposTheory.MarkedPointStraighteningExamples
