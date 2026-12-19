module

import HigherToposTheory.Chapter4.FiniteNonsingularGraphAttachment
import Mathlib.CategoryTheory.Adhesive.Basic

/-!
# A graph attachment over the collapsed boundary of an edge

The lift is the boundary of the ordinary edge in `Δ[1]`. Its projection to
the point gives the attaching map for the simplicial circle. The edge in the
graph model has distinct endpoints and the actual comparison identifies them.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open HigherToposTheory SSet
open scoped Simplicial

namespace HigherToposTheory.Examples.FiniteNonsingularGraphAttachment

noncomputable section

private abbrev liftedBoundary : (boundary 1 : SSet.{0}) ⟶ Δ[1] :=
  (boundary 1).ι

private def collapseEdge : (Δ[1] : SSet.{0}) ⟶ Δ[0] :=
  stdSimplex.isTerminalObj₀.from _

private abbrev collapsedBoundary := liftedBoundary ≫ collapseEdge

private abbrev model := nonsingularGraphAttachment liftedBoundary

private abbrev circle := pushout collapsedBoundary (boundary 1).ι

private def compare : model ⟶ circle :=
  nonsingularGraphAttachmentMap liftedBoundary collapseEdge collapsedBoundary rfl

private abbrev modelEdge : (Δ[1] : SSet.{0}) ⟶ model :=
  pushout.inr (boundaryLiftGraph liftedBoundary) (boundary 1).ι

private abbrev circleEdge : (Δ[1] : SSet.{0}) ⟶ circle :=
  pushout.inr collapsedBoundary (boundary 1).ι

example : model.Finite ∧ model.Nonsingular ∧ IsCofinal compare :=
  ⟨inferInstance, inferInstance,
    isCofinal_nonsingularGraphAttachmentMap liftedBoundary
      (isCofinal_stdSimplexOne_toPoint collapseEdge) collapsedBoundary rfl⟩

example : boundaryLiftGraph liftedBoundary ≫ fst _ _ = liftedBoundary ∧
    boundaryLiftGraph liftedBoundary ≫ snd _ _ = (boundary 1).ι := by
  simp

example :
    (stdSimplex.δ (0 : Fin 2)) ≫ modelEdge ≠ stdSimplex.δ (1 : Fin 2) ≫ modelEdge := by
  have : Mono modelEdge :=
    Adhesive.mono_of_isPushout_of_mono_left
      (IsPushout.of_hasPushout (boundaryLiftGraph liftedBoundary) (boundary 1).ι)
  intro h
  have he : stdSimplex.δ (0 : Fin 2) = stdSimplex.δ (1 : Fin 2) := (cancel_mono modelEdge).1 h
  exact (by decide : (0 : Fin 2) ≠ (1 : Fin 2))
    (SimplexCategory.δ_injective (stdSimplex.fullyFaithful.map_injective he))

private theorem circleEdge_endpoint (i : Fin 2) :
    stdSimplex.δ i ≫ circleEdge =
      boundary.ι i ≫ collapsedBoundary ≫ pushout.inl collapsedBoundary (boundary 1).ι := by
  rw [← boundary.ι_ι, Category.assoc, ← pushout.condition]

example : stdSimplex.δ (0 : Fin 2) ≫ modelEdge ≫ compare =
    stdSimplex.δ (1 : Fin 2) ≫ modelEdge ≫ compare := by
  change stdSimplex.δ (0 : Fin 2) ≫ _ ≫
    nonsingularGraphAttachmentMap liftedBoundary collapseEdge collapsedBoundary rfl = _
  dsimp only [compare]
  rw [nonsingularGraphAttachmentMap_inr, circleEdge_endpoint 0, circleEdge_endpoint 1]
  simpa only [Category.assoc] using
    congrArg (· ≫ pushout.inl collapsedBoundary (boundary 1).ι)
      (stdSimplex.isTerminalObj₀.hom_ext (boundary.ι (0 : Fin 2) ≫ collapsedBoundary)
        (boundary.ι (1 : Fin 2) ≫ collapsedBoundary))

end
end HigherToposTheory.Examples.FiniteNonsingularGraphAttachment
