module

import HigherToposTheory.Chapter5.IteratedJoinBoundary
import HigherToposTheory.Chapter4.Idempotents

open CategoryTheory HigherToposTheory HigherToposTheory.IteratedJoin Opposite
open scoped Simplicial

universe u

private abbrev intervals : Fin 2 → SSet.{u} := fun _ ↦ Δ[1]

private noncomputable def firstIntervalCone :
    (Δ[3] : SSet.{u}) ≅ shape 1 (Fin.init intervals) :=
  (simplicialJoinStdIso 2 0).symm.trans
    (simplicialJoinBifunctor.mapIso ((simplicialJoinStdIso 0 1).symm.prod (Iso.refl _)))

private noncomputable def prefixIso :
    (Δ[5] : SSet.{u}) ≅ simplicialJoin (shape 1 (Fin.init intervals)) Δ[1] :=
  (simplicialJoinStdIso 3 1).symm.trans
    (simplicialJoinBifunctor.mapIso (firstIntervalCone.prod (Iso.refl _)))

private noncomputable def fullIso : (Δ[6] : SSet.{u}) ≅ shape 2 intervals :=
  (simplicialJoinStdIso 5 0).symm.trans
    (simplicialJoinBifunctor.mapIso (prefixIso.prod (Iso.refl _)))

private noncomputable def prefixFace : (Δ[5] : SSet.{u}) ⟶ shape 2 intervals :=
  prefixIso.hom ≫ simplicialJoinInl _ Δ[0]

/-- Both ordinary interval factors move in the alternating join. -/
example : SimplicialMap.IsCategoricalEquivalence (boundary 2 intervals.{u}).ι :=
  isCategoricalEquivalence_boundary_ι 1 intervals (fun _ ↦ isWeaklyContractible_stdSimplex ⦋1⦌)

/-- The literal `Δ[5]` prefix omits the last point. -/
example : SSet.yonedaEquiv prefixFace.{u} ∈ (boundary 2 intervals).obj (op ⦋5⦌) := by
  rw [mem_boundary_iff intervals prefixFace]
  refine ⟨Fin.last 2, (omits_pointInclusion_last_iff intervals prefixFace).2 ?_⟩
  exact ⟨prefixIso.hom, rfl⟩

/-- The full `Δ[6]` simplex contains all three marked points. -/
example : SSet.yonedaEquiv fullIso.{u}.hom ∉ (boundary 2 intervals).obj (op ⦋6⦌) := by
  intro h
  rw [mem_boundary_iff intervals fullIso.hom] at h
  obtain ⟨i, hi⟩ := h
  let v := pointInclusion 2 intervals i ≫ fullIso.inv
  obtain ⟨j, hj⟩ := SSet.stdSimplex.map_surjective v
  exact hi j (by rw [hj, Category.assoc, Iso.inv_hom_id, Category.comp_id])
