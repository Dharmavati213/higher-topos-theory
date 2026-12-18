import HigherToposTheory.Chapter3.MarkedCartesianRecognition

/-! The recognition criterion for the sharply marked standard interval over itself.
The Cartesian edge is the nondegenerate base edge, while the fiber edge above its source
projects to the degeneracy of that vertex. -/

open CategoryTheory Limits MorphismProperty SSet
open HigherToposTheory HigherToposTheory.MarkedSSet
open scoped Simplicial

private abbrev base := (Δ[1] : SSet.{0})
private abbrev p := 𝟙 (sharp.obj base)
private abbrev s : (Δ[0] : SSet.{0}) ⟶ base := stdSimplex.δ 1

private noncomputable def fiberEdge : (Δ[1] : SSet.{0}) ⟶ pullback p.hom s :=
  pullback.lift (stdSimplex.σ 0 ≫ s) (stdSimplex.σ 0) (Category.comp_id _)

example :
    markedAnodyne.rlp p ∧
      IsCartesianEdge p.hom (𝟙 base) ∧
      (fiberEdge ≫ pullback.fst p.hom s = stdSimplex.σ 0 ≫ s) ∧
      (fiberEdge ≫ pullback.fst p.hom s ≠ 𝟙 base) := by
  have h : IsCartesianFibration p.hom ∧ CartesianConditions p :=
    cartesianConditions_of_horn_lifts_of_marks_fiber_equivalences p
      (fun _ _ _ _ ↦ inferInstance) (fun _ ↦ inferInstance) inferInstance (fun _ _ _ ↦ trivial)
  have hproj : fiberEdge ≫ pullback.fst p.hom s = stdSimplex.σ 0 ≫ s := pullback.lift_fst _ _ _
  have hmarked : (𝟙 base) ∈ (sharp.obj base).marked := trivial
  have hedge : IsCartesianEdge p.hom (𝟙 base) :=
    ((h.2.mem_marked_iff (𝟙 base)).1 hmarked).2
  refine ⟨h.2.rlp_markedAnodyne, hedge, hproj, ?_⟩
  intro he
  have hend : (stdSimplex.δ (0 : Fin 2) : Δ[0] ⟶ base) = s := by
    rw [← Category.comp_id (stdSimplex.δ 0 : Δ[0] ⟶ base), ← he, hproj, ← Category.assoc,
      stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.δ 0 ≫ stdSimplex.σ 0) (𝟙 _),
      Category.id_comp]
  have hv := congrArg (fun v : (Δ[0] : SSet.{0}) ⟶ base ↦ SSet.yonedaEquiv v 0) hend
  change (1 : Fin 2) = 0 at hv
  exact (by decide : (1 : Fin 2) ≠ 0) hv
