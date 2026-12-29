module

import HigherToposTheory.Chapter3.CoherentSliceBaseChange

open CategoryTheory Limits MonoidalCategory MorphismProperty SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory HigherToposTheory.SimplicialSliceCylinder
open scoped Simplicial

private abbrev interval := (Δ[1] : SSet.{0})
private abbrev walkingIso := coherentIso.{0}
private abbrev total := interval ⊗ walkingIso

private noncomputable abbrev projection : total ⟶ interval := fst _ _
private noncomputable abbrev source : Over interval := Over.mk projection
private abbrev target : Over interval := Over.mk (𝟙 interval)

private noncomputable def comparison : source ⟶ target :=
  Over.homMk projection (Category.comp_id _)

private noncomputable def inverse : target ⟶ source :=
  Over.homMk (lift (𝟙 interval) (SSet.const coherentIso.x₀))
    (CartesianMonoidalCategory.lift_fst _ _)

private noncomputable def contraction : total ⊗ walkingIso ⟶ total :=
  lift (fst _ _ ≫ projection)
    (lift (fst _ _ ≫ snd interval walkingIso) (snd _ _) ≫ coherentIso.sourceContraction)

private theorem contraction_over :
    contraction ≫ source.hom = fst _ _ ≫ source.hom :=
  CartesianMonoidalCategory.lift_fst _ _

private theorem contraction_endpoint (j : walkingIso _⦋0⦌) :
    lift (𝟙 total) (SSet.const j) ≫ contraction =
      lift projection
        (snd interval walkingIso ≫ lift (𝟙 walkingIso) (SSet.const j) ≫
          coherentIso.sourceContraction) := by
  have hTime : lift (𝟙 total) (SSet.const j) ≫
      lift (fst _ _ ≫ snd interval walkingIso) (snd _ _) =
      snd interval walkingIso ≫ lift (𝟙 walkingIso) (SSet.const j) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
  apply CartesianMonoidalCategory.hom_ext
  · simp [contraction]
  · simpa only [contraction, Category.assoc, CartesianMonoidalCategory.lift_snd] using
      congrArg (· ≫ coherentIso.sourceContraction) hTime

private theorem contraction_zero :
    lift (𝟙 total) (SSet.const coherentIso.x₀) ≫ contraction =
      (comparison ≫ inverse).left := by
  rw [contraction_endpoint, coherentIso.sourceContraction_equations.1, SSet.comp_const]
  change _ = projection ≫ lift (𝟙 interval) (SSet.const coherentIso.x₀)
  apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]

private theorem contraction_one :
    lift (𝟙 total) (SSet.const coherentIso.x₁) ≫ contraction = 𝟙 total := by
  rw [contraction_endpoint, coherentIso.sourceContraction_equations.2.1, Category.comp_id]
  apply CartesianMonoidalCategory.hom_ext <;> simp

private theorem inverse_comparison : (inverse ≫ comparison).left = 𝟙 target.left :=
  CartesianMonoidalCategory.lift_fst _ _

private abbrev vertex : (Δ[0] : SSet.{0}) ⟶ interval := stdSimplex.δ (1 : Fin 2)

-- Over the first vertex of a nonterminal base, the actual fiber projection
-- is a categorical equivalence. Both restrictions of the pulled-back
-- contraction have the expected first projection in the total space.
example :
    SimplicialMap.IsCategoricalEquivalence (((Over.pullback vertex).map comparison).left) ∧
      (lift (𝟙 (pullback source.hom vertex)) (SSet.const coherentIso.x₀) ≫
          baseChange (P := source) (Q := source) vertex contraction contraction_over ≫ pullback.fst source.hom vertex =
        pullback.fst source.hom vertex ≫ projection ≫ inverse.left) ∧
      (lift (𝟙 (pullback source.hom vertex)) (SSet.const coherentIso.x₁) ≫
          baseChange (P := source) (Q := source) vertex contraction contraction_over ≫ pullback.fst source.hom vertex =
        pullback.fst source.hom vertex) := by
  have hRight : IsRightFibration projection := by
    intro n i hi
    exact coherentIso.rlp_cylinder_fst _ _ (monomorphisms.infer_property _)
  have hCart := ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge projection).1 hRight).1
  refine ⟨isCategoricalEquivalence_vertexFiber_of_coherentInverse vertex hCart
    (isCartesianFibration_of_isIso (𝟙 interval)) comparison inverse contraction (fst _ _)
    contraction_over rfl ?_ ?_ ?_ ?_, ?_, ?_⟩
  · exact contraction_zero
  · exact contraction_one
  · exact (CartesianMonoidalCategory.lift_fst _ _).trans inverse_comparison.symm
  · exact CartesianMonoidalCategory.lift_fst _ _
  · have h := baseChange_endpoint vertex contraction contraction_over coherentIso.x₀
      (comparison ≫ inverse) contraction_zero
    change (lift (𝟙 ((Over.pullback vertex).obj source).left) _ ≫
      baseChange (P := source) (Q := source) vertex contraction contraction_over) ≫ pullback.fst source.hom vertex = _
    rw [h]
    exact pullback.lift_fst _ _ _
  · have h := baseChange_endpoint vertex contraction contraction_over coherentIso.x₁
      (𝟙 source) contraction_one
    change (lift (𝟙 ((Over.pullback vertex).obj source).left) _ ≫
      baseChange (P := source) (Q := source) vertex contraction contraction_over) ≫ pullback.fst source.hom vertex = _
    rw [h]
    exact (pullback.lift_fst _ _ _).trans (Category.comp_id _)
