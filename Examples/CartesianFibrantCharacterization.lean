module

import HigherToposTheory.Chapter3.CartesianFibrantCharacterization
import HigherToposTheory.Chapter3.MarkedTriangleRestrictions
import HigherToposTheory.Chapter4.CategoricalEquivalenceApplications
import LeanFormalizations.Quasicategories.CoherentCylinder

open CategoryTheory MonoidalCategory MorphismProperty SSet
open CartesianMonoidalCategory (fst lift lift_fst)
open HigherToposTheory HigherToposTheory.MarkedSSet
open scoped Simplicial

namespace CartesianFibrantCharacterizationExamples

noncomputable section

private abbrev base := (Δ[1] : SSet.{0})
private abbrev total := base ⊗ coherentIso.{0}
private abbrev projection : total ⟶ base := fst _ _

private theorem projection_right : IsRightFibration projection := by
  intro n i hi
  exact coherentIso.rlp_cylinder_fst base _ (monomorphisms.infer_property _)

private theorem projection_cartesian : IsCartesianFibration projection :=
  ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1 projection_right).1

private abbrev target := MarkedSSetOver.mk (natural projection projection_cartesian) projection
private abbrev endpoint : (Δ[0] : SSet.{0}) ⟶ base := stdSimplex.δ 0
private abbrev markedEndpoint : flat.obj (Δ[0] : SSet.{0}) ⟶ sharp.obj base :=
  (flatHomEquiv _ _).symm endpoint
private abbrev prescribed : (Δ[0] : SSet.{0}) ⟶ total :=
  lift endpoint (SSet.const coherentIso.x₁)

-- The reverse implication extends this specific vertex across the marked
-- interval, with its endpoint and projection specified as equalities.
example : ∃ e : base ⟶ total, e ≫ projection = 𝟙 base ∧
    endpoint ≫ e = prescribed ∧ IsCartesianEdge projection e := by
  let A : MarkedSSetOver base := Over.mk markedEndpoint
  let B : MarkedSSetOver base := Over.mk (𝟙 (sharp.obj base))
  let i : A ⟶ B := Over.homMk markedEndpoint (Category.comp_id _)
  let a : A ⟶ target := Over.homMk ((flatHomEquiv _ _).symm prescribed)
    (MarkedSSet.hom_ext (lift_fst _ _))
  have hAn : markedAnodyne i.left := markedAnodyne_terminalVertexToSharpEdge
  have h : IsCartesianFibrant target :=
    (isCartesianFibrant_iff_exists_iso_natural target).mpr
      ⟨total, projection, projection_cartesian, ⟨Iso.refl _⟩⟩
  obtain ⟨b, hb⟩ := h i (markedAnodyne_le_cofibrations _ hAn)
    (isCartesianEquivalence_of_markedAnodyne i hAn) a
  refine ⟨b.left.hom, congrArg MarkedSSet.Hom.hom (Over.w b),
    congrArg (fun f : A ⟶ target ↦ f.left.hom) hb, ?_⟩
  have hEdge := b.left.map_mem (e := 𝟙 base) (by trivial)
  change 𝟙 base ≫ b.left.hom ∈ (natural projection projection_cartesian).marked at hEdge
  rw [Category.id_comp] at hEdge
  exact (mem_natural_marked_iff projection_cartesian _).mp hEdge

end

end CartesianFibrantCharacterizationExamples
