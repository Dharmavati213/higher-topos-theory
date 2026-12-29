module

import HigherToposTheory.Chapter4.PointwiseKanExtensionFiltration

open CategoryTheory Limits Opposite
open scoped Simplicial CategoryTheory.Prod
open AugmentedSimplexCategory (inl' inr' inr'_eval)

namespace HigherToposTheory.PointwiseKanExtension.Examples

noncomputable section

private abbrev B := (Δ[2] : SSet.{1})

-- The first and last vertices are in the full subcategory, while the
-- middle vertex is outside. Thus membership need not stay false on the suffix.
private def selected : ObjectProperty B.HomotopyCategory :=
  fun x ↦ SSet.stdSimplex.obj₀Equiv (SSet.HomotopyCategory.objEquiv x) ≠ 1

private def triangle : B _⦋2⦌ := SSet.yonedaEquiv (𝟙 B)

private theorem selected_triangle (a : Fin 3) :
    selected (vertexAt triangle a) ↔ a ≠ 1 := by
  unfold selected vertexAt triangle
  rw [SSet.yonedaEquiv_naturality, Category.comp_id, SSet.yonedaEquiv_map]
  rfl

private theorem triangle_cut : IsFirstOutside selected triangle 1 := by
  refine ⟨fun h ↦ (selected_triangle 1).1 h rfl, fun j hj ↦
    (selected_triangle j).2 (ne_of_lt hj)⟩

-- Deleting the middle vertex leaves the nonidentity edge from 0 to 2,
-- and this edge lies in the actual full simplicial subcategory.
example : B.map (SimplexCategory.δ (1 : Fin 3)).op triangle ∈
    (fullSubcategory B selected).obj (op ⦋1⦌) := by
  rw [mem_fullSubcategory_iff_forall_vertexAt]
  intro a
  rw [vertexAt_map, selected_triangle]
  fin_cases a <;> decide

private abbrev repeated := SimplexCategory.σ (1 : Fin 3)

-- Duplicating the first outside vertex keeps its first occurrence as the
-- cut and duplicates the first vertex of the suffix.
example :
    IsFirstOutside selected (B.map repeated.op triangle) 1 ∧
      Function.Surjective (suffixOperator repeated (1 : Fin 3) (1 : Fin 4)).toOrderHom := by
  have h : IsFirstOutside selected (B.map repeated.op triangle) 1 := by
    refine ⟨?_, fun j hj ↦ ?_⟩
    · rw [vertexAt_map, selected_triangle]
      exact fun h ↦ h (by decide)
    · have h0 : j = 0 := Fin.ext (by
        change j.val = 0
        have h' : j.val < 1 := Fin.lt_def.mp hj
        omega)
      subst j
      rw [vertexAt_map, selected_triangle]
      decide
  exact ⟨h, triangle_cut.suffixOperator_surjective repeated (SimplexCategory.epi_iff_surjective.1
    inferInstance) h⟩

private theorem triangle_suffix_outside :
    ¬ selected (vertexAt (B.map (inr' ⦋0⦌ ⦋1⦌).op triangle) 0) := by
  rw [vertexAt_map, show (inr' ⦋0⦌ ⦋1⦌).toOrderHom 0 = 1 by decide]
  exact triangle_cut.1

private def triangleSuffix : OutsideSimplex selected :=
  ⟨1, ⟨B.map (inr' ⦋0⦌ ⦋1⦌).op triangle, triangle_suffix_outside⟩⟩

-- The full subcategory misses the triangle, while the stage obtained by
-- adjoining the actual edge suffix contains the whole triangle.
example :
    triangle ∉ (suffixStage selected ∅).obj (op ⦋2⦌) ∧
      triangle ∈ (suffixStage selected {triangleSuffix}).obj (op ⦋2⦌) := by
  constructor
  · rw [suffixStage_empty, mem_fullSubcategory_iff_forall_vertexAt]
    exact fun h ↦ triangle_cut.1 (h 1)
  · refine mem_suffixStage_of_mixed selected (p := 0) (q := 1) triangle ?_
      triangle_suffix_outside _ (Set.mem_singleton _)
    intro a
    rw [selected_triangle]
    fin_cases a
    decide

private theorem triangleSuffix_nondegenerate :
    triangleSuffix.2.val ∈ B.nonDegenerate 1 := by
  dsimp only [triangleSuffix, triangle]
  rw [SSet.yonedaEquiv_naturality]
  erw [Category.comp_id, SSet.yonedaEquiv_map, SSet.stdSimplex.mem_nonDegenerate_iff_strictMono]
  intro a b hab
  change ((inr' ⦋0⦌ ⦋1⦌).toOrderHom a).val < ((inr' ⦋0⦌ ⦋1⦌).toOrderHom b).val
  simpa only [inr'_eval, Fin.val_cast, Fin.val_natAdd, Nat.add_lt_add_iff_left] using Fin.lt_def.mp hab

private def vertexSuffixes : Set (OutsideSimplex selected) := {t | t.1 < 1}

-- After the vertex stage, the actual nondegenerate suffix edge 1→2
-- attaches by its joined boundary. The new stage also contains the triangle
-- with prefix vertex zero.
example : IsPushout (outsideCellBoundaryLift selected (U := vertexSuffixes) triangleSuffix
      (fun _ h ↦ h))
    (outsideCellBoundary selected triangleSuffix)
    (SSet.Subcomplex.homOfLE (suffixStage_mono selected (Set.subset_insert triangleSuffix vertexSuffixes)))
    (outsideCellLift selected vertexSuffixes triangleSuffix) :=
  isPushout_outsideCell_successor selected triangleSuffix (fun _ h ↦ h)
    (fun _ h ↦ Nat.le_of_lt h) (by change ¬ (1 : ℕ) < 1; exact lt_irrefl _) triangleSuffix_nondegenerate


end

end HigherToposTheory.PointwiseKanExtension.Examples
