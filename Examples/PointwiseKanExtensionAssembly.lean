module

import HigherToposTheory.Chapter4.PointwiseKanExtensionAssembly

open CategoryTheory Opposite
open scoped Simplicial

namespace HigherToposTheory.PointwiseKanExtension.Examples

noncomputable section

private abbrev Triangle := (Δ[2] : SSet.{1})
private abbrev Interval := (Δ[1] : SSet.{1})

private def ends : ObjectProperty Triangle.HomotopyCategory :=
  fun x ↦ SSet.stdSimplex.obj₀Equiv (SSet.HomotopyCategory.objEquiv x) ≠ 1

private def triangle : Triangle _⦋2⦌ := SSet.yonedaEquiv (𝟙 Triangle)

private theorem ends_triangle (a : Fin 3) : ends (vertexAt triangle a) ↔ a ≠ 1 := by
  unfold ends vertexAt triangle
  rw [SSet.yonedaEquiv_naturality, Category.comp_id, SSet.yonedaEquiv_map]
  rfl

private def middle : OutsideVertex ends :=
  ⟨Triangle.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op triangle, by
    rw [vertexAt_map, ends_triangle]
    exact fun h ↦ h rfl⟩

private def prefixEdge : Interval ⟶ (fullSubcategory Triangle ends : SSet.{1}) :=
  SSet.yonedaEquiv.symm ⟨Triangle.map (SimplexCategory.δ (1 : Fin 3)).op triangle, by
    rw [mem_fullSubcategory_iff_forall_vertexAt]
    intro a
    rw [vertexAt_map, ends_triangle]
    fin_cases a <;> decide⟩

private theorem prefixEdge_ι :
    prefixEdge ≫ (fullSubcategory Triangle ends).ι = SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, prefixEdge, Equiv.apply_symm_apply]
  change Triangle.map (SimplexCategory.δ (1 : Fin 3)).op triangle = _
  rw [triangle, SSet.yonedaEquiv_naturality, Category.comp_id]

private abbrev base : Triangle ⟶ Interval := SSet.stdSimplex.map (SimplexCategory.σ (1 : Fin 2))

private def original : (fullSubcategory Triangle ends : SSet.{1}) ⟶ Interval :=
  (fullSubcategory Triangle ends).ι ≫ base

private def cones : OutsideVertexCones ends Interval :=
  fun x ↦ outsideCellEvaluation ends (outsideVertexIndex x) ≫ base

private theorem apex_middle :
    simplicialJoinInr (cellLink ends (outsideVertexIndex middle)) Δ[0] ≫ cones middle =
      SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) := by
  have hmiddle : SSet.yonedaEquiv.symm middle.val =
      SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    change Triangle.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op triangle = _
    rw [triangle, SSet.yonedaEquiv_naturality, Category.comp_id]
  change simplicialJoinInr _ _ ≫
    linkEvaluation (fullSubcategory Triangle ends).ι (SSet.yonedaEquiv.symm middle.val) ≫
      base = _
  rw [← Category.assoc, linkEvaluation_inr, hmiddle]
  change SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) = _
  rw [← SSet.stdSimplex.map_comp]
  congr 1
  decide

-- The strict lift of the collapse 0 ↦ 0, 1 ↦ 1, 2 ↦ 1 agrees with the
-- nonidentity original edge 0 → 2 and with the actual cone at vertex 1.
example : ∃ f : Triangle ⟶ Interval,
    (fullSubcategory Triangle ends).ι ≫ f = original ∧
    f ≫ 𝟙 Interval = base ∧
    outsideCellEvaluation ends (outsideVertexIndex middle) ≫ f = cones middle ∧
    prefixEdge ≫ (fullSubcategory Triangle ends).ι ≫ f = 𝟙 Interval ∧
    simplicialJoinInr (cellLink ends (outsideVertexIndex middle)) Δ[0] ≫
      outsideCellEvaluation ends (outsideVertexIndex middle) ≫ f = SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) := by
  obtain ⟨f, hf, hp, hc⟩ :=
    exists_suffixStageExtension ends original (𝟙 Interval) base cones (Category.comp_id _) (fun x ↦ by
      change simplicialJoinInl _ _ ≫ linkEvaluation _ _ ≫ base = _
      rw [← Category.assoc, linkEvaluation_inl, Category.assoc]
      rfl) (fun _ ↦ Category.comp_id _) (fun X s _ _ _ _ ↦ by
      refine ⟨(suffixStage ends (insert s X.indices)).ι ≫ base, ?_, Category.comp_id _⟩
      rw [SSet.Subcomplex.homOfLE_ι_assoc, ← X.base_eq, Category.comp_id])
  refine ⟨f, hf, hp, hc middle, ?_, ?_⟩
  · rw [hf, original, ← Category.assoc, prefixEdge_ι]
    change SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) ≫
      SSet.stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) = 𝟙 Interval
    have h : SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 _ := by decide
    rw [← SSet.stdSimplex.map_comp, h, CategoryTheory.Functor.map_id]
  · rw [hc middle, apex_middle]

end

end HigherToposTheory.PointwiseKanExtension.Examples
