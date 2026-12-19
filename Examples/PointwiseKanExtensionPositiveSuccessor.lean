module

import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter4.PointwiseKanExtensionPositiveSuccessor
import all HigherToposTheory.Chapter4.PointwiseKanExtensionAssembly
import LeanFormalizations.Quasicategories.CoherentCylinder
import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence
import LeanFormalizations.Quasicategories.UndercategoryRelativeTrivialFibration

open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite
open LeanFormalizations.Quasicategories
  (rlp_monomorphisms_joinExtensionsRelativeComparison_of_rlp_monomorphisms)
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.PointwiseKanExtension.Examples

noncomputable section

private abbrev Triangle := (Δ[2] : SSet.{1})
private abbrev Total := Triangle ⊗ SSet.coherentIso
private abbrev projection : Total ⟶ Triangle := CartesianMonoidalCategory.fst _ _

private def ends : ObjectProperty Triangle.HomotopyCategory :=
  fun x ↦ SSet.stdSimplex.obj₀Equiv (SSet.HomotopyCategory.objEquiv x) ≠ 1

private def triangle : Triangle _⦋2⦌ := SSet.yonedaEquiv (𝟙 Triangle)

private theorem ends_triangle (a : Fin 3) : ends (vertexAt triangle a) ↔ a ≠ 1 := by
  unfold ends vertexAt triangle
  rw [SSet.yonedaEquiv_naturality, Category.comp_id, SSet.yonedaEquiv_map]
  rfl

private abbrev face := SimplexCategory.δ (0 : Fin 3)

private def x : {x : Triangle _⦋1⦌ // ¬ ends (vertexAt x 0)} :=
  ⟨Triangle.map face.op triangle, by
    rw [vertexAt_map, ends_triangle]
    exact fun h ↦ h rfl⟩

private abbrev s : OutsideSimplex ends := ⟨1, x⟩

private theorem simplex_s :
    SSet.yonedaEquiv.symm s.2.val = SSet.stdSimplex.map face := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  change Triangle.map face.op triangle = _
  rw [triangle, SSet.yonedaEquiv_naturality, Category.comp_id]

private theorem nondegenerate_x : x.val ∈ Triangle.nonDegenerate 1 := by
  rw [← Equiv.apply_symm_apply SSet.yonedaEquiv x.val, show x.val = s.2.val from rfl,
    simplex_s, SSet.yonedaEquiv_map, SSet.stdSimplex.mem_nonDegenerate_iff_strictMono]
  exact (Fin.succAboveOrderEmb (0 : Fin 3)).strictMono

private def label {X : SSet.{1}} (a : X ⟶ Triangle) : X ⟶ Total :=
  CartesianMonoidalCategory.lift a (SSet.const SSet.coherentIso.x₀)

private theorem label_projection {X : SSet.{1}} (a : X ⟶ Triangle) :
    label a ≫ projection = a := CartesianMonoidalCategory.lift_fst _ _

private theorem comp_label {X Y : SSet.{1}} (a : X ⟶ Y) (b : Y ⟶ Triangle) :
    a ≫ label b = label (a ≫ b) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [label]
  · simp [label, SSet.comp_const]

private abbrev original := label (fullSubcategory Triangle ends).ι
private abbrev cones : OutsideVertexCones ends Total :=
  fun v ↦ label (outsideCellEvaluation ends (outsideVertexIndex v))

private abbrev vertices : Set (OutsideSimplex ends) := {s | s.1 < 1}

private abbrev old : SuffixExtensionStage ends original projection (𝟙 Triangle) cones where
  indices := vertices
  dimensionInitial := by
    unfold IsDimensionInitial
    intro a b ha hb
    exact lt_trans hb ha
  diagram := label (suffixStage ends vertices).ι
  prefix_eq := by rw [comp_label, suffixStagePrefix_ι]
  base_eq := by rw [label_projection, Category.comp_id]
  vertex_eq _ h := by rw [comp_label, outsideCellStageMap_ι]

private abbrev first := outsideCellFirstVertex ends s

example : SSet.yonedaEquiv.symm first.val =
    SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) := by
  rw [outsideCellFirstVertex_map, simplex_s, ← SSet.stdSimplex.map_comp]
  exact congrArg (SSet.stdSimplex.{1}.map) (by decide)

-- The old stage has all vertex indices. Attach the actual edge 1 → 2 over
-- the coherent-cylinder projection. Its first-vertex cone stays fixed and
-- its right factor still projects to the nondegenerate edge of the base.
example :
    ∃ f : (suffixStage ends (insert s vertices) : SSet.{1}) ⟶ Total,
      suffixStageInclusion ends (Set.subset_insert s vertices) ≫ f = old.diagram ∧
      f ≫ projection = (suffixStage ends (insert s vertices)).ι ∧
      outsideCellStageMap ends
        (Set.mem_insert_of_mem s (show outsideVertexIndex first ∈ vertices from Nat.zero_lt_one)) ≫ f =
        cones first ∧
      simplicialJoinInr (cellLink ends s) Δ[1] ≫ outsideCellLift ends vertices s ≫
        f ≫ projection = SSet.stdSimplex.map face := by
  have hp := SSet.coherentIso.rlp_cylinder_fst Triangle
  let : SSet.InnerFibration projection :=
    (SSet.innerFibration_iff _).2
      (MorphismProperty.antitone_rlp SSet.innerHornInclusions_le_monomorphisms _ hp)
  let : Triangle.Quasicategory := quasicategory_stdSimplex 2
  let : Mono (simplicialJoinInl (cellLink ends (outsideVertexIndex first)) (Δ[0] : SSet.{1})) :=
    LeanFormalizations.Quasicategories.mono_rightConeInclusion _
  have hc : IsRelativeColimitDiagram projection (cones first) :=
    (isRelativeColimitDiagram_iff_rlp _ _).2
      (rlp_monomorphisms_joinExtensionsRelativeComparison_of_rlp_monomorphisms _ _ _ hp)
  have hcF : simplicialJoinInl _ _ ≫ cones first = linkProjection (fullSubcategory Triangle ends).ι
      (SSet.yonedaEquiv.symm first.val) ≫ original := by
    simp only [cones, original, comp_label, linkEvaluation_inl]
  have hfirst : outsideVertexIndex first ∈ vertices := Nat.zero_lt_one
  obtain ⟨f, hf, hg⟩ := old.exists_positive_nondegenerate_prolongation 0 x (by
    change ¬ (1 : ℕ) < 1
    exact lt_irrefl _) (fun _ h ↦ h) (fun _ h ↦ Nat.le_of_lt h) nondegenerate_x hc hcF
  have hg' : f ≫ projection = (suffixStage ends (insert s vertices)).ι :=
    hg.trans (Category.comp_id _)
  refine ⟨f, hf, hg', ?_, ?_⟩
  · rw [← outsideCellStageMap_inclusion_assoc ends hfirst (Set.subset_insert s vertices), hf,
      old.vertex_eq]
  · rw [hg', ← outsideCellStageMap_insert, outsideCellStageMap_ι, linkEvaluation_inr]
    exact simplex_s

end

end HigherToposTheory.PointwiseKanExtension.Examples
