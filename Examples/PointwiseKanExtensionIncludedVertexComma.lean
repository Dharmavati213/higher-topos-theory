module

import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter4.PointwiseKanExtensionFiltration
import HigherToposTheory.Chapter4.PointwiseKanExtensionIncludedVertexComma
import LeanFormalizations.Quasicategories.PrefixPointJoinHorn

/-!
The full subcategory of `Δ²` on vertices `0` and `1` has a comma simplicial set at
vertex `1` with both the identity and the distinct edge `0 → 1`. Its evaluation on
the latter point is the actual edge in `Δ²`, and its identity inclusion is right anodyne.
-/

open CategoryTheory Limits Opposite SSet
open HigherToposTheory
open LeanFormalizations.Quasicategories
  (prefixPointJoinStdIso prefixPointJoinStdIso_base prefixPointJoinStdIso_point)
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.PointwiseKanExtension.Examples

noncomputable section

private abbrev Triangle := (Δ[2] : SSet.{1})
private abbrev Interval := (Δ[1] : SSet.{1})
private abbrev Point := (Δ[0] : SSet.{1})
private def firstTwo : ObjectProperty Triangle.HomotopyCategory :=
  fun x ↦ (stdSimplex.obj₀Equiv (SSet.HomotopyCategory.objEquiv x)).val < 2

private abbrev A := (fullSubcategory Triangle firstTwo : SSet.{1})
private abbrev incl := (fullSubcategory Triangle firstTwo).ι

private def face : Triangle _⦋1⦌ := SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3))

private theorem face_mem : face ∈ (fullSubcategory Triangle firstTwo).obj (op ⦋1⦌) := by
  apply (mem_fullSubcategory_iff_forall_vertexAt firstTwo face).2
  intro a
  unfold firstTwo vertexAt face
  rw [SSet.yonedaEquiv_naturality]
  change (stdSimplex.obj₀Equiv.{1} (SSet.yonedaEquiv
    (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ a) ≫
      stdSimplex.map (SimplexCategory.δ (2 : Fin 3))))).val < 2
  rw [← stdSimplex.map_comp, SSet.yonedaEquiv_map]
  fin_cases a
  · change 0 < (2 : ℕ)
    omega
  · change 1 < (2 : ℕ)
    omega

private def edge : Interval ⟶ A := SSet.yonedaEquiv.symm ⟨face, face_mem⟩

private theorem edge_incl : edge ≫ incl = stdSimplex.δ (2 : Fin 3) := by
  apply SSet.yonedaEquiv.injective
  rw [edge, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rfl

private def source : A _⦋0⦌ := SSet.yonedaEquiv (firstVertex 1 ≫ edge)
private def target : A _⦋0⦌ := SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ edge)

private theorem sourceMap : (SSet.const source : Point ⟶ A) = firstVertex 1 ≫ edge := by
  rw [source, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]

private theorem targetMap :
    (SSet.const target : Point ⟶ A) = stdSimplex.δ (0 : Fin 2) ≫ edge := by
  rw [target, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]

private theorem sourceMap_ne_targetMap :
    (SSet.const source : Point ⟶ A) ≠ SSet.const target := by
  intro h
  rw [sourceMap, targetMap] at h
  have h' := congrArg (fun f : Point ⟶ A ↦ f ≫ incl) h
  rw [Category.assoc, Category.assoc, edge_incl] at h'
  change stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) ≫
      stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) =
    stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫
      stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) at h'
  simp only [← stdSimplex.map_comp] at h'
  have hFin := congrArg (fun f : Point ⟶ Triangle ↦ stdSimplex.obj₀Equiv (SSet.yonedaEquiv f)) h'
  rw [SSet.yonedaEquiv_map, SSet.yonedaEquiv_map] at hFin
  change (0 : Fin 3) = 1 at hFin
  exact Fin.zero_ne_one hFin

private abbrev targetPoint : Point ⟶ A := SSet.const target

/-- The proper full subcategory contains an arrow into the chosen vertex
whose point in the actual comma simplicial set differs from the identity. -/
theorem includedVertexComma_contains_edge :
    ∃ w : Point ⟶ relativeLink incl (targetPoint ≫ incl),
      w ≠ includedVertexCommaIdentityInclusion firstTwo target ∧
      w ≫ linkProjection incl (targetPoint ≫ incl) = SSet.const source ∧
      simplicialJoinBifunctor.map (w ×ₘ 𝟙 Point) ≫ linkEvaluation incl (targetPoint ≫ incl) =
        (prefixPointJoinStdIso 0).hom ≫ stdSimplex.δ (2 : Fin 3) ∧
      IsRightAnodyne (includedVertexCommaIdentityInclusion firstTwo target) := by
  let joinToInterval : simplicialJoin Point Point ⟶ Interval := (prefixPointJoinStdIso 0).hom
  have hinr : simplicialJoinInr Point Point ≫ joinToInterval = stdSimplex.δ (0 : Fin 2) :=
    prefixPointJoinStdIso_base 0
  have hinl : simplicialJoinInl Point Point ≫ joinToInterval = firstVertex 1 :=
    prefixPointJoinStdIso_point 0
  let f : simplicialJoin Point Point ⟶ A := joinToInterval ≫ edge
  have hf : simplicialJoinInr Point Point ≫ f = targetPoint := by
    change simplicialJoinInr Point Point ≫ joinToInterval ≫ edge = _
    rw [← Category.assoc, hinr]
    exact targetMap.symm
  let k := (simplicialOvercategoryHomEquiv targetPoint Point).symm ⟨f, hf⟩
  let w := k ≫ (fullSubcategoryLinkIso firstTwo targetPoint).hom
  have hproj : w ≫ linkProjection incl (targetPoint ≫ incl) = SSet.const source := by
    rw [Category.assoc, fullSubcategoryLinkIso_hom_projection,
      simplicialOvercategoryProjection_homEquiv, Equiv.apply_symm_apply]
    change simplicialJoinInl Point Point ≫ joinToInterval ≫ edge = _
    rw [← Category.assoc, hinl, sourceMap]
  refine ⟨w, ?_, hproj, ?_, isRightAnodyne_includedVertexCommaIdentityInclusion firstTwo target⟩
  · intro h
    rw [h, includedVertexCommaIdentityInclusion_projection] at hproj
    exact sourceMap_ne_targetMap hproj.symm
  · rw [linkEvaluation_on_probe, Category.assoc, fullSubcategoryLinkIso_hom_fst,
      simplicialOvercategoryHomEquiv_postcomp, Equiv.apply_symm_apply]
    change ((prefixPointJoinStdIso 0).hom ≫ edge) ≫ incl = _
    rw [Category.assoc, edge_incl]

end

end HigherToposTheory.PointwiseKanExtension.Examples
