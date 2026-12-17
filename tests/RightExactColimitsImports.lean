module

import HigherToposTheory.Chapter5.RightExactColimits
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import LeanFormalizations.Quasicategories.KappaFilteredProducts
import LeanFormalizations.Quasicategories.PointUndercategoryInitial

/-! Ordinary-import tests for preserving an actual cocone and for the converse with colimits. -/

open CategoryTheory Limits Opposite HigherToposTheory SSet
open scoped Simplicial

namespace RightExactColimitsImports

noncomputable section

private abbrev Point : SSet.{0} := Δ[0]
private abbrev Edge : SSet.{0} := Δ[1]
private abbrev κ := Cardinal.aleph0.{0}

private def projection : Edge ⨯ Edge ⟶ Edge := prod.fst

private def pointInProduct : (Edge ⨯ Edge) _⦋0⦌ :=
  SSet.yonedaEquiv (prod.lift (SSet.const (stdSimplex.obj₀Equiv.symm 0))
    (SSet.const (stdSimplex.obj₀Equiv.symm 1)) : Point ⟶ Edge ⨯ Edge)

private abbrev p : Point ⟶ Edge ⨯ Edge := SSet.const pointInProduct

private def cocone : (simplicialUndercategory p) _⦋0⦌ :=
  (simplicialUndercategoryIsoShared p).inv.app (op ⦋0⦌)
    (LeanFormalizations.Quasicategories.pointUndercategoryIdentity pointInProduct)

-- The colimit of the point (0, 1) projects to the colimit with apex 0.
example :
    IsInfinityColimit (p ≫ projection)
      ((simplicialUndercategoryPostcomp p projection).app (op ⦋0⦌) cocone) ∧
    (simplicialUndercategoryProjection (p ≫ projection)).app (op ⦋0⦌)
      ((simplicialUndercategoryPostcomp p projection).app (op ⦋0⦌) cocone) =
        stdSimplex.obj₀Equiv.symm 0 := by
  have hEdge := LeanFormalizations.Quasicategories.isKappaFiltered_stdSimplexOne.{0}
    Cardinal.isRegular_aleph0.{0}
  have : Edge.Quasicategory := hEdge.quasicategory
  have hProjection : IsKappaRightExact projection κ :=
    (isKappaRightExact_iff_shared projection κ).2
      (LeanFormalizations.Quasicategories.isKappaRightExact_prodFst hEdge)
  have : (Edge ⨯ Edge).Quasicategory := hProjection.1
  let e := simplicialUndercategoryIsoShared p
  have hC : e.hom.app (op ⦋0⦌) cocone =
      LeanFormalizations.Quasicategories.pointUndercategoryIdentity pointInProduct := by
    change (e.inv ≫ e.hom).app (op ⦋0⦌) _ = _
    rw [e.inv_hom_id]
    rfl
  have hColim : IsInfinityColimit p cocone := by
    apply (isInfinityColimit_iff_isColimitCocone p cocone).2
    change LeanFormalizations.Quasicategories.IsColimitCocone p (e.hom.app (op ⦋0⦌) cocone)
    rw [hC]
    exact LeanFormalizations.Quasicategories.isInitial_pointUndercategoryIdentity pointInProduct
  refine ⟨hProjection.isInfinityColimit_postcomp (hasCardinalLT_of_finite _ κ le_rfl) hColim, ?_⟩
  have hApex := ConcreteCategory.congr_hom
    (congr_app (simplicialUndercategoryIsoShared_projection p) (op ⦋0⦌)) cocone
  change (LeanFormalizations.Quasicategories.joinExtensionsProjection p).app (op ⦋0⦌)
      (e.hom.app (op ⦋0⦌) cocone) = (simplicialUndercategoryProjection p).app (op ⦋0⦌) cocone
    at hApex
  rw [hC, LeanFormalizations.Quasicategories.joinExtensionsProjection_app_identity] at hApex
  have hProjectionEq := ConcreteCategory.congr_hom
    (congr_app (simplicialUndercategoryChange_projection (r := p ≫ projection) p (𝟙 Point)
      projection (Category.id_comp _)) (op ⦋0⦌)) cocone
  change (simplicialUndercategoryProjection (p ≫ projection)).app (op ⦋0⦌)
      ((simplicialUndercategoryPostcomp p projection).app (op ⦋0⦌) cocone) =
    projection.app (op ⦋0⦌) ((simplicialUndercategoryProjection p).app (op ⦋0⦌) cocone)
    at hProjectionEq
  rw [hProjectionEq, ← hApex]
  change projection.app (op ⦋0⦌) pointInProduct = _
  rw [pointInProduct, ← SSet.yonedaEquiv_comp]
  exact (congrArg SSet.yonedaEquiv (prod.lift_fst _ _)).trans (SSet.yonedaEquiv_const _)

private def terminalSlice {K : SSet.{0}} (q : K ⟶ Point) :
    IsTerminal (simplicialUndercategory q) := by
  let h := stdSimplex.isTerminalObj₀.{0}
  refine IsTerminal.ofUniqueHom (fun Y ↦ (simplicialUndercategoryHomEquiv q Y).symm
    ⟨h.from _, h.hom_ext _ _⟩) ?_
  intro Y g
  apply (simplicialUndercategoryHomEquiv q Y).injective
  apply Subtype.ext
  exact h.hom_ext _ _

private theorem terminalColimit {K : SSet.{0}} (q : K ⟶ Point)
    (c : (simplicialUndercategory q) _⦋0⦌) : IsInfinityColimit q c := by
  apply LeanFormalizations.Quasicategories.isInitial_iff_boundary.2
  intro n d _
  exact ⟨(terminalSlice q).from _, (terminalSlice q).hom_ext _ _⟩

-- The terminal simplicial set supplies actual colimits for all shapes in the converse.
example : IsKappaRightExact (𝟙 Point) κ := by
  have : Point.Quasicategory := quasicategory_stdSimplex 0
  apply isKappaRightExact_of_preservesKappaSmallColimits Cardinal.isRegular_aleph0
  · intro K _ q
    let c := SSet.yonedaEquiv ((terminalSlice q).from Point)
    exact ⟨c, terminalColimit q c⟩
  · intro K _ q c _
    exact terminalColimit _ _

example : List Lean.Name := [``IsKappaRightExact.simplicialUndercategoryPostcomp,
  ``IsKappaRightExact.isInfinityColimit_postcomp, ``IsKappaRightExact.isColimitDiagram_postcomp,
  ``isKappaRightExact_of_preservesKappaSmallColimits]

end

end RightExactColimitsImports
