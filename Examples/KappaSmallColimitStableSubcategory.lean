module

public import HigherToposTheory.Chapter4.KappaSmallColimitStableSubcategory
public import HigherToposTheory.Chapter5.SmallPosetNerve
import all Examples.KappaSmallColimits

/-! The stability criterion applies to the whole sequential nerve and factors its specified
ambient colimit cone through the original full subcategory. -/

open CategoryTheory Limits Opposite SSet
open scoped Simplicial Cardinal

universe u v

namespace HigherToposTheory.Examples

/-- The shape here is the nerve of the full ordered set of natural numbers. -/
theorem sequentialColimitCone_factors
    {C : SSet.{u}} {κ : Cardinal.{v}} (hC : IsKappaClosed C κ) (hκ : Cardinal.aleph0 < κ)
    (P : ObjectProperty C.HomotopyCategory)
    (hcoeq : StableUnderColimitsOfShape P CoequalizerShape)
    (hsum : ∀ I : Type u, HasCardinalLT I κ → StableUnderColimitsOfShape P (nerve (Discrete I)))
    (p : nerve (ULift.{u} ℕ) ⟶ C)
    (hp : Subcomplex.range p ≤ fullSubcategory C P)
    (c : (simplicialUndercategory p) _⦋0⦌) (hc : IsInfinityColimit p c) :
    ∃ g : simplicialRightCone (nerve (ULift.{u} ℕ)) ⟶ (fullSubcategory C P : SSet.{u}),
      g ≫ (fullSubcategory C P).ι = (simplicialUndercategoryVertexEquiv p c).val := by
  have hN : HasCardinalLT ℕ κ := by simpa [HasCardinalLT] using hκ
  have hLift : HasCardinalLT (ULift.{u} ℕ) κ := hN.of_injective ULift.down ULift.down_injective
  have hSize := (hasCardinalLT_nonDegenerate_posetNerve_iff hκ.le).2 hLift
  exact ((stableUnderKappaSmallColimits_iff hC P).2 ⟨hcoeq, hsum⟩ hSize).factors_colimitCone
    p hp c hc

private abbrev point : SSet.{u} := Δ[0]

private def selectedPoint : ObjectProperty point.{u}.HomotopyCategory :=
  fun X ↦ X = SSet.HomotopyCategory.mk (SSet.yonedaEquiv (𝟙 point.{u}))

private theorem stable_selectedPoint (B : SSet.{u}) :
    StableUnderColimitsOfShape selectedPoint B := by
  intro q _ c _
  change SSet.HomotopyCategory.mk ((simplicialUndercategoryProjection q).app (op ⦋0⦌) c) =
    SSet.HomotopyCategory.mk (SSet.yonedaEquiv (𝟙 point.{u}))
  apply congrArg SSet.HomotopyCategory.mk
  apply stdSimplex.ext
  intro i
  exact Subsingleton.elim (α := Fin 1) _ _

/-- At `ℵ₁`, the actual colimit cone of the diagram on the full ordinal nerve in
`Δ[0]` factors through the full subcategory on the specified point. -/
theorem ordinalDiagram_colimitCone_factors :
    let K := nerve (ULift.{u} ℕ)
    let bar : simplicialRightCone K ⟶ point.{u} := SSet.stdSimplex.isTerminalObj₀.from _
    ∃ g : simplicialRightCone K ⟶ (fullSubcategory point.{u} selectedPoint : SSet.{u}),
      g ≫ (fullSubcategory point.{u} selectedPoint).ι = bar := by
  let K := nerve (ULift.{u} ℕ)
  let h := SSet.stdSimplex.isTerminalObj₀.{u}
  let p : K ⟶ point.{u} := h.from _
  let bar : simplicialRightCone K ⟶ point.{u} := h.from _
  let c := (simplicialUndercategoryVertexEquiv p).symm ⟨bar, h.hom_ext _ _⟩
  have hc : IsInfinityColimit p c := by
    rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
    exact KappaSmallColimitsExamples.isColimitDiagram_deltaZero _
  have hC := isKappaClosed_of_admitsKappaSmallCoproducts Cardinal.isRegular_aleph_one.{u + 1}
    KappaSmallColimitsExamples.admitsPushouts_deltaZero
    (KappaSmallColimitsExamples.admitsKappaSmallCoproducts_deltaZero _)
  have hp : Subcomplex.range p ≤ fullSubcategory point.{u} selectedPoint := by
    apply range_le_fullSubcategory_of_vertices selectedPoint
    intro x
    change SSet.HomotopyCategory.mk (p.app (op ⦋0⦌) x) =
      SSet.HomotopyCategory.mk (SSet.yonedaEquiv (𝟙 point.{u}))
    apply congrArg SSet.HomotopyCategory.mk
    apply stdSimplex.ext
    intro i
    exact Subsingleton.elim (α := Fin 1) _ _
  obtain ⟨g, hg⟩ := sequentialColimitCone_factors hC Cardinal.aleph0_lt_aleph_one selectedPoint
    (stable_selectedPoint _) (fun I _ ↦ stable_selectedPoint (nerve (Discrete I))) p hp c hc
  exact ⟨g, hg.trans (h.hom_ext _ _)⟩

end HigherToposTheory.Examples
