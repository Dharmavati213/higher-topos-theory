module

public import HigherToposTheory.Chapter7.RelativeBandFunctor.CanonicalMappingSpace
public import HigherToposTheory.Chapter7.RelativeBandFunctor.TrivialGerbeProductBanding

import all HigherToposTheory.Chapter7.BandedGerbeLemma72225

/-! # HTT Lemma 7.2.2.25 for the canonical higher-degree product source -/

public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.AbelianSheafCohomology HigherToposTheory.BandedGerbeBaseChange
open HigherToposTheory.BandedGerbeCompatibility HigherToposTheory.BandedGerbeLemma72225
open HigherToposTheory.BandedGerbeMappingEquivalence HigherToposTheory.GerbeCohomologyClassification
open HigherToposTheory.UndercategoryMappingFiber LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.RelativeBandFunctor

set_option maxHeartbeats 2600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The canonical fixed-band comparison for the actual product projection with factor
`K(A,m+2)` and an arbitrary target gerbe with its specified geometric banding. -/
theorem exists_relativeBandMappingSpaceComparison_trivialProduct
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ)
    {t_X : X _⦋0⦌} (ht_X : IsFinal X t_X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)] [BraidedCategory (discreteObjectsCategory X)]
    (S : X _⦋0⦌) (g₀ : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌) :
    let Y := (unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) g₀
    let g_slice := unbandedGerbeSliceVertex g₀
    letI := sliceHomotopyCart hX Y
    ∀
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    (A_comm : CommGrp (discreteObjectsCategory X))
    (U_A_iso : A_comm.X ≅ HomotopyCategory.mk A)
    {qY : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqY : simplicialJoinInr _ _ ≫ qY = coprod.desc (SSet.const Y) (SSet.const A.val))
    (hlimY : IsLimitDiagram qY)
    {πY₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qY)) Y}
    {πY₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qY)) A.val}
    (hY₁ : SSet.yonedaEquiv.symm πY₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qY)
    (hY₂ : SSet.yonedaEquiv.symm πY₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qY)
    (A_Y : (truncatedObjects 0 (sliceAt X Y) : SSet.{u + 1}) _⦋0⦌)
    (hAY : A_Y.val = overcategoryVertex πY₁)
    {qK : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (_hqK : simplicialJoinInr _ _ ≫ qK =
      coprod.desc (SSet.const S) (SSet.const (abelianEMTarget hX (m + 2) A_comm)))
    (_hlimK : IsLimitDiagram qK)
    {p₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qK)) S}
    {p₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qK))
      (abelianEMTarget hX (m + 2) A_comm)}
    (_h₁ : SSet.yonedaEquiv.symm p₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qK)
    (_h₂ : SSet.yonedaEquiv.symm p₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qK)
    {qgY : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ sliceAt X Y}
    (hqgY : simplicialJoinInr _ _ ≫ qgY = coprod.desc (SSet.const g_slice) (SSet.const A_Y.val))
    (hlimgY : IsLimitDiagram qgY)
    {πgY₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qgY)) g_slice}
    {πgY₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qgY)) A_Y.val}
    (hgY₁ : SSet.yonedaEquiv.symm πgY₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qgY)
    (hgY₂ : SSet.yonedaEquiv.symm πgY₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qgY)
    (_bandg :
      letI : (sliceAt X Y).Quasicategory := quasicategory_simplicialOvercategory _
      letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
      letI : GrpObj (HomotopyCategory.mk A_Y.val) :=
        hAY.symm ▸ constantSliceGrpObj hqY hlimY hY₁ hY₂
      GerbeBanding (isInfinityTopos_simplicialOvercategory hX Y) (m + 1)
        g_slice A_Y hqgY hlimgY hgY₁ hgY₂),
    let χ := relativeBandFunctor hX m
    let c₀ := finalBandObject hX ht_X A_comm
    ∃ (f_A g_A : (bandedGerbesPullback (m + 2) χ (Over.forget c₀)) _⦋0⦌),
      (bandedGerbesIncl (m + 2) χ (Over.forget c₀)).app (op ⦋0⦌) f_A =
        (overcategoryArrow (SSet.const S)).app (op ⦋0⦌) (overcategoryVertex p₁) ∧
      (bandedGerbesIncl (m + 2) χ (Over.forget c₀)).app (op ⦋0⦌) g_A =
        (overcategoryArrow (SSet.const Y)).app (op ⦋0⦌) g_slice ∧
      ∃ e : leftMappingSpace f_A g_A ⟶ leftMappingSpace S
          ((arrowEndpoint X 0).app (op ⦋0⦌) ((overcategoryArrow (SSet.const Y)).app (op ⦋0⦌) g_slice)),
        HasSimplicialHomotopyInverse e := by
  intro Y g_slice A A_comm U_A_iso qY hqY hlimY πY₁ πY₂ hY₁ hY₂
    A_Y hAY qK hqK hlimK p₁ p₂ h₁ h₂ qgY hqgY hlimgY πgY₁ πgY₂ hgY₁ hgY₂ bandg χ c₀
  let := discSliceCart hX S
  let := discSliceBraided hX S
  obtain ⟨πS, adjS, -⟩ := hX.exists_geometricMorphism_slice S
  obtain ⟨qS, hqS, hlimS, πS₁, πS₂, hS₁, hS₂⟩ := exists_binaryProductCone hX S A.val
  let A_S := constantSliceTruncatedVertex πS adjS A hqS hlimS hS₁ hS₂
  have hAS := constantSliceTruncatedVertex_val πS adjS A hqS hlimS hS₁ hS₂
  obtain ⟨f₀, hS, α, hα₀, hα₁, hu, hf, ⟨D⟩⟩ :=
    exists_trivialGerbeProductBanding hX m S A A_comm U_A_iso πS adjS hqS hlimS hS₁ hS₂ A_S hAS hqK hlimK h₁ h₂
  have hf₀ : (unbandedGerbesIncl X (m + 2)).app (op ⦋0⦌) f₀ =
      (overcategoryArrow (SSet.const S)).app (op ⦋0⦌) (overcategoryVertex p₁) := by
    rw [hf, sectionArrow, ← Category.assoc, hα₁, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  subst S
  let : (sliceAt X ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f₀)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let := sliceHomotopyCart hX ((unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f₀)
  obtain ⟨qKS, hqKS, hlimKS, πKS₁, πKS₂, hKS₁, hKS₂⟩ :=
    exists_binaryProductCone πS.sourceTopos (SSet.yonedaEquiv (UndercategoryMappingFiber.targetPoint ≫ α)) A_S.val
  obtain ⟨f_A, g_A, hf_A, hg_A, -, -, -, e, he⟩ :=
    exists_relativeBandMappingSpaceComparison hX m ht_X f₀ g₀ πS adjS A A_comm U_A_iso
      hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂ A_S hAS A_Y hAY α hα₀ hu hf hqKS hlimKS hKS₁ hKS₂
      D.sphere D.pullback D.iso D.isMonHom hqgY hlimgY hgY₁ hgY₂ bandg
  exact ⟨f_A, g_A, hf_A.trans (hf.symm.trans hf₀), hg_A, e, he⟩

end HigherToposTheory.RelativeBandFunctor
