module

import all HigherToposTheory.Chapter7.RelativeBandFunctor
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Descent
import all HigherToposTheory.Chapter7.RelativeBandFunctor.DescentBaseChange
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Markings
import all HigherToposTheory.Chapter7.RelativeBandFunctor.GerbeMarkings

/-! # Recovering the gerbe banding from a marking of its descended band -/

open CategoryTheory Limits MonoidalCategory Opposite SSet
open HigherToposTheory.BandedGerbeCompatibility HigherToposTheory.GerbeCohomologyClassification
open scoped Simplicial CategoryTheory.Prod MonObj

universe u

namespace HigherToposTheory.RelativeBandFunctor

noncomputable section

section

variable {X : SSet.{u + 1}} [X.Quasicategory]
  {hX : IsInfinityTopos.{u, u + 1} X} {m : ℕ}
  {f : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌}
  (D : GerbeBandDescentData hX m f)

variable [((sliceAt X D.band.base)).Quasicategory]
  {A : (truncatedObjects 0 (sliceAt X D.band.base) : SSet.{u + 1}) _⦋0⦌}
  {q : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ (sliceAt X D.band.base)}
  (hq : simplicialJoinInr _ _ ≫ q = coprod.desc (SSet.const (unbandedGerbeSliceVertex f)) (SSet.const A.val))
  (hl : IsLimitDiagram q)
  {p₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q)) (unbandedGerbeSliceVertex f)}
  {p₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q)) A.val}
  (h₁ : SSet.yonedaEquiv.symm p₁.edge = (simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ q)
  (h₂ : SSet.yonedaEquiv.symm p₂.edge = (simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ q)

variable
  (G : letI := sliceHomotopyCart hX D.band.base; GrpObj (HomotopyCategory.mk A.val))
  (β : HomotopyCategory.mk D.band.sliceVertex ≅ HomotopyCategory.mk A.val)
  (hβ : letI := sliceHomotopyCart hX D.band.base
    @IsMonHom _ _ _ _ _ D.band.sliceGrpObj.toMonObj G.toMonObj β.hom)

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- A marking of the descended band gives a banding on the chosen sphere
presentation in the actual gerbe slice. -/
private def GerbeBandDescentData.bandingOfMarking :
    letI := sliceHomotopyCart hX D.band.base
    letI := G
    GerbeBanding (isInfinityTopos_simplicialOvercategory hX D.band.base) (m + 1)
      (unbandedGerbeSliceVertex f) A hq hl h₁ h₂ := by
  let := sliceHomotopyCart hX D.band.base
  let : GrpObj (HomotopyCategory.mk A.val) := G
  let := D.piData.cartSlice
  let R := SSet.mapHomotopyCategory D.r
  let : PreservesLimits R := D.adj.rightAdjoint_preservesLimits
  let : R.Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let e := sliceRightAdjointConstantIso hq hl h₁ h₂ D.adj
  let mA := D.band.sliceGrpObj.toMonObj
  let mRA := @Functor.monObjObj _ _ _ _ _ _ R _ _ mA
  let mRB := @Functor.monObjObj _ _ _ _ _ _ R _ _ G.toMonObj
  let mP := (constantSliceGrpObj hq hl h₁ h₂).toMonObj
  let mπ := D.grpObj.toMonObj
  refine ⟨D.piData, D.δ.symm ≪≫ R.mapIso β ≪≫ e, ?_⟩
  change @IsMonHom _ _ _ _ _ mπ mP (D.δ.inv ≫ R.map β.hom ≫ e.hom)
  have hδ : @IsMonHom _ _ _ _ _ mπ mRA D.δ.inv :=
    @isMonHom_inv_of_iso _ _ _ _ _ mRA mπ D.δ D.hδ_mon
  have hRβ : @IsMonHom _ _ _ _ _ mRA mRB (R.map β.hom) :=
    @Functor.map.instIsMonHom _ _ _ _ _ _ R _ _ _ mA G.toMonObj _ hβ
  have he : @IsMonHom _ _ _ _ _ mRB mP e.hom :=
    isMonHom_sliceRightAdjointConstantIso hq hl h₁ h₂ D.adj
  exact @isMonHom_comp' _ _ _ _ _ _ mπ mRA mP _ _ hδ
    (@isMonHom_comp' _ _ _ _ _ _ mRA mRB mP _ _ hRβ he)

end

end

end HigherToposTheory.RelativeBandFunctor
