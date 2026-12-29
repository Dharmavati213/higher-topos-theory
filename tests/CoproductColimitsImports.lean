module

import HigherToposTheory.Chapter4.CoproductColimits

/-!
Narrow-import test for `HigherToposTheory.Chapter4.CoproductColimits`.
Verifies that every public API for HTT Proposition 4.4.1.1 (coproduct decomposition of colimits
over disjoint unions and dual product decomposition of limits) is accessible without importing the
full Book root or any internal modules.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open scoped Simplicial

universe u

noncomputable section

section SignatureChecks

example {A : Type u} : nerve (Discrete A) ≅ ∐ (fun _ : A ↦ (Δ[0] : SSet.{u})) :=
  discreteNerveIsoCoproduct A

example {A : Type u} {C : SSet.{u}} (X : A → C _⦋0⦌) : nerve (Discrete A) ⟶ C :=
  discreteDiagram X

example {A : Type u} {K : A → SSet.{u}} {C : SSet.{u}} [C.Quasicategory]
    (p : ∀ α : A, K α ⟶ C)
    (pBar : ∀ α : A, simplicialJoin (K α) (Δ[0] : SSet.{u}) ⟶ C)
    (hrest : ∀ α : A, simplicialJoinInl (K α) (Δ[0] : SSet.{u}) ≫ pBar α = p α)
    (hcolim : ∀ α : A, IsColimitDiagram (pBar α)) :
    (∃ c, IsInfinityColimit (Sigma.desc p) c) ↔
      (∃ d, IsCoproduct (fun α ↦ rightConePoint (pBar α)) d) :=
  exists_isInfinityColimit_sigma_iff p pBar hrest hcolim

example {A : Type u} {K : A → SSet.{u}} {C : SSet.{u}} [C.Quasicategory]
    (p : ∀ α : A, K α ⟶ C)
    (pBar : ∀ α : A, simplicialJoin (K α) (Δ[0] : SSet.{u}) ⟶ C)
    (hrest : ∀ α : A, simplicialJoinInl (K α) (Δ[0] : SSet.{u}) ≫ pBar α = p α)
    (hcolim : ∀ α : A, IsColimitDiagram (pBar α))
    (Y : C _⦋0⦌) :
    (∃ c, IsInfinityColimit (Sigma.desc p) c ∧
        (simplicialUndercategoryProjection (Sigma.desc p)).app (op ⦋0⦌) c = Y) ↔
      (∃ d, IsCoproduct (fun α ↦ rightConePoint (pBar α)) d ∧
        (simplicialUndercategoryProjection
          (discreteDiagram (fun α ↦ rightConePoint (pBar α)))).app (op ⦋0⦌) d = Y) :=
  exists_isInfinityColimit_sigma_with_vertex_iff p pBar hrest hcolim Y

example {A : Type u} {K : A → SSet.{u}} {C : SSet.{u}} [C.Quasicategory]
    (p : ∀ α : A, K α ⟶ C)
    (c : ∀ α : A, (simplicialUndercategory (p α)) _⦋0⦌)
    (hcolim : ∀ α : A, IsInfinityColimit (p α) (c α)) :
    (∃ d, IsInfinityColimit (Sigma.desc p) d) ↔
      (∃ d, IsCoproduct
        (fun α ↦ (simplicialUndercategoryProjection (p α)).app (op ⦋0⦌) (c α)) d) :=
  exists_isInfinityColimit_sigma_of_colimits_iff p c hcolim

example {A : Type u} {K : A → SSet.{u}} {C : SSet.{u}} [C.Quasicategory]
    (p : ∀ α : A, K α ⟶ C)
    (c : ∀ α : A, (simplicialOvercategory (p α)) _⦋0⦌)
    (hlim : ∀ α : A, IsInfinityLimit (p α) (c α)) :
    (∃ d, IsInfinityLimit (Sigma.desc p) d) ↔
      (∃ d, IsProduct
        (fun α ↦ (simplicialOvercategoryProjection (p α)).app (op ⦋0⦌) (c α)) d) :=
  exists_isInfinityLimit_sigma_iff p c hlim

example {A : Type u} {K : A → SSet.{u}} {C : SSet.{u}} [C.Quasicategory]
    (p : ∀ α : A, K α ⟶ C)
    (c : ∀ α : A, (simplicialOvercategory (p α)) _⦋0⦌)
    (hlim : ∀ α : A, IsInfinityLimit (p α) (c α))
    (Y : C _⦋0⦌) :
    (∃ d, IsInfinityLimit (Sigma.desc p) d ∧
        (simplicialOvercategoryProjection (Sigma.desc p)).app (op ⦋0⦌) d = Y) ↔
      (∃ d, IsProduct
          (fun α ↦ (simplicialOvercategoryProjection (p α)).app (op ⦋0⦌) (c α)) d ∧
        (simplicialOvercategoryProjection
          (discreteDiagram
            (fun α ↦ (simplicialOvercategoryProjection (p α)).app (op ⦋0⦌) (c α)))).app
          (op ⦋0⦌) d = Y) :=
  exists_isInfinityLimit_sigma_with_vertex_iff p c hlim Y

-- Reference check of all public names in `CoproductColimits.lean`
example : True := by
  let _ := @discreteNerveVertex.{u}
  let _ := @discreteNerveToCoproduct.{u}
  let _ := @discreteNerveIsoCoproduct.{u}
  let _ := @discreteNerveIsoCoproduct_inv_comp_ι.{u}
  let _ := @discreteNerveVertex_comp_hom.{u}
  let _ := @discreteDiagram.{u}
  let _ := @discreteNerveVertex_comp_discreteDiagram.{u}
  let _ := @discreteDiagram_app_zero.{u}
  let _ := @IsCoproduct.{u}
  let _ := @IsCoproductDiagram.{u}
  let _ := @IsProduct.{u}
  let _ := @IsProductDiagram.{u}
  let _ := @isRightAnodyne_sigmaMap.{u}
  let _ := @simplicialUndercategoryCoproductHomEquiv.{u}
  let _ := @simplicialUndercategoryCoproductHomEquiv_apply_fst.{u}
  let _ := @simplicialUndercategoryCoproductHomEquiv_apply_snd.{u}
  let _ := @simplicialUndercategoryCoproductHomEquiv_naturality.{u}
  let _ := @simplicialUndercategoryCoproductHomEquiv_change.{u}
  let _ := @trivialKanFibrations_simplicialUndercategoryRestrict_sigmaMap.{u}
  let _ := @isRightAnodyne_coproductConePoints.{u}
  let _ := @rightConePoint.{u}
  let _ := @coproductConePoints_comp_desc.{u}
  let _ := @coproductColimitLeftMap.{u}
  let _ := @coproductColimitRightMap.{u}
  let _ := @coproductColimitLeftMap_projection.{u}
  let _ := @coproductColimitRightMap_projection.{u}
  let _ := @trivialKanFibrations_coproductColimitLeftMap.{u}
  let _ := @trivialKanFibrations_coproductColimitRightMap.{u}
  let _ := @isInfinityColimit_coproductColimitSpan_iff.{u}
  let _ := @exists_isInfinityColimit_sigma_with_vertex_iff.{u}
  let _ := @exists_isInfinityColimit_sigma_iff.{u}
  let _ := @exists_isInfinityColimit_sigma_with_vertex_of_colimits_iff.{u}
  let _ := @exists_isInfinityColimit_sigma_of_colimits_iff.{u}
  let _ := @coproductOpIso.{u}
  let _ := @coproductOpIso_ι_hom.{u}
  let _ := @discreteNerveOpIso.{u}
  let _ := @discreteNerveOpIso_inv_comp_op_discreteDiagram.{u}
  let _ := @exists_isInfinityLimit_sigma_with_vertex_iff.{u}
  let _ := @exists_isInfinityLimit_sigma_iff.{u}
  trivial

end SignatureChecks

end
