module

import all HigherToposTheory.Chapter3.MarkedCartesianMappingSimplexEquivalence
import all HigherToposTheory.Chapter5.PresheafAmbient
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter4.PointwiseKanExtensionIncludedVertexComma
import HigherToposTheory.Chapter2.HomotopicMorphisms
import LeanFormalizations.Quasicategories.CategoricalInverses

open CategoryTheory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace HigherToposTheory.PresentableRepresentability

noncomputable section

private theorem homotopic_app_iso {A B : SSet.{v}} {f g : A ⟶ B}
    (h : AreHomotopic f g) (x : A _⦋0⦌) :
    Nonempty (HomotopyCategory.mk (f.app (op ⦋0⦌) x) ≅
      HomotopyCategory.mk (g.app (op ⦋0⦌) x)) := by
  obtain ⟨i⟩ := h
  rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv] at i
  have j := (mapHomotopyCategory (evalAtVertex x B)).mapIso i
  change HomotopyCategory.mk ((evalAtVertex x B).app (op ⦋0⦌)
    (functionSpaceVertexEquiv A B f)) ≅
    HomotopyCategory.mk ((evalAtVertex x B).app (op ⦋0⦌)
      (functionSpaceVertexEquiv A B g)) at j
  rw [eval_functionSpaceVertex, eval_functionSpaceVertex] at j
  exact ⟨j⟩

private theorem iso_of_categoricalEquivalence_app {A B : SSet.{v}} [A.Quasicategory]
    [B.Quasicategory] {r : A ⟶ B} (hr : categoricalEquivalences r)
    {x y : A _⦋0⦌}
    (h : Nonempty (HomotopyCategory.mk (r.app (op ⦋0⦌) x) ≅
      HomotopyCategory.mk (r.app (op ⦋0⦌) y))) :
    Nonempty (HomotopyCategory.mk x ≅ HomotopyCategory.mk y) := by
  obtain ⟨s, hs, _⟩ := (categoricalEquivalences_iff_exists_inverse r).1 hr
  have hs' := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hs
  obtain ⟨hx⟩ := homotopic_app_iso hs' x
  obtain ⟨hy⟩ := homotopic_app_iso hs' y
  obtain ⟨j⟩ := h
  let e := (mapHomotopyCategory s).mapIso j
  exact ⟨hx.symm ≪≫ e ≪≫ hy⟩

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Coherent uniqueness from the actual small-colimit-preserving Yoneda
restriction. The input is an equivalence of the two restrictions. -/
theorem colimitPreserving_homotopic_of_yonedaRestriction
    (A : SSet.{u}) {C : SSet.{u+2}} [C.Quasicategory]
    (hC : PresheafAmbient.AdmitsSmallColimits.{u} C)
    {F G : PresheafAmbient.presheaves.{u,u+2} A ⟶ C}
    (hF : PresheafAmbient.PreservesSmallColimits.{u} F)
    (hG : PresheafAmbient.PreservesSmallColimits.{u} G)
    (h : AreHomotopic (PresheafAmbient.yoneda.{u,u+2} A ≫ F)
      (PresheafAmbient.yoneda.{u,u+2} A ≫ G)) : AreHomotopic F G := by
  let P := PresheafAmbient.presheaves.{u,u+2} A
  let J := (ihom P).obj C
  let W : ObjectProperty J.HomotopyCategory := fun v ↦
    PresheafAmbient.PreservesSmallColimits.{u}
      ((functionSpaceVertexEquiv P C).symm (HomotopyCategory.objEquiv v))
  let T := fullSubcategory J W
  let r : (T : SSet.{u+2}) ⟶
      (ihom (PresheafAmbient.ambientLift.{u,u+2}.obj
        (SSet.uliftFunctor.{u+1,u}.obj A))).obj C :=
    PresheafAmbient.yonedaRestriction.{u,u+2} A C
  let x₀ := functionSpaceVertexEquiv P C F
  let y₀ := functionSpaceVertexEquiv P C G
  have hx : x₀ ∈ T.obj (op ⦋0⦌) := by
    apply (mem_fullSubcategory_obj_zero W x₀).2
    change PresheafAmbient.PreservesSmallColimits.{u} ((functionSpaceVertexEquiv P C).symm x₀)
    have hx' : (functionSpaceVertexEquiv P C).symm x₀ = F :=
      (functionSpaceVertexEquiv P C).symm_apply_apply F
    rw [hx']
    exact @hF
  have hy : y₀ ∈ T.obj (op ⦋0⦌) := by
    apply (mem_fullSubcategory_obj_zero W y₀).2
    change PresheafAmbient.PreservesSmallColimits.{u} ((functionSpaceVertexEquiv P C).symm y₀)
    have hy' : (functionSpaceVertexEquiv P C).symm y₀ = G :=
      (functionSpaceVertexEquiv P C).symm_apply_apply G
    rw [hy']
    exact @hG
  let x : (T : SSet.{u+2}) _⦋0⦌ := ⟨x₀, hx⟩
  let y : (T : SSet.{u+2}) _⦋0⦌ := ⟨y₀, hy⟩
  have hxr : r.app (op ⦋0⦌) x =
      functionSpaceVertexEquiv _ _ (PresheafAmbient.yoneda.{u,u+2} A ≫ F) := by
    change ((pre (PresheafAmbient.yoneda.{u,u+2} A)).app C).app (op ⦋0⦌) x₀ = _
    exact functionSpaceVertexEquiv_pre (PresheafAmbient.yoneda.{u,u+2} A) F
  have hyr : r.app (op ⦋0⦌) y =
      functionSpaceVertexEquiv _ _ (PresheafAmbient.yoneda.{u,u+2} A ≫ G) := by
    change ((pre (PresheafAmbient.yoneda.{u,u+2} A)).app C).app (op ⦋0⦌) y₀ = _
    exact functionSpaceVertexEquiv_pre (PresheafAmbient.yoneda.{u,u+2} A) G
  have hr : categoricalEquivalences r := PresheafAmbient.categoricalEquivalences_yonedaRestriction A hC
  let : J.Quasicategory := quasicategory_ihom _ _
  let : (T : SSet.{u+2}).Quasicategory := PointwiseKanExtension.quasicategory_fullSubcategory W
  have hi : Nonempty (HomotopyCategory.mk (r.app (op ⦋0⦌) x) ≅
      HomotopyCategory.mk (r.app (op ⦋0⦌) y)) := by
    rw [hxr, hyr]
    exact Quotient.exact ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h)
  obtain ⟨k⟩ := iso_of_categoricalEquivalence_app hr hi
  apply (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
  exact Quotient.sound ⟨(mapHomotopyCategory T.ι).mapIso k⟩

end
end HigherToposTheory.PresentableRepresentability
