module

import all HigherToposTheory.Chapter5.PresentableRepresentability.RepresentabilityAndLimits
import all HigherToposTheory.Chapter5.PresentableRepresentability.LocalizationLimits
import all HigherToposTheory.Chapter5.PresentableRepresentability.LocalizationDescent
import all HigherToposTheory.Chapter5.PresentableRepresentability.PresheafLimitTransfer
import all HigherToposTheory.Chapter5.PresentableRepresentability.YonedaUniqueness
import all HigherToposTheory.Chapter5.PresentableRepresentability.RepresentableLimits
import all HigherToposTheory.Chapter5.PresentableRepresentability.EquivalentRepresentatives
import all HigherToposTheory.Chapter5.PrintedOppositeYonedaRestriction
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.OppositeAbsolutePointKan
import all HigherToposTheory.Chapter5.FactorizationSystems
import HigherToposTheory.Chapter5.FactorizationHelpers

open CategoryTheory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.PresentableRepresentability

noncomputable section

private abbrev V₁ := SSet.uliftFunctor.{u+2,u+1}

/-- The coherent form of the corrected opposite Yoneda restriction
needed by the remaining presheaf step. -/
def PrintedOppositeYonedaCoherence : Prop :=
  ∀ (A : SSet.{u}) (f : (SSet.uliftFunctor.{u+1,u}).obj A.op ⟶ spaces.{u}),
    AreHomotopic (printedOppositeYonedaRepresentedDiagram A f)
      (V₁.map f ≫ spacesValueUniverseLift)

set_option backward.isDefEq.respectTransparency false in
private theorem areHomotopic_op {B D : SSet.{u+1}} [D.Quasicategory]
    {f g : B ⟶ D} (h : AreHomotopic f g) :
    AreHomotopic (SSet.opFunctor.map f) (SSet.opFunctor.map g) := by
  obtain ⟨v, hv₀, hv₁, hv⟩ := (areHomotopic_iff_exists_equivalenceEdge f g).1 h
  let J := (ihom B).obj D
  let E := functionSpaceOpIso B D
  let a : (Δ[1] : SSet.{u+1}) ⟶ J := SSet.yonedaEquiv.symm v
  let b := edgeOp a ≫ E.hom
  let : J.Quasicategory := quasicategory_ihom _ _
  let : J.op.Quasicategory := quasicategory_op
  let : D.op.Quasicategory := quasicategory_op
  let : ((ihom B.op).obj D.op).Quasicategory := quasicategory_ihom _ _
  have he : IsEquivalenceEdge a := by
    unfold IsEquivalenceEdge
    rw [Equiv.apply_symm_apply]
    exact hv
  have hb := (isEquivalenceEdge_iff_of_iso E).2 (isEquivalenceEdge_op_iff.2 he)
  have ha₀ : edgeSource a = functionSpaceVertexEquiv B D f := by
    rw [edgeSource_eq_d1, Equiv.apply_symm_apply]
    rwa [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv] at hv₀
  have ha₁ : edgeTarget a = functionSpaceVertexEquiv B D g := by
    rw [edgeTarget_eq_d0, Equiv.apply_symm_apply]
    rwa [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv] at hv₁
  apply AreHomotopic.symm
  refine (areHomotopic_iff_exists_equivalenceEdge _ _).2 ⟨SSet.yonedaEquiv b, ?_, ?_, hb⟩
  · change ((ihom B.op).obj D.op).δ 1 (SSet.yonedaEquiv b) = _
    rw [← edgeSource_eq_d1]
    have hmap : edgeSource b = E.hom.app (op ⦋0⦌) (edgeSource (edgeOp a)) := rfl
    rw [hmap, edgeOp_source, ha₁, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
    exact functionSpaceOpIso_vertex g
  · change ((ihom B.op).obj D.op).δ 0 (SSet.yonedaEquiv b) = _
    rw [← edgeTarget_eq_d0]
    have hmap : edgeTarget b = E.hom.app (op ⦋0⦌) (edgeTarget (edgeOp a)) := rfl
    rw [hmap, edgeOp_target, ha₀, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
    exact functionSpaceOpIso_vertex f

set_option backward.isDefEq.respectTransparency false in
private theorem areHomotopic_of_reverseFunctor {B D : SSet.{u+1}} [D.Quasicategory]
    {f g : B.op ⟶ D} (h : AreHomotopic (reverseFunctor f) (reverseFunctor g)) :
    AreHomotopic f g := by
  let : D.op.Quasicategory := quasicategory_op
  have hh := (areHomotopic_op h).comp_right (SSet.opFunctorCompOpFunctorIso.app D).hom
  have he (k : B.op ⟶ D) : SSet.opFunctor.map (reverseFunctor k) ≫
      (SSet.opFunctorCompOpFunctorIso.app D).hom = k := by
    change SSet.opFunctor.map ((SSet.opFunctorCompOpFunctorIso.app B).inv ≫ SSet.opFunctor.map k) ≫ _ = _
    have hn : SSet.opFunctor.map (SSet.opFunctor.map k) ≫
        (SSet.opFunctorCompOpFunctorIso.app D).hom =
      (SSet.opFunctorCompOpFunctorIso.app B.op).hom ≫ k :=
      SSet.opFunctorCompOpFunctorIso.hom.naturality k
    rw [Functor.map_comp, Category.assoc, hn, ← Category.assoc]
    have hi : SSet.opFunctor.map (SSet.opFunctorCompOpFunctorIso.app B).inv =
        (SSet.opFunctorCompOpFunctorIso.app B.op).inv := rfl
    rw [hi, Iso.inv_hom_id, Category.id_comp]
  rwa [he f, he g] at hh

set_option backward.isDefEq.respectTransparency false in
/-- The presheaf step of HTT 5.5.2.2 uses the actual corrected opposite
Yoneda restriction and the mounted coherent Yoneda universal property. -/
theorem represented_presheaf_of_preservesSmallLimits_direct (A : SSet.{u})
    (hYoneda : PrintedOppositeYonedaCoherence.{u})
    (F : (printedPresheaves A).op ⟶ spaces.{u}) (hF : PreservesSmallLimits F) :
    IsRepresented F := by
  let P := printedPresheaves A
  let j := PresheafAmbient.yoneda.{u,u+2} A
  let b := V₁.map (printedOppositeYonedaEmbedding A)
  let f := printedOppositeYonedaEmbedding A ≫ F
  let x : P _⦋0⦌ := functionSpaceVertexEquiv _ _ f
  let F₀ : V₁.obj P.op ⟶ spaces.{u+1} := V₁.map F ≫ spacesValueUniverseLift
  let F₁ := printedCovariantYonedaRestriction (SSet.opObjEquiv.symm x : P.op _⦋0⦌)
  let : P.Quasicategory := inferInstance
  let : P.op.Quasicategory := quasicategory_op
  let : (spaces.{u+1}).op.Quasicategory := quasicategory_op
  have hRestriction : AreHomotopic (b ≫ F₀) (b ≫ F₁) := by
    have hh := hYoneda A f
    change AreHomotopic (b ≫ F₁) (V₁.map (printedOppositeYonedaEmbedding A ≫ F) ≫ spacesValueUniverseLift) at hh
    rw [Functor.map_comp, Category.assoc] at hh
    exact hh.symm
  let EP := liftedOpposite.{u+1} P
  let D := spaces.{u+1}
  let H₀ : (V₁.obj P).op ⟶ D := EP.inv ≫ F₀
  let H₁ : (V₁.obj P).op ⟶ D := EP.inv ≫ F₁
  have h₀ : PresheafAmbient.PreservesSmallColimits.{u} (reverseFunctor H₀) := by
    apply reverseFunctor_preservesSmallColimits
    intro K hK q hq
    rw [← Category.assoc]
    apply enlarged_preservesSmallLimits hF
    exact (isLimitDiagram_iff_of_iso_right EP.symm q).2 hq
  have h₁ : PresheafAmbient.PreservesSmallColimits.{u} (reverseFunctor H₁) := by
    apply reverseFunctor_preservesSmallColimits
    intro K hK q hq
    rw [← Category.assoc]
    exact printedCovariantYonedaRestriction_preservesLimits (SSet.opObjEquiv.symm x)
      _ ((isLimitDiagram_iff_of_iso_right EP.symm q).2 hq)
  let A' := (SSet.uliftFunctor.{u+1,u}).obj A
  let EA := V₁.mapIso (liftedOpposite A) ≪≫ liftedOpposite.{u+1} A'
  have hb : b ≫ EP.hom = EA.hom ≫ SSet.opFunctor.map j := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro p
    rfl
  have hEA (F' : V₁.obj P.op ⟶ D) :
      EA.inv ≫ b ≫ F' = SSet.opFunctor.map j ≫ EP.inv ≫ F' := by
    have h₀ : EA.inv ≫ b = SSet.opFunctor.map j ≫ EP.inv := by
      apply (cancel_mono EP.hom).1
      rw [Category.assoc, hb, Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id,
        Category.comp_id]
    rw [← Category.assoc, h₀, Category.assoc]
  have hLeft := hRestriction.comp_left EA.inv
  rw [hEA F₀, hEA F₁] at hLeft
  have hRev (k : (V₁.obj P).op ⟶ D) :
      j ≫ reverseFunctor k =
        (SSet.opFunctorCompOpFunctorIso.app (V₁.obj A')).inv ≫
          SSet.opFunctor.map (SSet.opFunctor.map j ≫ k) := by
    change j ≫ (SSet.opFunctorCompOpFunctorIso.app (V₁.obj P)).inv ≫ SSet.opFunctor.map k = _
    rw [Functor.map_comp, ← Category.assoc, ← Category.assoc]
    congr 1
  have ht := (areHomotopic_op (show AreHomotopic (SSet.opFunctor.map j ≫ H₀)
    (SSet.opFunctor.map j ≫ H₁) from hLeft)).comp_left
    (SSet.opFunctorCompOpFunctorIso.app (V₁.obj A')).inv
  rw [← hRev H₀, ← hRev H₁] at ht
  have he := colimitPreserving_homotopic_of_yonedaRestriction A spacesOpposite_admitsSmallColimits h₀ h₁ ht
  have hFinal := (areHomotopic_of_reverseFunctor he).comp_left EP.hom
  change AreHomotopic (EP.hom ≫ EP.inv ≫ F₀) (EP.hom ≫ EP.inv ≫ F₁) at hFinal
  rw [Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc] at hFinal
  exact ⟨x, hFinal⟩

set_option backward.isDefEq.respectTransparency false in
/-- For the chosen original presheaf localization, the original equivalence
reduces to coherent uniqueness for the pointed classifier. -/
theorem representable_iff_preservesSmallLimits_of_presheafLocalization_direct (A : SSet.{u})
    {C : SSet.{u+1}} [C.Quasicategory] {L : printedPresheaves A ⟶ C}
    {G : C ⟶ printedPresheaves A} (hAdj : IsQuasicategoryLeftAdjoint L G)
    (hG : SimplicialMap.IsFullyFaithful G)
    (hYoneda : PrintedOppositeYonedaCoherence.{u}) (F : C.op ⟶ spaces.{u}) :
    IsRepresented F ↔ PreservesSmallLimits F :=
  ⟨IsRepresented.preservesSmallLimits, fun h ↦ represented_of_localizationComposite_direct hAdj hG
    (represented_presheaf_of_preservesSmallLimits_direct A hYoneda _
      (preservesSmallLimits_localizationComposite hAdj h))⟩

end
end HigherToposTheory.PresentableRepresentability
