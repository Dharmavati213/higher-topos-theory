module

import all HigherToposTheory.Chapter5.PresentableRepresentability.RepresentabilityAndLimits
import all HigherToposTheory.Chapter4.OppositeLimitDiagrams
import all HigherToposTheory.Chapter4.SpacesLimitExistence
import all HigherToposTheory.Chapter5.FactorizationSystems
import all HigherToposTheory.Chapter5.IndAmbientCones
import all HigherToposTheory.Chapter5.PrintedYonedaLimits
import all HigherToposTheory.Chapter5.SmallLimitsOpposite
import all HigherToposTheory.Chapter5.PresheafAmbient

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial

universe u v

namespace HigherToposTheory.PresentableRepresentability

noncomputable section

private abbrev U := SSet.uliftFunctor.{u+2,u+1}

private theorem small_op {K : SSet.{v}} [hK : FunctorToTypes.Small.{u} K] :
    FunctorToTypes.Small.{u} K.op := fun d ↦
  small_of_injective (SSet.opObjEquiv (X := K) (n := d)).injective

set_option backward.isDefEq.respectTransparency false in
private theorem final_lift_iff {X : SSet.{u+1}} (x : X _⦋0⦌) :
    IsFinal (U.obj X) (ULift.up x) ↔ IsFinal X x := by
  rw [isFinal_iff_isInitial_op, isFinal_iff_isInitial_op]
  exact IndAmbient.isInitial_lift_iff.{u+1,u+2} (SSet.opObjEquiv.symm x)

set_option backward.isDefEq.respectTransparency false in
private theorem limit_lift_reflect {K B : SSet.{u+1}} (q : simplicialLeftCone K ⟶ B)
    (hq : IsLimitDiagram ((printedYonedaLiftedConeIso K).inv ≫ U.map q)) :
    IsLimitDiagram q := by
  let p := simplicialLeftConeDiagram.app K ≫ q
  let c := (simplicialOvercategoryVertexEquiv p).symm ⟨q, rfl⟩
  let x := (simplicialOvercategoryIsoShared p).hom.app (op ⦋0⦌) c
  let q' := (printedYonedaLiftedConeIso K).inv ≫ U.map q
  have hq' : simplicialLeftConeDiagram.app (U.obj K) ≫ q' = U.map p := by
    rw [← Category.assoc, printedYonedaLiftedConeIso_diagram, ← Functor.map_comp]
  let e := uliftLeftJoinExtensionsIso.{u+1,u+2} p
  have he : e.hom.app (op ⦋0⦌) (ULift.up x) =
      (Under.homMk q' hq' : (leftJoinExtensions (U.map p)) _⦋0⦌) := by
    apply Under.UnderMorphism.ext
    rw [show x = Under.homMk q rfl from sharedConeVertex _ _ _]
    simp only [e, uliftLeftJoinExtensionsIso, NatIso.ofComponents_hom_app]
    change (q' ≫ 𝟙 _ : _ ⟶ _) = q'
    exact Category.comp_id _
  let c' := (simplicialOvercategoryVertexEquiv (U.map p)).symm ⟨q', hq'⟩
  have hc' : IsInfinityLimit (U.map p) c' := by
    rw [isInfinityLimit_iff_isLimitDiagram, show c' =
      (simplicialOvercategoryVertexEquiv (U.map p)).symm ⟨q', hq'⟩ from rfl, Equiv.apply_symm_apply]
    exact hq
  have hf : IsFinal (leftJoinExtensions (U.map p)) (e.hom.app (op ⦋0⦌) (ULift.up x)) := by
    rw [he, ← sharedConeVertex (U.map p) q' hq']
    exact IsFinal.map_iso hc' (simplicialOvercategoryIsoShared (U.map p))
  have hf' := IsFinal.map_iso hf e.symm
  change IsFinal _ (e.inv.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) (ULift.up x))) at hf'
  rw [Iso.hom_inv_id_app_apply] at hf'
  have h := IsFinal.map_iso ((final_lift_iff x).1 hf') (simplicialOvercategoryIsoShared p).symm
  change IsFinal _ ((simplicialOvercategoryIsoShared p).inv.app (op ⦋0⦌)
    ((simplicialOvercategoryIsoShared p).hom.app (op ⦋0⦌) c)) at h
  rwa [Iso.hom_inv_id_app_apply] at h

set_option backward.isDefEq.respectTransparency false in
/-- The original preservation property controls the ambient lifted functor
on every cone of the original smallness bound. -/
theorem enlarged_preservesSmallLimits {P : SSet.{u+1}}
    {F : P ⟶ spaces.{u}} (hF : PreservesSmallLimits F)
    {K : SSet.{u+2}} [hK : FunctorToTypes.Small.{u} K]
    (c : simplicialLeftCone K ⟶ U.obj P) (hc : IsLimitDiagram c) :
    IsLimitDiagram (c ≫ U.map F ≫ spacesValueUniverseLift) := by
  let : FunctorToTypes.Small.{u+1} K := fun d ↦ by
    let : Small.{u} (K.obj d) := hK d
    exact Small.mk' ((equivShrink (K.obj d)).trans Equiv.ulift.{u+1}.symm)
  let J := FunctorToTypes.shrink.{u+1} K
  let e := IndAmbient.shrinkLiftIso.{u+1,u+2} K
  let : FunctorToTypes.Small.{u} J := fun d ↦
    small_of_injective ((e.app d).toEquiv.injective.comp ULift.up_injective)
  let t := simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u+2}) ×ₘ e.hom)
  let E := printedYonedaLiftedConeIso J
  let ff := fullyFaithfulSSetULift.{u+1,u+2}
  let q := ff.preimage (E.hom ≫ t ≫ c)
  have hq : E.inv ≫ U.map q = t ≫ c := by
    rw [ff.map_preimage, Iso.inv_hom_id_assoc]
  have hl : IsLimitDiagram q := limit_lift_reflect q
    (hq.symm ▸ (isLimitDiagram_iff_of_iso_left e c).2 hc)
  have hh := (isLimitDiagram_enlargedCone_iff (q ≫ F)).2 (hF q hl)
  apply (isLimitDiagram_iff_of_iso_left e (c ≫ U.map F ≫ spacesValueUniverseLift)).1
  change IsLimitDiagram (t ≫ c ≫ U.map F ≫ spacesValueUniverseLift)
  rw [← Category.assoc t, ← hq]
  change IsLimitDiagram ((E.inv ≫ U.map q) ≫ U.map F ≫ spacesValueUniverseLift)
  rw [Category.assoc, ← Functor.map_comp_assoc]
  exact hh

private abbrev reverseFunctor {P D : SSet.{v}} (f : P.op ⟶ D) : P ⟶ D.op :=
  (SSet.opFunctorCompOpFunctorIso.app P).inv ≫ SSet.opFunctor.map f

set_option backward.isDefEq.respectTransparency false in
/-- Dualizing a functor that preserves limits turns the original small
colimit cones into colimit cones under the actual opposite functor. -/
theorem reverseFunctor_preservesSmallColimits {P D : SSet.{v}} (f : P.op ⟶ D)
    (hF : ∀ {K : SSet.{v}} [FunctorToTypes.Small.{u} K]
      (q : simplicialLeftCone K ⟶ P.op), IsLimitDiagram q → IsLimitDiagram (q ≫ f)) :
    PresheafAmbient.PreservesSmallColimits.{u} (reverseFunctor f) := by
  intro K hK c hc
  let : FunctorToTypes.Small.{u} K.op := small_op
  let q := oppositeCoconeDiagram c
  have hq := @hF K.op (small_op (K := K)) q ((isColimitDiagram_iff_isLimitDiagram_opposite c).1 hc)
  apply (isColimitDiagram_iff_isLimitDiagram_opposite _).2
  rw [oppositeCoconeDiagram_postcomp]
  apply (isLimitDiagram_iff_of_iso_right (SSet.opFunctorCompOpFunctorIso.app D) _).1
  change IsLimitDiagram (q ≫ SSet.opFunctor.map (reverseFunctor f) ≫
    (SSet.opFunctorCompOpFunctorIso.app D).hom)
  have he : SSet.opFunctor.map (reverseFunctor f) ≫
      (SSet.opFunctorCompOpFunctorIso.app D).hom = f := by
    change SSet.opFunctor.map ((SSet.opFunctorCompOpFunctorIso.app P).inv ≫ SSet.opFunctor.map f) ≫ _ = _
    have hn : SSet.opFunctor.map (SSet.opFunctor.map f) ≫
        (SSet.opFunctorCompOpFunctorIso.app D).hom =
      (SSet.opFunctorCompOpFunctorIso.app P.op).hom ≫ f :=
      SSet.opFunctorCompOpFunctorIso.hom.naturality f
    rw [Functor.map_comp, Category.assoc, hn, ← Category.assoc]
    have hi : SSet.opFunctor.map (SSet.opFunctorCompOpFunctorIso.app P).inv =
        (SSet.opFunctorCompOpFunctorIso.app P.op).inv := rfl
    rw [hi, Iso.inv_hom_id, Category.id_comp]
  rwa [he]

set_option backward.isDefEq.respectTransparency false in
/-- The actual opposite of the ambient value classifier has the small
colimits required by the printed Yoneda universal property. -/
theorem spacesOpposite_admitsSmallColimits : PresheafAmbient.AdmitsSmallColimits.{u}
    (spaces.{u+1}).op := by
  intro K hK d
  let : FunctorToTypes.Small.{u} K.op := small_op
  let : FunctorToTypes.Small.{u+1} K.op := fun n ↦ by
    let : Small.{u} (K.op.obj n) := (small_op (K := K)) n
    exact Small.mk' ((equivShrink (K.op.obj n)).trans Equiv.ulift.{u+1}.symm)
  let E := SSet.opFunctorCompOpFunctorIso.app spaces.{u+1}
  obtain ⟨q, hq, _, hq'⟩ := exists_limitDiagram_spaces (SSet.opFunctor.map d ≫ E.hom)
  let e := simplicialOvercategoryVertexEquiv (SSet.opFunctor.map d ≫ E.hom)
  let p : _ := e.symm ⟨q, hq⟩
  have hz : IsInfinityLimit (SSet.opFunctor.map d ≫ E.hom) p := by
    apply (isInfinityLimit_iff_isLimitDiagram _ _).2
    change IsLimitDiagram (e p).val
    have hEq : (e p).val = q := congrArg Subtype.val (e.apply_symm_apply ⟨q, hq⟩)
    rw [hEq]
    exact hq'
  obtain ⟨c, hc⟩ := (exists_isInfinityColimit_iff_exists_isInfinityLimit_op d E).2 ⟨p, hz⟩
  exact ⟨(simplicialUndercategoryVertexEquiv d c).val,
    (simplicialUndercategoryVertexEquiv d c).property,
    (isInfinityColimit_iff_isColimitDiagram d c).1 hc⟩

end
end HigherToposTheory.PresentableRepresentability
