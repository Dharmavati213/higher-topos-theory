module

import all HigherToposTheory.Chapter5.PresentableRepresentability.OppositeYonedaModel
import all HigherToposTheory.Chapter5.PresentableRepresentability.StrictNerveYoneda
import all HigherToposTheory.Chapter5.PresentableRepresentability.FullyFaithfulYonedaRestriction
import all HigherToposTheory.Chapter5.PrintedOppositeYonedaRestriction
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness

open CategoryTheory EnrichedCategory Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.SimplicialPresheaf.Correspondence (apex asSCat)
open scoped Simplicial

universe u

namespace HigherToposTheory.PresentableRepresentability

noncomputable section

private abbrev U := SSet.uliftFunctor.{u+1,u}
private abbrev V := SSet.uliftFunctor.{u+2,u+1}
private abbrev N := simplicialNerveFunctor.{u}

/-- Coherent compatibility of a strict nerve Hom diagram with value lift.
The enriched category on the right is the actual widened category. -/
def StrictNerveValueLiftCoherence : Prop :=
  ∀ (B : SmallSimplicialCategory.{u}) (a : B) (h : ∀ x, (x ⟶[SSet.{u}] a).KanComplex),
    AreHomotopic
      (V.map (SSet.opFunctor.map (coherentYonedaLiftNerveIso B).hom) ≫
        strictNerveRepresentable (coherentYonedaLiftObject a)
          (fun x ↦ (kanComplex_ulift_iff _).2 (h x.down)))
      (V.map ((liftedOpposite (N.obj B)).inv ≫ strictNerveRepresentable a h) ≫
        spacesValueUniverseLift)

set_option backward.isDefEq.respectTransparency false in
private theorem model_strict_restriction (A : SSet.{u})
    (P : SimplicialPresheaf (realizationSingularCategory A))
    (hP : ∀ x, (P.value x).KanComplex) :
    oppositeBaseInModel A P ≫ (liftedOpposite (N.obj (asSCat P))).inv ≫
      strictNerveRepresentable (apex P) (fun x ↦ correspondence_kan P (modelKan A) hP x _) =
        presheafInModel A P hP := by
  let ψ := spaceUnit A ≫ N.map (enrichedOldInclusion P)
  have hψ : oppositeBaseInModel A P ≫ (liftedOpposite (N.obj (asSCat P))).inv =
      U.map (SSet.opFunctor.map ψ) := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro a
    rfl
  have hAct := modelAction_reversed A P hP
  have he := modelAction_eq A P hP
  rw [he] at hAct
  apply reversedPresheaf_injective
  rw [hAct, ← Category.assoc (oppositeBaseInModel A P), hψ]
  unfold strictNerveRepresentable
  rw [← Category.assoc, ← Functor.map_comp, reversedPresheaf_from_label]
  change U.map ψ ≫ _ = actualBaseInModel A P ≫ _
  rw [Functor.map_comp]

set_option backward.isDefEq.respectTransparency false in
/-- The locally Kan nerve comparison and strict value lift comparison
apply to the exact original presheaf model. -/
theorem strictModelRepresentableValueLift_of_nerve
    (hLift : StrictNerveValueLiftCoherence.{u}) : StrictModelRepresentableValueLift.{u} := by
  intro A P hP
  let B := asSCat P
  let D := coherentYonedaLift B
  let a := apex P
  let t := oppositeBaseInModel A P
  let e := SSet.opFunctor.mapIso (coherentYonedaLiftNerveIso B)
  let x : (U.obj (N.obj B)).op _⦋0⦌ := SSet.opObjEquiv.symm
    (show (U.obj (N.obj B)) _⦋0⦌ from ULift.up ((coherentNerveVertexEquiv B).symm a))
  let hB := correspondence_kan P (modelKan A) hP
  let hD (x y : D) := (kanComplex_ulift_iff _).2 (hB x.down y.down)
  let : (N.obj B).Quasicategory := nerve_quasicategory_of_locallyKan B hB
  let : (U.obj (N.obj B)).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : (U.obj (N.obj B)).op.Quasicategory := quasicategory_op
  let : (simplicialNerveFunctor.obj D).Quasicategory := nerve_quasicategory_of_locallyKan D hD
  let : (simplicialNerveFunctor.obj D).op.Quasicategory := quasicategory_op
  have hff : SimplicialMap.IsFullyFaithful e.hom :=
    ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_isIso e.hom)).1
  have hx : e.hom.app (op ⦋0⦌) x =
      SSet.opObjEquiv.symm ((coherentNerveVertexEquiv D).symm (coherentYonedaLiftObject a)) := by
    apply SSet.opObjEquiv.injective
    apply (coherentNerveVertexEquiv D).injective
    change coherentNerveVertexEquiv D ((coherentYonedaLiftNerveIso B).hom.app (op ⦋0⦌)
      (ULift.up ((coherentNerveVertexEquiv (asSCat P)).symm a))) = coherentNerveVertexEquiv D ((coherentNerveVertexEquiv D).symm _)
    rw [coherentYonedaLiftNerveIso_vertex, Equiv.apply_symm_apply]
    exact ((coherentNerveVertexEquiv D).apply_symm_apply (coherentYonedaLiftObject a)).symm
  have hR := fullyFaithful_covariantYonedaRestriction e.hom hff x
  rw [hx] at hR
  have hN := printedCovariantYonedaRestriction_homotopic_strictNerve D hD (coherentYonedaLiftObject a)
  have hUp := hR.trans (hN.comp_left (V.map e.hom))
  have hS := hLift B a (fun y ↦ hB y a)
  have hT := (hUp.trans hS).comp_left (V.map t)
  have hEq := model_strict_restriction A P hP
  have hComp : V.map t ≫ V.map ((liftedOpposite (N.obj B)).inv ≫ strictNerveRepresentable a (fun y ↦ hB y a)) ≫
      spacesValueUniverseLift = V.map (presheafInModel A P hP) ≫ spacesValueUniverseLift := by
    rw [← Functor.map_comp_assoc, hEq]
  exact hComp ▸ hT

end
end HigherToposTheory.PresentableRepresentability
