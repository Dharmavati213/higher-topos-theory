module

import all HigherToposTheory.Chapter5.PresentableRepresentability.RelativeYonedaRestriction
import all HigherToposTheory.Chapter5.PresentableRepresentability.LocalizationDescent
import all HigherToposTheory.Chapter5.PresentableRepresentability.PresheafRepresentability
import all HigherToposTheory.Chapter5.PrintedOppositeYonedaRestriction
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness
import all HigherToposTheory.Chapter4.GeometricUniverseLift

open CategoryTheory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.SimplicialPresheaf.Correspondence (apex asSCat)
open scoped Simplicial

universe u

namespace HigherToposTheory.PresentableRepresentability

noncomputable section

private abbrev U := SSet.uliftFunctor.{u+1,u}
private abbrev V := SSet.uliftFunctor.{u+2,u+1}
private abbrev N := simplicialNerveFunctor.{u}

/-- The comparison on the exact locally Kan correspondence, its original
base and chosen presheaf apex. -/
def StrictModelRepresentableValueLift : Prop :=
  ∀ (A : SSet.{u}) (P : SimplicialPresheaf (realizationSingularCategory A))
    (hP : ∀ x, (P.value x).KanComplex),
    AreHomotopic
      (V.map (oppositeBaseInModel A P) ≫ printedCovariantYonedaRestriction
        (SSet.opObjEquiv.symm (ULift.up ((coherentNerveVertexEquiv (asSCat P)).symm (apex P)))))
      (V.map (presheafInModel A P hP) ≫ spacesValueUniverseLift)

set_option backward.isDefEq.respectTransparency false in
private theorem originalModel_coherentRestriction (A : SSet.{u})
    (P : SimplicialPresheaf (realizationSingularCategory A))
    (hP : ∀ x, (P.value x).KanComplex)
    (hstrict : StrictModelRepresentableValueLift.{u}) :
    AreHomotopic (printedOppositeYonedaRepresentedDiagram A (presheafInModel A P hP))
      (V.map (presheafInModel A P hP) ≫ spacesValueUniverseLift) := by
  let Q := U.obj (N.obj (asSCat P))
  let M := U.obj (N.obj (NativeCoherentOpposite.O (realizationSingularCategory A)))
  let : Q.Quasicategory := (quasicategory_ulift_iff _).2
    (nerve_quasicategory_of_locallyKan _ (correspondence_kan P (modelKan A) hP))
  let : Q.op.Quasicategory := quasicategory_op
  let : (printedPresheaves A).Quasicategory := inferInstance
  let : (printedPresheaves A).op.Quasicategory := quasicategory_op
  let : M.Quasicategory := (quasicategory_ulift_iff _).2
    (nerve_quasicategory_of_locallyKan _ (oldKan (modelKan A)))
  let : ((ihom M).obj spaces.{u}).op.Quasicategory := quasicategory_op
  let q := modelYoneda P (modelKan A) hP
  let i := oldRestrictionMap P
  let r := modelPresheafRestriction A
  let t := oppositeBaseInModel A P
  let a : Q.op _⦋0⦌ := SSet.opObjEquiv.symm (ULift.up ((coherentNerveVertexEquiv (asSCat P)).symm (apex P)))
  have ht : t ≫ SSet.opFunctor.map (q ≫ i ≫ r) = printedOppositeYonedaEmbedding A := by
    change (liftedOpposite A).hom ≫ SSet.opFunctor.map (actualBaseInModel A P) ≫
        SSet.opFunctor.map (q ≫ i ≫ r) = (liftedOpposite A).hom ≫
          SSet.opFunctor.map (printedYonedaEmbedding A)
    rw [← Functor.map_comp, actualModelYoneda]
  have ha : (SSet.opFunctor.map (q ≫ i ≫ r)).app (op ⦋0⦌) a =
      SSet.opObjEquiv.symm (functionSpaceVertexEquiv _ _ (presheafInModel A P hP)) := by
    change SSet.opObjEquiv.symm ((q ≫ i ≫ r).app (op ⦋0⦌) (ULift.up ((coherentNerveVertexEquiv (asSCat P)).symm (apex P)))) = _
    exact congrArg SSet.opObjEquiv.symm (actualModelYoneda_at_apex A P hP)
  have hRel := covariantYonedaRestriction_homotopic_on_base t
    (SSet.opFunctor.map (q ≫ i ≫ r)) a (fun s ↦ by
      rw [← Category.assoc, Functor.map_comp, Functor.map_comp, rightMappingMap_comp]
      refine simplicialGeometricWeakEquivalences.comp_mem _ _ ?_ ?_
      · let t₀ := (liftedOpposite A).hom ≫ SSet.opFunctor.map (U.map (spaceUnit A))
        have ht₀ : t = t₀ ≫ SSet.opFunctor.map (nerveOldInclusion P) := by
          simp [t, t₀, oppositeBaseInModel, actualBaseInModel, Category.assoc, Functor.map_comp]
        rw [ht₀]
        exact modelYoneda_op_old_geometric P (modelKan A) hP (t₀.app (op ⦋0⦌) s)
      · have hr : SSet.categoricalEquivalences r :=
          (SSet.categoricalEquivalences_iff_pre (oldPresentation A)).1
            (oldPresentation_isCategoricalEquivalence A) spaces.{u}
        exact geometric_rightMap_of_categorical _ ((SSet.categoricalEquivalences_op_iff r).2 hr) _ _)
  change AreHomotopic (V.map t ≫ printedCovariantYonedaRestriction a)
    (V.map (t ≫ SSet.opFunctor.map (q ≫ i ≫ r)) ≫
      printedCovariantYonedaRestriction ((SSet.opFunctor.map (q ≫ i ≫ r)).app (op ⦋0⦌) a)) at hRel
  rw [ht, ha] at hRel
  exact hRel.symm.trans (hstrict A P hP)

set_option backward.isDefEq.respectTransparency false in
/-- The comparison on the explicit strict model is enough to recover the
coherent corrected opposite Yoneda statement on the original presheaf. -/
theorem printedOppositeYonedaCoherence_of_strictModel
    (hstrict : StrictModelRepresentableValueLift.{u}) : PrintedOppositeYonedaCoherence.{u} := by
  intro A f
  let P := singularPresheaf (strictOriginalPresheaf f)
  let hP := singularPresheaf_kan (strictOriginalPresheaf f)
  let g := presheafInModel A P hP
  have hm : AreHomotopic f g := originalModel_homotopic f
  obtain ⟨iso⟩ := Quotient.exact ((areHomotopic_iff_functionSpaceIsoClass_eq f g).1 hm)
  have hv : IsIso iso.hom := inferInstance
  obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom iso.hom
  have hi : IsIso (SSet.HomotopyCategory.homMk e) := he.symm ▸ hv
  have hVert := (printedCovariantYonedaRestriction_homotopic_of_edge e hi).comp_left
    (V.map (printedOppositeYonedaEmbedding A))
  change AreHomotopic (printedOppositeYonedaRepresentedDiagram A f)
    (printedOppositeYonedaRepresentedDiagram A g) at hVert
  have hLift : AreHomotopic (V.map f ≫ spacesValueUniverseLift) (V.map g ≫ spacesValueUniverseLift) :=
    ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
      (functionSpaceIsoClass_ulift_eq ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hm))).comp_right _
  exact hVert.trans ((originalModel_coherentRestriction A P hP hstrict).trans hLift.symm)

end
end HigherToposTheory.PresentableRepresentability
