module

import HigherToposTheory

/-! The recognition criterion and the equational theories are usable from the Book root. A theory
without operations and equations has the category of sets as its category of models. -/

open CategoryTheory FirstOrder HigherToposTheory

example : List Lean.Name :=
  [``IsOrdinaryIndCompletion.equivalenceCompInclusion, ``IsOrdinaryIndCompletion.compEquivalence,
    ``IsOrdinaryIndCompletion.exists_isCategoricalEquivalence_indObjects_nerve,
    ``isOrdinaryIndCompletion_finitelyPresentedGroupsInclusion,
    ``indSmallModelFinitelyPresentedGroupsEquiv,
    ``exists_isCategoricalEquivalence_indObjects_nerve_groups,
    ``EquationalTheory.modelsEquivIndFinitelyPresentedInclusion,
    ``EquationalTheory.finitelyPresentedModelsInclusionCompEquivInd,
    ``EquationalTheory.exists_isCategoricalEquivalence_indObjects_nerve_models]

private def pureSets : EquationalTheory.{0} where
  signature := Language.empty
  isAlgebraic := inferInstance
  equations _ := ∅

/-- The universal property of a presentation computes morphisms out of a free model. -/
private noncomputable example (X : Type) (M : pureSets.Model) :
    (EquationalTheory.presented (T := pureSets) (X := X) ∅ ⟶ M) ≃ (X → M) :=
  (EquationalTheory.presentedHomEquiv M).trans
    ⟨fun f ↦ f.1, fun f ↦ ⟨f, fun _ h ↦ h.elim⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

private noncomputable def freeModel (X : Type) [Finite X] :
    EquationalTheory.FinitelyPresentedModels pureSets :=
  ⟨EquationalTheory.presented (X := X) ∅,
    EquationalTheory.isFinitelyPresented_presented Set.finite_empty⟩

/-- A finite set gives a finitely presentable object, and a representable Ind-object. -/
example (X : Type) [Finite X] : IsFinitelyPresentable.{0} (freeModel X).obj ∧
    Nonempty ((EquationalTheory.modelsEquivIndFinitelyPresented pureSets).functor.obj
      (freeModel X).obj ≅ Ind.yoneda.obj (freeModel X)) :=
  ⟨(EquationalTheory.isFinitelyPresentable_iff _).2 (freeModel X).property,
    ⟨(EquationalTheory.finitelyPresentedModelsInclusionCompEquivInd pureSets).app (freeModel X)⟩⟩
