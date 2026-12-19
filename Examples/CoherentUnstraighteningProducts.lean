module

import HigherToposTheory

/-! Apply the public enrichment to a nonconstant representable and a genuine
degree-two parameter, and compute its slice maps and their composition. -/

open CategoryTheory EnrichedCategory HigherToposTheory MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open scoped Simplicial SimplicialUnstraightening

noncomputable section

namespace CoherentUnstraighteningProductsWitness

private abbrev triangle : SSet.{1} := Δ[2]
private abbrev W : SmallSimplicialCategory.{1} := SimplicialWalkingArrow.asSCat triangle
private abbrev x : W := SimplicialWalkingArrow.source triangle
private abbrev y : W := SimplicialWalkingArrow.target triangle
private abbrev R : SimplicialPresheaf W := enrichedHomPresheaf (𝟙 W) x
private abbrev E : SimplicialPresheaf W := SimplicialPresheaf.const W triangle
private abbrev P : SimplicialPresheaf W := SimplicialPresheaf.const W (triangle ⊗ triangle)
private abbrev base : coherentRealization.obj (simplicialNerveFunctor.obj W) ⟶ W :=
  coherentRealizationAdjunction.counit.app W

private def evaluate : R.ParameterizedTransformation E triangle where
  app _ := snd _ _
  naturality a b := by
    rw [SimplicialPresheaf.const_action]
    rfl

private def pair : E.ParameterizedTransformation P triangle where
  app _ := 𝟙 _
  naturality a b := by
    rw [SimplicialPresheaf.const_action, SimplicialPresheaf.const_action]
    rfl

example : Nonempty (R.value x _⦋2⦌) ∧ IsEmpty (R.value y _⦋2⦌) :=
  ⟨⟨PUnit.unit⟩, ⟨fun v ↦ v.property⟩⟩

private abbrev top : triangle _⦋2⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋2⦌)
private abbrev collapsed : triangle _⦋2⦌ :=
  stdSimplex.objEquiv.symm (SimplexCategory.const ⦋2⦌ ⦋2⦌ 0)

example :
    (evaluate.app x).app (op ⦋2⦌) ⟨PUnit.unit, top⟩ ≠
      (evaluate.app x).app (op ⦋2⦌) ⟨PUnit.unit, collapsed⟩ := by
  intro h
  change top = collapsed at h
  exact (by decide : (2 : Fin 3) ≠ 0)
    (congrArg (fun (f : ⦋2⦌ ⟶ ⦋2⦌) ↦ f.toOrderHom 2) (stdSimplex.objEquiv.symm.injective h))

private def evaluated :
    SliceParameterizedMap (R.unstraightening base) (E.unstraightening base) triangle :=
  ((coherentUnstraighteningEnrichedFunctor base).map ⟨R⟩ ⟨E⟩).app (op ⦋2⦌) evaluate

example : evaluated.val ≫ (E.unstraightening base).hom = fst _ _ ≫ (R.unstraightening base).hom :=
  evaluated.property

private theorem evaluated_val : evaluated.val = coherentUnstraighteningParameterizedMap R base evaluate :=
  coherentUnstraighteningEnrichedHom_app_val R base (op ⦋2⦌) evaluate

example :
    (((coherentUnstraighteningEnrichedFunctor base).map ⟨R⟩ ⟨P⟩).app (op ⦋2⦌) (evaluate.comp pair)).val =
      lift evaluated.val (snd _ _) ≫
        (((coherentUnstraighteningEnrichedFunctor base).map ⟨E⟩ ⟨P⟩).app (op ⦋2⦌) pair).val := by
  have hp := coherentUnstraighteningEnrichedHom_app_val E base (op ⦋2⦌) pair
  have h := coherentUnstraighteningEnrichedHom_app_val R base (op ⦋2⦌) (evaluate.comp pair)
  exact h.trans ((coherentUnstraighteningParameterizedMap_comp R base evaluate pair).trans
    (congrArg₂ (fun f g ↦ lift f (snd _ _) ≫ g) evaluated_val.symm hp.symm))

example :
    (((coherentUnstraighteningEnrichedFunctor base).map ⟨R⟩ ⟨R⟩).app (op ⦋2⦌)
      (SimplicialPresheaf.ParameterizedTransformation.id R triangle)).val =
      fst (R.unstraightening base).left triangle := by
  change ((coherentUnstraighteningEnrichedHom R base).app (op ⦋2⦌)
    (SimplicialPresheaf.ParameterizedTransformation.id R triangle)).val = _
  rw [coherentUnstraighteningEnrichedHom_app_val, coherentUnstraighteningParameterizedMap_id]

private abbrev face : ⦋1⦌ ⟶ ⦋2⦌ := SimplexCategory.δ 1

example :
    ((coherentUnstraighteningEnrichedHom R base).app (op ⦋1⦌)
      (evaluate.reparameterize (SSet.stdSimplex.map face))).val =
      (R.unstraightening base).left ◁ SSet.stdSimplex.map face ≫ evaluated.val := by
  rw [coherentUnstraighteningEnrichedHom_app_val, evaluated_val]
  exact coherentUnstraighteningParameterizedMap_reparameterize R base _ evaluate

example (f : SimplicialPresheafDiagram.mk R ⟶ SimplicialPresheafDiagram.mk E) :
    SimplicialPresheafDiagram.enrichedUnitHomEquiv _ _ f ≫
      (coherentUnstraighteningEnrichedFunctor base).map _ _ =
    sliceEnrichedUnitHomEquiv _ _ ((coherentUnstraighteningFunctor base).map f) :=
  coherentUnstraighteningEnrichedFunctor_unitHom base f

end CoherentUnstraighteningProductsWitness
