module

public import HigherToposTheory.Chapter1.FunctorSimplicialSets
public import HigherToposTheory.Chapter3.CartesianExponentials
import Mathlib.CategoryTheory.Adjunction.Mates

/-!
# Taking opposites of functor simplicial sets

Opposition preserves the chosen Cartesian products of simplicial sets. The
mate of the product comparison identifies the opposite of a functor
simplicial set with the functor simplicial set on the opposite source and
target. Evaluation under this isomorphism uses the original vertex.
-/

public section

open CategoryTheory Limits SSet MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open scoped Simplicial

universe u

namespace HigherToposTheory

private noncomputable def oppositeTensorLeftIso (A : SSet.{u}) :
    (curriedTensor SSet.{u}).obj A.op ⋙ opFunctor ≅
      opFunctor ⋙ (curriedTensor SSet.{u}).obj A := by
  letI : PreservesLimits opFunctor.{u} := SSet.opEquivalence.toAdjunction.rightAdjoint_preservesLimits
  exact prodComparisonNatIso opFunctor A.op ≪≫
    Functor.isoWhiskerLeft opFunctor
      ((curriedTensor SSet.{u}).mapIso (SSet.opFunctorCompOpFunctorIso.app A))

/-- Opposing a functor simplicial set opposes its source and target. -/
noncomputable def functorSimplicialSetOpIso (A D : SSet.{u}) :
    (functorSimplicialSet A D).op ≅ functorSimplicialSet A.op D.op :=
  (conjugateIsoEquiv (SSet.opEquivalence.toAdjunction.comp (ihom.adjunction A))
    ((ihom.adjunction A.op).comp SSet.opEquivalence.toAdjunction) (oppositeTensorLeftIso A)).app D

set_option backward.isDefEq.respectTransparency false in
/-- The opposite functor isomorphism compares evaluations at the same vertex. -/
theorem functorSimplicialSetOpIso_hom_evalAtVertex {A : SSet.{u}} (a : A _⦋0⦌)
    (D : SSet.{u}) :
    (functorSimplicialSetOpIso A D).hom ≫ evalAtVertex (opObjEquiv.symm a) D.op =
      opFunctor.map (evalAtVertex a D) := by
  let X := (ihom A).obj D
  let e : X.op ≅ (ihom A.op).obj D.op := functorSimplicialSetOpIso A D
  let j := SSet.opFunctorCompOpFunctorIso
  let t := lift (SSet.const (opObjEquiv.symm a)) (𝟙 X.op)
  have hMate := conjugateEquiv_counit
    (SSet.opEquivalence.toAdjunction.comp (ihom.adjunction A))
    ((ihom.adjunction A.op).comp SSet.opEquivalence.toAdjunction)
    (oppositeTensorLeftIso A).hom D
  have hUncurry : opFunctor.map (uncurry e.hom) ≫ (j.app D).hom =
      CartesianMonoidalCategory.prodComparison opFunctor A.op X.op ≫ ((j.app A).hom ▷ X.op.op) ≫
        (A ◁ (j.app X).hom) ≫ (ihom.ev A).app D := by
    rw [uncurry_eq, Functor.map_comp, Category.assoc]
    rw [Adjunction.comp_counit_app, Adjunction.comp_counit_app] at hMate
    change opFunctor.map (A.op ◁ e.hom) ≫
      opFunctor.map ((ihom.ev A.op).app D.op) ≫ (j.app D).hom =
      (CartesianMonoidalCategory.prodComparison opFunctor A.op X.op ≫
      ((j.app A).hom ▷ X.op.op)) ≫ (A ◁ (j.app X).hom) ≫ (ihom.ev A).app D at hMate
    simpa only [Category.assoc] using hMate
  have hConst : opFunctor.map (SSet.const (opObjEquiv.symm a) : X.op ⟶ A.op) ≫ (j.app A).hom =
      (j.app X).hom ≫ SSet.const a := by
    ext n x
    rfl
  have hPoint : opFunctor.map t ≫ CartesianMonoidalCategory.prodComparison opFunctor A.op X.op ≫
      ((j.app A).hom ▷ X.op.op) ≫ (A ◁ (j.app X).hom) =
        (j.app X).hom ≫ lift (SSet.const a) (𝟙 X) := by
    apply CartesianMonoidalCategory.hom_ext
    · simpa [t, ← Functor.map_comp_assoc, ← Functor.map_comp] using hConst
    · simp [t, ← Functor.map_comp_assoc]
  apply SSet.opEquivalence.fullyFaithfulFunctor.map_injective
  apply (cancel_mono (j.app D).hom).1
  change opFunctor.map (e.hom ≫ evalAtVertex (opObjEquiv.symm a) D.op) ≫ (j.app D).hom =
    opFunctor.map (opFunctor.map (evalAtVertex a D)) ≫ (j.app D).hom
  have hEval : e.hom ≫ evalAtVertex (opObjEquiv.symm a) D.op = t ≫ uncurry e.hom :=
    comp_evalAtVertex _ _
  rw [hEval, Functor.map_comp, Category.assoc, hUncurry]
  have hNat : opFunctor.map (opFunctor.map (evalAtVertex a D)) ≫ (j.app D).hom =
      (j.app X).hom ≫ evalAtVertex a D := j.hom.naturality (evalAtVertex a D)
  rw [hNat, ← Category.id_comp (evalAtVertex a D), comp_evalAtVertex, uncurry_id_eq_ev]
  simpa only [t, Category.assoc, Category.comp_id] using
    congrArg (fun g ↦ g ≫ (ihom.ev A).app D) hPoint

end HigherToposTheory
