module

public import HigherToposTheory.Chapter1.SimplicialGeometricComponents
import all HigherToposTheory.Chapter1.SimplicialGeometricComponents

/-!
# The singular evaluation counit on points and components

The geometric model comparison of [HTT p. 19](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=37),
used in [Remark 1.2.10.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=61),
uses the evaluation map `|Sing X| ⟶ X`. The right triangle of the realization and
singular adjunction computes this map on each realized vertex. Passing to
components identifies the induced map using the existing component equivalences
for realization and singular complex.
-/

public section

open CategoryTheory SSet Simplicial Opposite

universe u

namespace HigherToposTheory
noncomputable section

/-- Evaluation recovers the point corresponding to each singular vertex. -/
theorem singularEvaluationCounit_realizedVertex {X : TopCat.{u}} (p : (TopCat.toSSet.obj X) _⦋0⦌) :
    (sSetTopAdj.counit.app X) (realizedVertex p) = TopCat.toSSetObj₀Equiv p := by
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (sSetTopAdj.right_triangle_components X) (op ⦋0⦌)) p
  exact congrArg TopCat.toSSetObj₀Equiv h

/-- Every point is the evaluation of a realized singular vertex. -/
theorem singularEvaluationCounit_surjective (X : TopCat.{u}) :
    Function.Surjective (sSetTopAdj.counit.app X) := by
  intro x
  exact ⟨realizedVertex (TopCat.toSSetObj₀Equiv.symm x),
    (singularEvaluationCounit_realizedVertex _).trans (TopCat.toSSetObj₀Equiv.apply_symm_apply x)⟩

/-- The actual counit map on components agrees with the singular component comparison. -/
theorem singularEvaluationCounit_components (X : TopCat.{u}) (p : (TopCat.toSSet.obj X).π₀) :
    zerothHomotopyMap (sSetTopAdj.counit.app X).hom
      (realizationComponentEquiv (TopCat.toSSet.obj X) p) = TopCat.zerothHomotopyEquiv.symm p := by
  obtain ⟨v, rfl⟩ := π₀.mk_surjective p
  rw [realizationComponentEquiv_mk, TopCat.zerothHomotopyEquiv_symm_mk]
  exact congrArg ZerothHomotopy.mk (singularEvaluationCounit_realizedVertex v)

/-- Evaluation induces a bijection on path components. -/
theorem singularEvaluationCounit_components_bijective (X : TopCat.{u}) :
    Function.Bijective (zerothHomotopyMap (sSetTopAdj.counit.app X).hom) := by
  let e := realizationComponentEquiv (TopCat.toSSet.obj X)
  have h : zerothHomotopyMap (sSetTopAdj.counit.app X).hom =
      (e.symm.trans TopCat.zerothHomotopyEquiv.symm : ZerothHomotopy |TopCat.toSSet.obj X| ≃ _) := by
    funext q
    obtain ⟨p, rfl⟩ := e.surjective q
    simpa only [Equiv.trans_apply, Equiv.symm_apply_apply] using singularEvaluationCounit_components X p
  rw [h]
  exact (e.symm.trans TopCat.zerothHomotopyEquiv.symm).bijective

end
end HigherToposTheory
