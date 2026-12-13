module

public import HigherToposTheory.Chapter1.HomotopyGroupBasepointPaths
public import HigherToposTheory.Chapter1.SingularEvaluationCounitCubes

/-!
# Singular evaluation at arbitrary realized basepoints

For the geometric comparison in [HTT p. 19](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=37)
and [Remark 1.2.10.2, p. 43](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=61),
every realized point is joined by a path to a realized vertex. The natural
basepoint change transports positive-degree surjectivity of evaluation from
that vertex to the chosen point.
-/

public section

open CategoryTheory SSet Simplicial

universe u

namespace HigherToposTheory

/-- The actual evaluation counit induces a surjective homomorphism at every
realized basepoint in every positive degree. -/
theorem singularEvaluationCounit_homotopyGroupMap_surjective_at {X : TopCat.{u}}
    (z : |TopCat.toSSet.obj X|) (n : ℕ) :
    Function.Surjective (homotopyGroupMap (sSetTopAdj.counit.app X).hom z n) := by
  let e := realizationComponentEquiv (TopCat.toSSet.obj X)
  obtain ⟨v, hv⟩ := π₀.mk_surjective (e.symm (ZerothHomotopy.mk z))
  have hc : ZerothHomotopy.mk (realizedVertex v) = ZerothHomotopy.mk z := by
    rw [← realizationComponentEquiv_mk]
    change e (π₀.mk v) = _
    rw [hv, Equiv.apply_symm_apply]
  obtain ⟨γ⟩ : Joined (realizedVertex v) z := Quotient.exact hc
  exact (homotopyGroupMap_surjective_iff_of_path (sSetTopAdj.counit.app X).hom γ n).mp
    (singularEvaluationCounit_homotopyGroupMap_surjective v n)

end HigherToposTheory
