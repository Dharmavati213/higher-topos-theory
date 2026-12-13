module

public import HigherToposTheory.Chapter1.LabeledResolutionApproximation
public import HigherToposTheory.Chapter1.SingularEvaluationCounitBasepoints

/-!
# Weak homotopy equivalence of ordinary singular evaluation

Relative simplicial approximation supplies the missing representatives in
the kernel argument for the actual ordinary realization–singular counit.
Together with its path-component comparison, positive-degree surjectivity
and basepoint transfer, this proves the evaluation part of the ordinary
topological comparison in [HTT p. 19](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=37).
-/

public section

open CategoryTheory SSet Simplicial
open scoped unitInterval Topology Topology.Homotopy

universe u

namespace HigherToposTheory

open RealizedGrid

/-- The actual evaluation map is injective on each positive homotopy group
at a realized singular vertex. -/
theorem singularEvaluationCounit_homotopyGroupMap_injective {X : TopCat.{u}}
    (v : (TopCat.toSSet.obj X) _⦋0⦌) (n : ℕ) :
    Function.Injective (homotopyGroupMap (sSetTopAdj.counit.app X).hom (realizedVertex v) n) := by
  apply (injective_iff_map_eq_one _).mpr
  intro w
  refine Quotient.inductionOn w ?_
  intro q hq
  obtain ⟨m, a, r, ha, hr⟩ := exists_simplicialRepresentative v (n + 1) q
  have he : (⟦q⟧ : π_ (n + 1) |TopCat.toSSet.obj X| (realizedVertex v)) = ⟦r⟧ := Quotient.sound hr
  rw [he] at hq ⊢
  exact singularEvaluationCounit_represented_kernel v n (gridBoundary m (n + 1))
    (cubicalHomeomorph m (n + 1)) a r (range_realization_gridBoundary m (n + 1)) ha hq

/-- The actual evaluation map is injective on each positive homotopy group
at every point of the ordinary singular realization. -/
theorem singularEvaluationCounit_homotopyGroupMap_injective_at {X : TopCat.{u}}
    (z : |TopCat.toSSet.obj X|) (n : ℕ) :
    Function.Injective (homotopyGroupMap (sSetTopAdj.counit.app X).hom z n) := by
  let e := realizationComponentEquiv (TopCat.toSSet.obj X)
  obtain ⟨v, hv⟩ := π₀.mk_surjective (e.symm (ZerothHomotopy.mk z))
  have hc : ZerothHomotopy.mk (realizedVertex v) = ZerothHomotopy.mk z := by
    rw [← realizationComponentEquiv_mk]
    change e (π₀.mk v) = _
    rw [hv, Equiv.apply_symm_apply]
  obtain ⟨γ⟩ : Joined (realizedVertex v) z := Quotient.exact hc
  exact (homotopyGroupMap_injective_iff_of_path (sSetTopAdj.counit.app X).hom γ n).mp
    (singularEvaluationCounit_homotopyGroupMap_injective v n)

/-- The counit `|Sing X| → X` of the actual ordinary realization–singular
adjunction is a weak homotopy equivalence for every topological space. -/
theorem singularEvaluationCounit_isWeakHomotopyEquivalence (X : TopCat.{u}) :
    IsWeakHomotopyEquivalence (sSetTopAdj.counit.app X).hom :=
  ⟨singularEvaluationCounit_components_bijective X, fun z n =>
    ⟨singularEvaluationCounit_homotopyGroupMap_injective_at z n,
      singularEvaluationCounit_homotopyGroupMap_surjective_at z n⟩⟩

end HigherToposTheory
