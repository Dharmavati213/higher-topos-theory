module

public import HigherToposTheory.Chapter5.PresentableSmallLimits
public import HigherToposTheory.Chapter6.GiraudFromDescent
public import HigherToposTheory.Chapter6.SmallColimitDescent
public import HigherToposTheory.Chapter6.InfinityToposDescentAmbient
import HigherToposTheory.Chapter6.SliceTopoi

/-!
# Colimit descent and Giraud's axioms in an ∞-topos

* `presentableHasPullbacks`: the hypothesis `PresentableHasPullbacks` of `htt61319` holds, by
  [HTT Corollary 5.5.2.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=482)
  (`IsPresentableQuasicategory.exists_limitDiagram`) applied to cospans.
* `IsInfinityTopos.hasColimitDescent`: an ∞-topos satisfies condition (4) of
  [HTT Theorem 6.1.3.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=566), restating
  `IsInfinityTopos.isColimitDiagram_iff_isCartesianTransformation`.
* `IsInfinityTopos.hasDisjointCoproducts` and `IsInfinityTopos.isEffectiveGroupoid`: the axioms
  (iii) and (iv) of [HTT Theorem 6.1.0.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=547)
  (3) for an ∞-topos, from HTT Proposition 6.1.3.19 (`HasColimitDescent.hasDisjointCoproducts`,
  `HasColimitDescent.isEffectiveGroupoid`).

All statements hold in every ambient universe `max (u + 1) v`.
-/

public section

open CategoryTheory Limits MonoidalClosed SSet
open LeanFormalizations.Quasicategories (arrowEndpoint)
open scoped Simplicial

universe u v

namespace HigherToposTheory

/-- **HTT Corollary 5.5.2.4, pullbacks.** A presentable quasicategory admits pullbacks: target
evaluation on its arrows is a Cartesian fibration. This discharges the hypothesis
`PresentableHasPullbacks` of HTT Proposition 6.1.3.19 (`htt61319`) in every ambient universe. -/
theorem presentableHasPullbacks : PresentableHasPullbacks.{u, max (u + 1) v} := by
  intro C _ hC
  apply isCartesianFibration_arrowTarget_iff_cospanLimits.2
  intro d
  let : FunctorToTypes.Small.{u} (Λ[2, 2] : SSet.{max (u + 1) v}) := fun _ ↦ inferInstance
  obtain ⟨q, hq, hl⟩ := hC.exists_limitDiagram d
  refine ⟨(simplicialOvercategoryVertexEquiv d).symm ⟨q, hq⟩,
    (isInfinityLimit_iff_isLimitDiagram _ _).2 ?_⟩
  rw [Equiv.apply_symm_apply]
  exact hl

variable {X : SSet.{max (u + 1) v}}

/-- **HTT Theorem 6.1.3.9 (4) for an ∞-topos**, as the predicate `HasColimitDescent`. -/
theorem IsInfinityTopos.hasColimitDescent (hX : IsInfinityTopos.{u, v} X) :
    HasColimitDescent.{u, max (u + 1) v} X :=
  fun _ _ _ hq hK ↦ hX.isColimitDiagram_iff_isCartesianTransformation hq hK

/-- An ∞-topos admits pullbacks. -/
theorem IsInfinityTopos.isCartesianFibration_arrowTarget (hX : IsInfinityTopos.{u, v} X) :
    IsCartesianFibration (arrowEndpoint X 1) :=
  let : FunctorToTypes.Small.{u} (Λ[2, 2] : SSet.{max (u + 1) v}) := fun _ ↦ inferInstance
  (hX.hasSmallUniversalColimits_anyUniverse (Λ[2, 2] : SSet.{max (u + 1) v})).1

/-- **HTT Theorem 6.1.0.6, (1) ⇒ (3), axiom (iii).** Coproducts in an ∞-topos are disjoint. -/
theorem IsInfinityTopos.hasDisjointCoproducts (hX : IsInfinityTopos.{u, v} X) :
    DisjointCoproductPullback.HasDisjointCoproducts X :=
  let : X.Quasicategory := IsInfinityTopos.quasicategory_ambient hX
  HasColimitDescent.hasDisjointCoproducts hX.isCartesianFibration_arrowTarget
    (IsInfinityTopos.admitsSmallColimits hX) hX.hasColimitDescent

/-- **HTT Theorem 6.1.0.6, (1) ⇒ (3), axiom (iv).** Every groupoid object of an ∞-topos is
effective. -/
theorem IsInfinityTopos.isEffectiveGroupoid (hX : IsInfinityTopos.{u, v} X)
    (U : SimplicialObjectIn X) (hU : IsGroupoidObject U) : IsEffectiveGroupoid U :=
  let : X.Quasicategory := IsInfinityTopos.quasicategory_ambient hX
  HasColimitDescent.isEffectiveGroupoid (IsInfinityTopos.admitsSmallColimits hX)
    hX.hasColimitDescent U hU

end HigherToposTheory
