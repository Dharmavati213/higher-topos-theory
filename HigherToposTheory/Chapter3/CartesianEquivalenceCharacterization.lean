module

public import HigherToposTheory.Chapter3.CartesianStrongInverse
public import HigherToposTheory.Chapter3.StrongInverseStrictFibers
import HigherToposTheory.Chapter3.CartesianStrongLeftInverse
import Mathlib.Tactic.TFAE

/-!
# Cartesian equivalences of Cartesian fibrations

[HTT Proposition 3.1.3.5, printed pp. 156–157](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=174)
characterizes Cartesian equivalences by strong homotopy inverses and
equivalences on the strict vertex fibers. The comparison here is a map of
the natural markings, which supplies the Cartesian-edge preservation used
in the proof. The missing hypothesis in the printed statement is recorded in
[Hub issue #2209](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/2209).
-/

public section

open CategoryTheory SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSSet

variable {X Y S : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S}

/-- A marked comparison that induces categorical equivalences on the strict
vertex fibers of Cartesian fibrations has a two-sided strong homotopy inverse. -/
theorem exists_strongInverse_of_vertexFibers
    (hp : IsCartesianFibration p) (hq : IsCartesianFibration q)
    (f : MarkedSSetOver.mk (natural p hp) p ⟶ MarkedSSetOver.mk (natural q hq) q)
    (hFiber : ∀ s : (Δ[0] : SSet.{u}) ⟶ S, SimplicialMap.IsCategoricalEquivalence
      (baseChangeMap (r := f.left.hom) (congrArg Hom.hom (Over.w f)) s)) :
    ∃ r : MarkedSSetOver.mk (natural q hq) q ⟶ MarkedSSetOver.mk (natural p hp) p,
      StronglyHomotopic (f ≫ r) (𝟙 _) ∧ StronglyHomotopic (r ≫ f) (𝟙 _) := by
  obtain ⟨r, hLeft⟩ := exists_strongLeftInverse_of_vertexFibers hp hq f hFiber
  obtain ⟨s, hNext⟩ := exists_strongLeftInverse_of_vertexFibers hq hp r fun t ↦
    isCategoricalEquivalence_inverseVertexFiber_of_strongLeftInverse t f r hLeft (hFiber t)
  let Y' := MarkedSSetOver.mk (natural q hq) q
  let : (flatMapOver Y' Y' : SSet.{u}).Quasicategory := quasicategory_flatMapOver_natural Y' hq
  exact ⟨r, hLeft, stronglyHomotopic_right_of_successive_leftInverses hLeft hNext⟩

/-- HTT Proposition 3.1.3.5 for a comparison that preserves Cartesian edges,
expressed as a map between the naturally marked fibrations over an arbitrary base. -/
theorem cartesianEquivalence_tfae
    (hp : IsCartesianFibration p) (hq : IsCartesianFibration q)
    (f : MarkedSSetOver.mk (natural p hp) p ⟶ MarkedSSetOver.mk (natural q hq) q) :
    List.TFAE
      [IsCartesianEquivalence f,
        ∃ r : MarkedSSetOver.mk (natural q hq) q ⟶ MarkedSSetOver.mk (natural p hp) p,
          StronglyHomotopic (f ≫ r) (𝟙 _) ∧ StronglyHomotopic (r ≫ f) (𝟙 _),
        ∀ s : (Δ[0] : SSet.{u}) ⟶ S, SimplicialMap.IsCategoricalEquivalence
          (baseChangeMap (r := f.left.hom) (congrArg Hom.hom (Over.w f)) s)] := by
  tfae_have 1 ↔ 2 := isCartesianEquivalence_iff_exists_strongInverse hp hq f
  tfae_have 2 → 3 := by
    rintro ⟨r, hLeft, hRight⟩ s
    exact isCategoricalEquivalence_vertexFiber_of_strongInverse s f r hLeft hRight
  tfae_have 3 → 2 := exists_strongInverse_of_vertexFibers hp hq f
  tfae_finish

end HigherToposTheory.MarkedSSet
