module

import all Examples.UniversalColimits
import all Examples.ColimitTransformations
import HigherToposTheory.Chapter6.CanonicalTopologies

/-! Witnesses for HTT Definition 6.2.4.1 and Proposition 6.2.4.2.

The terminal quasicategory `Δ[0]` has pullbacks, universal colimits and colimits of every shape
(private helpers of `Examples/ColimitTransformations` and `Examples/UniversalColimits`, reached
through `import all`), and the identity carries pullback squares to pullback squares. So the
canonical topology relative to the identity of `Δ[0]` exists. In it the empty sieve covers: the
empty coproduct maps to the point by an effective epimorphism, since every monomorphism of `Δ[0]`
is an equivalence. Hence this topology is not the trivial one of HTT Example 6.2.2.2. -/

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint)
open scoped Simplicial

namespace HigherToposTheory.Examples

noncomputable section

/-- The vertex of the terminal quasicategory. -/
private abbrev pt : (Δ[0] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0

/-- The canonical topology relative to the identity of `Δ[0]`. -/
private def canonicalPoint : InfinityGrothendieckTopology (Δ[0] : SSet.{0}) :=
  canonicalInfinityGrothendieckTopology (𝟙 _) (hasUniversalColimitsOfShape_point Δ[0]).1
    (fun σ hσ ↦ by rwa [Category.comp_id]) (hasUniversalColimitsOfShape_point _)
    exists_isInfinityColimit_point (fun _ ↦ hasUniversalColimitsOfShape_point _)
    (fun _ ↦ exists_isInfinityColimit_point)

/-- The empty sieve on the point is a canonical covering relative to the identity of `Δ[0]`. -/
example : IsCanonicalCovering (𝟙 (Δ[0] : SSet.{0})) (⊥ : Sieve (HomotopyCategory.mk pt)) :=
  (isCanonicalCovering_iff_forall_isIso _ (hasUniversalColimitsOfShape_point _)
    exists_isInfinityColimit_point (fun _ ↦ hasUniversalColimitsOfShape_point _)
    (fun _ ↦ exists_isInfinityColimit_point) _).2 fun _ _ ↦ isIso_homMk_point _

/-- The canonical topology relative to the identity of `Δ[0]` is not the trivial topology: the
empty sieve covers in the first but not in the second. -/
example : canonicalPoint ≠ trivialInfinityGrothendieckTopology (Δ[0] : SSet.{0}) := by
  intro h
  have hbot : (⊥ : ObjectSieve pt) ∈ canonicalPoint.sieves pt := by
    rw [canonicalPoint, mem_canonicalInfinityGrothendieckTopology_iff, OrderIso.map_bot]
    exact (isCanonicalCovering_iff_forall_isIso _ (hasUniversalColimitsOfShape_point _)
      exists_isInfinityColimit_point (fun _ ↦ hasUniversalColimitsOfShape_point _)
      (fun _ ↦ exists_isInfinityColimit_point) _).2 fun _ _ ↦ isIso_homMk_point _
  rw [h] at hbot
  have hEq : (⊥ : ObjectSieve pt) = ⊤ := hbot
  exact InfinitySieve.bot_obj (HomotopyCategory.mk (overcategoryVertex (SSet.Edge.id pt)))
    (hEq ▸ InfinitySieve.top_obj _)

end

end HigherToposTheory.Examples
