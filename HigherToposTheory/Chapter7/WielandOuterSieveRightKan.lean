module

public import HigherToposTheory.Chapter7.WielandOuterSieveFiber
public import HigherToposTheory.Chapter6.CoveringSievePlusConstruction

import all HigherToposTheory.Chapter6.CoveringSievePlusConstruction

/-! # Right Kan extension over the outer Wieland sieve arrows

For the finite-site comparison in
[HTT Warning 7.2.2.31, p. 736](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=754),
the input diagram on orbit probes pulls back to the total category of sieve
factorizations. Its outer extension is along the lifted opposite nerve of
the Grothendieck projection to the original sieve arrows.
-/

@[expose] public section

open CategoryTheory MonoidalClosed SSet
open HigherToposTheory.CoveringSievePlus (IsPointwiseRightExtensionFunctor)
open scoped Simplicial

namespace HigherToposTheory.WielandProfiniteSite

open SieveFactorization

noncomputable section

variable {p : ℕ} [Fact p.Prime] {X : FiniteSite p} (R : Sieve X)

local notation "I" => orbitInclusion p

/-- The presheaf index of the actual outer Grothendieck projection. -/
abbrev orbitOuterIndexMap :
    (SSet.uliftFunctor.{1,0}).obj (nerve (Total I R)).op ⟶ (SSet.uliftFunctor.{1,0}).obj (nerve R.arrows.category).op :=
  (SSet.uliftFunctor.{1,0}).map (SSet.opFunctor.map (nerveMap (outerProjection I R)))

/-- The input on factorizations, evaluated on the original orbit probes. -/
abbrev orbitFactorizationDiagram
    (F : (SSet.uliftFunctor.{1,0}).obj (nerve (WielandObj p)).op ⟶ spaces.{0}) :
    (SSet.uliftFunctor.{1,0}).obj (nerve (Total I R)).op ⟶ spaces.{0} :=
  (SSet.uliftFunctor.{1,0}).map (SSet.opFunctor.map (nerveMap (totalProj I R))) ≫ F

/-- Restriction along the actual outer projection has a right adjoint given
by pointwise right Kan extension. -/
theorem exists_orbitOuterRightExtension :
    ∃ E : (ihom _).obj spaces.{0} ⟶ (ihom _).obj spaces.{0},
      IsQuasicategoryLeftAdjoint ((pre (orbitOuterIndexMap R)).app spaces.{0}) E ∧
      IsPointwiseRightExtensionFunctor (orbitOuterIndexMap R) E := by
  let : FunctorToTypes.Small.{0} ((SSet.uliftFunctor.{1,0}).obj (nerve (Total I R)).op) :=
    fun _ ↦ small_ulift _
  let : FunctorToTypes.Small.{0} ((SSet.uliftFunctor.{1,0}).obj (nerve R.arrows.category).op) :=
    fun _ ↦ small_ulift _
  exact CoveringSievePlus.exists_rightExtension_spaces (orbitOuterIndexMap R)

end
end HigherToposTheory.WielandProfiniteSite
