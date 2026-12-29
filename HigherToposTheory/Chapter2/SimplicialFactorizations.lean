module

public import HigherToposTheory.Chapter2.OneSidedFibrationDuality
public import Mathlib.CategoryTheory.MorphismProperty.Factorization

import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable

/-!

# Small-object factorizations of simplicial maps

HTT Example 2.0.0.2 tests trivial Kan fibrations with standard boundaries.
The left orthogonal of these maps is the class of simplicial
monomorphisms. Remark 2.0.0.6 gives the resulting factorization and the
four factorizations associated to the different horn families. The same
closure argument for the horn inclusions shows that anodyne extensions
are monomorphisms (`anodyneExtensions_le_monomorphisms`).

We use Mathlib's small-object argument and its finite-presentability
theorem for finite simplicial sets. The passage from finite domains to
the regular cardinal `ℵ₀` follows Joël Riou's Mathlib argument for the
ordinary horns at the pinned revision `fc4f59e`.

-/

@[expose] public section

open CategoryTheory HomotopicalAlgebra MorphismProperty SSet
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

/-- A trivial Kan fibration lifts against every standard boundary inclusion. -/
abbrev trivialKanFibrations : MorphismProperty SSet.{u} :=
  SSet.modelCategoryQuillen.I.rlp

/-- Trivial Kan fibrations are tested by all standard boundary inclusions,
including the empty boundary in degree zero (HTT Example 2.0.0.2). -/
theorem trivialKanFibrations_iff {X Y : SSet.{u}} (p : X ⟶ Y) :
    trivialKanFibrations p ↔ ∀ n : ℕ, HasLiftingProperty (boundary n).ι p := by
  constructor
  · intro h n
    exact h _ (SSet.modelCategoryQuillen.boundary_ι_mem_I n)
  · intro h
    rintro _ _ _ ⟨n⟩
    exact h n

attribute [local instance] Cardinal.fact_isRegular_aleph0 Cardinal.orderBotAleph0OrdToType

/-- A small family of simplicial maps with finite domains admits the small-object
argument at `ℵ₀`, following Joël Riou's Mathlib argument for the ordinary horns. -/
theorem hasSmallObjectArgument_of_finite_domains (W : MorphismProperty SSet.{u})
    [IsSmall.{u} W] (finiteDomain : ∀ {A B : SSet.{u}} (f : A ⟶ B), W f → A.Finite) :
    HasSmallObjectArgument.{u} W := by
  have presentableDomains : IsCardinalForSmallObjectArgument W Cardinal.aleph0.{u} :=
    { preservesColimit {A B X Y} f hf _ _ := by
        let : A.Finite := finiteDomain f hf
        infer_instance }
  exact ⟨.aleph0, inferInstance, inferInstance, presentableDomains⟩

private theorem smallObjectForBoundaries :
    HasSmallObjectArgument.{u} SSet.modelCategoryQuillen.I.{u} := by
  have : IsSmall.{u} SSet.modelCategoryQuillen.I.{u} := isSmall_ofHoms _
  apply hasSmallObjectArgument_of_finite_domains
  rintro _ _ _ ⟨n⟩
  infer_instance

/-- A map is a cofibration exactly when it has the left lifting property
against trivial Kan fibrations (HTT Example 2.0.0.2). -/
theorem trivialKanFibrations_llp_eq_monomorphisms :
    trivialKanFibrations.{u}.llp = monomorphisms SSet.{u} := by
  have := smallObjectForBoundaries.{u}
  apply le_antisymm
  · change SSet.modelCategoryQuillen.I.rlp.llp ≤ _
    rw [llp_rlp_of_hasSmallObjectArgument]
    exact retracts_le_iff.mpr (transfiniteCompositions_le_iff.mpr
      (pushouts_le_iff.mpr (coproducts_le_iff.mpr SSet.modelCategoryQuillen.I_le_monomorphisms)))
  · change monomorphisms _ ≤ SSet.modelCategoryQuillen.I.rlp.llp
    rw [← SSet.rlp_monomorphisms]
    exact le_llp_rlp _

/-- Anodyne extensions are monomorphisms: they are retracts of transfinite composites of cobase
changes of coproducts of horn inclusions. -/
theorem anodyneExtensions_le_monomorphisms :
    SSet.anodyneExtensions.{u} ≤ monomorphisms SSet.{u} := by
  rw [SSet.anodyneExtensions_eq_retracts_transfiniteCompositions, retracts_le_iff,
    transfiniteCompositions_le_iff, pushouts_le_iff, coproducts_le_iff]
  exact SSet.modelCategoryQuillen.J_le_monomorphisms

/-- Cofibration followed by trivial Kan fibration, functorially in the map. -/
instance hasFunctorialFactorization_mono_trivialKanFibration :
    HasFunctorialFactorization (monomorphisms SSet.{u}) trivialKanFibrations.{u} := by
  have := smallObjectForBoundaries.{u}
  rw [← trivialKanFibrations_llp_eq_monomorphisms]
  exact inferInstanceAs (HasFunctorialFactorization
    SSet.modelCategoryQuillen.I.{u}.rlp.llp SSet.modelCategoryQuillen.I.{u}.rlp)

private def selectedHorns (P : ∀ n : ℕ, Fin (n + 2) → Prop) : MorphismProperty SSet.{u} :=
  .ofHoms (fun j : Σ n : ℕ, {i : Fin (n + 2) // P n i} => (horn (j.1 + 1) j.2.val).ι)

private theorem selectedHorns_rlp_iff (P : ∀ n : ℕ, Fin (n + 2) → Prop)
    {X Y : SSet.{u}} (p : X ⟶ Y) :
    (selectedHorns P).rlp p ↔
      ∀ n (i : Fin (n + 2)), P n i → HasLiftingProperty (horn (n + 1) i).ι p := by
  constructor
  · intro h n i hi
    refine h (horn (n + 1) i).ι ?_
    exact ⟨(⟨n, ⟨i, hi⟩⟩ : Σ m : ℕ, {j : Fin (m + 2) // P m j})⟩
  · intro h
    rintro _ _ _ ⟨⟨n, i, hi⟩⟩
    exact h n i hi

private theorem smallObjectForSelectedHorns (P : ∀ n : ℕ, Fin (n + 2) → Prop) :
    HasSmallObjectArgument.{u} (selectedHorns.{u} P) := by
  have : IsSmall.{u} (selectedHorns.{u} P) := isSmall_ofHoms _
  apply hasSmallObjectArgument_of_finite_domains
  rintro _ _ _ ⟨⟨n, i, hi⟩⟩
  infer_instance

/-- Left anodyne followed by left fibration, functorially in the map. -/
instance hasFunctorialFactorization_leftAnodyne_leftFibration :
    HasFunctorialFactorization
      (fun _ _ f => IsLeftAnodyne f : MorphismProperty SSet.{u})
      (fun _ _ p => IsLeftFibration p : MorphismProperty SSet.{u}) := by
  let P := fun (n : ℕ) (i : Fin (n + 2)) => i < Fin.last (n + 1)
  have h : (selectedHorns.{u} P).rlp =
      (fun _ _ p => IsLeftFibration p : MorphismProperty SSet.{u}) := by
    ext X Y p
    exact selectedHorns_rlp_iff P p
  have := smallObjectForSelectedHorns.{u} P
  have factorizations : HasFunctorialFactorization
      (selectedHorns.{u} P).rlp.llp (selectedHorns.{u} P).rlp := inferInstance
  rw [h] at factorizations
  exact factorizations

/-- Right anodyne followed by right fibration, functorially in the map. -/
instance hasFunctorialFactorization_rightAnodyne_rightFibration :
    HasFunctorialFactorization
      (fun _ _ f => IsRightAnodyne f : MorphismProperty SSet.{u})
      (fun _ _ p => IsRightFibration p : MorphismProperty SSet.{u}) := by
  let P := fun (n : ℕ) (i : Fin (n + 2)) => 0 < i
  have h : (selectedHorns.{u} P).rlp =
      (fun _ _ p => IsRightFibration p : MorphismProperty SSet.{u}) := by
    ext X Y p
    exact selectedHorns_rlp_iff P p
  have := smallObjectForSelectedHorns.{u} P
  have factorizations : HasFunctorialFactorization
      (selectedHorns.{u} P).rlp.llp (selectedHorns.{u} P).rlp := inferInstance
  rw [h] at factorizations
  exact factorizations

/-- The five simplicial factorizations of HTT Remark 2.0.0.6 are
functorial in the given map. -/
theorem hasSimplicialFunctorialFactorizations :
    HasFunctorialFactorization anodyneExtensions.{u} (fibrations SSet.{u}) ∧
    HasFunctorialFactorization
      (fun _ _ f => IsLeftAnodyne f : MorphismProperty SSet.{u})
      (fun _ _ p => IsLeftFibration p : MorphismProperty SSet.{u}) ∧
    HasFunctorialFactorization
      (fun _ _ f => IsRightAnodyne f : MorphismProperty SSet.{u})
      (fun _ _ p => IsRightFibration p : MorphismProperty SSet.{u}) ∧
    HasFunctorialFactorization innerAnodyneExtensions.{u} innerFibrations.{u} ∧
    HasFunctorialFactorization (monomorphisms SSet.{u}) trivialKanFibrations.{u} := by
  refine ⟨?_, inferInstance, inferInstance, ?_, inferInstance⟩
  · exact inferInstanceAs (HasFunctorialFactorization
      SSet.modelCategoryQuillen.J.{u}.rlp.llp SSet.modelCategoryQuillen.J.{u}.rlp)
  · exact inferInstanceAs (HasFunctorialFactorization
      SSet.innerHornInclusions.{u}.rlp.llp SSet.innerHornInclusions.{u}.rlp)

end HigherToposTheory
