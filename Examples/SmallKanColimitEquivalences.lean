module

import HigherToposTheory.Chapter5.SmallKanColimitEquivalencesEquality
import HigherToposTheory.Chapter1.RealizedKanComparison
import HigherToposTheory.Chapter1.SimplicialGeometricComponents
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence

/-!
The diagram on the natural numbers retains the original distinguished point
while a strict transition kills the other vertex. The strict-cardinal theorem
gives a small filtered restriction containing the original initial stage even
though the transformation at that stage is not a homotopy equivalence.
-/

open Cardinal CategoryTheory Limits Opposite SSet
open HigherToposTheory HigherToposTheory.SmallKanColimitEquivalences
open LeanFormalizations.Quasicategories
open scoped Simplicial

noncomputable section

private theorem sharp_aleph_one : HasSharpCardinalBound ℵ₀ ℵ₁ := by
  intro a ha b hb
  obtain ⟨n, rfl⟩ := Cardinal.lt_aleph0.mp hb
  rw [Cardinal.power_natCast]
  have pow_bound : ∀ k : ℕ, (ℵ₀ : Cardinal) ^ k ≤ ℵ₀ := by
    intro k
    induction k with
    | zero => simpa only [pow_zero] using Cardinal.one_le_aleph0
    | succ k ih =>
      calc
        (ℵ₀ : Cardinal) ^ (k + 1) = ℵ₀ ^ k * ℵ₀ := pow_succ _ _
        _ ≤ ℵ₀ * ℵ₀ := mul_le_mul' ih le_rfl
        _ = ℵ₀ := Cardinal.aleph0_mul_aleph0
  exact ((pow_le_pow_left' (Cardinal.lt_aleph_one_iff.mp ha) n).trans (pow_bound n)).trans_lt
    Cardinal.aleph0_lt_aleph_one

example :
    ((collapseDiagram ℕ).map (homOfLE (show (0 : ℕ) ≤ 1 by decide))).app (op ⦋0⦌)
        (collapseVertex ℕ 0 true) = collapseVertex ℕ 1 false :=
  collapseDiagram_map_vertex ℕ (show (0 : ℕ) < 1 by decide) _

example : ¬ IsIso (π₀Functor.map ((pointIntoCollapse ℕ).app 0)) :=
  not_isIso_stageComponents ℕ 0

section Countable

local instance : Fact (ℵ₀ : Cardinal.{0}).IsRegular := ⟨Cardinal.isRegular_aleph0⟩
local instance : Fact (ℵ₁ : Cardinal.{0}).IsRegular := ⟨Cardinal.isRegular_aleph_one⟩

example :
    ∃ U : Set ℕ, (0 : ℕ) ∈ U ∧ HasCardinalLT.{0, 0} U ℵ₁ ∧ IsCardinalFiltered U ℵ₀ ∧
      HasSimplicialHomotopyInverse
        (colimMap (Functor.whiskerLeft U.mono_coe.functor (pointIntoCollapse ℕ))) := by
  let : IsCardinalFiltered ℕ ℵ₀ := (isCardinalFiltered_aleph0_iff ℕ).2 inferInstance
  let X := fun _ : Unit ↦ pointDiagram ℕ
  let Y := fun _ : Unit ↦ collapseDiagram ℕ
  let f : ∀ g : Unit, X g ⟶ Y g := fun _ ↦ pointIntoCollapse ℕ
  have values := pointIntoCollapse_values ℕ Cardinal.aleph0_lt_aleph_one.le
  have hMap : HasSimplicialHomotopyInverse (colimMap (pointIntoCollapse ℕ)) := by
    let : IsIso (colimMap (pointIntoCollapse ℕ)) := isIso_colimMap_pointIntoCollapse ℕ
    exact hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
      (MorphismProperty.rlp_of_isIso _ _)
  obtain ⟨U, hSeed, hU, hFiltered, hEq⟩ := exists_smallFilteredSubposet_colimitEquivalences
    Cardinal.aleph0_lt_aleph_one sharp_aleph_one Cardinal.aleph0_lt_aleph_one
    (hasCardinalLT_of_finite Unit _ Cardinal.aleph0_lt_aleph_one.le)
    X Y f (fun _ a ↦ (values a).1) (fun _ a ↦ (values a).2.1)
    (fun _ a ↦ ⟨_, (values a).1, (values a).2.2.1, 𝟙 _, by
      exact hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ (MorphismProperty.rlp_of_isIso _ _)⟩)
    (fun _ a ↦ ⟨_, (values a).2.1, (values a).2.2.2, 𝟙 _, by
      exact hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ (MorphismProperty.rlp_of_isIso _ _)⟩)
    (fun _ ↦ hMap) {0}
    (hasCardinalLT_of_finite _ _ Cardinal.aleph0_lt_aleph_one.le)
  exact ⟨U, hSeed (by simp), hU, hFiltered, hEq ()⟩

end Countable

example (κ : Cardinal) [Fact κ.IsRegular] (hκ : Cardinal.aleph0 < κ) :
    ¬ ∃ U : Set κ.ord.ToType, HasCardinalLT U κ ∧ IsCardinalFiltered U κ ∧
      HasSimplicialHomotopyInverse
        (colimMap (Functor.whiskerLeft U.mono_coe.functor (pointIntoCollapse κ.ord.ToType))) := by
  rintro ⟨U, hU, hFiltered, hEq⟩
  exact (equality_counterexample κ hκ).2.2 U hU hFiltered hEq
