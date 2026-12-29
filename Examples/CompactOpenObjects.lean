module

import HigherToposTheory.Chapter5.CompactOpenObjects
import Mathlib.CategoryTheory.Limits.Lattice

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace HigherToposTheory

attribute [local instance] Cardinal.fact_isRegular_aleph0

private def twoPointOpen : Opens ℕ := ⟨{1, 2}, isOpen_discrete _⟩

-- A proper open with two points is finitely presentable in the category of all opens.
example : IsCardinalPresentable twoPointOpen Cardinal.aleph0.{0} ∧
    1 ∈ twoPointOpen ∧ 2 ∈ twoPointOpen ∧ 0 ∉ twoPointOpen := by
  refine ⟨(isCardinalPresentable_aleph0_opens_iff_isCompact twoPointOpen).2 ?_, ?_⟩
  · exact ((Set.finite_singleton (2 : ℕ)).insert 1).isCompact
  · change (1 : ℕ) ∈ ({1, 2} : Set ℕ) ∧ 2 ∈ ({1, 2} : Set ℕ) ∧ 0 ∉ ({1, 2} : Set ℕ)
    simp

private def positiveNaturals : Opens ℕ := ⟨Set.Ioi 0, isOpen_discrete _⟩

private def positiveInitialSegments : ℕ ⥤ Opens ℕ :=
  (show Monotone fun n : ℕ ↦ (⟨Set.Ioc 0 n, isOpen_discrete _⟩ : Opens ℕ) from
    fun _ _ h _ hx ↦ ⟨hx.1, hx.2.trans h⟩).functor

-- The inclusions of finite positive intervals give a filtered diagram whose union
-- contains the positive ray, though none of its stages contains that ray.
example : ¬ PreservesColimit positiveInitialSegments (coyoneda.obj (op positiveNaturals)) := by
  intro h
  let c := CompleteLattice.colimitCocone positiveInitialSegments
  have le_c : positiveNaturals ≤ c.cocone.pt := by
    intro n hn
    change n ∈ ⨆ i, positiveInitialSegments.obj i
    exact Opens.mem_iSup.mpr ⟨n, hn, le_rfl⟩
  obtain ⟨j, f, -⟩ := exists_hom_of_preservesColimit_coyoneda c.isColimit (homOfLE le_c)
  have hj : j + 1 ∈ positiveInitialSegments.obj j := leOfHom f (Nat.zero_lt_succ j)
  exact Nat.not_succ_le_self j hj.2

end HigherToposTheory
