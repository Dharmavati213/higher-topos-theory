module

import HigherToposTheory.Chapter7.WallSkeletonCW

/-!
# Moving tests for HTT Example 7.2.1.4 in dimensions at least three

Run the Wall implication on singular realizations of simplex boundaries,
and exercise the relative cover calculation with an arbitrary group ring.
-/

open CategoryTheory Limits SSet HigherToposTheory
open scoped Simplicial

universe u

namespace HigherToposTheoryExamples.WallSkeletonCW

private noncomputable abbrev sphere (n : ℕ) : KanCat.{u} :=
  singularKan.obj (toTop.obj (∂Δ[n + 1] : SSet.{u}))

example (n : ℕ) (hn : 3 ≤ n) :
    IsHomotopyEquivToCWComplex (toTop.obj (sphere.{u} n).obj) n :=
  (hasHomotopyDimensionLE_slice_spaces_iff_isHomotopyEquivToCWComplex_of_three_le
    (sphere n) hn).mp
    (hasHomotopyDimensionLE_slice_spaces_singularKan_toTop (∂Δ[n + 1] : SSet.{u}) n)

example (n : ℕ) (hn : 3 ≤ n) {G : Type u} [Group G] (α : (sphere n).obj ⟶ BG G) :
    Module.Projective (MonoidAlgebra ℤ G) ((WallSkeleton.relativeChains α n).homology n) ∧
      IsZero ((WallSkeleton.relativeChains α n).homology (n + 1)) := by
  have h := (hasHomotopyDimensionLE_slice_spaces_iff (sphere n) n).mp
    (hasHomotopyDimensionLE_slice_spaces_singularKan_toTop (∂Δ[n + 1] : SSet.{u}) n)
  obtain ⟨hp, hz⟩ := WallSkeleton.relativeHomology (sphere n) n (by omega) h α
  exact ⟨hp, hz _ (by omega)⟩

end HigherToposTheoryExamples.WallSkeletonCW
