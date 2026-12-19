module

import HigherToposTheory.Chapter1.CellTreeSaturation
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.Order.Interval.Set.Monotone

/-!
# A nonconstant cover of the natural numbers

The initial segments of the natural numbers give a sequential cover. The leg
at the first nonempty segment sends its vertex to the same vertex in the
colimit of the whole diagram, in the undercategory.
-/

open CategoryTheory CategoryTheory.Limits
open HigherToposTheory HigherToposTheory.CellTree

namespace HigherToposTheory.Examples.DirectedCellSubtreeColimits

private abbrev F : ℕ ⥤ Under (PUnit : Type) :=
  (Functor.const ℕ).obj (Under.mk (𝟙 (PUnit : Type)))

private theorem mem_union (n : ℕ) : n ∈ ⋃ k : ℕ, Set.Iio k :=
  Set.mem_iUnion.mpr ⟨n + 1, Nat.lt_succ_self n⟩

/-- The zero vertex is absent at stage zero and its first occurrence maps to
the actual zero vertex of the union. -/
example :
    0 ∉ Set.Iio (0 : ℕ) ∧
    Nonempty (IsColimit (stageCocone F Set.Iio monotone_Iio
      (Set.subset_iUnion Set.Iio))) ∧
    colimit.ι (restrict F (Set.Iio 1)) ⟨0, Nat.zero_lt_succ 0⟩ ≫
      (stageCocone F Set.Iio monotone_Iio (Set.subset_iUnion Set.Iio)).ι.app 1 =
    colimit.ι (restrict F (⋃ k : ℕ, Set.Iio k)) ⟨0, mem_union 0⟩ := by
  refine ⟨Nat.lt_irrefl _, ⟨isColimit_stageUnionCocone F Set.Iio monotone_Iio⟩, ?_⟩
  exact ι_inclusion F (Set.subset_iUnion Set.Iio 1) ⟨0, Nat.zero_lt_succ 0⟩

local instance : Fact (Cardinal.aleph0.{0}.IsRegular) := Cardinal.fact_isRegular_aleph0

private theorem small_predecessors (n : ℕ) : HasCardinalLT (Set.Iio n) Cardinal.aleph0.{0} :=
  have : Finite (Set.Iio n) := Set.finite_lt_nat n
  hasCardinalLT_of_finite _ _ le_rfl

private def smallZero : SmallLowerSet ℕ Cardinal.aleph0.{0} :=
  ⟨LowerSet.Iic 0, hasCardinalLT_Iic 0 (small_predecessors 0)⟩

private theorem zero_mem_smallZero : (0 : ℕ) ∈ (smallZero.val : Set ℕ) := by
  change (0 : ℕ) ≤ 0
  exact le_rfl

/-- The singleton lower stage has the actual vertex-zero inclusion into the
colimit of all the finitely supported stages. -/
example :
    Nonempty (IsColimit (smallLowerSetCocone F Cardinal.aleph0.{0})) ∧
    colimit.ι (restrict F (smallZero.val : Set ℕ)) ⟨0, zero_mem_smallZero⟩ ≫
      (smallLowerSetCocone F Cardinal.aleph0.{0}).ι.app smallZero =
    colimit.ι (restrict F Set.univ) ⟨0, Set.mem_univ _⟩ := by
  refine ⟨⟨isColimit_smallLowerSetCocone F Cardinal.aleph0.{0} small_predecessors⟩, ?_⟩
  exact ι_inclusion F (Set.subset_univ (smallZero.val : Set ℕ)) ⟨0, zero_mem_smallZero⟩

end HigherToposTheory.Examples.DirectedCellSubtreeColimits
