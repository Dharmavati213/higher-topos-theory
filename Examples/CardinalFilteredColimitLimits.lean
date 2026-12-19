module

import HigherToposTheory.Chapter5.CardinalFilteredColimitLimits
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex

open CategoryTheory Limits HigherToposTheory
open scoped Cardinal Simplicial

namespace CardinalFilteredColimitLimitsExamples

noncomputable section

private abbrev κ : Cardinal.{0} := ℵ₁
local instance : Fact κ.IsRegular := ⟨Cardinal.isRegular_aleph_one⟩

private abbrev J := κ.ord.ToType

private theorem naturals_small : HasCardinalLT ℕ κ := by
  rw [hasCardinalLT_iff_cardinal_mk_lt, Cardinal.mk_nat]
  exact Cardinal.aleph0_lt_aleph_one

private def diagrams (n : ℕ) : J ⥤ SSet.{0} :=
  (Functor.const J).obj (Δ[n] : SSet.{0})

-- This product has one coordinate for each standard simplex, indexed by ℕ.
-- At each ordinal stage the comparison gives the original leg in every coordinate.
example (j : J) (n : ℕ) :
    colimit.ι (∏ᶜ diagrams) j ≫
      (cardinalFilteredSimplicialColimProductIso naturals_small diagrams).hom ≫
        Pi.π (fun i ↦ colimit (diagrams i)) n = (Pi.π diagrams n).app j ≫ colimit.ι (diagrams n) j :=
  cardinalFilteredSimplicialColimProductIso_ι_π naturals_small diagrams j n

end

end CardinalFilteredColimitLimitsExamples
