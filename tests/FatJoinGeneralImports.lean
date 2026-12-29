module

import HigherToposTheory.Chapter4.FatJoinGeneral

/-!
Narrow-import witnesses for HTT Proposition 4.2.1.2 for arbitrary simplicial sets and for HTT
Corollary 4.2.1.3. Run with `lake env lean -DwarningAsError=true tests/FatJoinGeneralImports.lean`
after building the Book.

The module alone supplies the fat join with one factor held fixed and its comparison with the
join, whose components unfold to the fat join and to `fatJoinComparison`; the instances for
connected colimits and monomorphisms; the comparison for all simplicial sets; and Corollary
4.2.1.3 for the shared test. This file is itself a module, so it sees only what the module
exports.
-/

open CategoryTheory Limits SSet HigherToposTheory
open scoped Simplicial CategoryTheory.Prod

universe u

namespace FatJoinGeneralImportTests

noncomputable section

-- The functors with a fixed factor and the comparisons between them unfold.
example (X Y : SSet.{u}) : (fatJoinFixedRight Y).obj X = fatJoin X Y := rfl

example (X Y : SSet.{u}) : (fatJoinFixedLeft X).obj Y = fatJoin X Y := rfl

example (X Y : SSet.{u}) : (fatJoinComparisonFixedRight Y).app X = fatJoinComparison X Y := rfl

example (X Y : SSet.{u}) : (fatJoinComparisonFixedLeft X).app Y = fatJoinComparison X Y := rfl

-- The instances are visible: pushouts, sequential colimits and wide pushouts are preserved.
example (Y : SSet.{u}) : PreservesColimitsOfShape WalkingSpan (fatJoinFixedRight Y) :=
  inferInstance

example (X : SSet.{u}) : PreservesColimitsOfShape ℕ (fatJoinFixedLeft X) := inferInstance

example (X : SSet.{u}) (I : Type u) :
    PreservesColimitsOfShape (WidePushoutShape I) (fatJoinFixedLeft X) := inferInstance

example (n : ℕ) (Y : SSet.{u}) : Mono ((fatJoinFixedRight Y).map (boundary.{u} n).ι) :=
  mono_fatJoin_map (boundary.{u} n).ι (𝟙 Y)

-- The comparison at the boundary of a simplex, joined with a categorical equivalence.
example {Y Y' : SSet.{u}} {g : Y ⟶ Y'} (hg : categoricalEquivalences g) (n : ℕ) :
    categoricalEquivalences (fatJoinComparison (∂Δ[n] : SSet.{u}) Y ≫
      simplicialJoinBifunctor.map (𝟙 (∂Δ[n] : SSet.{u}) ×ₘ g)) :=
  categoricalEquivalences.comp_mem _ _ (categoricalEquivalences_fatJoinComparison _ _)
    (categoricalEquivalences_simplicialJoin_map (categoricalEquivalences.id_mem _) hg)

end

end FatJoinGeneralImportTests

/-! Resolve the remaining names to check that the module exports them. -/
example : List Lean.Name := [
  ``HigherToposTheory.categoricalEquivalences_app_of_stdSimplex,
  ``HigherToposTheory.isCategoricalEquivalence_fatJoinComparison,
  ``HigherToposTheory.isCategoricalEquivalence_simplicialJoin_map,
  ``HigherToposTheory.isIso_fatJoinInr_of_isInitial,
  ``HigherToposTheory.isIso_fatJoinInl_of_isInitial,
  ``HigherToposTheory.isIso_fatJoinComparison_of_isInitial_left,
  ``HigherToposTheory.isIso_fatJoinComparison_of_isInitial_right,
  ``HigherToposTheory.fatJoin_range_inf]
