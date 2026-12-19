module

import HigherToposTheory.Chapter4.RelativeColimits

/-!
Narrow-import witnesses for HTT §4.3.1 (Definition 4.3.1.1, Examples 4.3.1.3–4.3.1.4, and
Proposition 4.3.1.5). Run with
`lake env lean -DwarningAsError=true tests/RelativeColimitsImports.lean` after building the Book.

The module `HigherToposTheory.Chapter4.RelativeColimits` alone supplies the relative colimit
predicate, the shared comparison isomorphism, the terminal-base and coCartesian-edge examples,
the left-fibration cancellation helpers, and all four stability properties of Proposition 4.3.1.5.
This file is itself a module, so it sees only what the module exports.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open scoped Simplicial

universe u

namespace RelativeColimitsImportTests

example {K C D : SSet.{u}} (f : C ⟶ D) [SSet.InnerFibration f]
    (p : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    IsPRelativeColimitDiagram f p ↔ IsRelativeColimitDiagram f p :=
  Iff.rfl

end RelativeColimitsImportTests

/-! Resolve every public declaration of `HigherToposTheory.Chapter4.RelativeColimits` explicitly. -/
example : List Lean.Name := [
  ``HigherToposTheory.simplicialUndercategoryRelativeComparisonIsoShared,
  ``HigherToposTheory.trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_shared,
  ``HigherToposTheory.IsRelativeColimitDiagram,
  ``HigherToposTheory.IsPRelativeColimitDiagram,
  ``HigherToposTheory.isRelativeColimitDiagram_iff_shared,
  ``HigherToposTheory.simplicialUndercategoryConeIso,
  ``HigherToposTheory.simplicialUndercategoryConeIso_projection,
  ``HigherToposTheory.isColimitDiagram_iff_trivialKanFibrations_restrict,
  ``HigherToposTheory.isRelativeColimitDiagram_iff_isColimitDiagram_of_isTerminal,
  ``HigherToposTheory.isRelativeColimitDiagram_terminal_iff,
  ``HigherToposTheory.isRelativeColimitDiagram_stdSimplexZero_iff,
  ``HigherToposTheory.isRelativeColimitDiagram_iff_isHInitial_of_isTerminal,
  ``HigherToposTheory.isRelativeColimitDiagram_terminal_iff_isHInitial,
  ``HigherToposTheory.isRelativeColimitDiagram_stdSimplexZero_iff_isHInitial,
  ``HigherToposTheory.isRelativeColimitDiagram_iff_isCocartesianEdge,
  ``HigherToposTheory.isPRelativeColimitDiagram_iff_isPCocartesianEdge,
  ``HigherToposTheory.isRelativeColimitDiagram_pointCone_iff_isCocartesianEdge,
  ``HigherToposTheory.trivialKanFibrations_of_isLeftFibration_of_comp_right,
  ``HigherToposTheory.trivialKanFibrations_of_isLeftFibration_of_comp_left,
  ``HigherToposTheory.isRelativeColimitDiagram_of_trivialKanFibrations,
  ``HigherToposTheory.isRelativeColimitDiagram_iff_comp,
  ``HigherToposTheory.isRightAnodyne_coherentIso_endpoint,
  ``HigherToposTheory.isRelativeColimitDiagram_iff_of_functionSpaceIsoClass_eq,
  ``HigherToposTheory.isRelativeColimitDiagram_iff_of_homotopyIso,
  ``HigherToposTheory.innerFibration_and_isRelativeColimitDiagram_of_isPullback,
  ``HigherToposTheory.isRelativeColimitDiagram_of_isPullback]
