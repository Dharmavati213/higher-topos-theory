module

import HigherToposTheory.Chapter4.NecklaceIntervals

/-!
Narrow-import witnesses for the simplices and intervals of necklaces. Run with
`lake env lean -DwarningAsError=true tests/NecklaceIntervalsImports.lean` after building the Book.

The module alone supplies the simplices of a necklace given by maps of simplices, the intervals
between vertices in a common bead, the factorization of maps through segments, and the
determination of maps out of a necklace by its beads. This file is itself a module, so it sees
only what the module exports.
-/

open CategoryTheory Opposite SSet HigherToposTheory
open SimplexCategory (subinterval)
open scoped Simplicial

universe u

namespace NecklaceIntervalsImportTests
noncomputable section

example (T : NecklaceShape.{u}) (a m : ℕ) (h : a + m ≤ T.dim)
    (hb : InNecklaceBead T.beads a (a + m)) :
    necklaceInterval T a m h hb = necklaceSimplex T (subinterval a m h) (by simpa using hb) :=
  necklaceInterval_eq_necklaceSimplex a m h hb

end

end NecklaceIntervalsImportTests

example : List Lean.Name := [
  ``HigherToposTheory.eq_necklaceSimplex,
  ``HigherToposTheory.necklaceSimplex_eq_map_necklaceInterval,
  ``HigherToposTheory.necklace_hom_ext]
