module

import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter5.FilteredHFinal

open CategoryTheory HigherToposTheory
open scoped Simplicial

universe u v

namespace FilteredHFinalImportTests

-- Vertex 1 of the walking arrow is final in that sense, so `Δ[1]` is κ-filtered for every
-- regular κ, in particular filtered.
example {κ : Cardinal.{v}} (hκ : κ.IsRegular) : IsKappaFiltered (Δ[1] : SSet.{u}) κ :=
  isKappaFiltered_of_isHFinal hκ _ isHFinal_stdSimplex_one

example : IsFiltered (Δ[1] : SSet.{u}) :=
  isKappaFiltered_of_isHFinal Cardinal.isRegular_aleph0 _ isHFinal_stdSimplex_one

end FilteredHFinalImportTests
