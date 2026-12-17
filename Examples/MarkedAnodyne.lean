import HigherToposTheory.Chapter3.MarkedAnodyne

open CategoryTheory Limits MorphismProperty HigherToposTheory HigherToposTheory.MarkedSSet SSet
open scoped Simplicial

universe u

namespace MarkedAnodyneImportTests

noncomputable section

example : markedAnodyne.{u} (markSubcomplexToSharp Λ[2, 1]) :=
  markedAnodyne_markSubcomplexToSharp_horn_two_one

end

end MarkedAnodyneImportTests
