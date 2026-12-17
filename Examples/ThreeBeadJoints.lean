module

import HigherToposTheory.Chapter4.NecklaceMaps

open CategoryTheory Limits Opposite SSet HigherToposTheory
open scoped Simplicial

universe u

namespace NecklaceMapsImportTests
noncomputable section

-- Being a joint is decidable by evaluation outside the module.
example : IsNecklaceJoint [3, 2, 4] 5 ∧ ¬ IsNecklaceJoint [3, 2, 4] 4 := by
  decide

end

end NecklaceMapsImportTests
