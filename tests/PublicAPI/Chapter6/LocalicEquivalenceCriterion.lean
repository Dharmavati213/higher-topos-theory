module

import HigherToposTheory

-- LocalicEquivalenceCriterion (toward HTT Corollary 6.3.6.7)
example : List Lean.Name :=
  [``HigherToposTheory.nonempty_iso_geometricVertex_iff,
    ``HigherToposTheory.GeometricMorphism.categoricalEquivalences_of_isLocalic_of_essSurj,
    ``HigherToposTheory.TruncatedEssentialSurjectivity,
    ``HigherToposTheory.GeometricMorphism.categoricalEquivalences_of_isLocalic]
