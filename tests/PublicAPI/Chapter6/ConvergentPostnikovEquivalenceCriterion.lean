module

import HigherToposTheory

example : List Lean.Name := [
  ``HigherToposTheory.isLocalizationMorphism_leftAdjoint,
  ``HigherToposTheory.isLocalizationMorphism_rightAdjoint_of_isFullyFaithful,
  ``HigherToposTheory.GeometricMorphism.isPostnikovTower_comp_inverseImage,
  ``HigherToposTheory.GeometricMorphism.isPostnikovPretower_restrict_comp_pushforward,
  ``HigherToposTheory.GeometricMorphism.categoricalEquivalences_of_hasConvergentPostnikovTowers_of_essSurj,
  ``HigherToposTheory.GeometricMorphism.categoricalEquivalences_of_hasConvergentPostnikovTowers,
  ``HigherToposTheory.GeometricMorphism.categoricalEquivalences_of_hasConvergentPostnikovTowers_of_hasGerbeDelooping]
