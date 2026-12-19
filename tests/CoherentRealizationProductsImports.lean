module

import HigherToposTheory.Chapter4.CoherentRealizationProducts

/-!
Narrow-import regression checks for `HigherToposTheory.Chapter4.CoherentRealizationProducts`
(HTT Corollaries 2.2.5.4 and 2.2.5.6).
-/

example : List Lean.Name :=
  [ ``HigherToposTheory.coherentRealizationProductComparison,
    ``HigherToposTheory.coherentRealizationProductComparison_π₁,
    ``HigherToposTheory.coherentRealizationProductComparison_π₂,
    ``HigherToposTheory.coherentRealizationProductComparison_naturality,
    ``HigherToposTheory.coherentNerveProductIso,
    ``HigherToposTheory.coherentNerveProductIso_π₁,
    ``HigherToposTheory.coherentNerveProductIso_π₂,
    ``HigherToposTheory.coherentRealizationProductComparison_of_locallyKan,
    ``HigherToposTheory.IsofibrationKernel.coherentRealizationProductComparison_isGeometricEquivalence,
    ``HigherToposTheory.SimplicialMap.IsCategoricalEquivalence.whiskerRight,
    ``HigherToposTheory.SimplicialMap.IsCategoricalEquivalence.whiskerLeft,
    ``HigherToposTheory.SimplicialMap.IsCategoricalEquivalence.tensorHom,
    ``HigherToposTheory.isGeometricEquivalence_coherentRealizationProductComparison,
    ``HigherToposTheory.isFullyFaithful_coherentRealizationProductComparison,
    ``HigherToposTheory.isEssentiallySurjective_coherentRealizationProductComparison,
    ``HigherToposTheory.isCGGeometricEquivalence_coherentRealizationProductComparison,
    ``HigherToposTheory.coherentRealizationProduct_not_nonempty_iso,
    ``HigherToposTheory.coherentRealizationProductComparison_not_isIso ]
