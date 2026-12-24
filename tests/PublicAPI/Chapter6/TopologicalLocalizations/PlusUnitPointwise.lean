module

import HigherToposTheory

/-!
Root exposure check for `HigherToposTheory.Chapter6.TopologicalLocalizations.PlusUnitPointwise`
(pointwise ingredients for HTT Remark 6.2.2.15 and Proposition 6.2.2.7).
-/

open HigherToposTheory

example : List Lean.Name := [
  ``CoveringSievePlus.sieveShape,
  ``CoveringSievePlus.sieveYonedaDiagram,
  ``CoveringSievePlus.sieveRepresentableCocone,
  ``CoveringSievePlus.sieveRepresentableCocone_diagram,
  ``CoveringSievePlus.sieveRepresentableCocone_point,
  ``CoveringSievePlus.sieveRepresentableCocone_isColimit,
  ``CoveringSievePlus.sieveRepresentableCone_isLimit,
  ``CoveringSievePlus.forgetAdjunctionUnit_naturality]
