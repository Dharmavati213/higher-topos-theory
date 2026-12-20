module

import HigherToposTheory.Chapter3.CoherentPointedSpacesClassifier

open HigherToposTheory HigherToposTheory.RelativeNerve

example : List Lean.Name := [
  ``simplicialNerveOppositeIso,
  ``onePointSpaceVertex,
  ``pointedSpacesProjection,
  ``leftFibrations_pointedSpacesProjection,
  ``pointedSpacesRightProjection,
  ``rightFibrations_pointedSpacesRightProjection,
  ``pointedSpacesSliceOppositeIso_projection,
  ``strictKanDiagramPointedCorrespondence_mixed,
  ``strictKanDiagramPointedBase,
  ``strictKanDiagramPointedComparison_projection,
  ``strictKanDiagramPointedLeftComparison_projection,
  ``coherentRepresentableUnstraighteningComparison_probe,
  ``coherentRepresentableUnstraighteningIso,
  ``coherentPointedRepresentableValueIso,
  ``coherentPointedRightUnstraighteningIso,
  ``MarkedSimplicialPresheafDiagram.sharpAdjunction,
  ``sharpCoherentUnstraighteningHomEquiv_naturality_left,
  ``sharpCoherentUnstraighteningHomEquiv_naturality_right,
  ``sharpCoherentUnstraighteningIso,
  ``sharpCoherentUnstraighteningIsoNatural,
  ``coherentPointedMarkedUnstraighteningIso,
  ``coherentPointedMarkedUnstraighteningHomEquiv,
  ``coherentPointedMarkedUnstraightening_isCartesianFibrant,
  ``coherentPointedLeftUnstraighteningIso,
  ``coherentPointedLeftUnstraightening_classified,
  ``isLimitDiagram_iff_coherentClassifiedSectionRestriction,
  ``nonempty_limitSpaceIso_coherentClassifiedSections]
