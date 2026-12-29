module

import HigherToposTheory

open HigherToposTheory.CoveringSievePlus

example : List Lean.Name :=
  [``arrowPullback, ``arrowInCover, ``plusSite, ``source, ``projection,
    ``sourceRestriction, ``projectionRestriction, ``forgetRestriction, ``restrict_vertex,
    ``forgetLeftExtension, ``forgetLeftExtension_isLeftAdjoint, ``forgetLeftExtension_pointwise,
    ``projectionRightExtension, ``projectionRightExtension_isRightAdjoint,
    ``projectionRightExtension_pointwise, ``plus]
