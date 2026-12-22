module

import HigherToposTheory

open HigherToposTheory HigherToposTheory.SplitUniverseQuillen.ObjectPresentation

example : List Lean.Name :=
  [``nonempty_simplicialNerve_compStruct, ``homMk_simplicialNerveEdge_eq,
    ``exists_edge_simplicialNerve, ``simplicialNerveHomotopyLift_map_bijective,
    ``homotopyCategoryULiftEquivalence, ``CollageComparison.homEquiv_leftTrans,
    ``IntervalCorrespondence.exists_homotopyCategory_comparison,
    ``SimplicialTensorCotensor.simplicialHomVertex_mappingVertexEquiv,
    ``nerveToLocalization_map_bijective, ``bifibrantNerveToLocalization,
    ``nerveMapLocalizationIso, ``collageToLocalization_bijective,
    ``exists_derivedFunctor_comparison, ``nonempty_leftDerivedIso, ``nonempty_rightDerivedIso,
    ``exists_derivedFunctor_comparison_onNerves]
