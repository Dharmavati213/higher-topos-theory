module

import HigherToposTheory

/-! A public caller can state and use left exactness at an object and effective epimorphisms. -/

open CategoryTheory Opposite HigherToposTheory
open scoped Simplicial

universe u

variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {c d : C _⦋0⦌}

example (F : C ⟶ D) (z : C _⦋0⦌) (hF : IsLeftExact F) : IsLeftExactAt F z :=
  hF.isLeftExactAt z

example {U : SimplicialObjectIn C} (hU : IsGroupoidObject U) {F : C ⟶ D}
    (hF : IsLeftExactAt F (SSet.yonedaEquiv (U.degree 0))) : IsGroupoidObject (U ≫ F) :=
  hU.comp_of_isLeftExactAt hF

example (V : AugmentedSimplicialObjectIn C) (f : SSet.Edge c d) (hV : IsCechNerve V)
    (he : V.app (op ⦋1⦌) augmentationEdge = f.edge)
    (hres : IsColimitDiagram (augmentedSimplicialObjectConeEquiv C V)) :
    IsEffectiveEpimorphism f :=
  ⟨V, ⟨hV, he⟩, hres⟩

example {f : SSet.Edge c d} (hf : IsEffectiveEpimorphism f) {V : AugmentedSimplicialObjectIn C}
    (hV : IsCechNerveOf V f) : IsSimplicialResolution V :=
  hf.isSimplicialResolution hV

example : List Lean.Name :=
  [``cospanSquareCorner, ``isLeftExactAt_iff, ``faceSquareDiagram_corner,
    ``augmentationPullbackSquare_corner, ``finite_nerve_faceCospan,
    ``isCechNerve_comp_of_isLeftExactAt, ``isLimitDiagram_iff_of_areHomotopic,
    ``PointwiseKanExtension.IsPointwiseRelativeLeftKanExtension.areHomotopic,
    ``IsPointwiseRightKan.areHomotopic_op, ``augmentationEdgeMap,
    ``truncatedAugmentedSimplexIndex_hom_ext, ``isSimplicialResolution_iff_isGeometricRealization,
    ``IsCechNerveOf.isSimplicialResolution_iff, ``isEffectiveEpimorphism_iff_forall,
    ``IsCechNerveOf.exists_of_areHomotopic, ``isEffectiveEpimorphism_iff_of_areHomotopic,
    ``isEffectiveEpimorphism_of_isIso, ``isEffectiveEpimorphism_iff_of_homMk_eq,
    ``IsEffectiveEpimorphism.map, ``IsEffectiveEpimorphism.map_of_isLeftExact]
