module

import HigherToposTheory

open HigherToposTheory

-- Čech induction toward HTT Proposition 6.4.3.6
example : List Lean.Name := [
  ``isTruncatedMorphism_functorSpaces_iff_forall,
  ``SimplicialObjectRestriction.faceSquareDiagram_app_vertex,
  ``SimplicialObjectRestriction.faceSquareDiagram_app_left,
  ``SimplicialObjectRestriction.faceSquareDiagram_app_right,
  ``simplexOpVertex,
  ``exists_eq_simplexOpVertex,
  ``IsGroupoidObject.prop_app_of_isStableUnderFiniteLimits,
  ``IsGroupoidObject.range_le_essentialImageSubcategory,
  ``IsGroupoidObject.of_areHomotopic_comp,
  ``IsGroupoidObject.exists_lift,
  ``simplicialOvercategoryPostcomp_app_vertexEquiv_symm,
  ``isTruncatedObject_vertexEquiv_symm_comp_iff,
  ``isNEfficientGroupoid_comp_iff,
  ``isNEfficientGroupoid_iff_of_areHomotopic,
  ``isTruncatedMorphism_of_isTruncatedMorphism_map,
  ``IsNEfficientGroupoid.of_comp,
  ``IsNEfficientGroupoid.exists_lift,
  ``IsCechNerve.isNEfficientGroupoid_forget,
  ``SiteSheaves.IsLocallySurjective.of_comp_eq,
  ``SiteSheaves.IsLocallySurjective.isIso_homMk_of_isMonomorphism,
  ``SiteSheaves.isIso_homMk_of_isMonomorphism_of_comp_eq_map]
