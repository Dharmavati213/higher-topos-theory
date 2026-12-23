module

import HigherToposTheory

open HigherToposTheory.SheafPushforwardCriterion

example : List Lean.Name := [
  ``exists_comp_homMk_of_edge,
  ``exists_homMk_comp_of_simplex,
  ``presheavesIso,
  ``ambientEdge,
  ``nonempty_edge_of_triangle,
  ``exists_triangle_of_hom,
  ``nonempty_edge_ambientEdge,
  ``isIso_map_of_isEffectiveEpimorphism,
  ``mem_sheavesOnSite_of_isEffectiveEpimorphism,
  ``isEffectiveEpimorphism_of_mem_sheavesOnSite,
  ``mem_sheavesOnSite_iff_isEffectiveEpimorphism]
