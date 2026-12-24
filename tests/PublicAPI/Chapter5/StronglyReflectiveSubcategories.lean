module

import HigherToposTheory

open HigherToposTheory

-- Strongly reflective subcategories (HTT Lemmas 5.5.4.17–5.5.4.19)
example : List Lean.Name := [
  ``IsStronglyReflectiveSubcategory,
  ``isClosedUnderIsomorphisms_localObjects,
  ``isStronglyReflectiveSubcategory_localObjects,
  ``isStronglyReflectiveSubcategory_of_eq_localObjects,
  ``IsStronglyReflectiveSubcategory.exists_small_isLocal,
  ``isStronglyReflectiveSubcategory_iff_exists_small_isLocal,
  ``IsStronglyReflectiveSubcategory.inverseImage_rightAdjoint,
  ``IsStronglyReflectiveSubcategory.iInf,
  ``isStronglyReflectiveSubcategory_limitConeObjects,
  ``isStronglyReflectiveSubcategory_limitConeObjects_of_finitePoset,
  ``isStronglyReflectiveSubcategory_limitConeObjects_stdSimplex]
