module

import HigherToposTheory

open HigherToposTheory

-- Strong reflectivity of groupoid objects (HTT Proposition 6.1.2.9)
example : List Lean.Name := [
  ``hasAccessibleSmallSetLocalizations_of_isPresentable,
  ``isStronglyReflective_groupoidObjectProperty_of_presentable_simplicialObjects,
  ``groupoidObjects_stronglyReflective_of_presentable_simplicialObjects,
  ``isPresentableQuasicategory_simplicialObjectCategory,
  ``isStronglyReflectiveSubcategory_groupoidObjectProperty,
  ``groupoidObjects_stronglyReflective_of_isPresentable,
  ``simplexCategoryNerveULiftIso,
  ``simplicialObjectCategorySpacesIso,
  ``isPresentableQuasicategory_simplicialObjectCategory_spaces,
  ``isStronglyReflectiveSubcategory_groupoidObjectProperty_spaces]
