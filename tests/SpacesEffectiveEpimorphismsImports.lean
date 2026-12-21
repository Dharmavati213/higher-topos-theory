module

import HigherToposTheory.Chapter7.SpacesEffectiveEpimorphisms

open CategoryTheory SSet
open scoped Simplicial

section PublicApiCheck

example : List Lean.Name :=
  [ ``HigherToposTheory.kanHomOfSpacesEdge
  , ``HigherToposTheory.mapOfSpacesEdge
  , ``HigherToposTheory.mapOfSpacesEdge_spacesEdge
  , ``HigherToposTheory.spacesEdge_mapOfSpacesEdge
  , ``HigherToposTheory.mapπ₀_compStruct
  , ``HigherToposTheory.spacesPiZeroFunctor
  , ``HigherToposTheory.spacesPiZeroFunctor_obj
  , ``HigherToposTheory.spacesPiZeroFunctor_map_homMk
  , ``HigherToposTheory.spacesPiZeroFunctor_map_spacesEdge
  , ``HigherToposTheory.exists_isCechNerveOf_spaces
  , ``HigherToposTheory.componentSubcomplex
  , ``HigherToposTheory.componentSubcomplex_fibration
  , ``HigherToposTheory.componentSubcomplex_kanComplex
  , ``HigherToposTheory.isTruncatedKanMap_neg_one_componentSubcomplex_ι
  , ``HigherToposTheory.isTruncatedKanMap_neg_two_of_neg_one_of_surjective_mapπ₀
  , ``HigherToposTheory.isEffectiveEpimorphism_spacesEdge_iff_surjective_mapπ₀
  , ``HigherToposTheory.isEffectiveEpimorphism_spaces_iff_surjective_mapπ₀ ]

end PublicApiCheck
