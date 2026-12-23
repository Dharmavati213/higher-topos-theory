module

import HigherToposTheory.Chapter6.GrothendieckSiteSheaves

/-!
Import regression test: all public definitions and theorems of HTT Definition 6.2.2.6 in
`HigherToposTheory.Chapter6.GrothendieckSiteSheaves` are available from the narrow import, and the
exposed definitions unfold definitionally.
-/

open CategoryTheory Opposite SSet HigherToposTheory HigherToposTheory.GrothendieckSiteSheaves
open scoped Simplicial

example : List Lean.Name :=
  [ ``HigherToposTheory.GrothendieckSiteSheaves.sieveOfMap
  , ``HigherToposTheory.GrothendieckSiteSheaves.sieveOfMap_obj_mk
  , ``HigherToposTheory.GrothendieckSiteSheaves.correspondsToSieve_iff_sieveOfMap_eq
  , ``HigherToposTheory.GrothendieckSiteSheaves.sieveOfMap_eq_of_over_iso
  , ``HigherToposTheory.GrothendieckSiteSheaves.sieveOfMap_yonedaArrow
  , ``HigherToposTheory.GrothendieckSiteSheaves.isEquivalenceEdge_yonedaArrow_const
  , ``HigherToposTheory.GrothendieckSiteSheaves.isMonomorphism_yonedaArrow_const
  , ``HigherToposTheory.GrothendieckSiteSheaves.sieveOfMap_yonedaArrow_const
  , ``HigherToposTheory.GrothendieckSiteSheaves.isEquivalenceEdge_of_isMonomorphism_of_sieveOfMap_top
  , ``HigherToposTheory.GrothendieckSiteSheaves.supportSieve_of_sieveOfMap
  , ``HigherToposTheory.GrothendieckSiteSheaves.subterminalPresheafClassesEquivSieve_of_sieveOfMap
  , ``HigherToposTheory.GrothendieckSiteSheaves.coveringMonomorphisms
  , ``HigherToposTheory.GrothendieckSiteSheaves.coveringMonomorphisms_eq_siteSheaves
  , ``HigherToposTheory.GrothendieckSiteSheaves.yonedaArrow_const_mem_coveringMonomorphisms
  , ``HigherToposTheory.GrothendieckSiteSheaves.IsSheaf
  , ``HigherToposTheory.GrothendieckSiteSheaves.sheafObjectProperty
  , ``HigherToposTheory.GrothendieckSiteSheaves.sheaves
  , ``HigherToposTheory.GrothendieckSiteSheaves.isSheaf_iff_isLocal_coveringSubobjectMaps
  , ``HigherToposTheory.GrothendieckSiteSheaves.isSheaf_iff_nativePrecomposition
  , ``HigherToposTheory.GrothendieckSiteSheaves.sheaves_eq_sheavesOnSite
  , ``HigherToposTheory.GrothendieckSiteSheaves.mem_sheaves_obj_zero_iff
  , ``HigherToposTheory.GrothendieckSiteSheaves.quasicategory_sheaves
  , ``HigherToposTheory.GrothendieckSiteSheaves.isFullyFaithful_sheaves_ι
  , ``HigherToposTheory.GrothendieckSiteSheaves.isSheaf_iff_of_iso
  , ``HigherToposTheory.GrothendieckSiteSheaves.sheafObjectProperty_isClosedUnderIsomorphisms
  , ``HigherToposTheory.GrothendieckSiteSheaves.coveringMonomorphisms_mono
  , ``HigherToposTheory.GrothendieckSiteSheaves.IsSheaf.of_le
  , ``HigherToposTheory.GrothendieckSiteSheaves.sheaves_antitone
  , ``HigherToposTheory.GrothendieckSiteSheaves.isSheaf_ofSieve_top
  , ``HigherToposTheory.GrothendieckSiteSheaves.isEquivalenceEdge_of_mem_coveringMonomorphisms_trivial
  , ``HigherToposTheory.GrothendieckSiteSheaves.isSheaf_trivial
  , ``HigherToposTheory.GrothendieckSiteSheaves.sheaves_trivial
  , ``HigherToposTheory.GrothendieckSiteSheaves.isIso_sheaves_trivial_ι
  ]

universe u

example {C : SSet.{u}} [C.Quasicategory] (J : InfinityGrothendieckTopology C)
    (F : (presheaves C) _⦋0⦌) :
    IsSheaf J F = LocalEquivalences.IsLocal (coveringMonomorphisms J) F :=
  rfl

example {C : SSet.{u}} [C.Quasicategory] (J : InfinityGrothendieckTopology C) :
    sheaves J = fullSubcategory (presheaves C) (sheafObjectProperty J) :=
  rfl
