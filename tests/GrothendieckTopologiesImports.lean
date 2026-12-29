module

import HigherToposTheory.Chapter6.GrothendieckTopologies

/-!
Import regression test verifying that `HigherToposTheory.Chapter6.GrothendieckTopologies`
exports all expected public declarations with narrow imports, and that `@[expose]`d
definitions unfold cleanly across the modern `module` boundary. Run with
`lake env lean -DwarningAsError=true tests/GrothendieckTopologiesImports.lean` after building
the Book.
-/

open CategoryTheory Opposite SSet HigherToposTheory
open scoped Simplicial

example : List Lean.Name :=
  [ ``HigherToposTheory.edgeVertex
  , ``HigherToposTheory.edge_δ_one
  , ``HigherToposTheory.edge_δ_zero
  , ``HigherToposTheory.edgeOfMap
  , ``HigherToposTheory.InfinitySieve
  , ``HigherToposTheory.InfinitySieve.ext
  , ``HigherToposTheory.InfinitySieve.subcomplex
  , ``HigherToposTheory.InfinitySieve.mem_subcomplex_obj_zero
  , ``HigherToposTheory.InfinitySieve.subcomplex_injective
  , ``HigherToposTheory.InfinitySieve.closed_iff_edges
  , ``HigherToposTheory.InfinitySieve.top_obj
  , ``HigherToposTheory.InfinitySieve.bot_obj
  , ``HigherToposTheory.InfinitySieve.comap
  , ``HigherToposTheory.InfinitySieve.comap_obj
  , ``HigherToposTheory.InfinitySieve.comap_mono
  , ``HigherToposTheory.InfinitySieve.comap_id
  , ``HigherToposTheory.InfinitySieve.comap_comp
  , ``HigherToposTheory.InfinitySieve.comap_top
  , ``HigherToposTheory.InfinitySieve.subcomplex_comap
  , ``HigherToposTheory.InfinitySieve.downwardClosedEquivOfFullEssSurj
  , ``HigherToposTheory.InfinitySieve.comapEquivOfCategoricalEquivalence
  , ``HigherToposTheory.InfinitySieve.comapEquivOfCategoricalEquivalence_apply
  , ``HigherToposTheory.InfinitySieve.charBit
  , ``HigherToposTheory.InfinitySieve.charMap
  , ``HigherToposTheory.InfinitySieve.ofCharMap
  , ``HigherToposTheory.InfinitySieve.charMapEquiv
  , ``HigherToposTheory.edgeVertex_δ_one
  , ``HigherToposTheory.edgeVertex_δ_zero
  , ``HigherToposTheory.ObjectSieve
  , ``HigherToposTheory.overEdgeToSource
  , ``HigherToposTheory.overEdgeToTarget
  , ``HigherToposTheory.trivialKanFibrations_overEdgeToSource
  , ``HigherToposTheory.categoricalEquivalences_overEdgeToSource
  , ``HigherToposTheory.ObjectSieve.pullback
  , ``HigherToposTheory.ObjectSieve.pullback_spec
  , ``HigherToposTheory.ObjectSieve.pullback_unique
  , ``HigherToposTheory.ObjectSieve.pullback_top
  , ``HigherToposTheory.overVertexEdge
  , ``HigherToposTheory.overVertexEdge_target
  , ``HigherToposTheory.overVertexEdge_source
  , ``HigherToposTheory.InfinityGrothendieckTopology
  , ``HigherToposTheory.InfinityGrothendieckTopology.ext
  , ``HigherToposTheory.trivialInfinityGrothendieckTopology
  , ``HigherToposTheory.overVertexEdgeStruct
  , ``HigherToposTheory.overEdge_comp_homMk
  , ``HigherToposTheory.overHomotopyFunctor
  , ``HigherToposTheory.overHomotopyFunctor_obj_mk
  , ``HigherToposTheory.overHomotopyFunctor_map_homMk
  , ``HigherToposTheory.overHomotopyFunctor_obj_surjective
  , ``HigherToposTheory.overHomotopyFunctor_full
  , ``HigherToposTheory.overHomotopyFunctor_essSurj
  , ``HigherToposTheory.sieveEquivObjectSieve
  , ``HigherToposTheory.sieveEquivObjectSieve_apply_obj
  , ``HigherToposTheory.sieveEquivObjectSieve_pullback
  , ``HigherToposTheory.infinityGrothendieckTopologyEquivHomotopy
  , ``HigherToposTheory.grothendieckTopologyEquivOfEquivalence
  , ``HigherToposTheory.infinityGrothendieckTopologyNerveEquiv
  , ``HigherToposTheory.CovCat
  , ``HigherToposTheory.CovCat.Hom
  , ``HigherToposTheory.CovCat.Hom.ext
  , ``HigherToposTheory.CovCat.forget
  , ``HigherToposTheory.CovCat.isStronglyCartesian_pullback
  , ``HigherToposTheory.CovCat.isFibered_forget
  , ``HigherToposTheory.CovCat.isCartesianFibration_nerveMap_forget
  , ``HigherToposTheory.CovCat.Fiber
  , ``HigherToposTheory.CovCat.fiberInclusion
  , ``HigherToposTheory.CovCat.nerveMap_fiberInclusion_isPullback
  , ``HigherToposTheory.covInfinityCat
  , ``HigherToposTheory.covForget
  , ``HigherToposTheory.isCartesianFibration_covForget
  , ``HigherToposTheory.quasicategory_covInfinityCat
  , ``HigherToposTheory.covInfinityCatFiberIso
  ]

section UnfoldingChecks

universe u

example {C : SSet.{u}} (S : InfinitySieve C) :
    S.subcomplex = fullSubcategory C S.obj :=
  rfl

example {C D : SSet.{u}} (f : C ⟶ D) (S : InfinitySieve D) (x : C.HomotopyCategory) :
    (S.comap f).obj x ↔ S.obj ((SSet.mapHomotopyCategory f).obj x) :=
  Iff.rfl

example {C : SSet.{u}} (χ : C ⟶ (Δ[1] : SSet.{u})) (x : C.HomotopyCategory) :
    (InfinitySieve.ofCharMap χ).obj x ↔
      stdSimplex.obj₀Equiv (χ.app (op ⦋0⦌) (SSet.HomotopyCategory.objEquiv x)) = 0 :=
  Iff.rfl

example {C : SSet.{u}} [C.Quasicategory] (c : C _⦋0⦌) (S : ObjectSieve c) :
    S ∈ (trivialInfinityGrothendieckTopology C).sieves c ↔ S = ⊤ :=
  Iff.rfl

example {C : SSet.{u}} [C.Quasicategory] (c : C _⦋0⦌) (S : Sieve (SSet.HomotopyCategory.mk c))
    (x : (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)).HomotopyCategory) :
    (sieveEquivObjectSieve c S).obj x ↔ S.arrows ((overHomotopyFunctor c).obj x).hom :=
  Iff.rfl

example {C : Type u} [SmallCategory.{u} C] (J : CategoryTheory.GrothendieckTopology C)
    (X : CovCat J) :
    (CovCat.forget J).obj X = X.obj :=
  rfl

example {C : Type u} [SmallCategory.{u} C] (J : CategoryTheory.GrothendieckTopology C)
    (c : C) (S : CovCat.Fiber J c) :
    (CovCat.fiberInclusion J c).obj S = ⟨c, S.1, S.2⟩ :=
  rfl

example {C : SSet.{u}} [C.Quasicategory] (J : InfinityGrothendieckTopology C) :
    covInfinityCat J =
      Limits.pullback (nerveAdjunction.unit.app C)
        (nerveMap (CovCat.forget (infinityGrothendieckTopologyEquivHomotopy C J))) :=
  rfl

end UnfoldingChecks
