/-
Copyright (c) 2026 The lean-formalizations contributors.
SPDX-License-Identifier: Apache-2.0

Adapted from Keima Akasaka's `LeanFormalizations/InfinityCosmos/PullbackInvariance.lean`
in lean-formalizations at revision 261fbe0d5ea05b761b6a225f94ef5c19ac00d99f.
The Book copy keeps `categoricalEquivalences_of_pullbackMap` with its three private helpers,
moved to the `HigherToposTheory` namespace and a single universe, and omits the ∞-cosmos
corollary `isRepresentableEquivalence_of_pullbackMap`.
See LICENSES/lean-formalizations-Apache-2.0.txt.
-/
module

public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import LeanFormalizations.Quasicategories.Isofibrations
import LeanFormalizations.InfinityCosmos.CoherentBoundaryLeibnizLifting
import LeanFormalizations.InfinityCosmos.QuasicategoryPullbacks
import LeanFormalizations.InfinityCosmos.QuasicategoryRepresentableEquivalences
import LeanFormalizations.Quasicategories.CategoricalGluing
import LeanFormalizations.Quasicategories.EquivalenceCoreCategoricalEquivalence
import LeanFormalizations.Quasicategories.EquivalenceCoreIsoClasses
import LeanFormalizations.Quasicategories.EquivalenceCorePullbacks
import LeanFormalizations.Quasicategories.KanPullbackCospans
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
import Mathlib.CategoryTheory.Monoidal.Closed.Braided

/-!
# Comparison of pullbacks along isofibrations

Consider two cospans of quasicategories whose right legs are isofibrations,
and a map between them whose three components are in the shared
`SSet.categoricalEquivalences` test. Then the induced map of pullbacks is in
that test as well. Its use here is the base-change step in the proof of
HTT Proposition 5.3.2.4 (April 9, 2017, printed p. 390), where the printed
argument cites Proposition 3.3.1.3 (printed p. 205,
[PDF p. 223](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=223)).

The proof is Emily Riehl and Dominic Verity, [*Elements of ∞-Category Theory* (2022),
Proposition 3.3.4, pp. 75–76](https://math.jhu.edu/~eriehl/elements.pdf#page=89),
specialized to quasicategories. After applying a simplicial function space
functor and taking equivalence cores, the two pullbacks become pullbacks of
Kan complexes along Kan fibrations. Comparison of Kan cospans then gives the
bijection on isomorphism classes required by the postcomposition test.

## Provenance and debt

This module copies the first part of
[`PullbackInvariance.lean`](https://github.com/higher-category-formalization/lean-formalizations/blob/261fbe0d5ea05b761b6a225f94ef5c19ac00d99f/LeanFormalizations/InfinityCosmos/PullbackInvariance.lean#L85-L204)
by Keima Akasaka, at the Book's dependency pin, under the Apache-2.0 option of its license.
That module publicly imports the Complete Segal Spaces library for its ∞-cosmos corollary.
The Book would otherwise build about 94 further shared modules to use the quasicategory
statement. The copy is debt. Delete it, and point `categoricalEquivalences_of_pullbackMap`
at the shared declaration, once the shared module is split so that the quasicategory
statement can be imported without the Complete Segal Spaces library.

The original module credits the Mathlib API that the copied proofs call:
[pullback squares](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Defs.lean#L49-L64),
[comparison with the chosen pullback](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Defs.lean#L191-L208),
[symmetry of pullback squares](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Defs.lean#L357-L358)
and [mapping preserved pullback squares](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Basic.lean#L793-L802)
by Kim Morrison, Joël Riou and Calle Sönne (copyright (c) 2022 Kim Morrison).
[Pullback projections of lifts](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/HasPullback.lean#L173-L181),
[pullback extensionality](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/HasPullback.lean#L219-L225)
and [maps of chosen pullbacks](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/HasPullback.lean#L256-L270)
are by Kim Morrison, Markus Himmel, Bhavik Mehta, Andrew Yang, Emily Riehl and Calle Sönne
(copyright (c) 2018 Kim Morrison).
[Internal hom and its right adjoint structure](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monoidal/Closed/Basic.lean#L74-L89)
are by Kim Morrison, Bhavik Mehta, Daniel Carranza and Joël Riou (copyright (c) 2020 Kim Morrison).
[Preservation of limits by right adjoints](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Adjunction/Limits.lean#L354-L357)
is by Reid Barton and Johan Commelin (copyright (c) 2019 Reid Barton).
[Leibniz pullbacks with an initial source](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/PullbackObjObj.lean#L371-L391)
are by Joël Riou and Jack McKoen (copyright (c) 2025 Joël Riou).
[Quasicategorical function spaces](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/AnodyneExtensions/Inner/PushoutProduct.lean#L151-L158)
are by Jack McKoen and Joël Riou (copyright (c) 2026 Jack McKoen).
[Fibrancy of the domain of a fibration over a fibrant object](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/ModelCategory/IsCofibrant.lean#L95-L100)
is by Joël Riou (copyright (c) 2025 Joël Riou).
The [homotopy category functor](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/HomotopyCat.lean#L606-L613)
is by Mario Carneiro, Emily Riehl and Joël Riou
(copyright (c) 2024 Mario Carneiro and Emily Riehl).
The [isomorphism class functor](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/IsomorphismClasses.lean#L41-L52)
is by Yury Kudryashov (copyright (c) 2019 Yury Kudryashov).
[Functoriality of composition](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Functor/Basic.lean#L39-L50)
is by Tim Baumann, Stephen Morgan and Kim Morrison (copyright (c) 2017 Kim Morrison).
[Associativity of composition](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Category/Basic.lean#L234-L241)
is by Stephen Morgan, Kim Morrison, Johannes Hölzl and Reid Barton
(copyright (c) 2017 Kim Morrison).
[Composition and cancellation of isomorphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Iso.lean#L315-L360)
and [preservation of isomorphisms by functors](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Iso.lean#L502-L504)
are by Tim Baumann, Stephen Morgan, Kim Morrison and Floris van Doorn
(copyright (c) 2017 Kim Morrison).
[Isomorphisms as bijections in the category of types](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Types/Basic.lean#L424-L427)
are by Stephen Morgan, Kim Morrison, Johannes Hölzl and Dagur Asgeirsson
(copyright (c) 2017 Kim Morrison).
Mathlib is licensed under Apache-2.0. The conical-pullback and enriched-representable
credits of the original belong to the omitted ∞-cosmos corollary.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MonoidalClosed SSet
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

open LeanFormalizations.Quasicategories

private theorem map_comparison_square {D E : Type*} [Category* D] [Category* E]
    (F : D ⥤ E) {W X Y Z : D}
    {a : W ⟶ X} {b : X ⟶ Z} {c : W ⟶ Y} {d : Y ⟶ Z} (h : a ≫ b = c ≫ d) :
    F.map a ≫ F.map b = F.map c ≫ F.map d := by
  simpa only [Functor.map_comp] using congrArg F.map h

-- Retained from the original for fidelity; this copy also compiles without it.
set_option backward.isDefEq.respectTransparency false in
private theorem isofibration_ihom_map (L : SSet.{u})
    {X Y : SSet.{u}} [Y.Quasicategory] {f : X ⟶ Y} (hf : quasicategoryIsofibrations f) :
    quasicategoryIsofibrations ((ihom L).map f) :=
  quasicategoryIsofibrations_leibnizCotensor hf
    (Functor.PullbackObjObj.ofIsInitial MonoidalClosed.internalHom (initial.to L) f
      initialIsInitial)

private theorem bijective_hoIsoClasses_of_pullbackMap
    {C A B P C' A' B' P' : SSet.{u}}
    [C.Quasicategory] [A.Quasicategory] [B.Quasicategory] [P.Quasicategory]
    [C'.Quasicategory] [A'.Quasicategory] [B'.Quasicategory] [P'.Quasicategory]
    {g : C ⟶ A} {f : B ⟶ A} {g' : C' ⟶ A'} {f' : B' ⟶ A'}
    {πC : P ⟶ C} {πB : P ⟶ B} {πC' : P' ⟶ C'} {πB' : P' ⟶ B'}
    {r : C ⟶ C'} {p : A ⟶ A'} {q : B ⟶ B'} {m : P ⟶ P'}
    (sq : IsPullback πC πB g f) (sq' : IsPullback πC' πB' g' f')
    (hf : quasicategoryIsofibrations f) (hf' : quasicategoryIsofibrations f')
    (hleft : g ≫ p = r ≫ g') (hright : f ≫ p = q ≫ f')
    (hr : categoricalEquivalences r) (hp : categoricalEquivalences p)
    (hq : categoricalEquivalences q)
    (hπC : m ≫ πC' = πC ≫ r) (hπB : m ≫ πB' = πB ≫ q) :
    Function.Bijective ((hoFunctor ⋙ isomorphismClasses).map m) := by
  -- Taking cores gives Kan cospans with a fibration on the right.
  let I := equivalenceCoreFunctor.{u}
  let : (I.obj C).KanComplex := kanComplex_equivalenceCore C
  let : (I.obj A).KanComplex := kanComplex_equivalenceCore A
  let : (I.obj B).KanComplex := kanComplex_equivalenceCore B
  let : (I.obj C').KanComplex := kanComplex_equivalenceCore C'
  let : (I.obj A').KanComplex := kanComplex_equivalenceCore A'
  let : (I.obj B').KanComplex := kanComplex_equivalenceCore B'
  let : Fibration (I.map f) := fibration_equivalenceCoreMap_of_quasicategoryIsofibrations f hf
  let : Fibration (I.map f') := fibration_equivalenceCoreMap_of_quasicategoryIsofibrations f' hf'
  have s : IsPullback (I.map πB) (I.map πC) (I.map f) (I.map g) :=
    (isPullback_equivalenceCoreMap_of_quasicategoryIsofibrations sq hf).flip
  have s' : IsPullback (I.map πB') (I.map πC') (I.map f') (I.map g') :=
    (isPullback_equivalenceCoreMap_of_quasicategoryIsofibrations sq' hf').flip
  let n := pullback.map (I.map f) (I.map g) (I.map f') (I.map g')
    (I.map q) (I.map r) (I.map p) (map_comparison_square I hright) (map_comparison_square I hleft)
  have hn : HasSimplicialHomotopyInverse n :=
    hasSimplicialHomotopyInverse_pullbackMap_of_kanCospans (I.map r) (I.map q) (I.map p)
      (map_comparison_square I hleft.symm) (map_comparison_square I hright.symm)
      (hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences hr)
      (hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences hq)
      (hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences hp)
  -- Compare the supplied core map with the map of chosen Kan pullbacks.
  have comm : I.map m ≫ s'.isoPullback.hom = s.isoPullback.hom ≫ n := by
    apply pullback.hom_ext
    · simp only [Category.assoc, n, pullback.map, pullback.lift_fst]
      rw [s'.isoPullback_hom_fst, s.isoPullback_hom_fst_assoc]
      exact map_comparison_square I hπB
    · simp only [Category.assoc, n, pullback.map, pullback.lift_snd]
      rw [s'.isoPullback_hom_snd, s.isoPullback_hom_snd_assoc]
      exact map_comparison_square I hπC
  let : Fibration (pullback.snd (I.map f) (I.map g)) :=
    kanFibration_pullback_snd (I.map f) (I.map g)
  let : Fibration (pullback.snd (I.map f') (I.map g')) :=
    kanFibration_pullback_snd (I.map f') (I.map g')
  let : (Limits.pullback (I.map f) (I.map g)).KanComplex :=
    isFibrant_of_fibration (pullback.snd (I.map f) (I.map g))
  let : (Limits.pullback (I.map f') (I.map g')).KanComplex :=
    isFibrant_of_fibration (pullback.snd (I.map f') (I.map g'))
  let F := hoFunctor ⋙ isomorphismClasses
  let : IsIso (F.map n) :=
    (CategoryTheory.isIso_iff_bijective _).2 (bijective_hoIsoClasses_of_kanHomotopyInverse hn)
  let : IsIso (F.map s.isoPullback.hom) := F.map_isIso s.isoPullback.hom
  let : IsIso (F.map s'.isoPullback.hom) := F.map_isIso s'.isoPullback.hom
  have : IsIso (F.map (I.map m) ≫ F.map s'.isoPullback.hom) := by
    rw [map_comparison_square F comm]
    infer_instance
  let : IsIso (F.map (I.map m)) := IsIso.of_isIso_comp_right _ (F.map s'.isoPullback.hom)
  -- The core inclusions induce bijections on isomorphism classes.
  let i : I.obj P ⟶ P := (equivalenceCore P).ι
  let i' : I.obj P' ⟶ P' := (equivalenceCore P').ι
  let : IsIso (F.map i) :=
    (CategoryTheory.isIso_iff_bijective _).2 (bijective_hoIsoClasses_equivalenceCore_inclusion P)
  let : IsIso (F.map i') :=
    (CategoryTheory.isIso_iff_bijective _).2 (bijective_hoIsoClasses_equivalenceCore_inclusion P')
  have naturality : i ≫ m = I.map m ≫ i' := (equivalenceCoreMap_ι m).symm
  have : IsIso (F.map i ≫ F.map m) := by
    rw [map_comparison_square F naturality]
    infer_instance
  exact (CategoryTheory.isIso_iff_bijective _).1 (IsIso.of_isIso_comp_left (F.map i) (F.map m))

/-- A comparison of pullbacks of quasicategories is in `SSet.categoricalEquivalences`
when its three components on the cospans are and the two right legs are isofibrations.
Riehl–Verity, *Elements*, Proposition 3.3.4, for quasicategories; a provenance copy of the
lean-formalizations declaration of the same name (see the module docstring). -/
theorem categoricalEquivalences_of_pullbackMap
    {C A B P C' A' B' P' : SSet.{u}}
    [C.Quasicategory] [A.Quasicategory] [C'.Quasicategory] [A'.Quasicategory]
    {g : C ⟶ A} {f : B ⟶ A} {g' : C' ⟶ A'} {f' : B' ⟶ A'}
    {πC : P ⟶ C} {πB : P ⟶ B} {πC' : P' ⟶ C'} {πB' : P' ⟶ B'}
    {r : C ⟶ C'} {p : A ⟶ A'} {q : B ⟶ B'} {m : P ⟶ P'}
    (sq : IsPullback πC πB g f) (sq' : IsPullback πC' πB' g' f')
    (hf : quasicategoryIsofibrations f) (hf' : quasicategoryIsofibrations f')
    (hleft : g ≫ p = r ≫ g') (hright : f ≫ p = q ≫ f')
    (hr : categoricalEquivalences r) (hp : categoricalEquivalences p)
    (hq : categoricalEquivalences q)
    (hπC : m ≫ πC' = πC ≫ r) (hπB : m ≫ πB' = πB ≫ q) :
    categoricalEquivalences m := by
  let : InnerFibration f := ((quasicategoryIsofibrations_iff f).1 hf).1
  let : InnerFibration f' := ((quasicategoryIsofibrations_iff f').1 hf').1
  let : B.Quasicategory := quasicategory_of_innerFibration f
  let : B'.Quasicategory := quasicategory_of_innerFibration f'
  let : P.Quasicategory := (quasicategory_and_isofibration_of_isPullback sq.flip hf).1
  let : P'.Quasicategory := (quasicategory_and_isofibration_of_isPullback sq'.flip hf').1
  apply (categoricalEquivalences_iff_postcomposition m).2
  intro L
  let F := ihom L
  exact bijective_hoIsoClasses_of_pullbackMap (F.map_isPullback sq) (F.map_isPullback sq')
    (isofibration_ihom_map L hf) (isofibration_ihom_map L hf')
    (map_comparison_square F hleft) (map_comparison_square F hright)
    (hr.ihom_map L) (hp.ihom_map L) (hq.ihom_map L)
    (map_comparison_square F hπC) (map_comparison_square F hπB)

end HigherToposTheory
