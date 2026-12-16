/-
The join comparison for left cones and its cobase-change square adapt the
right-cone argument in LeanFormalizations/Quasicategories/StraighteningInnerAnodyne.lean
at 8ee304188d38b22d3972836a7a7f75c9c4a04c41.
Copyright (c) 2026 The lean-formalizations contributors.
Used under Apache-2.0, see LICENSES/lean-formalizations-Apache-2.0.txt.
-/
module

public import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
public import HigherToposTheory.Chapter2.OneSidedFibrationDuality
public import HigherToposTheory.Chapter2.RelativeCones
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
import HigherToposTheory.Chapter2.JoinedAnodyneExtensions

/-!
# The covariant classes over a simplicial set

[HTT Definition 2.1.4.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=86)
(April 9, 2017, printed pp. 68–69) introduces three classes of maps in the
category of simplicial sets over `S`. Here they are morphism properties of
`Over S`.

* `covariantCofibrations S`: the underlying simplicial map is a monomorphism.
* `covariantHEquivalences S`: the induced map of left cones
  `C◁(X ⟶ S) ⟶ C◁(Y ⟶ S)` is a categorical equivalence in the sense of HTT
  Definition 1.1.5.14 (`SimplicialMap.IsCategoricalEquivalence`), as printed.
* `covariantHFibrations S`: the right lifting property against the maps that
  lie in both previous classes, as printed.

The classes `covariantEquivalences S` and `covariantFibrations S` are the
variants that test the map of left cones with the shared
`SSet.categoricalEquivalences` instead. That test restricts along the map into
every quasicategory of the same universe and compares isomorphism classes in
the homotopy categories. Its comparison with Definition 1.1.5.14 remains open,
so these variants are not identified with the printed classes.

[HTT Lemma 2.1.4.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=87)
(printed p. 69) says that left anodyne maps over `S` are covariant
equivalences. The source reduces to left horns and identifies the map of left
cones with a pushout of an inner horn. We use the saturated form of this
observation instead, HTT Lemma 2.1.2.3 for the empty inclusion `∅ ⟶ Δ[0]`.
For a left anodyne `i : X ⟶ Y` it makes the comparison `X◁ ⊔_X Y ⟶ Y◁`
inner anodyne. The map of left cones over `S` is a cobase change of that
comparison, so it is itself inner anodyne. Inner anodyne maps are categorical
equivalences in both senses: for Definition 1.1.5.14 this is HTT Lemma 2.2.5.2
(`SimplicialMap.isCategoricalEquivalence_of_innerAnodyneExtensions`).
-/

public section

open CategoryTheory Limits MorphismProperty
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

variable {X Y S : SSet.{u}}

section LeftAnodyne

/-- The cone of the source glued to the larger simplicial set along `i`. -/
private abbrev leftConeJoinPushout (i : X ⟶ Y) : SSet.{u} :=
  pushout (simplicialJoinInr (Δ[0] : SSet.{u}) X) i

/-- The comparison `X◁ ⊔_X Y ⟶ Y◁`. -/
private def leftConeJoinComparison (i : X ⟶ Y) :
    leftConeJoinPushout i ⟶ simplicialJoin (Δ[0] : SSet.{u}) Y :=
  pushout.desc (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ i))
    (simplicialJoinInr (Δ[0] : SSet.{u}) Y) (simplicialJoinInr_naturality (𝟙 _) i)

/-- The left-cone comparison of a left anodyne map is inner anodyne (HTT 2.1.2.3). -/
private theorem innerAnodyneExtensions_leftConeJoinComparison (i : X ⟶ Y)
    (hi : IsLeftAnodyne i) : SSet.innerAnodyneExtensions (leftConeJoinComparison i) := by
  let E := ⊥_ SSet.{u}
  let k : E ⟶ Δ[0] := initial.to _
  have : Mono k := inferInstanceAs (Mono (initial.to (Δ[0] : SSet.{u})))
  let eX := simplicialJoinLeftUnitIso (initialIsInitial : IsInitial E) X
  let eY := simplicialJoinLeftUnitIso (initialIsInitial : IsInitial E) Y
  let F := simplicialJoinBifunctor.{u}
  let s := pushout.inl (simplicialJoinInr (Δ[0] : SSet.{u}) X) i
  let t := pushout.inr (simplicialJoinInr (Δ[0] : SSet.{u}) X) i
  have hY : eY.hom ≫ F.map (k ×ₘ 𝟙 Y) = simplicialJoinInr (Δ[0] : SSet.{u}) Y :=
    (simplicialJoinInr_naturality k (𝟙 Y)).trans (Category.id_comp _)
  have po : IsPushout (F.map (k ×ₘ 𝟙 X)) (F.map (𝟙 E ×ₘ i)) s (eY.inv ≫ t) :=
    (IsPushout.of_hasPushout (simplicialJoinInr (Δ[0] : SSet.{u}) X) i).of_iso
      eX (Iso.refl _) eY (Iso.refl _)
      ((Category.comp_id _).trans
        ((simplicialJoinInr_naturality k (𝟙 X)).trans (Category.id_comp _)).symm)
      (simplicialJoinInr_naturality (𝟙 E) i).symm
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (eY.hom_inv_id_assoc t).symm)
  refine innerAnodyneExtensions_of_isPushout_join_leftAnodyne k i hi po ?_ ?_
  · exact pushout.inl_desc _ _ _
  · rw [Category.assoc, show t ≫ leftConeJoinComparison i =
      simplicialJoinInr (Δ[0] : SSet.{u}) Y from pushout.inr_desc _ _ _, ← hY,
      Iso.inv_hom_id_assoc]

variable {f : X ⟶ S} {g : Y ⟶ S}

/-- The glued cone maps to the left cone of `f` by sending `Y` into `S`. -/
private def leftConeJoinToRelativeCone (i : X ⟶ Y) (hi : i ≫ g = f) :
    leftConeJoinPushout i ⟶ simplicialRelativeLeftCone f :=
  pushout.desc (simplicialRelativeLeftConeLeg f) (g ≫ simplicialRelativeLeftConeBase f) (by
    rw [pushout.condition, ← hi, Category.assoc])

/-- The map of left cones is a cobase change of the join comparison. -/
private theorem isPushout_simplicialRelativeLeftConeMap (i : X ⟶ Y) (hi : i ≫ g = f) :
    IsPushout (leftConeJoinComparison i) (leftConeJoinToRelativeCone i hi)
      (simplicialRelativeLeftConeLeg g) (simplicialRelativeLeftConeMap i hi) := by
  let s := pushout.inl (simplicialJoinInr (Δ[0] : SSet.{u}) X) i
  let t := pushout.inr (simplicialJoinInr (Δ[0] : SSet.{u}) X) i
  have hs : s ≫ leftConeJoinToRelativeCone i hi = simplicialRelativeLeftConeLeg f :=
    pushout.inl_desc _ _ _
  have ht : t ≫ leftConeJoinToRelativeCone i hi = g ≫ simplicialRelativeLeftConeBase f :=
    pushout.inr_desc _ _ _
  have hc : t ≫ leftConeJoinComparison i = simplicialJoinInr (Δ[0] : SSet.{u}) Y :=
    pushout.inr_desc _ _ _
  have left : IsPushout t g (leftConeJoinToRelativeCone i hi)
      (simplicialRelativeLeftConeBase f) := by
    have outer : IsPushout (simplicialJoinInr (Δ[0] : SSet.{u}) X) (i ≫ g)
        (s ≫ leftConeJoinToRelativeCone i hi) (simplicialRelativeLeftConeBase f) := by
      rw [hi, hs]
      exact IsPushout.of_hasPushout _ _
    exact outer.of_top ht (IsPushout.of_hasPushout _ _)
  have outer : IsPushout (t ≫ leftConeJoinComparison i) g (simplicialRelativeLeftConeLeg g)
      (simplicialRelativeLeftConeBase f ≫ simplicialRelativeLeftConeMap i hi) := by
    rw [hc, simplicialRelativeLeftConeBase_map]
    exact IsPushout.of_hasPushout _ _
  refine outer.of_left ?_ left
  apply pushout.hom_ext
  · rw [← Category.assoc, ← Category.assoc, hs, simplicialRelativeLeftConeLeg_map]
    rw [show s ≫ leftConeJoinComparison i =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ i) from pushout.inl_desc _ _ _]
  · rw [← Category.assoc, ← Category.assoc, hc, ht, Category.assoc,
      simplicialRelativeLeftConeBase_map, pushout.condition]

/-- The map of left cones induced by a left anodyne map over `S` is inner anodyne.
This is the observation in the proof of HTT Lemma 2.1.4.6, for all left anodyne maps. -/
theorem innerAnodyneExtensions_simplicialRelativeLeftConeMap (i : X ⟶ Y) (hi : i ≫ g = f)
    (h : IsLeftAnodyne i) : SSet.innerAnodyneExtensions (simplicialRelativeLeftConeMap i hi) :=
  SSet.innerAnodyneExtensions.of_isPushout (isPushout_simplicialRelativeLeftConeMap i hi).flip
    (innerAnodyneExtensions_leftConeJoinComparison i h)

end LeftAnodyne

/-- Covariant cofibrations over `S`: maps whose underlying simplicial map is a
monomorphism (HTT Definition 2.1.4.5 (C)). -/
def covariantCofibrations (S : SSet.{u}) : MorphismProperty (Over S) :=
  (monomorphisms SSet.{u}).inverseImage (Over.forget S)

/-- Covariant equivalences over `S` as printed in HTT Definition 2.1.4.5 (W): maps whose
induced map of left cones is a categorical equivalence in the sense of HTT Definition 1.1.5.14.
-/
def covariantHEquivalences (S : SSet.{u}) : MorphismProperty (Over S) :=
  fun _ _ f ↦ SimplicialMap.IsCategoricalEquivalence ((simplicialRelativeLeftConeFunctor S).map f)

/-- Covariant fibrations over `S` as printed in HTT Definition 2.1.4.5 (F): maps that lift on
the right against every covariant cofibration that is a covariant equivalence in the sense of
`covariantHEquivalences`. -/
def covariantHFibrations (S : SSet.{u}) : MorphismProperty (Over S) :=
  (covariantCofibrations S ⊓ covariantHEquivalences S).rlp

/-- Covariant equivalences over `S`: maps whose induced map of left cones passes
the shared categorical-equivalence test (HTT Definition 2.1.4.5 (W), with the
shared test in place of HTT Definition 1.1.5.14). The printed class is
`covariantHEquivalences`. -/
def covariantEquivalences (S : SSet.{u}) : MorphismProperty (Over S) :=
  SSet.categoricalEquivalences.inverseImage (simplicialRelativeLeftConeFunctor S)

/-- Covariant fibrations over `S`: maps that lift on the right against all maps
lying in both previous classes (HTT Definition 2.1.4.5 (F), inheriting from
`covariantEquivalences` the shared test in place of HTT Definition 1.1.5.14 in (W)). The printed
class is `covariantHFibrations`. -/
def covariantFibrations (S : SSet.{u}) : MorphismProperty (Over S) :=
  (covariantCofibrations S ⊓ covariantEquivalences S).rlp

theorem covariantCofibrations_iff {X Y : Over S} (f : X ⟶ Y) :
    covariantCofibrations S f ↔ Mono f.left :=
  Iff.rfl

theorem covariantEquivalences_iff {X Y : Over S} (f : X ⟶ Y) :
    covariantEquivalences S f ↔
      SSet.categoricalEquivalences (simplicialRelativeLeftConeMap f.left (Over.w f)) :=
  Iff.rfl

theorem covariantFibrations_iff {X Y : Over S} (p : X ⟶ Y) :
    covariantFibrations S p ↔ ∀ ⦃A B : Over S⦄ (i : A ⟶ B), covariantCofibrations S i →
      covariantEquivalences S i → HasLiftingProperty i p :=
  ⟨fun h _ _ i hc he ↦ h i ⟨hc, he⟩, fun h _ _ i hi ↦ h i hi.1 hi.2⟩

theorem covariantHEquivalences_iff {X Y : Over S} (f : X ⟶ Y) :
    covariantHEquivalences S f ↔
      SimplicialMap.IsCategoricalEquivalence (simplicialRelativeLeftConeMap f.left (Over.w f)) :=
  Iff.rfl

theorem covariantHFibrations_iff {X Y : Over S} (p : X ⟶ Y) :
    covariantHFibrations S p ↔ ∀ ⦃A B : Over S⦄ (i : A ⟶ B), covariantCofibrations S i →
      covariantHEquivalences S i → HasLiftingProperty i p :=
  ⟨fun h _ _ i hc he ↦ h i ⟨hc, he⟩, fun h _ _ i hi ↦ h i hi.1 hi.2⟩

/-- **HTT Lemma 2.1.4.6.** Every left anodyne map over `S` is a covariant equivalence in the
printed sense: its map of left cones is inner anodyne, hence a categorical equivalence by HTT
Lemma 2.2.5.2. -/
theorem covariantHEquivalences_of_isLeftAnodyne {X Y : Over S} (f : X ⟶ Y)
    (hf : IsLeftAnodyne f.left) : covariantHEquivalences S f :=
  SimplicialMap.isCategoricalEquivalence_of_innerAnodyneExtensions
    (innerAnodyneExtensions_simplicialRelativeLeftConeMap f.left (Over.w f) hf)

/-- Every left anodyne map over `S` is a covariant equivalence (HTT Lemma 2.1.4.6,
with the shared categorical-equivalence test). -/
theorem covariantEquivalences_of_isLeftAnodyne {X Y : Over S} (f : X ⟶ Y)
    (hf : IsLeftAnodyne f.left) : covariantEquivalences S f :=
  (innerAnodyneExtensions_simplicialRelativeLeftConeMap f.left (Over.w f) hf).categoricalEquivalence

end

end HigherToposTheory
