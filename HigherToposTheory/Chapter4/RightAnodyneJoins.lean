/-
The proofs of `fibration_simplicialUndercategoryRelativeComparison_of_isRightFibration` and
`isRightAnodyne_of_isPushout_join_anodyne` follow, on the undercategory side, the proofs of
`fibration_leftJoinExtensionsRelativeComparison` and
`leftAnodyneExtensions_of_isPushout_join_of_anodyne` by Keima Akasaka in
LeanFormalizations/Quasicategories/OvercategoryRelativeLeftFibration.lean at
261fbe0d5ea05b761b6a225f94ef5c19ac00d99f.
Copyright (c) 2026 The lean-formalizations contributors.
Used under Apache-2.0, see LICENSES/lean-formalizations-Apache-2.0.txt.
-/
module

public import HigherToposTheory.Chapter1.WeakContractibility
public import HigherToposTheory.Chapter2.OneSidedFibrationDuality
public import HigherToposTheory.Chapter2.RelativeUndercategoryLifting
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic
import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory.Chapter1.RealizedLiftingTests
import HigherToposTheory.Chapter1.SimplicialJoinMonomorphisms
import HigherToposTheory.Chapter4.CofinalComposition
import HigherToposTheory.Chapter4.Idempotents
import LeanFormalizations.Quasicategories.JoinHornAnodyneExtensions
import LeanFormalizations.Quasicategories.KanQuillenCriterion

/-!
# Right anodyne join comparisons

HTT Lemmas 4.2.3.5 and 4.2.3.6 (April 9, 2017, printed p. 251,
[PDF p. 269](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=269)) concern joins
`A ⋆ B` along inclusions `A₀ ⊆ A` and `B₀ ⊆ B`. The geometric hypothesis of Lemma 4.2.3.5
is handled by the Kan–Quillen criterion from the pinned shared library.

* `fibration_simplicialUndercategoryRelativeComparison_of_isRightFibration`: over a right
  fibration, the Book relative undercategory comparison along a monomorphism lifts against every
  horn. Joining with a horn on the right gives right anodyne maps by the shared
  `rightAnodyneExtensions_of_isPushout_join_horn`, so the join-slice correspondence applies.
* `isRightAnodyne_of_isPushout_join_anodyne`: Lemma 4.2.3.5 for an anodyne `g`. An anodyne
  map lifts against the Kan fibrations of the previous item. This replaces the weak saturation
  argument of HTT's proof by the same correspondence.
* `isRightAnodyne_of_isPushout_join_weakEquivalence`: full Lemma 4.2.3.5. The Book's geometric
  comparison shows that Kan replacement inverts `g`, and the shared criterion makes `g` anodyne.
* `isRightAnodyne_simplicialJoin_map_point`: the case `B = Δ⁰` of Lemma 4.2.3.6. The cone points
  of `A₀ ⋆ Δ⁰` and `A ⋆ Δ⁰` are right anodyne, so Corollary 4.1.2.2 applies. HTT instead
  identifies the boundary case with a horn.
* `isRightAnodyne_simplicialJoin_map_of_anodyne_vertex`: Lemma 4.2.3.6 when some vertex
  inclusion `{b} ⊆ B` is anodyne. As in HTT, combine a cobase change of the point case with
  Lemma 4.2.3.5 for `{b} ⊆ B`.
* `isWeaklyContractible_of_anodyne_vertex`: a simplicial set with an anodyne vertex inclusion
  is weakly contractible, so the previous item covers a special case of HTT's hypothesis.

The undercategory arguments mirror Keima Akasaka's pinned overcategory results
[`fibration_leftJoinExtensionsRelativeComparison` and
`leftAnodyneExtensions_of_isPushout_join_of_anodyne`](https://github.com/higher-category-formalization/lean-formalizations/blob/261fbe0d5ea05b761b6a225f94ef5c19ac00d99f/LeanFormalizations/Quasicategories/OvercategoryRelativeLeftFibration.lean).
-/

public section

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra
open scoped CategoryTheory.Prod Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

open LeanFormalizations.Quasicategories (rightFibrations)

noncomputable section

/-- Over a right fibration, the relative undercategory comparison along a monomorphism is a
Kan fibration. -/
theorem fibration_simplicialUndercategoryRelativeComparison_of_isRightFibration
    {K L X Y : SSet.{u}} (k : K ⟶ L) [Mono k] (p : L ⟶ X) (q : X ⟶ Y)
    (hq : IsRightFibration q) :
    Fibration (simplicialUndercategoryRelativeComparison k p q) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro _ _ _ hj
  simp only [SSet.modelCategoryQuillen.J, iSup_iff] at hj
  obtain ⟨n, ⟨i⟩⟩ := hj
  let S := Functor.PushoutObjObj.ofHasPushout (Functor.curry.obj simplicialJoinBifunctor)
    k (SSet.horn (n + 1) i).ι
  refine (hasLiftingProperty_join_iff_relativeUndercategory _ k q S.isPushout S.inl_ι
    S.inr_ι).1 ?_ p
  exact LeanFormalizations.Quasicategories.rightAnodyneExtensions_of_isPushout_join_horn k i
    S.isPushout.flip S.inr_ι S.inl_ι q ((isRightFibration_iff_rightFibrations q).1 hq)

/-- HTT Lemma 4.2.3.5 for an anodyne `g`. For a monomorphism `f : A₀ ⟶ A` and an anodyne
`g : B₀ ⟶ B`, the comparison `(A ⋆ B₀) ⊔_{A₀ ⋆ B₀} (A₀ ⋆ B) ⟶ A ⋆ B` is right anodyne. HTT
assumes only that `g` is a monomorphism and a weak homotopy equivalence. -/
theorem isRightAnodyne_of_isPushout_join_anodyne {A₀ A B₀ B Q : SSet.{u}}
    (f : A₀ ⟶ A) [Mono f] (g : B₀ ⟶ B) (hg : SSet.anodyneExtensions g)
    {s : simplicialJoin A B₀ ⟶ Q} {t : simplicialJoin A₀ B ⟶ Q}
    (po : IsPushout (simplicialJoinBifunctor.map (f ×ₘ 𝟙 B₀))
      (simplicialJoinBifunctor.map (𝟙 A₀ ×ₘ g)) s t)
    {v : Q ⟶ simplicialJoin A B}
    (hs : s ≫ v = simplicialJoinBifunctor.map (𝟙 A ×ₘ g))
    (ht : t ≫ v = simplicialJoinBifunctor.map (f ×ₘ 𝟙 B)) :
    IsRightAnodyne v := fun _ _ q hq ↦
  (hasLiftingProperty_join_iff_relativeUndercategory g f q po hs ht).2 fun p ↦
    hg _ ((fibration_iff _).1
      (fibration_simplicialUndercategoryRelativeComparison_of_isRightFibration f p q hq))

/-- HTT Lemma 4.2.3.5 (Joyal). For monomorphisms `f : A₀ ⟶ A` and `g : B₀ ⟶ B`, if `g`
realizes to a weak homotopy equivalence, the induced map
`(A ⋆ B₀) ⊔_{A₀ ⋆ B₀} (A₀ ⋆ B) ⟶ A ⋆ B` is right anodyne. -/
theorem isRightAnodyne_of_isPushout_join_weakEquivalence {A₀ A B₀ B Q : SSet.{u}}
    (f : A₀ ⟶ A) [Mono f] (g : B₀ ⟶ B) [Mono g] (hg : simplicialGeometricWeakEquivalences g)
    {s : simplicialJoin A B₀ ⟶ Q} {t : simplicialJoin A₀ B ⟶ Q}
    (po : IsPushout (simplicialJoinBifunctor.map (f ×ₘ 𝟙 B₀))
      (simplicialJoinBifunctor.map (𝟙 A₀ ×ₘ g)) s t)
    {v : Q ⟶ simplicialJoin A B}
    (hs : s ≫ v = simplicialJoinBifunctor.map (𝟙 A ×ₘ g))
    (ht : t ≫ v = simplicialJoinBifunctor.map (f ×ₘ 𝟙 B)) :
    IsRightAnodyne v :=
  isRightAnodyne_of_isPushout_join_anodyne f g
    (LeanFormalizations.Quasicategories.anodyneExtensions_of_mono_of_isIso_toKanHomotopyCategory_map
      g (isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences g hg)) po hs ht

/-- The case `B = Δ⁰` of HTT Lemma 4.2.3.6: for every monomorphism `f : A₀ ⟶ A`, the map
`A₀ ⋆ Δ⁰ ⟶ A ⋆ Δ⁰` is right anodyne. -/
theorem isRightAnodyne_simplicialJoin_map_point {A₀ A : SSet.{u}} (f : A₀ ⟶ A) [Mono f] :
    IsRightAnodyne (simplicialJoinBifunctor.map (f ×ₘ 𝟙 (Δ[0] : SSet.{u}))) := by
  have : Mono (simplicialJoinBifunctor.map (f ×ₘ 𝟙 (Δ[0] : SSet.{u}))) :=
    simplicialJoin_map_mono f _
  refine isRightAnodyne_of_comp (isRightAnodyne_simplicialRightConePoint A₀) ?_
  change IsRightAnodyne (simplicialJoinInr A₀ Δ[0] ≫ _)
  rw [simplicialJoinInr_naturality, Category.id_comp]
  exact isRightAnodyne_simplicialRightConePoint A

/-- HTT Lemma 4.2.3.6 when a vertex inclusion `b : Δ⁰ ⟶ B` is anodyne: for every monomorphism
`f : A₀ ⟶ A`, the map `A₀ ⋆ B ⟶ A ⋆ B` is right anodyne. HTT assumes only that `B` is weakly
contractible. -/
theorem isRightAnodyne_simplicialJoin_map_of_anodyne_vertex {A₀ A B : SSet.{u}}
    (f : A₀ ⟶ A) [Mono f] (b : (Δ[0] : SSet.{u}) ⟶ B) (hb : SSet.anodyneExtensions b) :
    IsRightAnodyne (simplicialJoinBifunctor.map (f ×ₘ 𝟙 B)) := by
  let l := simplicialJoinBifunctor.map (f ×ₘ 𝟙 (Δ[0] : SSet.{u}))
  let r := simplicialJoinBifunctor.map (𝟙 A₀ ×ₘ b)
  have w : l ≫ simplicialJoinBifunctor.map (𝟙 A ×ₘ b) =
      r ≫ simplicialJoinBifunctor.map (f ×ₘ 𝟙 B) := by
    simp only [l, r, ← Functor.map_comp, prod_comp, Category.id_comp, Category.comp_id]
  let po := IsPushout.of_hasPushout l r
  have hv := isRightAnodyne_of_isPushout_join_anodyne f b hb po
    (pushout.inl_desc _ _ w) (pushout.inr_desc _ _ w)
  have hr : rightFibrations.llp (pushout.inr l r) :=
    MorphismProperty.of_isPushout po.flip
      ((isRightAnodyne_iff_rightAnodyneExtensions l).1 (isRightAnodyne_simplicialJoin_map_point f))
  rw [← pushout.inr_desc _ _ w, isRightAnodyne_iff_rightAnodyneExtensions]
  exact rightFibrations.llp.comp_mem _ _ hr ((isRightAnodyne_iff_rightAnodyneExtensions _).1 hv)

/-- A simplicial set with an anodyne vertex inclusion `b : Δ⁰ ⟶ B` is weakly contractible. So the
hypothesis of `isRightAnodyne_simplicialJoin_map_of_anodyne_vertex` is a special case of the
weak contractibility assumed in HTT Lemma 4.2.3.6. -/
theorem isWeaklyContractible_of_anodyne_vertex {B : SSet.{u}} (b : (Δ[0] : SSet.{u}) ⟶ B)
    (hb : SSet.anodyneExtensions b) : IsWeaklyContractible B :=
  (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
    (simplicialGeometricWeakEquivalences_of_anodyneExtensions hb)).1
    (isWeaklyContractible_stdSimplex ⦋0⦌)

end

end HigherToposTheory
