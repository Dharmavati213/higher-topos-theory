module

public import HigherToposTheory.Chapter6.FibrewiseComponents
public import HigherToposTheory.Chapter6.SpacesHomotopyGroupsZero

import HigherToposTheory.Chapter2.TruncatedKanSimplexExtensions
import Mathlib.CategoryTheory.LiftingProperties.Limits
import HigherToposTheory.Chapter5.SpacesEdgeTransport
import HigherToposTheory.Chapter6.ConnectiveTruncatedOrthogonality
import HigherToposTheory.Chapter6.ConnectivityBaseChange
import HigherToposTheory.Chapter6.SliceProducts
import HigherToposTheory.Chapter6.SphereHomotopyGroupsInfinityTopos
import HigherToposTheory.Chapter7.InfinityToposConnectivity
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter7.SpacesConnectivity
import HigherToposTheory.Chapter7.SpacesPointClasses

/-!
# The `0`-truncation of a Kan fibration over its base

Let `p : Y ⟶ X` be a Kan fibration of Kan complexes, regarded as an object of the slice
`spaces_{/X}` of the ∞-category of spaces. Its fibrewise path components
(`HigherToposTheory.Chapter6.FibrewiseComponents`) form a Kan complex `π₀(Y/X)` with a Kan fibration
`π₀(Y/X) ⟶ X` whose fibres are discrete, and a map `Y ⟶ π₀(Y/X)` over `X`. We show that this map is
a `0`-truncation of `p` in the slice `spaces_{/X}`, in the sense of
[HTT Proposition 5.5.6.18](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=459) for the
∞-topos `spaces_{/X}`. This is the relative version of
`HigherToposTheory.Chapter6.SpacesZeroTruncation` (the case `X = ∗`), and an auxiliary result for
HTT §6.5.1 (Hub #3245), where `π₀` of an object of a slice ∞-topos is its `0`-truncation
([HTT Definition 6.5.1.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=676)).

As everywhere in this library, a `0`-truncation is a morphism `e` with
`IsLocalizationMorphism (truncatedObjectProperty 0 _) e`. By
`ConnectivityAmbient.isLocalizationMorphism_overcategory` it suffices that the image of `e` in
`spaces` is `1`-connective and that its target is `0`-truncated in the slice.

## Main results

- `spacesCompStruct`: the `2`-simplex of `spaces` given by a composable pair of maps.
- `isNConnective_spacesEdgeOfHom_kanFibrewiseComponentsMap`: `Y ⟶ π₀(Y/X)` is `1`-connective.
- `isTruncatedMorphism_spacesEdgeOfHom_kanFibrewiseComponentsProj`: `π₀(Y/X) ⟶ X` is `0`-truncated.
- `exists_isLocalizationMorphism_kanFibrewiseComponents`: `Y ⟶ π₀(Y/X)`, as a morphism of the
  slice over `X`, is a `0`-truncation.
-/

public section

open CategoryTheory Limits Opposite SSet HomotopicalAlgebra
open SSet.HomotopyCategory (homMk)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

/-- The `2`-simplex of `spaces` given by a composable pair of maps of Kan complexes. -/
def spacesCompStruct {X Y Z : KanCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Edge.CompStruct (spacesEdgeOfHom f) (spacesEdgeOfHom g) (spacesEdgeOfHom (f ≫ g)) :=
  let N := ordinaryToSimplicialNerve KanCat.{u}
  Edge.CompStruct.mk (N.app (op ⦋2⦌) (ComposableArrows.mk₂ f g))
    ((SSet.δ_naturality_apply N 2 _).symm.trans (congrArg (N.app _) (nerve.δ₂_mk₂_eq f g)))
    ((SSet.δ_naturality_apply N 0 _).symm.trans (congrArg (N.app _) (nerve.δ₀_mk₂_eq f g)))
    ((SSet.δ_naturality_apply N 1 _).symm.trans (congrArg (N.app _) (nerve.δ₁_mk₂_eq f g)))

variable {Y X : KanCat.{u}} (p : Y ⟶ X) [Fibration p.hom]

/-- The fibrewise path components of a Kan fibration of Kan complexes, as a Kan complex. -/
abbrev kanFibrewiseComponents : KanCat.{u} :=
  let : X.obj.KanComplex := X.property
  KanCat.of (fibrewiseComponents p.hom)

/-- The quotient map to the fibrewise path components. -/
abbrev kanFibrewiseComponentsMap : Y ⟶ kanFibrewiseComponents p :=
  ObjectProperty.homMk (fibrewiseComponentsMap p.hom)

/-- The projection of the fibrewise path components to the base. -/
abbrev kanFibrewiseComponentsProj : kanFibrewiseComponents p ⟶ X :=
  ObjectProperty.homMk (fibrewiseComponentsProj p.hom)

theorem kanFibrewiseComponentsMap_proj :
    kanFibrewiseComponentsMap p ≫ kanFibrewiseComponentsProj p = p := by
  ext1
  exact fibrewiseComponentsMap_proj (p := p.hom)

/-- The quotient map to the fibrewise path components is `1`-connective in `spaces`. -/
theorem isNConnective_spacesEdgeOfHom_kanFibrewiseComponentsMap :
    IsNConnective ((1 : WithTop ℕ) : WithBot (WithTop ℕ))
      (spacesEdgeOfHom (kanFibrewiseComponentsMap p)) := by
  refine isNConnective_spacesEdgeOfHom_of_hasLiftingProperty _ _ fun k hk ↦ ?_
  obtain _ | _ | k := k
  · exact hasLiftingProperty_boundary_zero_fibrewiseComponentsMap
  · exact hasLiftingProperty_boundary_one_fibrewiseComponentsMap
  · exfalso
    have : ((k + 2 : ℕ) : WithTop ℕ) ≤ 1 := WithBot.coe_le_coe.1 hk
    norm_cast at this

/-- The projection of the fibrewise path components is `0`-truncated in `spaces`. -/
theorem isTruncatedMorphism_spacesEdgeOfHom_kanFibrewiseComponentsProj :
    IsTruncatedMorphism 0 (spacesEdgeOfHom (kanFibrewiseComponentsProj p)) := by
  let : X.obj.KanComplex := X.property
  let q := fibrewiseComponentsProj p.hom
  rw [← spacesEdge_eq_spacesEdgeOfHom q, isTruncatedMorphism_spacesEdge_iff,
    isTruncatedKanMap_iff_of_fibration]
  intro z
  have hpb := IsPullback.of_hasPullback q (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X.obj)
  let : (Δ[0] : SSet.{u}).KanComplex :=
    LeanFormalizations.Quasicategories.kanComplex_standardPoint
  let : (pullback q (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X.obj)).KanComplex :=
    kanComplex_of_isPullback hpb
  refine (isHomotopyTruncated_iff_exists_simplex_extension 0).2 fun k hk a ↦ ?_
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  have := hpb.hasLiftingProperty (boundary.{u} (n + 2)).ι
  have sq : CommSq a (boundary.{u} (n + 2)).ι
      (pullback.snd q (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X.obj))
      (stdSimplex.isTerminalObj₀.from _) := ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_left⟩

/-- **The `0`-truncation of a Kan fibration over its base.** Let `p : Y ⟶ X` be a Kan fibration of
Kan complexes. The quotient map `Y ⟶ π₀(Y/X)` to the fibrewise path components, a morphism of the
slice `spaces_{/X}` from `p` to the projection `π₀(Y/X) ⟶ X`, is a `0`-truncation in the slice. -/
theorem exists_isLocalizationMorphism_kanFibrewiseComponents :
    ∃ m : Edge (overcategoryVertex (spacesEdgeOfHom p))
        (overcategoryVertex (spacesEdgeOfHom (kanFibrewiseComponentsProj p))),
      (m.map (simplicialOvercategoryProjection _)).edge =
          (spacesEdgeOfHom (kanFibrewiseComponentsMap p)).edge ∧
        IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm m.edge) := by
  have hC := isInfinityTopos_spaces.{u}.connectivityAmbient
  have c := spacesCompStruct (kanFibrewiseComponentsMap p) (kanFibrewiseComponentsProj p)
  rw [kanFibrewiseComponentsMap_proj] at c
  obtain ⟨m, hm⟩ := exists_edge_overcategoryVertex_of_compStruct c
  refine ⟨m, hm, hC.isLocalizationMorphism_overcategory (n := 0) m ?_ ?_⟩
  · have h1 := connectivityDegreeOfInt_natCast 1
    rw [Nat.cast_one] at h1
    rw [isNConnective_iff_of_edge_eq hm, zero_add, h1]
    exact isNConnective_spacesEdgeOfHom_kanFibrewiseComponentsMap p
  · exact (isTruncatedMorphism_iff_isTruncatedObject_overcategory 0 _).1
      (isTruncatedMorphism_spacesEdgeOfHom_kanFibrewiseComponentsProj p)

end

end HigherToposTheory
