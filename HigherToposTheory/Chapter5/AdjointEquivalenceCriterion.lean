module

public import HigherToposTheory.Chapter5.AdjunctionEquivalences

import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import HigherToposTheory.Chapter5.AdjunctionTriangleComponents
import HigherToposTheory.Chapter5.FactorizationHelpers
import all HigherToposTheory.Chapter5.AdjunctionUnit
import all HigherToposTheory.Chapter5.EnrichedHomotopyAdjunction
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion

/-!
# Adjoint functors which are equivalences on homotopy categories

A functor between ∞-categories which induces an equivalence of homotopy categories need not be an
equivalence. This file shows that it is one if it has a right adjoint. Let `f ⊣ g` be an adjunction
of ∞-categories with unit `η`, in the sense of HTT Proposition 5.2.2.8 (April 2017), and suppose
that `hf` is an equivalence. Then all components of `η` are invertible, so `f ≫ g` is an equivalence
on mapping spaces. Since `g` is an equivalence on the mapping spaces out of the image of `f`, the
functor `f` is fully faithful.

## Main results

- `IsQuasicategoryLeftAdjoint.categoricalEquivalences_left`: if `f ⊣ g` and `hf` is an equivalence
  of categories, then `f` is a categorical equivalence.
- `areHomotopic_of_forall_isIso`: two functors with a natural transformation whose components are
  invertible are homotopic.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (lift)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

local notation "H" => SimplicialGeometricHomotopyCategory
local notation "Q" => toSimplicialGeometricHomotopyCategory
local notation "preHom" => eHomWhiskerRight H
local notation "postHom" => eHomWhiskerLeft H
local notation "ho" => SSet.HomotopyCategory.homMk

variable {A C D : SSet.{u}}

private abbrev mapHom (f : A ⟶ C) (x y : A _⦋0⦌) :=
  homotopyHomMap f (x := x) (y := y) rfl rfl

private theorem mapHom_comp (f : A ⟶ C) (g : C ⟶ D) (x y : A _⦋0⦌) :
    mapHom f x y ≫ mapHom g (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y) = mapHom (f ≫ g) x y :=
  homotopyHomMap_comp f g _ rfl rfl rfl rfl rfl rfl rfl

private def homEnrichedEquiv (x y : C _⦋0⦌) :
    (HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) ≃ (eVertex C x ⟶ eVertex C y) :=
  (hoToForgetEnrichmentFF C).homEquiv.trans
    (Iso.homCongr (eqToIso (hoToForgetEnrichment_obj x)) (eqToIso (hoToForgetEnrichment_obj y)))

private theorem homEnrichedEquiv_homMk {x y : C _⦋0⦌} (e : Edge x y) :
    homEnrichedEquiv x y (ho e) = eEdge e := by
  rw [eEdge_eq]
  rfl

private theorem homEnrichedEquiv_map [C.Quasicategory] (f : C ⟶ D) {x y : C _⦋0⦌}
    (φ : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) :
    ForgetEnrichment.homTo H (homEnrichedEquiv x y φ) ≫ mapHom f x y =
      ForgetEnrichment.homTo H (homEnrichedEquiv (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)
        ((mapHomotopyCategory f).map φ)) := by
  obtain ⟨e, rfl⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom φ
  let e' : Edge x y := e
  exact (congrArg (fun a ↦ ForgetEnrichment.homTo H a ≫ mapHom f x y)
    (homEnrichedEquiv_homMk e')).trans ((homotopyEnrichmentEdge_map f e').trans
      (congrArg (ForgetEnrichment.homTo H) (homEnrichedEquiv_homMk (e'.map f))).symm)

private theorem homTo_comp_eq_postHom {E : Type u} [EnrichedCategory H E]
    {a b c : ForgetEnrichment H E} (φ : a ⟶ b) (e : b ⟶ c) :
    ForgetEnrichment.homTo H (φ ≫ e) = ForgetEnrichment.homTo H φ ≫ postHom a e := by
  change eHomEquiv H (φ ≫ e) = eHomEquiv H φ ≫ (ρ_ _).inv ≫ _ ◁ eHomEquiv H e ≫ _
  rw [eHomEquiv_comp, rightUnitor_inv_naturality_assoc, ← tensorHom_def_assoc,
    unitors_inv_equal]
  rfl

section

variable [C.Quasicategory] [D.Quasicategory] {f : C ⟶ D} {g : D ⟶ C}

omit [C.Quasicategory] [D.Quasicategory] in
set_option backward.isDefEq.respectTransparency false in
private theorem postHom_component (η : AdjunctionUnitTransformation f g) (x y : C _⦋0⦌) :
    postHom (eVertex C x) (eEdge (η.component y)) =
      mapHom f x y ≫ η.geometricHomMap x (f.app (op ⦋0⦌) y) := by
  refine (preHom_naturality η x y).trans ?_
  rw [AdjunctionUnitTransformation.geometricHomMap_eq, ← Category.assoc]
  exact congrArg (· ≫ _) (mapHom_comp f g x y).symm

private theorem bijective_comp_component (η : AdjunctionUnitTransformation f g) (hη : η.IsUnit)
    [(mapHomotopyCategory f).Full] [(mapHomotopyCategory f).Faithful] (x y : C _⦋0⦌) :
    Function.Bijective fun φ : eVertex C x ⟶ eVertex C y ↦ φ ≫ eEdge (η.component y) := by
  let fx := f.app (op ⦋0⦌) x
  let fy := f.app (op ⦋0⦌) y
  let k := η.geometricHomMap x fy
  have : IsIso k := η.isIso_geometricHomMap hη x fy
  let F := mapHomotopyCategory f
  let E := (homEnrichedEquiv x y).symm.trans
    ((Functor.FullyFaithful.ofFullyFaithful F).homEquiv.trans (homEnrichedEquiv fx fy))
  have key (φ : eVertex C x ⟶ eVertex C y) :
      ForgetEnrichment.homTo H (φ ≫ eEdge (η.component y)) =
        ForgetEnrichment.homTo H (E φ) ≫ k := by
    obtain ⟨φ, rfl⟩ := (homEnrichedEquiv x y).surjective φ
    have hE : E (homEnrichedEquiv x y φ) = homEnrichedEquiv fx fy (F.map φ) :=
      congrArg (fun a : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y ↦
        homEnrichedEquiv fx fy (F.map a)) (Equiv.symm_apply_apply _ φ)
    refine (homTo_comp_eq_postHom _ _).trans ((congrArg (_ ≫ ·)
      (postHom_component η x y)).trans ((Category.assoc _ _ _).symm.trans ?_))
    exact congrArg (· ≫ k) ((homEnrichedEquiv_map f φ).trans
      (congrArg (ForgetEnrichment.homTo H) hE).symm)
  refine ⟨fun φ ψ h ↦ E.injective ?_, fun χ ↦ ?_⟩
  · have h' := congrArg (ForgetEnrichment.homTo H) h
    dsimp only at h'
    rw [key, key] at h'
    exact (cancel_mono k).1 h'
  · refine ⟨E.symm (ForgetEnrichment.homOf H (ForgetEnrichment.homTo H χ ≫ inv k)), ?_⟩
    change ForgetEnrichment.homTo H (_ ≫ eEdge (η.component y)) = ForgetEnrichment.homTo H χ
    rw [key, Equiv.apply_symm_apply, ForgetEnrichment.homTo_homOf, Category.assoc,
      IsIso.inv_hom_id, Category.comp_id]

/-- If `hf` is fully faithful, then the components of the unit of an adjunction `f ⊣ g` are
invertible. -/
theorem AdjunctionUnitTransformation.isIso_component (η : AdjunctionUnitTransformation f g)
    (hη : η.IsUnit) [(mapHomotopyCategory f).Full] [(mapHomotopyCategory f).Faithful]
    (x : C _⦋0⦌) : IsIso (ho (η.component x)) := by
  refine (isIso_eEdge_iff _).1 ?_
  obtain ⟨s, hs⟩ := (bijective_comp_component η hη ((f ≫ g).app (op ⦋0⦌) x) x).2 (𝟙 _)
  dsimp only at hs
  refine ⟨s, (bijective_comp_component η hη x x).1 ?_, hs⟩
  dsimp only
  rw [Category.assoc, hs, Category.comp_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- A left adjoint functor between ∞-categories is a categorical equivalence if it induces an
equivalence of homotopy categories. -/
theorem IsQuasicategoryLeftAdjoint.categoricalEquivalences_left
    (h : IsQuasicategoryLeftAdjoint f g) [(mapHomotopyCategory f).IsEquivalence] :
    categoricalEquivalences f := by
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation f g).1 h
  have hi (x : C _⦋0⦌) : IsIso (eEdge (η.component x)) :=
    (isIso_eEdge_iff _).2 (η.isIso_component hη x)
  have hf : SimplicialMap.IsFullyFaithful f := by
    refine (SimplicialMap.isFullyFaithful_iff Q f).2 fun x y ↦ ?_
    change IsIso (mapHom f x y)
    have := η.isIso_geometricHomMap hη x (f.app (op ⦋0⦌) y)
    have := hi y
    refine (isIso_comp_right_iff _ (η.geometricHomMap x (f.app (op ⦋0⦌) y))).1 ?_
    rw [← postHom_component]
    exact isIso_postHom _ _
  exact (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences f).1
    ((SimplicialMap.isGeometricEquivalence_iff f).2
      ⟨hf, inferInstanceAs (mapHomotopyCategory f).EssSurj⟩)

end

/-- Two functors into an ∞-category are homotopic if there is a natural transformation between them
whose components are invertible. This is the converse of `AreHomotopic.exists_homotopy`. -/
theorem areHomotopic_of_forall_isIso [C.Quasicategory] {f g : A ⟶ C} (β : SSet.Homotopy f g)
    (hβ : ∀ x : A _⦋0⦌,
      IsIso (ho (Edge.ofSimplicialObjectHomotopy β.toSimplicialObjectHomotopy x))) :
    AreHomotopic f g := by
  let a := curry β.h
  have hv (i : Fin 2) (k : A ⟶ C)
      (hk : lift (𝟙 A) (SSet.const (stdSimplex.obj₀Equiv.symm i.rev)) ≫ β.h = k) :
      ((ihom A).obj C).δ i (SSet.yonedaEquiv a) = functionSpaceVertexEquiv A C k := by
    rw [← hk, ← curry_vertex, Equiv.apply_symm_apply, ← stdSimplex.yonedaEquiv_δ_comp]
    fin_cases i
    · rw [show stdSimplex.δ (⟨0, by decide⟩ : Fin 2) = _ from stdSimplex.δ_zero_eq_const]
      rw [SSet.const_comp, SSet.yonedaEquiv_const]
      rfl
    · rw [show stdSimplex.δ (⟨1, by decide⟩ : Fin 2) = _ from stdSimplex.δ_one_eq_const]
      rw [SSet.const_comp, SSet.yonedaEquiv_const]
      rfl
  have ha : IsIso (ho (Edge.mk' (SSet.yonedaEquiv a))) :=
    (isEquivalenceEdge_iff_pointwise a).2 fun x ↦ by
      have h : lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})) ≫ uncurry a = SSet.yonedaEquiv.symm
          (Edge.ofSimplicialObjectHomotopy β.toSimplicialObjectHomotopy x).edge := by
        rw [simplicialHomotopy_component_yoneda, uncurry_curry]
      rw [h]
      exact isIso_homMk_of_edge_eq _ _ (Equiv.apply_symm_apply _ _).symm (hβ x)
  refine (areHomotopic_iff_functionSpaceIsoClass_eq f g).2 (Quotient.sound ?_)
  exact ⟨eqToIso (congrArg HomotopyCategory.mk (hv 1 f β.h₀).symm) ≪≫
    @asIso _ _ _ _ (ho (Edge.mk' (SSet.yonedaEquiv a))) ha ≪≫
      eqToIso (congrArg HomotopyCategory.mk (hv 0 g β.h₁))⟩

end

end HigherToposTheory
