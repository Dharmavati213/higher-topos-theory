/-
The walking-arrow lifting argument is adapted from lean-formalizations PR #835 (Hub #2769).
Copyright (c) 2026 The lean-formalizations contributors. SPDX-License-Identifier: MIT OR Apache-2.0
-/
module

public import HigherToposTheory.Chapter1.AccessibleSubcategories
public import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
public import HigherToposTheory.Chapter1.SimplicialCategoryCoproducts
public import HigherToposTheory.Chapter1.SimplicialCategoryFilteredHoms
public import HigherToposTheory.Chapter2.JoyalModelCategory
public import HigherToposTheory.Chapter4.NerveFunctorInvariance
public import LeanFormalizations.Quasicategories.SimplicialWalkingArrow

import HigherToposTheory.Chapter1.RealizedKanComparison
import HigherToposTheory.Chapter1.NerveReconstruction
import HigherToposTheory.Chapter3.CoherentRealizationCobaseChange
import HigherToposTheory.Chapter3.EnrichedHomWordComparison
import HigherToposTheory.Chapter5.CoherentBoundaryAttachment
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
import LeanFormalizations.Quasicategories.CoherentInnerHornRealization
import Mathlib.CategoryTheory.LiftingProperties.Adjunction
import Mathlib.CategoryTheory.Presentable.Finite
import Mathlib.CategoryTheory.Presentable.StrongGenerator

/-!
# The literal coherent realization and nerve in the Joyal–Bergner comparison

For [HTT Theorem 2.2.5.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=107),
we compare the printed weak equivalences and generating cofibrations of
small simplicial categories with the original coherent realization and nerve.
The hom objects use Kan–Quillen weak equivalences. The source of the adjunction
uses the separate Joyal model structure.
-/

@[expose] public section

open CategoryTheory Limits EnrichedCategory HomotopicalAlgebra MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.SimplicialWalkingArrow
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap)

universe u w

namespace HigherToposTheory.JoyalBergner

noncomputable section

/-- The object generator of HTT A.3.2.4, presented by the coherent
realization of the empty boundary into the standard point. -/
abbrev objectGenerator : coherentRealization.obj (SSet.boundary 0 : SSet.{u}) ⟶
    coherentRealization.obj (SSet.stdSimplex.obj (SimplexCategory.mk 0)) :=
  coherentRealization.map (SSet.boundary 0).ι

/-- The object and hom generators of the Bergner cofibrations. -/
inductive bergnerGenerators : MorphismProperty SmallSimplicialCategory.{u} where
  | object : bergnerGenerators objectGenerator
  | homBoundary (n : ℕ) : bergnerGenerators (walkingSimplicialArrow.map (SSet.boundary n).ι)

instance : IsSmall.{w} bergnerGenerators.{u} := by
  let gen : Option ℕ → bergnerGenerators.{u}.toSet := fun
    | none => ⟨Arrow.mk objectGenerator, .object⟩
    | some n => ⟨Arrow.mk (walkingSimplicialArrow.map (SSet.boundary n).ι), .homBoundary n⟩
  have surj : Function.Surjective gen := by
    rintro ⟨⟨_, _, _⟩, h⟩
    cases h with
    | object => exact ⟨none, rfl⟩
    | homBoundary n => exact ⟨some n, rfl⟩
  let : Small.{w} (Option ℕ) := small_lift.{0, 0, w} _
  exact ⟨small_of_surjective surj⟩

open scoped Simplicial

/-- The weak equivalences of HTT §A.3.2 for simplicial enrichment. -/
def bergnerWeakEquivalences : MorphismProperty SmallSimplicialCategory.{u} :=
  fun _ _ F ↦ (∀ x y, simplicialGeometricWeakEquivalences (F.map x y)) ∧
    (SimplicialComponents.componentFunctor F).EssSurj

/-- The printed homwise and component tests agree with equivalence in the
Book's geometric homotopy enrichment. -/
theorem bergnerWeakEquivalences_iff {C D : SmallSimplicialCategory.{u}} (F : C ⟶ D) :
    bergnerWeakEquivalences F ↔ SimplicialFunctor.IsGeometricEquivalence F := by
  rw [SimplicialFunctor.IsGeometricEquivalence, SimplicialFunctor.isGeometricEquivalence_iff,
    SimplicialFunctor.isFullyFaithful_iff toKanHomotopyCategory]
  exact and_congr_left fun _ ↦
    forall_congr' fun x ↦ forall_congr' fun y ↦
      simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map (F.map x y)

private theorem bergner_precomp_iff {A B C : SmallSimplicialCategory.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (hf : bergnerWeakEquivalences f) :
    bergnerWeakEquivalences (f ≫ g) ↔ bergnerWeakEquivalences g := by
  have h := SimplicialFunctor.precomp_geometricEquivalence_iff f g ((bergnerWeakEquivalences_iff f).1 hf)
  rw [bergnerWeakEquivalences_iff, bergnerWeakEquivalences_iff,
    SimplicialFunctor.IsGeometricEquivalence, SimplicialFunctor.IsGeometricEquivalence,
    SimplicialFunctor.isGeometricEquivalence_iff, SimplicialFunctor.isGeometricEquivalence_iff]
  exact and_congr h.1 h.2

private theorem bergner_postcomp_iff {A B C : SmallSimplicialCategory.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (hg : bergnerWeakEquivalences g) :
    bergnerWeakEquivalences (f ≫ g) ↔ bergnerWeakEquivalences f := by
  have h := SimplicialFunctor.postcomp_geometricEquivalence_iff f g ((bergnerWeakEquivalences_iff g).1 hg)
  rw [bergnerWeakEquivalences_iff, bergnerWeakEquivalences_iff,
    SimplicialFunctor.IsGeometricEquivalence, SimplicialFunctor.IsGeometricEquivalence,
    SimplicialFunctor.isGeometricEquivalence_iff, SimplicialFunctor.isGeometricEquivalence_iff]
  exact and_congr h.1 h.2

instance : bergnerWeakEquivalences.{u}.HasTwoOutOfThreeProperty where
  comp_mem f g hf hg := (bergner_precomp_iff f g hf).2 hg
  of_precomp f g hf := (bergner_precomp_iff f g hf).1
  of_postcomp f g hg := (bergner_postcomp_iff f g hg).1

instance : bergnerWeakEquivalences.{u}.ContainsIdentities where
  id_mem C := by
    refine ⟨fun x y ↦ ?_, ⟨fun y ↦ ⟨y, ⟨Iso.refl _⟩⟩⟩⟩
    change simplicialGeometricWeakEquivalences (𝟙 (x ⟶[SSet.{u}] y))
    exact simplicialGeometricWeakEquivalences.id_mem _

private theorem isomorphisms_le_bergnerWeakEquivalences :
    isomorphisms SmallSimplicialCategory.{u} ≤ bergnerWeakEquivalences := by
  intro A B f hf
  let e := @asIso _ _ _ _ f hf
  refine ⟨fun x y ↦ ?_, Functor.essSurj_of_surj (fun y ↦ ?_)⟩
  · have h := CoherentWeight.isIso_homMap_iso e (x := x) (y := y) rfl rfl
    rw [show homMap e.hom (a := x) (b := y) rfl rfl = f.map x y from Category.comp_id _] at h
    exact simplicialGeometricWeakEquivalences.of_isIso _
  · exact ⟨e.inv.obj y, congrArg (fun t : B ⟶ B ↦ t.obj y) e.inv_hom_id⟩

/-- The printed Bergner weak equivalences are closed under arbitrary small filtered
colimits in the arrow category. -/
theorem bergnerWeakEquivalences_of_isColimit_filtered {J : Type u} [SmallCategory J] [IsFiltered J]
    {D : J ⥤ Arrow SmallSimplicialCategory.{u}} {c : Cocone D} (hc : IsColimit c)
    (h : ∀ j, bergnerWeakEquivalences (D.obj j).hom) : bergnerWeakEquivalences c.pt.hom := by
  apply (bergnerWeakEquivalences_iff _).2
  exact SimplicialCategoryFilteredHoms.isGeometricEquivalence_of_filteredColimit
    (Functor.whiskerLeft D Arrow.leftToRight)
    (Arrow.leftFunc.mapCocone c) (Arrow.rightFunc.mapCocone c)
    (isColimitOfPreserves Arrow.leftFunc hc) (isColimitOfPreserves Arrow.rightFunc hc)
    c.pt.hom (fun j ↦ Arrow.w (c.ι.app j))
    (fun j ↦ (bergnerWeakEquivalences_iff _).1 (h j))

/-- The remaining perfection condition is a single small family of weak-equivalence
arrows presenting every weak-equivalence arrow by a small directed colimit. -/
theorem isPerfectMorphismClass_bergnerWeakEquivalences_iff_smallGenerator :
    IsPerfectMorphismClass.{u} bergnerWeakEquivalences.{u} ↔
      ∃ (Q : ObjectProperty (Arrow SmallSimplicialCategory.{u})) (_ : ObjectProperty.Small.{u} Q),
        (∀ A, Q A → bergnerWeakEquivalences A.hom) ∧
        ∀ A, bergnerWeakEquivalences A.hom →
          ∃ (J : Type u) (_ : PartialOrder J) (_ : IsFiltered J), Q.colimitsOfShape J A :=
  ⟨IsPerfectMorphismClass.smallGenerator, fun h ↦
    ⟨isomorphisms_le_bergnerWeakEquivalences, inferInstance,
      fun hc hD ↦ bergnerWeakEquivalences_of_isColimit_filtered hc hD, h⟩⟩

/-- Accessibility of the weak-equivalence arrows supplies the directed presentations
required by perfect model recognition. -/
theorem isPerfectMorphismClass_bergnerWeakEquivalences_of_accessible
    (h : IsAccessibleSubcategory.{u}
      (fun A : Arrow SmallSimplicialCategory.{u} ↦ bergnerWeakEquivalences A.hom)) :
    IsPerfectMorphismClass.{u} bergnerWeakEquivalences.{u} := by
  apply isPerfectMorphismClass_bergnerWeakEquivalences_iff_smallGenerator.2
  obtain ⟨κ, _, hκ⟩ := h
  obtain ⟨Q, hQ, hQW, hGen⟩ := ((isKappaAccessibleSubcategory_iff_posets _ _).1 hκ).2
  refine ⟨Q, hQ, hQW, fun A hA ↦ ?_⟩
  obtain ⟨J, hJ, hFiltered, hP⟩ := hGen A hA
  let : PartialOrder J := hJ
  exact ⟨J, hJ, isFiltered_of_isCardinalFiltered J κ, hP⟩

private abbrev Marked (K : SSet.{u}) {C : SmallSimplicialCategory.{u}} (x y : C) :=
  MarkedEnrichedFunctor (A := asSCat K) .source .target x y

private def pre {K L : SSet.{u}} (i : K ⟶ L) {C : SmallSimplicialCategory.{u}} {x y : C}
    (a : Marked L x y) : Marked K x y :=
  ⟨walkingSimplicialArrow.map i ≫ a.val, a.property⟩

private def post {K : SSet.{u}} {C D : SmallSimplicialCategory.{u}} (P : C ⟶ D)
    {x y : C} (a : Marked K x y) : Marked K (P.obj x) (P.obj y) :=
  ⟨a.val ≫ P, congrArg P.obj a.property.1, congrArg P.obj a.property.2⟩

private theorem classify_post {K : SSet.{u}} {C D : SmallSimplicialCategory.{u}} (P : C ⟶ D)
    {x y : C} (a : Marked K x y) :
    markedFunctorEquiv K _ _ (post P a) = markedFunctorEquiv K _ _ a ≫ P.map x y := by
  have h := RightMappingComparison.homMap_comp (F := a.val) (G := P) (H := a.val ≫ P)
    (a := .source) (b := .target) rfl a.property.1 a.property.2 rfl rfl
    (congrArg P.obj a.property.1) (congrArg P.obj a.property.2)
  change markedFunctorEquiv K _ _ a ≫ (P.map x y ≫ 𝟙 _) =
    markedFunctorEquiv K _ _ (post P a) at h
  rw [Category.comp_id] at h
  exact h.symm

private theorem classify_pre {K L : SSet.{u}} (i : K ⟶ L) {C : SmallSimplicialCategory.{u}}
    {x y : C} (a : Marked L x y) :
    markedFunctorEquiv K _ _ (pre i a) = i ≫ markedFunctorEquiv L _ _ a :=
  markedFunctorEquiv_precomp i x y a

/-- Lifting against the walking arrow on a map tests the original hom maps.
The diagonal solves the ordinary enriched square, including when either
attaching functor identifies the marked endpoints. -/
theorem hasLiftingProperty_walkingArrow_iff {K L : SSet.{u}} (i : K ⟶ L)
    {C D : SmallSimplicialCategory.{u}} (P : C ⟶ D) :
    HasLiftingProperty (walkingSimplicialArrow.map i) P ↔
      ∀ x y : C, HasLiftingProperty i (P.map x y) := by
  constructor
  · intro h x y
    refine ⟨fun {f g} sq ↦ ?_⟩
    let a := (markedFunctorEquiv K x y).symm f
    let b := (markedFunctorEquiv L (P.obj x) (P.obj y)).symm g
    have e : post P a = pre i b := by
      apply (markedFunctorEquiv K _ _).injective
      rw [classify_post, classify_pre, show markedFunctorEquiv K _ _ a = f from Equiv.apply_symm_apply ..,
        show markedFunctorEquiv L _ _ b = g from Equiv.apply_symm_apply ..]
      exact sq.w
    let s : CommSq a.val (walkingSimplicialArrow.map i) P b.val := ⟨congrArg Subtype.val e⟩
    obtain ⟨d⟩ := (h.sq_hasLift s).exists_lift
    let l : Marked L x y := ⟨d.l,
      (congrArg (fun H : asSCat K ⟶ C ↦ H.obj .source) d.fac_left).trans a.property.1,
      (congrArg (fun H : asSCat K ⟶ C ↦ H.obj .target) d.fac_left).trans a.property.2⟩
    have el : pre i l = a := Subtype.ext d.fac_left
    have er : post P l = b := Subtype.ext d.fac_right
    exact CommSq.HasLift.mk' ⟨markedFunctorEquiv L x y l,
      (classify_pre i l).symm.trans ((congrArg (markedFunctorEquiv K x y) el).trans (Equiv.apply_symm_apply ..)),
      (classify_post P l).symm.trans ((congrArg (markedFunctorEquiv L _ _) er).trans (Equiv.apply_symm_apply ..))⟩
  · intro h
    refine ⟨fun {f g} sq ↦ ?_⟩
    let x := f.obj .source
    let y := f.obj .target
    let a : Marked K x y := ⟨f, rfl, rfl⟩
    let b : Marked L (P.obj x) (P.obj y) := ⟨g,
      (congrArg (fun H : asSCat K ⟶ D ↦ H.obj .source) sq.w).symm,
      (congrArg (fun H : asSCat K ⟶ D ↦ H.obj .target) sq.w).symm⟩
    let e : post P a = pre i b := Subtype.ext sq.w
    let s : CommSq (markedFunctorEquiv K _ _ a) i (P.map x y) (markedFunctorEquiv L _ _ b) :=
      ⟨(classify_post P a).symm.trans ((congrArg (markedFunctorEquiv K _ _) e).trans (classify_pre i b))⟩
    obtain ⟨d⟩ := ((h x y).sq_hasLift s).exists_lift
    let l := (markedFunctorEquiv L x y).symm d.l
    have hl : markedFunctorEquiv L x y l = d.l := Equiv.apply_symm_apply ..
    refine CommSq.HasLift.mk' ⟨l.val, ?_, ?_⟩
    · apply congrArg Subtype.val (show pre i l = a from ?_)
      apply (markedFunctorEquiv K _ _).injective
      rw [classify_pre, hl]
      exact d.fac_left
    · apply congrArg Subtype.val (show post P l = b from ?_)
      apply (markedFunctorEquiv L _ _).injective
      rw [classify_post, hl]
      exact d.fac_right

private def boundaryZeroIsInitial : IsInitial (∂Δ[0] : SSet.{u}) :=
  Subcomplex.isInitialBot.ofIso (Subcomplex.eqToIso boundary_zero.symm)

/-- The coherent realization of the zero boundary is the empty simplicial category. -/
@[no_expose]
def realizedBoundaryZeroIsInitial :
    IsInitial (coherentRealization.obj (∂Δ[0] : SSet.{u})) :=
  IsInitial.isInitialObj coherentRealization _ boundaryZeroIsInitial

private def realizedPointFunctorEquiv (C : SmallSimplicialCategory.{u}) :
    (coherentRealization.obj Δ[0] ⟶ C) ≃ C :=
  (coherentRealizationAdjunction.homEquiv Δ[0] C).trans
    (SSet.yonedaEquiv.trans (coherentNerveVertexEquiv C))

private theorem realizedPointFunctorEquiv_comp {C D : SmallSimplicialCategory.{u}}
    (F : coherentRealization.obj Δ[0] ⟶ C) (G : C ⟶ D) :
    realizedPointFunctorEquiv D (F ≫ G) = G.obj (realizedPointFunctorEquiv C F) := by
  simp only [realizedPointFunctorEquiv, Equiv.trans_apply, Adjunction.homEquiv_naturality_right,
    SSet.yonedaEquiv_comp, coherentNerveVertexEquiv_naturality]

open SimplicialCategoryCoproduct in
open MonoidalCategory in
private def singletonFunctorEquiv (C : SmallSimplicialCategory.{u}) : (singleton ⟶ C) ≃ C where
  toFun F := F.obj PUnit.unit
  invFun x :=
    { obj _ := x
      map _ _ := eId SSet x
      map_id _ := Category.id_comp _
      map_comp _ _ _ := by
        change (λ_ (𝟙_ SSet.{u})).hom ≫ eId SSet x =
          (eId SSet x ⊗ₘ eId SSet x) ≫ eComp SSet x x x
        apply (cancel_epi (λ_ _).inv).mp
        rw [Iso.inv_hom_id_assoc, tensorHom_def'_assoc, ← leftUnitor_inv_naturality_assoc,
          e_id_comp, Category.comp_id] }
  left_inv F := by
    refine EnrichedFunctor.ext _ (fun a ↦ by cases a; rfl) ?_
    rintro ⟨⟩ ⟨⟩
    change eId SSet (F.obj PUnit.unit) ≫ 𝟙 _ = F.map PUnit.unit PUnit.unit
    have hi := F.map_id PUnit.unit
    change 𝟙 (𝟙_ SSet.{u}) ≫ F.map PUnit.unit PUnit.unit = _ at hi
    exact (Category.comp_id _).trans (hi.symm.trans (Category.id_comp _))
  right_inv _ := rfl

open SimplicialCategoryFilteredHoms

private abbrev walkingSimplex (n : SimplexCategory) : SmallSimplicialCategory.{u} :=
  walkingSimplicialArrow.obj (SSet.stdSimplex.obj n)

private def walkingSimplexArrow (n : SimplexCategory) :
    Arrow (degreeCat (walkingSimplex.{u} n) (op n)) :=
  @Arrow.mk (degreeCat (walkingSimplex.{u} n) (op n)) _ .source .target
    (SSet.yonedaEquiv (𝟙 _))

set_option backward.isDefEq.respectTransparency false in
private def walkingSimplexFunctorEquiv (n : SimplexCategory) (C : SmallSimplicialCategory.{u}) :
    (walkingSimplex n ⟶ C) ≃ Arrow (degreeCat C (op n)) where
  toFun f := (degreeArrows (op n)).map f (walkingSimplexArrow n)
  invFun a := ((markedFunctorEquiv _ a.left a.right).symm
    (SSet.yonedaEquiv.symm a.hom)).val
  left_inv f := by
    change ((markedFunctorEquiv _ (f.obj .source) (f.obj .target)).symm
      (SSet.yonedaEquiv.symm ((f.map .source .target).app (op n)
        (SSet.yonedaEquiv (𝟙 _))))).val = f
    simp only [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.symm_apply_apply]
    have hf := (markedFunctorEquiv (SSet.stdSimplex.obj n) _ _).symm_apply_apply
      ⟨f, rfl, rfl⟩
    change ((markedFunctorEquiv _ _ _).symm (f.map .source .target ≫ eqToHom rfl)) = _ at hf
    rw [eqToHom_refl, Category.comp_id] at hf
    exact congrArg Subtype.val hf
  right_inv a := by
    let f := (markedFunctorEquiv (SSet.stdSimplex.obj n) a.left a.right).symm
      (SSet.yonedaEquiv.symm a.hom)
    have h := (markedFunctorEquiv (SSet.stdSimplex.obj n) a.left a.right).apply_symm_apply
      (SSet.yonedaEquiv.symm a.hom)
    rw [markedFunctorEquiv_apply] at h
    have h' := congrArg SSet.yonedaEquiv h
    simp only [Equiv.apply_symm_apply] at h'
    change (degreeArrows (op n)).map f.val (walkingSimplexArrow n) = a
    refine (arrow_mk_homMap f.val f.property.1 f.property.2 (op n)
      (SSet.yonedaEquiv (𝟙 (SSet.stdSimplex.obj n)))).symm.trans ?_
    apply congrArg (fun t ↦ @Arrow.mk (degreeCat C (op n)) _ a.left a.right t)
    exact (SSet.yonedaEquiv_comp (𝟙 _) _).symm.trans
      ((congrArg SSet.yonedaEquiv (Category.id_comp _)).trans h')

private def walkingSimplexCoyonedaIso (n : SimplexCategory) :
    coyoneda.obj (op (walkingSimplex.{u} n)) ≅ degreeArrows (op n) :=
  NatIso.ofComponents (fun C ↦ (walkingSimplexFunctorEquiv n C).toIso) (by
    intro A B f
    apply ConcreteCategory.hom_ext
    intro g
    have h := (degreeArrows (op n)).map_comp g f
    exact (ConcreteCategory.congr_hom h (walkingSimplexArrow n)).symm)

private def realizedPointCoyonedaIso :
    coyoneda.obj (op (coherentRealization.obj (Δ[0] : SSet.{u}))) ≅ simplicialCategoryObjects :=
  NatIso.ofComponents (fun C ↦ (realizedPointFunctorEquiv C).toIso) (by
    intro A B f
    apply ConcreteCategory.hom_ext
    intro g
    exact realizedPointFunctorEquiv_comp g f)

private abbrev presentableGenerators (n : Option SimplexCategory) : SmallSimplicialCategory.{u} :=
  match n with
  | .none => coherentRealization.obj (Δ[0] : SSet.{u})
  | .some n => walkingSimplex n

private theorem presentableGenerators_finitelyPresentable (n : Option SimplexCategory) :
    IsFinitelyPresentable.{u} (presentableGenerators.{u} n) := by
  apply (isFinitelyPresentable_iff_preservesFilteredColimitsOfSize).mpr
  refine ⟨fun J _ _ ↦ ?_⟩
  cases n with
  | none =>
    let := preservesColimitsOfShape_objects.{u} (J := J)
    exact preservesColimitsOfShape_of_natIso realizedPointCoyonedaIso.symm
  | some n =>
    let := preservesColimitsOfShape_degreeArrows (J := J) (op n)
    exact preservesColimitsOfShape_of_natIso (walkingSimplexCoyonedaIso n).symm

private abbrev generatorTest (n : Option SimplexCategory) : SmallSimplicialCategory.{u} ⥤ Type u :=
  match n with
  | none => simplicialCategoryObjects
  | some d => degreeArrows (op d)

private def generatorTestIso (n : Option SimplexCategory) :
    coyoneda.obj (op (presentableGenerators.{u} n)) ≅ generatorTest n :=
  match n with
  | none => realizedPointCoyonedaIso
  | some d => walkingSimplexCoyonedaIso d

private theorem presentableGenerators_strong :
    (ObjectProperty.ofObj presentableGenerators.{u}).IsStrongGenerator := by
  refine (ObjectProperty.isStrongGenerator_iff).2 ⟨?_, ?_⟩
  · intro X Y f g h
    have ht (n : SimplexCategory) : (degreeArrows (op n)).map f =
        (degreeArrows (op n)).map g := by
      let e := walkingSimplexCoyonedaIso.{u} n
      apply (cancel_epi (e.hom.app X)).mp
      rw [← e.hom.naturality, ← e.hom.naturality]
      congr 1
      apply ConcreteCategory.hom_ext
      intro a
      exact h _ (.mk (some n)) a
    apply degreewiseCategoriesFullyFaithful.map_injective
    apply NatTrans.ext
    funext d
    apply Cat.Hom.ext
    apply Arrow.functor_ext
    intro x y a
    exact ConcreteCategory.congr_hom (ht d.unop) (Arrow.mk a)
  · intro X Y f hf h
    have ht (n : Option SimplexCategory) : IsIso ((generatorTest n).map f) := by
      let e := generatorTestIso.{u} n
      let : IsIso ((coyoneda.obj (op (presentableGenerators.{u} n))).map f) :=
        (isIso_iff_bijective _).2 ⟨fun _ _ ha ↦ (cancel_mono f).1 ha, h _ (.mk n)⟩
      exact IsIso.of_isIso_fac_left (e.hom.naturality f).symm
    have hn (d : SimplexCategoryᵒᵖ) : IsIso ((degreeNerve d).map f) := by
      apply isIso_of_bijective_vertices_edges_of_uniqueInnerHornFillers
      · exact fun _ _ h₀ hₙ a ↦
          existsUnique_innerHornFiller_of_iso_nerve (Iso.refl _) h₀ hₙ a
      · exact fun _ _ h₀ hₙ a ↦
          existsUnique_innerHornFiller_of_iso_nerve (Iso.refl _) h₀ hₙ a
      · let := ht none
        exact (isIso_iff_bijective _).1 (IsIso.of_isIso_fac_right
          ((degreeNerveVerticesIso d).hom.naturality f))
      · let := ht (some d.unop)
        exact (isIso_iff_bijective _).1 (IsIso.of_isIso_fac_right
          ((degreeNerveEdgesIso d).hom.naturality f))
    have : IsIso (degreewiseCategories.map f) := by
      rw [NatTrans.isIso_iff_isIso_app]
      intro d
      let : IsIso (nerveFunctor.map ((degreewiseCategories.map f).app d)) := hn d
      exact isIso_of_fully_faithful nerveFunctor _
    let := degreewiseCategoriesFullyFaithful.full
    let := degreewiseCategoriesFullyFaithful.faithful
    exact isIso_of_fully_faithful degreewiseCategories f

/-- Small simplicial categories are locally finitely presentable in their common universe.
The realized point and walking arrows on standard simplices detect the object function
and every map of hom simplices. -/
theorem isLocallyFinitelyPresentable_smallSimplicialCategory :
    IsLocallyFinitelyPresentable.{u} SmallSimplicialCategory.{u} := by
  let : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  apply (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator _ _).2
  refine ⟨.ofObj presentableGenerators.{u}, inferInstance, presentableGenerators_strong, ?_⟩
  rintro _ ⟨n⟩
  exact presentableGenerators_finitelyPresentable n

/-- The ordinary category of small simplicially enriched categories and strict enriched
functors is locally presentable, at the universe used by the coherent adjunction. -/
theorem isLocallyPresentable_smallSimplicialCategory :
    IsLocallyPresentable.{u} SmallSimplicialCategory.{u} :=
  ⟨Cardinal.aleph0, Cardinal.fact_isRegular_aleph0,
    isLocallyFinitelyPresentable_smallSimplicialCategory⟩

/-- The realized point is the Book's one-object simplicial category with unit hom. -/
@[no_expose]
def realizedPointIsoSingleton : coherentRealization.obj (Δ[0] : SSet.{u}) ≅
    SimplicialCategoryCoproduct.singleton := by
  let A := coherentRealization.obj (Δ[0] : SSet.{u})
  let B := SimplicialCategoryCoproduct.singleton.{u}
  let f := (realizedPointFunctorEquiv B).symm (singletonFunctorEquiv B (𝟙 B))
  let g := (singletonFunctorEquiv A).symm (realizedPointFunctorEquiv A (𝟙 A))
  refine ⟨f, g, (realizedPointFunctorEquiv A).injective ?_, (singletonFunctorEquiv B).injective ?_⟩
  · rw [realizedPointFunctorEquiv_comp, Equiv.apply_symm_apply]
    exact (singletonFunctorEquiv A).apply_symm_apply _
  · change f.obj (singletonFunctorEquiv A g) = singletonFunctorEquiv B (𝟙 B)
    rw [Equiv.apply_symm_apply, ← realizedPointFunctorEquiv_comp, Category.id_comp,
      Equiv.apply_symm_apply]

/-- The realized boundary in dimension zero identifies with the initial-to-singleton map. -/
theorem objectGenerator_comp_realizedPointIsoSingleton :
    objectGenerator.{u} ≫ realizedPointIsoSingleton.hom = realizedBoundaryZeroIsInitial.to _ :=
  realizedBoundaryZeroIsInitial.hom_ext _ _

/-- Lifting against the object generator detects strict surjectivity. -/
theorem hasLiftingProperty_objectGenerator_iff {C D : SmallSimplicialCategory.{u}} (P : C ⟶ D) :
    HasLiftingProperty objectGenerator P ↔ Function.Surjective P.obj := by
  rw [coherentRealizationAdjunction.hasLiftingProperty_iff]
  let hI : IsInitial (∂Δ[0] : SSet.{u}) := boundaryZeroIsInitial
  constructor
  · intro h y
    let b : Δ[0] ⟶ simplicialNerveFunctor.obj D :=
      SSet.yonedaEquiv.symm ((coherentNerveVertexEquiv D).symm y)
    let s : CommSq (hI.to _) ∂Δ[0].ι (simplicialNerveFunctor.map P) b := ⟨hI.hom_ext ..⟩
    obtain ⟨d⟩ := (h.sq_hasLift s).exists_lift
    refine ⟨coherentNerveVertexEquiv C (SSet.yonedaEquiv d.l), ?_⟩
    rw [← coherentNerveVertexEquiv_naturality, ← yonedaEquiv_comp, d.fac_right]
    simp only [b, Equiv.apply_symm_apply]
  · intro h
    refine ⟨fun {a b} _ ↦ ?_⟩
    obtain ⟨x, hx⟩ := h (coherentNerveVertexEquiv D (SSet.yonedaEquiv b))
    refine CommSq.HasLift.mk'
      ⟨SSet.yonedaEquiv.symm ((coherentNerveVertexEquiv C).symm x), hI.hom_ext .., ?_⟩
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
    apply (coherentNerveVertexEquiv D).injective
    rw [coherentNerveVertexEquiv_naturality, Equiv.apply_symm_apply, hx]

/-- The right lifting class of the printed generators, on the original
objects and hom maps of a simplicial functor. -/
theorem bergnerGenerators_rlp_iff {C D : SmallSimplicialCategory.{u}} (P : C ⟶ D) :
    bergnerGenerators.rlp P ↔ Function.Surjective P.obj ∧
      ∀ x y : C, (monomorphisms SSet.{u}).rlp (P.map x y) := by
  constructor
  · intro h
    refine ⟨(hasLiftingProperty_objectGenerator_iff P).1 (h _ .object), fun x y ↦ ?_⟩
    rw [SSet.rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    exact (hasLiftingProperty_walkingArrow_iff ∂Δ[n].ι P).1 (h _ (.homBoundary n)) x y
  · rintro ⟨h, k⟩ _ _ _ (⟨⟩ | ⟨n⟩)
    · exact (hasLiftingProperty_objectGenerator_iff P).2 h
    · exact (hasLiftingProperty_walkingArrow_iff _ P).2 fun x y ↦
        k x y _ (monomorphisms.infer_property ∂Δ[n].ι)

/-- The generating right class is contained in the weak equivalences,
including functors whose hom objects are not Kan. -/
theorem bergnerGenerators_rlp_le_weakEquivalences :
    bergnerGenerators.{u}.rlp ≤ bergnerWeakEquivalences.{u} := by
  intro C D P hP
  obtain ⟨hs, hh⟩ := (bergnerGenerators_rlp_iff P).1 hP
  refine ⟨fun x y ↦ simplicialGeometricWeakEquivalences_of_homotopyInverse
    (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ (hh x y)), ⟨fun y ↦ ?_⟩⟩
  obtain ⟨x, hx⟩ := hs (show D from y)
  exact ⟨SimplicialComponents.of x, ⟨eqToIso (congrArg SimplicialComponents.of hx)⟩⟩

/-- The two-pushout test of A.2.6.15 for every walking boundary generator.
This uses the comparison of the actual enriched hom word filtrations. -/
theorem walkingBoundary_preservesWeakEquivalencesAfterPushout (n : ℕ) :
    preservesWeakEquivalencesAfterPushout bergnerWeakEquivalences.{u}
      (walkingSimplicialArrow.map ∂Δ[n].ι) := by
  intro _ _ _ _ a b i g g' i' hAttach hChange hg
  exact (bergnerWeakEquivalences_iff g').2
    (EnrichedHomWordComparison.isGeometricEquivalence_of_walkingArrowCobaseChange _ a
      hAttach hChange ((bergnerWeakEquivalences_iff g).1 hg))

/-- The two-pushout test of A.2.6.15 for the whole generating family. -/
theorem bergnerGenerators_le_preservesWeakEquivalencesAfterPushout :
    bergnerGenerators.{u} ≤ preservesWeakEquivalencesAfterPushout bergnerWeakEquivalences.{u} := by
  intro X Y f hf
  cases hf with
  | object =>
    intro _ _ _ _ a b i g g' i' hAttach hChange hg
    exact (bergnerWeakEquivalences_iff g').2
      (CoherentRealizationCobaseChange.isGeometricEquivalence_of_realizedMonoCobaseChange ∂Δ[0].ι
        hAttach hChange ((bergnerWeakEquivalences_iff g).1 hg))
  | homBoundary n => exact walkingBoundary_preservesWeakEquivalencesAfterPushout n

/-- The generating-lift and cobase-change hypotheses of the Book's model
recognition theorem for the printed Bergner classes. The local presentability
input is supplied by the realized point and walking simplices. -/
theorem exists_bergnerModelCategory_of_perfect
    (hW : IsPerfectMorphismClass.{u} bergnerWeakEquivalences.{u}) :
    ∃ M : ModelCategory SmallSimplicialCategory.{u}, letI := M
      IsLeftProper SmallSimplicialCategory.{u} ∧
      cofibrations SmallSimplicialCategory.{u} = weakSaturation.{u} bergnerGenerators ∧
      weakEquivalences SmallSimplicialCategory.{u} = bergnerWeakEquivalences ∧
      fibrations SmallSimplicialCategory.{u} =
        (weakSaturation.{u} bergnerGenerators ⊓ bergnerWeakEquivalences).rlp ∧
      ∃ (J : MorphismProperty SmallSimplicialCategory.{u}) (_ : IsSmall.{u} J),
        trivialCofibrations SmallSimplicialCategory.{u} = weakSaturation.{u} J := by
  let := isLocallyPresentable_smallSimplicialCategory.{u}
  exact exists_leftProper_combinatorialModelCategory_of_perfect _ _ hW
    bergnerGenerators_le_preservesWeakEquivalencesAfterPushout bergnerGenerators_rlp_le_weakEquivalences

/-- A map of walking arrows induced by any monomorphism lifts against the
Bergner generating right class. -/
theorem walkingArrow_llp_of_mono {K L : SSet.{u}} (i : K ⟶ L) [Mono i] :
    bergnerGenerators.rlp.llp (walkingSimplicialArrow.map i) :=
  fun _ _ P hP ↦ (hasLiftingProperty_walkingArrow_iff i P).2 fun x y ↦
    ((bergnerGenerators_rlp_iff P).1 hP).2 x y i (monomorphisms.infer_property i)

/-- The coherent nerve preserves the right lifting class of the Bergner
generators, taking it to the trivial fibrations of the Joyal structure. -/
theorem nerve_rlp_monomorphisms {C D : SmallSimplicialCategory.{u}} (P : C ⟶ D)
    (hP : bergnerGenerators.rlp P) :
    (monomorphisms SSet.{u}).rlp (simplicialNerveFunctor.map P) := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  apply (coherentRealizationAdjunction.hasLiftingProperty_iff ∂Δ[n].ι P).1
  cases n with
  | zero => exact hP _ .object
  | succ n =>
    exact (bergnerGenerators.rlp.llp.of_isPushout
      (CoherentBoundaryAttachment.isPushout_realizedBoundaryCubeAttachment n).flip
      (walkingArrow_llp_of_mono _)) P hP

/-- Coherent realization sends every simplicial monomorphism to the left
lifting class of the Bergner generating right class. -/
theorem realization_llp_of_mono {X Y : SSet.{u}} (i : X ⟶ Y) [Mono i] :
    bergnerGenerators.rlp.llp (coherentRealization.map i) :=
  fun _ _ P hP ↦ (coherentRealizationAdjunction.hasLiftingProperty_iff i P).2
    (nerve_rlp_monomorphisms P hP i (monomorphisms.infer_property i))

/-- The walking arrow on a geometric weak equivalence is a Bergner weak equivalence. -/
theorem walkingArrow_weakEquivalence {K L : SSet.{u}} (i : K ⟶ L)
    (hi : simplicialGeometricWeakEquivalences i) :
    bergnerWeakEquivalences (walkingSimplicialArrow.map i) := by
  refine ⟨?_, ⟨fun y ↦ ?_⟩⟩
  · rintro (x | x) (y | y)
    · exact simplicialGeometricWeakEquivalences.id_mem _
    · exact hi
    · exact simplicialGeometricWeakEquivalences.id_mem _
    · exact simplicialGeometricWeakEquivalences.id_mem _
  · have hs : Function.Surjective (walkingSimplicialArrow.map i).obj := by
      rintro (y | y)
      · exact ⟨.source, rfl⟩
      · exact ⟨.target, rfl⟩
    obtain ⟨x, hx⟩ := hs (show asSCat L from y)
    exact ⟨SimplicialComponents.of x, ⟨eqToIso (congrArg SimplicialComponents.of hx)⟩⟩

/-- On the original coherent realization, Bergner weak equivalence is
exactly Joyal weak equivalence. -/
theorem realization_weakEquivalence_iff {X Y : SSet.{u}} (f : X ⟶ Y) :
    letI := joyalModelCategory.{u}
    bergnerWeakEquivalences (coherentRealization.map f) ↔ weakEquivalences SSet.{u} f :=
  (bergnerWeakEquivalences_iff _).trans
    ((SimplicialMap.isCategoricalEquivalence_iff_simplicial f).symm.trans
      (joyalModelCategory_weakEquivalences_iff f).symm)

/-- Every simplicial set is cofibrant in the chosen Joyal model structure. -/
theorem joyal_isCofibrant (X : SSet.{u}) : letI := joyalModelCategory.{u}
    IsCofibrant X := by
  let := joyalModelCategory.{u}
  rw [isCofibrant_iff, cofibration_iff, joyalModelCategory_classes.{u}.1]
  exact monomorphisms.infer_property (initial.to X)

/-- The weak-equivalence test on the two actual adjoints into a locally
Kan simplicial category. -/
theorem adjunct_weakEquivalence_iff {X : SSet.{u}} {C : SmallSimplicialCategory.{u}}
    [∀ x y : C, (x ⟶[SSet.{u}] y).KanComplex] (f : X ⟶ simplicialNerveFunctor.obj C) :
    letI := joyalModelCategory.{u}
    weakEquivalences SSet.{u} f ↔
      bergnerWeakEquivalences ((coherentRealizationAdjunction.homEquiv X C).symm f) :=
  (joyalModelCategory_weakEquivalences_iff f).trans
    ((SimplicialMap.isCategoricalEquivalence_iff_coherentNerveAdjunct f).trans
      (bergnerWeakEquivalences_iff _).symm)

/-- Any locally Kan replacement `C[X] ⟶ C'` representing a Bergner weak
equivalence gives a Joyal weak equivalence on the actual derived unit map. -/
theorem derivedUnit_weakEquivalence {X : SSet.{u}} {C' : SmallSimplicialCategory.{u}}
    [∀ x y : C', (x ⟶[SSet.{u}] y).KanComplex] (j : coherentRealization.obj X ⟶ C')
    (hj : bergnerWeakEquivalences j) :
    letI := joyalModelCategory.{u}
    weakEquivalences SSet.{u}
      (coherentRealizationAdjunction.unit.app X ≫ simplicialNerveFunctor.map j) := by
  let := joyalModelCategory.{u}
  have h := (adjunct_weakEquivalence_iff ((coherentRealizationAdjunction.homEquiv X C') j)).2
    (by simpa only [Equiv.symm_apply_apply] using hj)
  rwa [Adjunction.homEquiv_unit] at h

/-- The original counit on a locally Kan simplicial category. At a Bergner
fibrant object it computes the derived counit by Joyal cofibrancy of its nerve. -/
theorem derivedCounit_weakEquivalence (C : SmallSimplicialCategory.{u})
    [∀ x y : C, (x ⟶[SSet.{u}] y).KanComplex] :
    bergnerWeakEquivalences (coherentRealizationAdjunction.counit.app C) :=
  (bergnerWeakEquivalences_iff _).2 (coherentNerveCounit_isGeometricEquivalence C)

/-- A functorial locally Kan replacement on the original objects, using
singular complexes of the realized homs. -/
abbrev bergnerKanReplacement : SmallSimplicialCategory.{u} ⥤ SmallSimplicialCategory.{u} :=
  cgRealizationEnrichmentFunctor ⋙ cgSingularEnrichmentFunctor

instance (C : SmallSimplicialCategory.{u}) (x y : bergnerKanReplacement.obj C) :
    (x ⟶[SSet.{u}] y).KanComplex :=
  singularEnrichmentHom_kanComplex (cgRealizationEnrichmentFunctor.obj C) x y

/-- The original enrichment unit is a weak equivalence to the locally Kan replacement. -/
theorem bergnerKanReplacement_unit_weakEquivalence (C : SmallSimplicialCategory.{u}) :
    bergnerWeakEquivalences (cgEnrichmentAdjunction.unit.app C) :=
  (bergnerWeakEquivalences_iff _).2 (cgEnrichmentUnit_isGeometricEquivalence C)

/-- The weak Joyal unit for the explicit singular-realization replacement,
on every simplicial set. -/
theorem derivedUnit_weakEquivalence_singularRealization (X : SSet.{u}) :
    letI := joyalModelCategory.{u}
    weakEquivalences SSet.{u}
      (coherentRealizationAdjunction.unit.app X ≫
        simplicialNerveFunctor.map (cgEnrichmentAdjunction.unit.app (coherentRealization.obj X))) :=
  derivedUnit_weakEquivalence _ (bergnerKanReplacement_unit_weakEquivalence _)

section Model

variable [ModelCategory SmallSimplicialCategory.{u}]

/-- The generating cofibration equation determines the full trivial
fibration class of a model structure on small simplicial categories. -/
theorem trivialFibrations_eq_generating_rlp
    (hC : cofibrations SmallSimplicialCategory.{u} = weakSaturation.{u} bergnerGenerators) :
    trivialFibrations SmallSimplicialCategory.{u} = bergnerGenerators.rlp := by
  rw [← cofibrations_rlp, hC, rlp_weakSaturation]

private theorem walkingHorn_trivialCofibration
    (hC : cofibrations SmallSimplicialCategory.{u} = weakSaturation.{u} bergnerGenerators)
    (hW : weakEquivalences SmallSimplicialCategory.{u} = bergnerWeakEquivalences)
    (n : ℕ) (i : Fin (n + 2)) :
    trivialCofibrations SmallSimplicialCategory.{u} (walkingSimplicialArrow.map Λ[n + 1, i].ι) := by
  refine (mem_trivialCofibrations_iff _).2 ⟨?_, ?_⟩
  · rw [cofibration_iff, ← trivialFibrations_llp, trivialFibrations_eq_generating_rlp hC]
    exact walkingArrow_llp_of_mono Λ[n + 1, i].ι
  · rw [weakEquivalence_iff, hW]
    exact walkingArrow_weakEquivalence _
      ((anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).1
        (anodyneExtensions.horn_ι i)).2

open scoped SSet.modelCategoryQuillen in
/-- A fibration for the two printed Bergner classes is a Kan fibration on
each hom. Walking arrows on ordinary Kan horns are trivial cofibrations. -/
theorem fibration_hom_of_bergner
    (hC : cofibrations SmallSimplicialCategory.{u} = weakSaturation.{u} bergnerGenerators)
    (hW : weakEquivalences SmallSimplicialCategory.{u} = bergnerWeakEquivalences)
    {C D : SmallSimplicialCategory.{u}} (P : C ⟶ D) [Fibration P] (x y : C) :
    Fibration (P.map x y) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro A B j hj
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hj
  obtain ⟨n, ⟨i⟩⟩ := hj
  have h : (trivialCofibrations SmallSimplicialCategory.{u}).rlp P := by
    rw [trivialCofibrations_rlp]
    exact mem_fibrations P
  exact (hasLiftingProperty_walkingArrow_iff Λ[n + 1, i].ι P).1
    (h _ (walkingHorn_trivialCofibration hC hW n i)) x y

/-- A fibrant object in any model structure with the printed classes
has Kan homs, as needed for the original coherent nerve counit. -/
theorem locallyKan_of_isFibrant
    (hC : cofibrations SmallSimplicialCategory.{u} = weakSaturation.{u} bergnerGenerators)
    (hW : weakEquivalences SmallSimplicialCategory.{u} = bergnerWeakEquivalences)
    (C : SmallSimplicialCategory.{u}) [IsFibrant C] (x y : C) : (x ⟶[SSet.{u}] y).KanComplex := by
  let P := terminal.from C
  have hP : (trivialCofibrations SmallSimplicialCategory.{u}).rlp P := by
    rw [trivialCofibrations_rlp]
    exact (fibration_iff _).1 ((isFibrant_iff C).1 inferInstance)
  rw [KanComplex.iff]
  intro n i f hf
  obtain ⟨t, ht⟩ := hf.exists_desc
  let a := (markedFunctorEquiv _ x y).symm t
  let s : CommSq a.val (walkingSimplicialArrow.map Λ[n + 1, i].ι) P (terminal.from _) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  obtain ⟨d⟩ := ((hP _ (walkingHorn_trivialCofibration hC hW n i)).sq_hasLift s).exists_lift
  let l : Marked (Δ[n + 1]) x y := ⟨d.l,
    (congrArg (fun q : asSCat (Λ[n + 1, i] : SSet.{u}) ⟶ C ↦ q.obj .source) d.fac_left).trans a.property.1,
    (congrArg (fun q : asSCat (Λ[n + 1, i] : SSet.{u}) ⟶ C ↦ q.obj .target) d.fac_left).trans a.property.2⟩
  have e : pre Λ[n + 1, i].ι l = a := Subtype.ext d.fac_left
  have hel : Λ[n + 1, i].ι ≫ markedFunctorEquiv _ _ _ l = t :=
    (classify_pre _ l).symm.trans ((congrArg (markedFunctorEquiv _ _ _) e).trans (Equiv.apply_symm_apply ..))
  exact ⟨markedFunctorEquiv _ _ _ l, fun j hj ↦ by
    rw [← SSet.horn.ι_ι i j hj, Category.assoc, hel, ht j hj]⟩

/-- Quillen compatibility for the literal adjunction follows from the
printed classes in any model structure realizing them. -/
theorem isQuillenAdjunction_coherentRealization
    (hC : cofibrations SmallSimplicialCategory.{u} = weakSaturation.{u} bergnerGenerators)
    (hW : weakEquivalences SmallSimplicialCategory.{u} = bergnerWeakEquivalences) :
    letI := joyalModelCategory.{u}
    IsQuillenAdjunction coherentRealizationAdjunction.{u} := by
  let := joyalModelCategory.{u}
  have hc : ∀ ⦃X Y : SSet.{u}⦄ (f : X ⟶ Y), cofibrations SSet.{u} f →
      cofibrations SmallSimplicialCategory.{u} (coherentRealization.map f) := by
    intro X Y f hf
    rw [joyalModelCategory_classes.{u}.1] at hf
    let : Mono f := hf
    rw [← trivialFibrations_llp, trivialFibrations_eq_generating_rlp hC]
    exact realization_llp_of_mono f
  refine ⟨hc, fun _ _ f hf ↦ ?_⟩
  rw [mem_trivialCofibrations_iff] at hf ⊢
  refine ⟨(cofibration_iff _).2 (hc f ((cofibration_iff _).1 hf.1)), (weakEquivalence_iff _).2 ?_⟩
  rw [hW]
  exact (realization_weakEquivalence_iff f).2 ((weakEquivalence_iff _).1 hf.2)

/-- Given a model structure realizing the printed Bergner classes, the
literal adjunction satisfies the point-set Quillen equivalence criterion. -/
theorem coherentRealization_weakEquivalenceCriterion
    (hC : cofibrations SmallSimplicialCategory.{u} = weakSaturation.{u} bergnerGenerators)
    (hW : weakEquivalences SmallSimplicialCategory.{u} = bergnerWeakEquivalences) :
    letI := joyalModelCategory.{u}
    (isQuillenAdjunction_coherentRealization hC hW).WeakEquivalenceCriterion := by
  let := joyalModelCategory.{u}
  intro X C _ _ f
  let : ∀ x y : C, (x ⟶[SSet.{u}] y).KanComplex := locallyKan_of_isFibrant hC hW C
  rw [weakEquivalence_iff, weakEquivalence_iff, hW]
  exact adjunct_weakEquivalence_iff f

/-- Given a model structure with the printed Bergner classes, the left
derived functor of the literal coherent adjunction is an equivalence. -/
theorem coherentRealization_leftDerived_isEquivalence
    (hC : cofibrations SmallSimplicialCategory.{u} = weakSaturation.{u} bergnerGenerators)
    (hW : weakEquivalences SmallSimplicialCategory.{u} = bergnerWeakEquivalences) :
    letI := joyalModelCategory.{u}
    (isQuillenAdjunction_coherentRealization hC hW).leftDerived.IsEquivalence := by
  let := joyalModelCategory.{u}
  exact (isQuillenAdjunction_coherentRealization hC hW).left_isEquivalence_iff_criterion.2
    (coherentRealization_weakEquivalenceCriterion hC hW)

/-- The unit and counit of the actual derived adjunction are isomorphisms
in the localizations for any model structure with the printed Bergner classes. -/
theorem coherentRealization_derived_unit_counit_isIso
    (hC : cofibrations SmallSimplicialCategory.{u} = weakSaturation.{u} bergnerGenerators)
    (hW : weakEquivalences SmallSimplicialCategory.{u} = bergnerWeakEquivalences) :
    letI := joyalModelCategory.{u}
    let adj := (isQuillenAdjunction_coherentRealization hC hW).derivedAdjunction
    IsIso adj.unit ∧ IsIso adj.counit := by
  let := joyalModelCategory.{u}
  let h := isQuillenAdjunction_coherentRealization hC hW
  let : h.leftDerived.IsEquivalence := coherentRealization_leftDerived_isEquivalence hC hW
  exact ⟨inferInstance, inferInstance⟩

end Model

/-- Accessibility of the printed weak equivalences implies existence of the printed
Bergner model structure and the Quillen equivalence for the original adjunction. -/
theorem exists_bergnerModelCategory_quillenEquivalence_of_accessible
    (h : IsAccessibleSubcategory.{u}
      (fun A : Arrow SmallSimplicialCategory.{u} ↦ bergnerWeakEquivalences A.hom)) :
    ∃ M : ModelCategory SmallSimplicialCategory.{u}, letI := M
      IsLeftProper SmallSimplicialCategory.{u} ∧
      ∃ (hC : cofibrations SmallSimplicialCategory.{u} = weakSaturation.{u} bergnerGenerators)
        (hW : weakEquivalences SmallSimplicialCategory.{u} = bergnerWeakEquivalences),
        fibrations SmallSimplicialCategory.{u} =
          (weakSaturation.{u} bergnerGenerators ⊓ bergnerWeakEquivalences).rlp ∧
        (∃ (J : MorphismProperty SmallSimplicialCategory.{u}) (_ : IsSmall.{u} J),
          trivialCofibrations SmallSimplicialCategory.{u} = weakSaturation.{u} J) ∧
        (letI := joyalModelCategory.{u}
         let q := isQuillenAdjunction_coherentRealization hC hW
         q.leftDerived.IsEquivalence ∧ IsIso q.derivedAdjunction.unit ∧ IsIso q.derivedAdjunction.counit) := by
  obtain ⟨M, hP, hC, hW, hF, hJ⟩ :=
    exists_bergnerModelCategory_of_perfect
      (isPerfectMorphismClass_bergnerWeakEquivalences_of_accessible h)
  let : ModelCategory SmallSimplicialCategory.{u} := M
  refine ⟨M, hP, hC, hW, hF, hJ, ?_⟩
  exact ⟨coherentRealization_leftDerived_isEquivalence hC hW,
    coherentRealization_derived_unit_counit_isIso hC hW⟩

end

end HigherToposTheory.JoyalBergner
