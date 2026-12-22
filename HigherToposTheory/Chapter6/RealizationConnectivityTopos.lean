module

public import HigherToposTheory.Chapter6.RealizationConnectivityLocalization
public import HigherToposTheory.Chapter6.RealizationPrismDegree
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter5.IndAmbientCones
import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward

/-!
# Connectivity of geometric realizations in an ∞-topos

[HTT Lemma 6.5.3.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=697),
printed pp. 679–680.

Combining the localization reduction of `RealizationConnectivityLocalization`
with the direct weighted comparison and degreewise slice transfer of
`RealizationPrismDegree` discharges `RecognizesRealizations` unconditionally
and proves **HTT Lemma 6.5.3.10** for an arbitrary ∞-topos `X`.

We also record `PresheafAmbient.isInfinityTopos`: for every small ∞-category
`C : SSet.{u}`, `PresheafAmbient.presheaves.{u,v} C` satisfies
`IsInfinityTopos.{u,v}`.
-/

public section
noncomputable section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst lift)
open LeanFormalizations.Quasicategories
  (arrowEndpoint fullyFaithfulSSetULift isKappaSmall_aleph0_iff simplicialHomotopyOfCylinder)
open scoped Simplicial

universe u v w

namespace HigherToposTheory

namespace PresheafAmbient

open IndAmbient (liftCone isColimitDiagram_liftCone_iff shrinkLiftIso)

private theorem isQuasicategoryLeftAdjoint_iso {A B : SSet.{w}} [A.Quasicategory] [B.Quasicategory]
    (e : A ≅ B) : IsQuasicategoryLeftAdjoint e.hom e.inv := by
  have ff : SimplicialMap.IsFullyFaithful e.inv :=
    ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_isIso e.inv)).1
  let η : AdjunctionUnitTransformation e.hom e.inv :=
    simplicialHomotopyOfCylinder (fst A Δ[1]) (by simp) (by simp)
  refine (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).2
    ⟨η, (unit_iff_isIso_preHom ff η).2 ?_⟩
  intro x _
  have hi {T : A ⟶ A} (hT : T = 𝟙 A) (α : LocalizationUnit T)
      (h : α.h = fst A Δ[1]) : IsIso (eEdge (α.app x)) := by
    subst T
    have he : α.app x = Edge.id x := by
      apply Edge.ext
      apply SSet.yonedaEquiv.symm.injective
      rw [LocalizationUnit.app, simplicialHomotopy_component_yoneda, h,
        CartesianMonoidalCategory.lift_fst]
      rw [Edge.id_edge, ← SSet.stdSimplex.σ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
        SSet.comp_const]
    rw [he, isIso_eEdge_iff, HomotopyCategory.homMk_id]
    infer_instance
  have := hi e.hom_inv_id η rfl
  exact isIso_preHom (eEdge (LocalizationUnit.app η x)) _

private theorem isLeftExact_iso {A B : SSet.{w}} [A.Quasicategory] [B.Quasicategory]
    (e : A ≅ B) (limits : ∀ ⦃K : SSet.{w}⦄, K.Finite → ∀ p : K ⟶ A, ∃ c, IsInfinityLimit p c) :
    IsLeftExact e.hom := by
  let := LeanFormalizations.Quasicategories.quasicategory_op (X := A)
  let := LeanFormalizations.Quasicategories.quasicategory_op (X := B)
  have hc := (admitsFiniteColimits_op_iff_exists_isInfinityLimit (X := A)).2 limits
  have hClosed : IsKappaClosed A.op Cardinal.aleph0.{w} := by
    refine ⟨inferInstance, Cardinal.isRegular_aleph0, ?_⟩
    intro K hK p
    let : K.Finite := (isKappaSmall_aleph0_iff K).1 hK
    exact (admitsFiniteColimits_iff_exists_isInfinityColimit _).1 hc K p
  apply (isKappaLeftExact_iff_op _ _).2
  apply (isRightExact_iff_preservesFiniteColimits hClosed _).2
  intro K _ q hq
  exact (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
    (SimplicialMap.IsCategoricalEquivalence.of_isIso _) q).2 hq

set_option backward.isDefEq.respectTransparency false in
/-- Every ambient presheaf ∞-category `PresheafAmbient.presheaves.{u,v} C` on a
small ∞-category `C : SSet.{u}` is an ∞-topos (HTT Proposition 6.1.0.4). -/
theorem isInfinityTopos (C : SSet.{u}) [C.Quasicategory] :
    IsInfinityTopos.{u,v} (presheaves.{u,v} C) := by
  let X := presheaves.{u,v} C
  let e := Iso.refl X
  refine ⟨C, inferInstance, e.hom, e.inv, isQuasicategoryLeftAdjoint_iso e,
    ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_isIso e.inv)).1,
    isLeftExact_iso e (fun _ ↦ finiteLimits C), Cardinal.aleph0, ?_⟩
  refine ⟨inferInstance, inferInstance, Cardinal.isRegular_aleph0, ?_, ?_⟩
  · intro K hK _ d
    let : FunctorToTypes.Small.{u + 1} K := fun m ↦ by
      let : Small.{u} (K.obj m) := hK m
      exact Small.mk' ((equivShrink (K.obj m)).trans Equiv.ulift.{u + 1}.symm)
    let J := FunctorToTypes.shrink.{u + 1} K
    let i := shrinkLiftIso.{u + 1, v} K
    let : FunctorToTypes.Small.{u} J := fun m ↦
      small_of_injective ((i.app m).toEquiv.injective.comp ULift.up_injective)
    let : (printedPresheaves C).Quasicategory := presheaves.quasicategory C
    let d₀ := fullyFaithfulSSetULift.{u + 1, v}.preimage (i.hom ≫ d)
    obtain ⟨q, hq, hcol⟩ := exists_colimitDiagram_functorSpaces d₀
    refine ⟨simplicialRightConeFunctor.map i.inv ≫ liftCone.{u + 1, v} q, ?_,
      (isColimitDiagram_iff_of_iso i.symm _).1 ((isColimitDiagram_liftCone_iff.{u + 1, v} q).2 hcol)⟩
    have hd : ambientLift.{u, v}.map d₀ = i.hom ≫ d := fullyFaithfulSSetULift.map_preimage _
    have he : simplicialRightConeDiagram.app _ ≫ liftCone.{u + 1, v} q = i.hom ≫ d :=
      (IndAmbient.liftCone_diagram.{u + 1, v} (K := J) q).trans
        ((congrArg (ambientLift.{u, v}.map (X := J) (Y := printedPresheaves C)) hq).trans hd)
    change simplicialRightConeDiagram.app K ≫ simplicialRightConeFunctor.map i.inv ≫
      liftCone.{u + 1, v} q = d
    rw [← Category.assoc, ← simplicialRightConeDiagram.naturality, Category.assoc]
    exact (congrArg (i.inv ≫ ·) he).trans (i.inv_hom_id_assoc d)
  · intro K _ _ c hc
    rw [show e.hom ≫ e.inv = 𝟙 X from e.hom_inv_id, Category.comp_id]
    exact hc

end PresheafAmbient

namespace RealizationLocalization

open RealizationConnectivity RealizationConnectivity.PrismSupply

/-- Unconditional discharge of `RecognizesRealizations` in spaces via the
relative-nerve strict arrow on pointed prism totals and degreewise slice
transfer. -/
theorem recognizesRealizations (n : ℕ) : RecognizesRealizations.{u} n :=
  fun a ha h ↦ exists_weightedComparison_augmented a ha n h

/-- **HTT Lemma 6.5.3.10.** Let `X` be an ∞-topos and let `a` be an augmented
simplicial object in the arrow ∞-category `Fun(Δ¹, X)` whose two endpoints
exhibit geometric realizations (`Realizes a`). If for each `k ≤ n` the
degree-`k` component `term a k` is an equivalence in `X`, then the induced
augmentation morphism `|U_•| → |V_•|` at the empty ordinal is `n`-connective. -/
theorem isNConnective_augmentation {X : SSet.{max (u+1) v}}
    (hX : IsInfinityTopos.{u,v} X) (n : ℕ)
    (a : AugmentedSimplicialObjectIn ((ihom (Δ[1] : SSet.{max (u+1) v})).obj X))
    (ha : Realizes a) (h : ∀ k ≤ n, IsEquivalenceEdge (term a k)) :
    IsNConnective (↑(n : WithTop ℕ)) (edgeOfMap (augmentation a)) :=
  isNConnective_augmentation_of_comparison hX n (recognizesRealizations n) a ha h

/-- Degree-zero specialization of **HTT Lemma 6.5.3.10**: an equivalence on
zeroth components induces a `0`-connective morphism on geometric realizations
in any ∞-topos. -/
theorem isNConnective_zero_augmentation {X : SSet.{max (u+1) v}}
    (hX : IsInfinityTopos.{u,v} X)
    (a : AugmentedSimplicialObjectIn ((ihom (Δ[1] : SSet.{max (u+1) v})).obj X))
    (ha : Realizes a) (h : IsEquivalenceEdge (term a 0)) :
    IsNConnective 0 (edgeOfMap (augmentation a)) :=
  isNConnective_augmentation hX 0 a ha (fun _ hk ↦ (Nat.eq_zero_of_le_zero hk).symm ▸ h)

/-- An equivalence on zeroth components of a transformation of simplicial
objects in an ∞-topos induces an effective epimorphism on realizations. -/
theorem isEffectiveEpimorphism_augmentation {X : SSet.{max (u+1) v}}
    (hX : IsInfinityTopos.{u,v} X)
    (a : AugmentedSimplicialObjectIn ((ihom (Δ[1] : SSet.{max (u+1) v})).obj X))
    (ha : Realizes a) (h : IsEquivalenceEdge (term a 0)) :
    IsEffectiveEpimorphism (edgeOfMap (augmentation a)) :=
  (isNConnective_zero_iff _).1 (isNConnective_zero_augmentation hX a ha h)

private theorem yonedaEquiv_symm_arrowVertexEdge_any {C : SSet.{w}}
    (z : ((ihom (Δ[1] : SSet.{w})).obj C) _⦋0⦌) :
    SSet.yonedaEquiv.symm (arrowVertexEdge z).edge =
      (functionSpaceVertexEquiv (Δ[1] : SSet.{w}) C).symm z := by
  obtain ⟨f, rfl⟩ := (functionSpaceVertexEquiv (Δ[1] : SSet.{w}) C).surjective z
  rw [Equiv.symm_apply_apply]
  have hf : functionSpaceVertexEquiv (Δ[1] : SSet.{w}) C f =
      SSet.yonedaEquiv (curry (fst (Δ[1] : SSet.{w}) Δ[0] ≫ f)) := by
    simp only [functionSpaceVertexEquiv, Equiv.trans_apply, curryHomEquiv'_apply,
      Iso.homCongr_apply, Iso.refl_hom, Category.comp_id, curry', ← curry_natural_left,
      CartesianMonoidalCategory.rightUnitor_hom, CartesianMonoidalCategory.whiskerLeft_fst_assoc]
  change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫
    uncurry (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv _ _ f)))) = f
  rw [Equiv.symm_apply_apply, hf, Equiv.symm_apply_apply, uncurry_curry,
    CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]

/-- **HTT Lemma 6.5.3.10** formulated directly on the `arrowVertexEdge` of
`a.augmentationVertex`. -/
theorem isNConnective_augmentation_arrowVertexEdge {X : SSet.{max (u+1) v}}
    (hX : IsInfinityTopos.{u,v} X) (n : ℕ)
    (a : AugmentedSimplicialObjectIn ((ihom (Δ[1] : SSet.{max (u+1) v})).obj X))
    (ha : Realizes a) (h : ∀ k ≤ n, IsEquivalenceEdge (term a k)) :
    IsNConnective (↑(n : WithTop ℕ))
      (arrowVertexEdge (SSet.yonedaEquiv a.augmentationVertex)) := by
  have ⟨_, _, _, _, _, _, lex, _⟩ := hX
  let : X.Quasicategory := lex.2.1
  refine (isNConnective_iff_of_areHomotopic
    (f := edgeOfMap (augmentation a))
    (g := arrowVertexEdge (SSet.yonedaEquiv a.augmentationVertex)) ?_ _).1
      (isNConnective_augmentation.{u,v} hX n a ha h)
  have he₁ : SSet.yonedaEquiv.symm (edgeOfMap (augmentation a)).edge = augmentation a :=
    Equiv.symm_apply_apply _ _
  have he₂ : SSet.yonedaEquiv.symm (arrowVertexEdge (SSet.yonedaEquiv a.augmentationVertex)).edge =
      augmentation a :=
    yonedaEquiv_symm_arrowVertexEdge_any (SSet.yonedaEquiv a.augmentationVertex)
  rw [he₁, he₂]
  exact AreHomotopic.refl _

/-- **HTT Lemma 6.5.3.10** specialized to presheaves `PresheafAmbient.presheaves.{u,v} C`
on any small ∞-category `C : SSet.{u}`. -/
theorem isNConnective_augmentation_presheaves (C : SSet.{u}) [C.Quasicategory] (n : ℕ)
    (a : AugmentedSimplicialObjectIn
      ((ihom (Δ[1] : SSet.{max (u+1) v})).obj (PresheafAmbient.presheaves.{u,v} C)))
    (ha : Realizes a) (h : ∀ k ≤ n, IsEquivalenceEdge (term a k)) :
    IsNConnective (↑(n : WithTop ℕ)) (edgeOfMap (augmentation a)) :=
  isNConnective_augmentation (PresheafAmbient.isInfinityTopos C) n a ha h

end RealizationLocalization

end HigherToposTheory
