module

public import HigherToposTheory.Chapter5.AccessibleCoproducts
public import HigherToposTheory.Chapter5.AccessibleFunctorsDefinition
public import HigherToposTheory.Chapter6.GeometricMorphismCategories

import HigherToposTheory.Chapter4.FiniteColimits
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter6.AccessibleLimitConeFunctors
import HigherToposTheory.Chapter6.ColimitPreservingFunctorAccessibility
import HigherToposTheory.Chapter6.ColimitStableSubcategoryTopoi
import HigherToposTheory.Chapter6.LeftExactLocalizations.TerminalCriterion
import HigherToposTheory.Chapter6.LeftExactPresheafExtensions
import HigherToposTheory.Chapter6.LiteralAccessibility
import HigherToposTheory.Chapter6.PresentableFullSubcategories
import HigherToposTheory.Chapter6.SliceGeometricMorphism

/-!
# Accessibility of the ∞-category of geometric morphisms

[HTT Proposition 6.3.1.13](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=620) (April 9, 2017,
printed p. 602): for ∞-topoi `X` and `Y`, the ∞-category `Fun^*(Y, X)` of the inverse image functors
of geometric morphisms from `X` to `Y` is accessible.

## The proof

As in HTT, `Y` is presented by a small ∞-category `A` with finite limits, a model of the
`κ`-compact objects for a suitable `κ`. Then `Y` is a localization `R : P(A) ⟶ Y`, and the functor
`k : A ⟶ Y` which `R` extends is left exact.

The inverse images are the left exact functors in the ∞-category `Fun^L(Y, X)` of functors which
preserve small colimits, and `Fun^L(Y, X)` is accessible. An object `f` of `Fun^L(Y, X)` is left
exact if and only if `k ≫ f` is left exact, by HTT Proposition 6.1.5.2. This means that `f` sends a
small set of cones to limit cones: the images under `k` of the final objects and of the pullback
squares of `A`. These conditions define an accessible subcategory, because small filtered colimits
in `X` are left exact.

HTT expresses the conditions by homotopy fiber products and intersections of accessible
∞-categories (HTT Propositions 5.4.4.3 and 5.4.7.10) and describes `Fun^L(Y, X)` by `κ`-small
colimits in `A`. These results are not used here.

## Main results

* `IsInfinityTopos.isIndAccessible_funInverseImages`: HTT Proposition 6.3.1.13.
* `IsInfinityTopos.isAccessibleFunctor_funInverseImages_ι`: the inclusion into `Fun(Y, X)` is an
  accessible functor.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory.ColimitPreservingFunctorPresentability
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits PreservesSmallColimits)
open LeanFormalizations.Quasicategories hiding rightMappingSpace rightMappingSpaceMap
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

/-! ### Left exactness as a small set of conditions -/

/-- The shapes of the finite limits which detect left exactness: the empty diagram and the
cospan. -/
private def cospanOrEmpty (b : Bool) : SSet.{v} := if b then Λ[2, 2] else ⊥_ SSet.{v}

private instance (b : Bool) : (cospanOrEmpty.{v} b).Finite := by
  cases b
  · exact inferInstanceAs ((⊥_ SSet.{v}).Finite)
  · exact inferInstanceAs ((Λ[2, 2] : SSet.{v}).Finite)

/-- An object is final if and only if the constant cone on the empty diagram is a limit cone. -/
private theorem isLimitDiagram_const_iff {C : SSet.{v}} (x : C _⦋0⦌) :
    IsLimitDiagram (SSet.const x : simplicialLeftCone (⊥_ SSet.{v}) ⟶ C) ↔ IsFinal C x := by
  let q : simplicialLeftCone (⊥_ SSet.{v}) ⟶ C := SSet.const x
  change IsLimitDiagram q ↔ _
  have : SSet.opFunctor.{v}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  let q' : simplicialJoin (⊥_ SSet.{v}).op (Δ[0] : SSet.{v}) ⟶ C.op := oppositeLimitConeDiagram q
  have hq' : q' = SSet.const (opObjEquiv.symm x) := by
    change (simplicialLeftConeOpIso (⊥_ SSet.{v})).inv ≫ opFunctor.map q = _
    rw [show opFunctor.map q = SSet.const (opObjEquiv.symm x) from rfl, SSet.comp_const]
    rfl
  rw [isLimitDiagram_iff_isColimitDiagram_opposite q, isFinal_iff_isInitial_op]
  change IsColimitDiagram q' ↔ _
  rw [isColimitDiagram_iff_isInitial_of_isInitial
    (initialIsInitial.isInitialObj SSet.opFunctor.{v}), hq', SSet.comp_const]
  exact iff_of_eq (congrArg (IsInitial C.op) (SSet.yonedaEquiv_const _))

/-- A functor from an ∞-category with finite limits is left exact if and only if it sends the limit
cones on the empty diagram and on cospans to limit cones. -/
private theorem isLeftExact_iff_cospanOrEmpty {C D : SSet.{v}} [C.Quasicategory] [D.Quasicategory]
    (hC : AdmitsFiniteColimits C.op) {f : C ⟶ D} : IsLeftExact f ↔
      ∀ (b : Bool) (c : simplicialLeftCone (cospanOrEmpty b) ⟶ C), IsLimitDiagram c →
        IsLimitDiagram (c ≫ f) := by
  refine ⟨fun h b c hc ↦ (isLeftExact_iff_preservesFiniteLimitDiagrams hC f).1 h _ c hc,
    fun h ↦ isLeftExact_of_preservesFinalObjects_and_pullbackSquares hC (fun x hx ↦ ?_)
      fun σ hσ ↦ ?_⟩
  · have h₁ := h false (SSet.const x) ((isLimitDiagram_const_iff x).2 hx)
    rw [SSet.const_comp] at h₁
    exact (isLimitDiagram_const_iff _).1 h₁
  · have h₁ := h true _ hσ
    rwa [Category.assoc] at h₁

/-- The maps between small simplicial sets form a small set. -/
private theorem small_hom (K C : SSet.{v}) [hK : FunctorToTypes.Small.{u} K]
    [hC : FunctorToTypes.Small.{u} C] : Small.{u} (K ⟶ C) := by
  have (n : ℕ) : Small.{u} (K _⦋n⦌) := hK _
  have (n : ℕ) : Small.{u} (C _⦋n⦌) := hC _
  refine small_of_injective (β := ∀ n : ℕ, K _⦋n⦌ → C _⦋n⦌) (f := fun f n ↦ f.app (op ⦋n⦌))
    fun f g h ↦ ?_
  ext ⟨⟨n⟩⟩ x
  exact congrFun (congrFun h n) x

/-! ### Inverse images of geometric morphisms -/

variable {X Y : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
  (hY : IsInfinityTopos.{u, u + 1} Y)
include hX hY

private theorem isIndAccessible_and_isAccessibleFunctor_funInverseImages :
    IsIndAccessible.{u} (funInverseImages.{u, u + 1} Y X : SSet.{u + 1}) ∧
      AccessibleFunctorsDefinition.IsAccessibleFunctor.{u}
        (funInverseImages.{u, u + 1} Y X).ι := by
  have := hX.quasicategory_ambient
  have := hY.quasicategory_ambient
  have hYp := hY.isPresentableQuasicategory
  obtain ⟨A, _, R, G, -, hA, adj, hG, hRl, hAl, -, -⟩ :=
    hY.exists_leftExact_presheafLocalization_of_isFullyFaithful hYp hY.admitsFiniteColimits_op
      (U := 𝟙 Y) (SimplicialMap.isFullyFaithful_id Y) (fun c hc ↦ hc)
      (isLeftExact_of_isCategoricalEquivalence (.of_isIso (𝟙 Y)))
  -- The cones in `Y` which come from the limit cones in `A` on the empty diagram and on cospans.
  let LA : SSet.{u + 1} := (SSet.uliftFunctor.{u + 1, u}).obj A
  have : LA.Quasicategory := (quasicategory_ulift_iff A).2 inferInstance
  have hLA : AdmitsFiniteColimits LA.op := isKappaClosed_aleph0_iff_admitsFiniteColimits.1
    (isKappaClosed_aleph0_iff_admitsFiniteColimits.2 hA).uliftFunctor
  let i : LA ≅ PresheafAmbient.ambientLift.{u, u + 1}.obj LA :=
    NatIso.ofComponents (fun _ ↦ Equiv.ulift.{u + 1, u + 1}.symm.toIso) (fun _ ↦ rfl)
  let j : printedPresheaves A ≅ PresheafAmbient.presheaves.{u, u + 1} A :=
    NatIso.ofComponents (fun _ ↦ Equiv.ulift.{u + 1, u + 1}.symm.toIso) (fun _ ↦ rfl)
  have : (PresheafAmbient.ambientLift.{u, u + 1}.obj LA).Quasicategory :=
    quasicategory_of_iso i
  let k : LA ⟶ Y := i.hom ≫ PresheafAmbient.yoneda.{u, u + 1} A ≫ R
  have hk : IsLeftExact k :=
    IsKappaLeftExact.comp (isLeftExact_of_isCategoricalEquivalence (.of_isIso i.hom)) hAl
  let J₀ := Σ b, {c : simplicialLeftCone (cospanOrEmpty.{u + 1} b) ⟶ LA // IsLimitDiagram c}
  have : FunctorToTypes.Small.{u} LA := fun _ ↦ small_of_injective ULift.down_injective
  have (b : Bool) : Small.{u} (simplicialLeftCone (cospanOrEmpty.{u + 1} b) ⟶ LA) := small_hom _ _
  let J := Shrink.{u} J₀
  let c (t : J) := ((equivShrink J₀).symm t).2.1 ≫ k
  -- Left exactness of an object of `Fun^L(Y, X)` is tested on these cones.
  have hlex {f : Y ⟶ X} (hf : PreservesSmallColimits.{u} f) :
      (∀ t, IsLimitDiagram (c t ≫ f)) ↔ IsLeftExact f := by
    have h₁ : (∀ t, IsLimitDiagram (c t ≫ f)) ↔ IsLeftExact (k ≫ f) := by
      rw [isLeftExact_iff_cospanOrEmpty hLA, (equivShrink J₀).symm.forall_congr_left]
      simp only [c, Equiv.symm_symm, Equiv.symm_apply_apply, Category.assoc, J₀, Sigma.forall,
        Subtype.forall]
    refine h₁.trans ⟨fun h ↦ ?_, fun h ↦ IsKappaLeftExact.comp hk h⟩
    have hT : IsLeftExact (j.hom ≫ R ≫ f) := by
      refine hX.isLeftExact_of_isLeftExact_printedYonedaEmbedding_comp hA (fun {K} _ q hq ↦ ?_) h
      have h := hf _ (adj.isColimitDiagram_comp _ ((isColimitDiagram_comp_iff_of_isCategoricalEquivalence
        (SimplicialMap.IsCategoricalEquivalence.of_isIso j.hom) q).2 hq))
      exact h
    have hRf : IsLeftExact (j.inv ≫ j.hom ≫ R ≫ f) :=
      IsKappaLeftExact.comp (isLeftExact_of_isCategoricalEquivalence (.of_isIso j.inv)) hT
    rw [j.inv_hom_id_assoc] at hRf
    have h₂ : IsLeftExact (G ≫ R ≫ f) :=
      IsKappaLeftExact.comp (adj.isLeftExact_right hY.admitsFiniteColimits_op) hRf
    exact isLeftExact_of_areHomotopic_of_finiteLimits hY.admitsFiniteColimits_op
      ((adj.areHomotopic_counit hG).comp_right f) h₂
  -- The left exact functors in `Fun^L(Y, X)`.
  let F := colimitPreservingFunctors.{u, u + 1} Y X
  have : (F : SSet.{u + 1}).Quasicategory := colimitPreservingFunctors_quasicategory _ _
  have : ((ihom Y).obj X).Quasicategory := functorSimplicialSet_quasicategory _ _
  have : (funInverseImages.{u, u + 1} Y X : SSet.{u + 1}).Quasicategory :=
    quasicategory_funInverseImages Y X
  obtain ⟨hF, hFι⟩ := hX.isIndAccessible_colimitPreservingFunctors (isIndAccessible_iff.2 hYp.1)
    adj hG
  let Q : ObjectProperty (F : SSet.{u + 1}).HomotopyCategory := fun x ↦ ∀ t, IsLimitDiagram
    (c t ≫ (functionSpaceVertexEquiv Y X).symm (F.ι.app (op ⦋0⦌) (HomotopyCategory.objEquiv x)))
  let B := fullSubcategory (F : SSet.{u + 1}) Q
  have : (B : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨hB, hBι⟩ :=
    hX.isIndAccessible_fullSubcategory_and_isAccessibleFunctor_ι_of_isLimitDiagram hF hFι c
      (P := Q) fun _ ↦ Iff.rfl
  have hmem (f : Y ⟶ X) : functionSpaceVertexEquiv Y X f ∈
      (funInverseImages.{u, u + 1} Y X).obj (op ⦋0⦌) ↔
        PreservesSmallColimits.{u} f ∧ IsLeftExact f := by
    rw [← mem_funInverseImages_symm_iff_preservesSmallColimits_and_isLeftExact hX hY f,
      functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
  have hIF : funInverseImages.{u, u + 1} Y X ≤ F := by
    rw [← Subcomplex.range_eq_ofSimplex]
    sorry
  sorry

/-- **[HTT Proposition 6.3.1.13](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=620).** Let `X`
and `Y` be ∞-topoi. Then the ∞-category `Fun^*(Y, X)` of the inverse images of geometric morphisms
from `X` to `Y` is accessible, in the sense of HTT Definition 5.4.2.1. -/
theorem IsInfinityTopos.isIndAccessible_funInverseImages :
    IsIndAccessible.{u} (funInverseImages.{u, u + 1} Y X : SSet.{u + 1}) :=
  (isIndAccessible_and_isAccessibleFunctor_funInverseImages hX hY).1

/-- For ∞-topoi `X` and `Y`, the inclusion of `Fun^*(Y, X)` into `Fun(Y, X)` is an accessible
functor: it commutes with small `κ`-filtered colimits for some small regular cardinal `κ`. -/
theorem IsInfinityTopos.isAccessibleFunctor_funInverseImages_ι :
    AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} (funInverseImages.{u, u + 1} Y X).ι :=
  (isIndAccessible_and_isAccessibleFunctor_funInverseImages hX hY).2

end

end HigherToposTheory
