import HigherToposTheory.Chapter6.ZeroTopoiLocales

open CategoryTheory Opposite Order SSet TopologicalSpace
open scoped CategoryTheory.Prod MonoidalCategory Simplicial

namespace HigherToposTheory.ZeroTopoiLocalesImports

/-- Export inventory for HTT §6.4.2 (`6.4.2.3`, `6.4.2.4`, `6.4.2.5`, `6.4.2.7`). -/
def exportedDeclarations : List Lean.Name :=
  [ ``HigherToposTheory.IsLocale
  , ``HigherToposTheory.isLocale_iff_sSup_inf_eq
  , ``HigherToposTheory.Order.Frame.isLocale
  , ``HigherToposTheory.exists_completeLattice_of_forall_exists_isLUB
  , ``HigherToposTheory.IsLocale.exists_frame
  , ``HigherToposTheory.isLocale_iff_exists_frame
  , ``HigherToposTheory.IsLocale.of_orderIso
  , ``HigherToposTheory.isLocale_opens
  , ``HigherToposTheory.LocalePrimeFilter
  , ``HigherToposTheory.LocalePrimeFilter.equivFrameHom
  , ``HigherToposTheory.LocalePrimeFilter.comap
  , ``HigherToposTheory.LocalePrimeFilter.basicOpen
  , ``HigherToposTheory.LocalePrimeFilter.basicOpens
  , ``HigherToposTheory.LocalePrimeFilter.nhdsFilter
  , ``HigherToposTheory.localeToTop
  , ``HigherToposTheory.topToLocaleAdjunction
  , ``HigherToposTheory.isIso_topToLocaleAdjunction_unit_iff
  , ``HigherToposTheory.localeToTop_sober
  , ``HigherToposTheory.IsSpatialLocale
  , ``HigherToposTheory.isIso_topToLocaleAdjunction_counit_iff
  , ``HigherToposTheory.isSpatialLocale_topToLocale
  , ``HigherToposTheory.SoberTopCat
  , ``HigherToposTheory.SpatialLocale
  , ``HigherToposTheory.soberTopEquivSpatialLocale
  , ``HigherToposTheory.posetNerveEval
  , ``HigherToposTheory.nervePosetHomEquiv
  , ``HigherToposTheory.nerve_poset_hom_ext
  , ``HigherToposTheory.nerve_poset_join_hom_ext
  , ``HigherToposTheory.joinSubposetFunctor
  , ``HigherToposTheory.nervePosetJoinHomEquiv
  , ``HigherToposTheory.UpperBoundsPoset
  , ``HigherToposTheory.LowerBoundsPoset
  , ``HigherToposTheory.simplicialUndercategoryNervePosetIso
  , ``HigherToposTheory.simplicialOvercategoryNervePosetIso
  , ``HigherToposTheory.rightConeApex
  , ``HigherToposTheory.leftConeApex
  , ``HigherToposTheory.isColimitDiagram_nerve_iff
  , ``HigherToposTheory.isLimitDiagram_nerve_iff
  , ``HigherToposTheory.squareCorner
  , ``HigherToposTheory.isPushoutSquare_nerve_iff
  , ``HigherToposTheory.isPullbackSquare_nerve_iff
  , ``HigherToposTheory.HasSmallColimits
  , ``HigherToposTheory.hasSmallColimits_nerve_iff
  , ``HigherToposTheory.rightConeLeg
  , ``HigherToposTheory.coneCylinderEndpoint
  , ``HigherToposTheory.HasUniversalSmallColimits
  , ``HigherToposTheory.HasSmallColimits.of_iso
  , ``HigherToposTheory.HasUniversalSmallColimits.of_iso
  , ``HigherToposTheory.hasUniversalSmallColimits_nerve_iff_isLocale
  , ``HigherToposTheory.iicPullbackFunctor
  , ``HigherToposTheory.hasUniversalSmallColimits_nerve_iff_slicePullback
  , ``HigherToposTheory.exists_iso_nerve_of_categoricalEquivalence_zeroCat
  , ``HigherToposTheory.hasUniversalSmallColimits_tfae_of_isNCategory_zero
  , ``HigherToposTheory.selfCoproductDiagram
  , ``HigherToposTheory.isColimitDiagram_selfCoproductDiagram
  , ``HigherToposTheory.isPullbackSquare_const_nerve
  , ``HigherToposTheory.not_disjoint_coproducts_of_nontrivial_locale ]

/-! ### Modern `module` `@[expose]` unfolding checks (narrow public import only) -/

example (U : Type) [PartialOrder U] :
    IsLocale U ↔
      (∀ s : Set U, ∃ u : U, IsLUB s u) ∧
        ∀ (s : Set U) (v u m : U), IsLUB s u → IsGLB ({u, v} : Set U) m →
          IsLUB (Set.ofPred fun w : U ↦ ∃ x ∈ s, IsGLB ({x, v} : Set U) w) m :=
  Iff.rfl

example (U : Locale.{0}) :
    IsSpatialLocale U ↔
      ∀ u v : U, (∀ F : LocalePrimeFilter U, u ∈ F → v ∈ F) → u ≤ v :=
  Iff.rfl

example {U : Type} [Order.Frame U] (F : LocalePrimeFilter U) (u : U) :
    LocalePrimeFilter.equivFrameHom U F u = (u ∈ F) :=
  rfl

example {U V : Type} [Order.Frame U] [Order.Frame V] (φ : FrameHom V U)
    (F : LocalePrimeFilter U) :
    (F.comap φ).carrier = φ ⁻¹' F.carrier :=
  rfl

example {U : Type} [Order.Frame U] (u : U) :
    LocalePrimeFilter.basicOpen u = Set.ofPred fun F : LocalePrimeFilter U ↦ u ∈ F :=
  rfl

example {U : Type} [Order.Frame U] (u : U) :
    (LocalePrimeFilter.basicOpens u : Set (LocalePrimeFilter U)) = LocalePrimeFilter.basicOpen u :=
  rfl

example {X : Type} [TopologicalSpace X] (x : X) :
    (LocalePrimeFilter.nhdsFilter x).carrier = Set.ofPred fun U : Opens X ↦ x ∈ U :=
  rfl

example (U : Locale.{0}) :
    localeToTop.obj U = TopCat.of (LocalePrimeFilter U) :=
  rfl

example (X : TopCat.{0}) (x : X) :
    (topToLocaleAdjunction.unit.app X) x = LocalePrimeFilter.nhdsFilter x :=
  rfl

example (X : SoberTopCat.{0}) :
    (soberTopEquivSpatialLocale.functor.obj X).obj = topToLocale.obj X.obj :=
  rfl

example {K : SSet.{0}} {U : Type} [PartialOrder U] (p : K ⟶ nerve U) (k : K _⦋0⦌) :
    posetNerveEval p k = nerveEquiv (p.app (op ⦋0⦌) k) :=
  rfl

example {X : SSet.{0}} {U : Type} [PartialOrder U] (φ : X ⟶ nerve U) (x : X _⦋0⦌) :
    (nervePosetHomEquiv X U φ).1 x = posetNerveEval φ x :=
  rfl

example {K L : SSet.{0}} {U : Type} [PartialOrder U] (g : simplicialJoin K L ⟶ nerve U) :
    (nervePosetJoinHomEquiv K L U g).1 = (simplicialJoinInl K L ≫ g, simplicialJoinInr K L ≫ g) :=
  rfl

example {K : SSet.{0}} {U : Type} [PartialOrder U] (f : simplicialJoin K (Δ[0] : SSet.{0}) ⟶ nerve U) :
    rightConeApex f = nerveEquiv (f.app (op ⦋0⦌)
      ((simplicialJoinInr K (Δ[0] : SSet.{0})).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) :=
  rfl

example {K : SSet.{0}} {U : Type} [PartialOrder U] (f : simplicialJoin (Δ[0] : SSet.{0}) K ⟶ nerve U) :
    leftConeApex f = nerveEquiv (f.app (op ⦋0⦌)
      ((simplicialJoinInl (Δ[0] : SSet.{0}) K).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) :=
  rfl

example {U : Type} [PartialOrder U] (σ : (Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ nerve U) (i j : Fin 2) :
    squareCorner σ i j =
      nerveEquiv (σ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm j)) :=
  rfl

example (X : SSet.{0}) :
    HasSmallColimits X ↔
      ∀ (K : SSet.{0}) (p : K ⟶ X),
        ∃ f : simplicialJoin K (Δ[0] : SSet.{0}) ⟶ X,
          simplicialJoinInl K (Δ[0] : SSet.{0}) ≫ f = p ∧ IsColimitDiagram f :=
  Iff.rfl

example (X : SSet.{0}) :
    HasUniversalSmallColimits X ↔
      ∀ (K : SSet.{0}) (α : simplicialJoin K (Δ[0] : SSet.{0}) ⊗ (Δ[1] : SSet.{0}) ⟶ X),
        IsColimitDiagram (coneCylinderEndpoint K 1 ≫ α) →
        (∀ k : K _⦋0⦌, IsPullbackSquare ((rightConeLeg k ⊗ₘ 𝟙 (Δ[1] : SSet.{0})) ≫ α)) →
        IsColimitDiagram (coneCylinderEndpoint K 0 ≫ α) :=
  Iff.rfl

example {U : Type} [CompleteLattice U] {v w : U} (h : v ≤ w) (u : Set.Iic w) :
    (iicPullbackFunctor h).obj u = ⟨u.1 ⊓ v, inf_le_right⟩ :=
  rfl

example {U : Type} [PartialOrder U] (u : U) :
    selfCoproductDiagram u = SSet.const (ComposableArrows.mk₀ u) :=
  rfl

end HigherToposTheory.ZeroTopoiLocalesImports
