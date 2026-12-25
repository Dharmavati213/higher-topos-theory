module

public import HigherToposTheory.Chapter6.ClassifyingObjects
public import HigherToposTheory.Chapter6.CompactObjectsEssentiallySmall
public import HigherToposTheory.Chapter6.CompactSubobjectStability
public import HigherToposTheory.Chapter6.LocalMorphismClasses
public import HigherToposTheory.Chapter6.RelativeCompactClassifierDescent
public import HigherToposTheory.Chapter6.RelativelyCompactFilteredApex
public import HigherToposTheory.Chapter6.SlicePresentability
public import HigherToposTheory.Chapter6.SlicePullbackSquares

import HigherToposTheory.Chapter4.CoproductColimits
import HigherToposTheory.Chapter4.SmallSubcomplexColimitAssembly
import HigherToposTheory.Chapter6.ColimitTransformations
import HigherToposTheory.Chapter6.SmallUniversalColimits
import LeanFormalizations.InfinityCosmos.CoherentEndpointPushoutProduct
import all HigherToposTheory.Chapter6.CompactSubobjectStability.CompactColimitClosure
import all HigherToposTheory.Chapter6.CompactSubobjectStability.CompactLimitStability
import all HigherToposTheory.Chapter6.RelativelyCompactMonomorphisms

/-!
# Classifying objects for relatively compact local classes of morphisms

Formalization of [HTT Proposition 6.1.6.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=586)
(April 9, 2017, printed pp. 568–570):

> Let `X` be a presentable ∞-category in which colimits are universal and let `S` be a local
> class of morphisms in `X`. For each regular cardinal `κ`, let `S_κ` denote the collection of all
> morphisms `f` which belong to `S` and are relatively `κ`-compact. If `κ` is sufficiently large,
> then `S_κ` has a classifying object.

## Proof architecture

1. **Pullback closure of compact objects at sufficiently large regular ranks
   (`IsPullbackClosedCompactObjects`, `isPullbackClosedCompactObjects_of_sharp`,
   `exists_regular_pullbackClosed_above`)**:
   - Using HTT Proposition 5.4.7.4 (`IsKappaCompactObject.of_isLimitDiagram_finite`), in any
     `κ`-accessible quasicategory `X : SSet.{u + 1}` with small generator `B`, for every
     uncountable regular cardinal `τ` sharply above `κ` (`HasSharpCardinalBound κ τ`) with
     `IsKappaSmall B τ`, the full subcategory `X^τ` of `τ`-compact objects is closed under
     pullbacks (`IsPullbackClosedCompactObjects X τ`) and `X` is `τ`-accessible.
2. **Pullback stability and small coproduct stability of `S_τ` (unconditional)**:
   - Pullback stability of `S_τ = S ∩ relativelyKappaCompactArrows X τ` follows from pullback
     stability of `S` and `isPullbackStableArrowClass_relativelyKappaCompactArrows`.
   - Small coproduct stability (`IsStableUnderSmallCoproducts`) is proved unconditionally using
     locality of `S`, target refinement by `τ`-compact colimits via HTT Proposition 4.4.1.1
     (`CoproductColimits`), small-subcomplex filtered decomposition (`SmallSubcomplexColimitAssembly`),
     HTT Lemma 6.1.6.5 (`isRelativelyKappaCompact_of_filteredConePullbacks`), and HTT Corollary
     5.3.4.15 (`IsKappaCompactObject.of_isColimitDiagram_smallCardinal`).
3. **Essential smallness of restricted slices `arrowClassSlice S_τ x` (unconditional)**:
   - For every `x : X _⦋0⦌`, writing `x` as a `u`-small colimit `q : K▷ ⟶ X` of `τ`-compact
     objects and pulling back along `q` embeds the isomorphism classes of arrows over `x` in `S_τ`
     into a `u`-small index built from a small model of `X^τ` (`CompactObjectsEssentiallySmall`).
4. **Assembly of HTT Proposition 6.1.6.7**:
   - Cartesian pushout stability of `S_τ` reduces directly to HTT Lemma 6.1.6.6
     (`RelativeCompactCartesianPushoutHypothesis`, matching the exact statement of PR #1827).
   - Locality of `S_τ` then follows unconditionally from `isLocalMorphismClass_iff_coproductAndPushoutDescent`.
   - Existence of a classifying object for `S_τ` then follows from HTT Proposition 6.1.6.3
     (`ClassifyingObjectCriterionHypothesis`).
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Cardinal CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Section 1: Core definitions and pullback-closure bounds -/

/-- The class `S_κ` of morphisms in `S` that are relatively `κ`-compact
(HTT Proposition 6.1.6.7). -/
def relativelyKappaCompactLocalClass (X : SSet.{u + 1})
    (S : Set ((Δ[1] : SSet.{u + 1}) ⟶ X)) (κ : Cardinal.{u}) :
    Set ((Δ[1] : SSet.{u + 1}) ⟶ X) :=
  S ∩ relativelyKappaCompactArrows X κ

/-- The full subcategory of the slice `X_{/x} = simplicialOvercategory (SSet.const x)` spanned by
morphisms belonging to `S` (HTT Proposition 6.1.6.3(2) / 6.1.6.7). -/
def arrowClassSlice {X : SSet.{u}} (S : Set ((Δ[1] : SSet.{u}) ⟶ X)) (x : X _⦋0⦌) :
    (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)).Subcomplex :=
  fullSubcategory (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X))
    (fun v ↦ arrowVertexEquiv X
      ((overcategoryArrow (SSet.const x)).app (op ⦋0⦌) (HomotopyCategory.objEquiv v)) ∈ S)

/-- The full subcategory of the strict arrow target fiber `fixedTargetArrowFiber (SSet.const x)`
spanned by morphisms belonging to `S`. -/
def fixedTargetArrowClassFiber {X : SSet.{u}} (S : Set ((Δ[1] : SSet.{u}) ⟶ X)) (x : X _⦋0⦌) :
    (fixedTargetArrowFiber (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)).Subcomplex :=
  fullSubcategory (fixedTargetArrowFiber (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X))
    (fun v ↦ arrowVertexEquiv X
      ((pullback.fst (arrowEndpoint X 1) (SSet.const x)).app (op ⦋0⦌)
        (HomotopyCategory.objEquiv v)) ∈ S)

/-- Stability of the `τ`-compact objects of `X` under pullbacks (`IsPullbackSquare`), matching the
exact pullback-closure hypothesis of HTT Lemma 6.1.6.6. -/
def IsPullbackClosedCompactObjects (X : SSet.{u + 1}) (τ : Cardinal.{u}) : Prop :=
  ∀ P : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X, IsPullbackSquare P →
    IsKappaCompactObject.{u + 1, u, u} τ (P.app (op ⦋0⦌) (squareShapeVertex 1 0)) →
    IsKappaCompactObject.{u + 1, u, u} τ (P.app (op ⦋0⦌) (squareShapeVertex 0 1)) →
    IsKappaCompactObject.{u + 1, u, u} τ (P.app (op ⦋0⦌) (squareShapeVertex 1 1)) →
    IsKappaCompactObject.{u + 1, u, u} τ (P.app (op ⦋0⦌) (squareShapeVertex 0 0))

/-- Exact statement of **HTT Lemma 6.1.6.6** at fixed rank `τ` (matching
`isRelativelyKappaCompact_fourth_of_cartesianPushoutSquares` from PR #1827): for a Cartesian
transformation between two pushout squares in `X`, relative `τ`-compactness of the three span
components implies relative `τ`-compactness of the fourth component. -/
def RelativeCompactCartesianPushoutHypothesis (X : SSet.{u + 1})
    (τ : Cardinal.{u}) : Prop :=
  ∀ (α : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X),
    IsCartesianTransformation α →
    IsPushoutSquare (α ≫ arrowEndpoint X 0) ∧ IsPushoutSquare (α ≫ arrowEndpoint X 1) →
    IsRelativelyKappaCompact.{u + 1, u, u} τ
      (arrowVertexEquiv X (α.app (op ⦋0⦌) (squareShapeVertex 0 0))) →
    IsRelativelyKappaCompact.{u + 1, u, u} τ
      (arrowVertexEquiv X (α.app (op ⦋0⦌) (squareShapeVertex 1 0))) →
    IsRelativelyKappaCompact.{u + 1, u, u} τ
      (arrowVertexEquiv X (α.app (op ⦋0⦌) (squareShapeVertex 0 1))) →
    IsRelativelyKappaCompact.{u + 1, u, u} τ
      (arrowVertexEquiv X (α.app (op ⦋0⦌) (squareShapeVertex 1 1)))

/-- Exact statement of the sufficient direction of **HTT Proposition 6.1.6.3**: a local class `S`
whose restricted slices `arrowClassSlice S x` are all essentially small admits a classifying
object. -/
def ClassifyingObjectCriterionHypothesis (X : SSet.{u + 1})
    (S : Set ((Δ[1] : SSet.{u + 1}) ⟶ X)) : Prop :=
  LocalMorphismClasses.IsLocalMorphismClass.{u + 1, u} S →
  (∀ x : X _⦋0⦌, IsEssentiallySmallQuasicategory.{u} (arrowClassSlice S x : SSet.{u + 1})) →
  ∃ y : X _⦋0⦌, IsClassifyingObject S y

/-- If `S` is pullback-stable, then `S_κ = S ∩ relativelyKappaCompactArrows X κ` is
pullback-stable. -/
theorem isPullbackStableArrowClass_relativelyKappaCompactLocalClass {X : SSet.{u + 1}}
    [X.Quasicategory] {S : Set ((Δ[1] : SSet.{u + 1}) ⟶ X)}
    (hS : IsPullbackStableArrowClass S) (κ : Cardinal.{u}) :
    IsPullbackStableArrowClass (relativelyKappaCompactLocalClass X S κ) :=
  fun F hF h0 ↦
    ⟨hS F hF h0.1, isPullbackStableArrowClass_relativelyKappaCompactArrows κ F hF h0.2⟩

private theorem ι₀_app_zero_coord (j : Fin 2) :
    (SSet.ι₀ : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1] ⊗ Δ[1]).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j) =
      squareShapeVertex j 0 := by
  apply Prod.ext
  · rfl
  · change ((SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1]).app (op ⦋0⦌))
      (stdSimplex.obj₀Equiv.symm j) = stdSimplex.obj₀Equiv.symm 0
    rfl

private theorem ι₁_app_zero_coord (j : Fin 2) :
    (SSet.ι₁ : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1] ⊗ Δ[1]).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j) =
      squareShapeVertex j 1 := by
  apply Prod.ext
  · rfl
  · change ((SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1]).app (op ⦋0⦌))
      (stdSimplex.obj₀Equiv.symm j) = stdSimplex.obj₀Equiv.symm 1
    rfl

private theorem leftCylinderEndpoint_app_zero_coord (i j : Fin 2) :
    (leftCylinderEndpoint i (Δ[1] : SSet.{u + 1})).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j) =
      squareShapeVertex i j := by
  apply Prod.ext
  · change ((SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1]).app (op ⦋0⦌))
      (stdSimplex.obj₀Equiv.symm j) = stdSimplex.obj₀Equiv.symm i
    rfl
  · rfl

/-- When `X^τ` is closed under pullbacks, any morphism `f : Δ[1] ⟶ X` whose source and target are
`τ`-compact is relatively `τ`-compact. -/
theorem isRelativelyKappaCompact_of_compactEndpoints_of_pullbackClosed {X : SSet.{u + 1}}
    {τ : Cardinal.{u}} (hPull : IsPullbackClosedCompactObjects X τ)
    (f : (Δ[1] : SSet.{u + 1}) ⟶ X)
    (hSrc : IsKappaCompactObject.{u + 1, u, u} τ (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))
    (hTgt : IsKappaCompactObject.{u + 1, u, u} τ (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) :
    IsRelativelyKappaCompact.{u + 1, u, u} τ f := by
  intro P hPRight hPPull hPLow
  have h00 : (SSet.ι₀ ≫ P).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      P.app (op ⦋0⦌) (squareShapeVertex 0 0) := by
    rw [← ι₀_app_zero_coord 0]; rfl
  have h01 : (SSet.ι₁ ≫ P).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      P.app (op ⦋0⦌) (squareShapeVertex 0 1) := by
    rw [← ι₁_app_zero_coord 0]; rfl
  have h10 : P.app (op ⦋0⦌) (squareShapeVertex 1 0) =
      f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
    rw [← hPRight, ← leftCylinderEndpoint_app_zero_coord 1 0]; rfl
  have h11 : P.app (op ⦋0⦌) (squareShapeVertex 1 1) =
      f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) := by
    rw [← hPRight, ← leftCylinderEndpoint_app_zero_coord 1 1]; rfl
  rw [h00]
  exact hPull P hPPull (h10.symm ▸ hSrc) (h01 ▸ hPLow) (h11.symm ▸ hTgt)

private def horn22VertexLocal (k : Fin 3) : (Λ[2, 2] : SSet.{u + 1}) _⦋0⦌ :=
  match k with
  | 0 => SSet.horn₂₂.ι₀₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  | 1 => SSet.horn₂₂.ι₁₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  | 2 => SSet.horn₂₂.ι₀₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)

private theorem horn22_vertex_cases_local (v : (Λ[2, 2] : SSet.{u + 1}) _⦋0⦌) :
    ∃ k : Fin 3, v = horn22VertexLocal k := by
  obtain ⟨k, hk⟩ := stdSimplex.obj₀Equiv.symm.surjective v.val
  refine ⟨k, Subtype.ext (hk.symm.trans ?_)⟩
  apply stdSimplex.obj₀Equiv.injective
  rw [Equiv.apply_symm_apply]
  fin_cases k <;> rfl

private theorem simplicialJoinInl_ne_inr_local {A B : SSet.{u + 1}} (a : A _⦋0⦌) (b : B _⦋0⦌) :
    (simplicialJoinInl A B).app (op ⦋0⦌) a ≠ (simplicialJoinInr A B).app (op ⦋0⦌) b := by
  let tA := stdSimplex.isTerminalObj₀.from A
  let tB := stdSimplex.isTerminalObj₀.from B
  let π : simplicialJoin A B ⟶ (Δ[1] : SSet.{u + 1}) :=
    simplicialJoinBifunctor.map (tA ×ₘ tB) ≫ (simplicialJoinStdIso 0 0).hom
  intro hEq
  have hπ := congrArg (stdSimplex.obj₀Equiv ∘ π.app (op ⦋0⦌)) hEq
  have hL : stdSimplex.obj₀Equiv (π.app (op ⦋0⦌) ((simplicialJoinInl A B).app (op ⦋0⦌) a)) = 0 := by
    change stdSimplex.obj₀Equiv (((simplicialJoinInl A B ≫
      simplicialJoinBifunctor.map (tA ×ₘ tB) ≫ (simplicialJoinStdIso 0 0).hom).app (op ⦋0⦌)) a) = 0
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, simplicialJoinStdIso_inl]
    have hx : tA.app (op ⦋0⦌) a = stdSimplex.obj₀Equiv.symm 0 :=
      stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
    change stdSimplex.obj₀Equiv ((stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌)).app
      (op ⦋0⦌) (tA.app (op ⦋0⦌) a)) = 0
    rw [hx]; rfl
  have hR : stdSimplex.obj₀Equiv (π.app (op ⦋0⦌) ((simplicialJoinInr A B).app (op ⦋0⦌) b)) = 1 := by
    change stdSimplex.obj₀Equiv (((simplicialJoinInr A B ≫
      simplicialJoinBifunctor.map (tA ×ₘ tB) ≫ (simplicialJoinStdIso 0 0).hom).app (op ⦋0⦌)) b) = 1
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc, simplicialJoinStdIso_inr]
    have hy : tB.app (op ⦋0⦌) b = stdSimplex.obj₀Equiv.symm 0 :=
      stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
    change stdSimplex.obj₀Equiv ((stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌)).app
      (op ⦋0⦌) (tB.app (op ⦋0⦌) b)) = 1
    rw [hy]; rfl
  exact absurd (hL.symm.trans (hπ.trans hR)) (by decide)

private theorem horn22LeftConeIsoSquare_inr_comp_local :
    simplicialJoinInr (Δ[0] : SSet.{u + 1}) Λ[2, 2] ≫ horn22LeftConeIsoSquare.hom =
      productSquareCospan ≫ (β_ (Δ[1] : SSet.{u + 1}) Δ[1]).hom :=
  (congrArg (simplicialJoinInr (Δ[0] : SSet.{u + 1}) Λ[2, 2] ≫ ·)
    horn22LeftConeIsoSquare_hom_eq).trans
      ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ (β_ (Δ[1] : SSet.{u + 1}) Δ[1]).hom) productSquareCospan_eq))

private theorem horn22LeftConeIsoSquare_inr_vertex_local (k : Fin 3) :
    (simplicialJoinInr (Δ[0] : SSet.{u + 1}) Λ[2, 2] ≫ horn22LeftConeIsoSquare.hom).app (op ⦋0⦌)
      (horn22VertexLocal k) =
      match k with
      | 0 => squareShapeVertex 1 0
      | 1 => squareShapeVertex 0 1
      | 2 => squareShapeVertex 1 1 := by
  fin_cases k
  · change ((SSet.horn₂₂.ι₀₂ ≫ simplicialJoinInr (Δ[0] : SSet.{u + 1}) Λ[2, 2] ≫
      horn22LeftConeIsoSquare.hom).app (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0) = _
    rw [horn22LeftConeIsoSquare_inr_comp_local, ← Category.assoc, productSquareCospan_first,
      ι₁_braiding_eq_leftCylinderEndpoint]
    exact leftCylinderEndpoint_app_zero_coord 1 0
  · change ((SSet.horn₂₂.ι₁₂ ≫ simplicialJoinInr (Δ[0] : SSet.{u + 1}) Λ[2, 2] ≫
      horn22LeftConeIsoSquare.hom).app (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0) = _
    rw [horn22LeftConeIsoSquare_inr_comp_local, ← Category.assoc, productSquareCospan_second]
    have hLift : CartesianMonoidalCategory.lift
        (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1]) (𝟙 Δ[1]) ≫
        (β_ (Δ[1] : SSet.{u + 1}) Δ[1]).hom = SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁]
    rw [hLift]
    exact ι₁_app_zero_coord 0
  · change ((SSet.horn₂₂.ι₀₂ ≫ simplicialJoinInr (Δ[0] : SSet.{u + 1}) Λ[2, 2] ≫
      horn22LeftConeIsoSquare.hom).app (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 1) = _
    rw [horn22LeftConeIsoSquare_inr_comp_local, ← Category.assoc, productSquareCospan_first,
      ι₁_braiding_eq_leftCylinderEndpoint]
    exact leftCylinderEndpoint_app_zero_coord 1 1

private theorem horn22LeftConeIsoSquare_apex_vertex_local :
    horn22LeftConeIsoSquare.{u + 1}.hom.app (op ⦋0⦌) (simplicialLeftConeVertex Λ[2, 2]) =
      squareShapeVertex 0 0 := by
  have hApexEq : simplicialLeftConeVertex (Λ[2, 2] : SSet.{u + 1}) =
      (simplicialJoinInl (Δ[0] : SSet.{u + 1}) Λ[2, 2]).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0) := by
    have h : SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫
        simplicialJoinInl (Δ[0] : SSet.{u + 1}) Λ[2, 2] =
        simplicialJoinInl (Δ[0] : SSet.{u + 1}) Λ[2, 2] := by
      rw [show (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0]) = 𝟙 _ from
        stdSimplex.isTerminalObj₀.{u + 1}.hom_ext _ _, Category.id_comp]
    exact (congrArg SSet.yonedaEquiv h.symm).trans (by rw [SSet.const_comp, SSet.yonedaEquiv_const])
  let w₀ := horn22LeftConeIsoSquare.{u + 1}.hom.app (op ⦋0⦌) (simplicialLeftConeVertex Λ[2, 2])
  obtain ⟨ia, ha⟩ := stdSimplex.obj₀Equiv.symm.surjective w₀.1
  obtain ⟨ib, hb⟩ := stdSimplex.obj₀Equiv.symm.surjective w₀.2
  have hw₀ : w₀ = squareShapeVertex ia ib := Prod.ext ha.symm hb.symm
  have hInj : Function.Injective (horn22LeftConeIsoSquare.{u + 1}.hom.app (op ⦋0⦌)) :=
    (ConcreteCategory.bijective_of_isIso (horn22LeftConeIsoSquare.{u + 1}.hom.app (op ⦋0⦌))).1
  fin_cases ia <;> fin_cases ib
  · exact hw₀
  · exfalso
    have hEq := hInj (hw₀.trans (horn22LeftConeIsoSquare_inr_vertex_local 1).symm)
    rw [hApexEq] at hEq
    exact simplicialJoinInl_ne_inr_local _ _ hEq
  · exfalso
    have hEq := hInj (hw₀.trans (horn22LeftConeIsoSquare_inr_vertex_local 0).symm)
    rw [hApexEq] at hEq
    exact simplicialJoinInl_ne_inr_local _ _ hEq
  · exfalso
    have hEq := hInj (hw₀.trans (horn22LeftConeIsoSquare_inr_vertex_local 2).symm)
    rw [hApexEq] at hEq
    exact simplicialJoinInl_ne_inr_local _ _ hEq

/-- Via HTT Proposition 5.4.7.4 (`IsKappaCompactObject.of_isLimitDiagram_finite`), in any
`κ`-accessible quasicategory `X` witnessed by a small generator `B`, for every uncountable regular
cardinal `τ` sharply above `κ` with `IsKappaSmall B τ`, the `τ`-compact objects of `X` are closed
under pullbacks (`IsPullbackClosedCompactObjects X τ`). -/
theorem isPullbackClosedCompactObjects_of_sharp {X B : SSet.{u + 1}}
    [X.Quasicategory] [B.Quasicategory] [FunctorToTypes.Small.{u} B]
    {κ τ : Cardinal.{u}} (hCol : HasSmallKappaFilteredColimits.{u + 1, u, u} X κ)
    (hτ : τ.IsRegular) (hτ₀ : Cardinal.aleph0 < τ) (hκτ : HasSharpCardinalBound κ τ)
    (hBsmall : IsKappaSmall B τ) (f : B ⟶ X) (hf : SimplicialMap.IsFullyFaithful f)
    (hComp : ∀ b : B _⦋0⦌, IsKappaCompactObject.{u + 1, u, u} κ (f.app (op ⦋0⦌) b))
    (hGen : ∀ x : X _⦋0⦌, ∃ (J : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} J)
      (_ : IsKappaFiltered J κ) (d : J ⟶ B) (c : simplicialRightCone J ⟶ X),
      simplicialRightConeDiagram.app J ≫ c = d ≫ f ∧ IsColimitDiagram c ∧
      Nonempty (SSet.HomotopyCategory.mk (c.app (op ⦋0⦌) (simplicialRightConeVertex J)) ≅
        SSet.HomotopyCategory.mk x)) :
    IsPullbackClosedCompactObjects X τ := by
  intro P hPPull h10 h01 h11
  let c : simplicialLeftCone (Λ[2, 2] : SSet.{u + 1}) ⟶ X := horn22LeftConeIsoSquare.hom ≫ P
  have hBase (v : (Λ[2, 2] : SSet.{u + 1}) _⦋0⦌) :
      IsKappaCompactObject.{u + 1, u, u} τ
        ((simplicialLeftConeDiagram.app Λ[2, 2] ≫ c).app (op ⦋0⦌) v) := by
    obtain ⟨k, rfl⟩ := horn22_vertex_cases_local v
    have hVal : (simplicialLeftConeDiagram.app Λ[2, 2] ≫ c).app (op ⦋0⦌) (horn22VertexLocal k) =
        P.app (op ⦋0⦌)
          ((simplicialJoinInr (Δ[0] : SSet.{u + 1}) Λ[2, 2] ≫
            horn22LeftConeIsoSquare.hom).app (op ⦋0⦌) (horn22VertexLocal k)) := rfl
    rw [hVal, horn22LeftConeIsoSquare_inr_vertex_local]
    fin_cases k
    · exact h10
    · exact h01
    · exact h11
  have hApexComp := IsKappaCompactObject.of_isLimitDiagram_finite
    hCol hτ hτ₀ hκτ hBsmall f hf hComp hGen c hPPull hBase
  have hApexEq : c.app (op ⦋0⦌) (simplicialLeftConeVertex Λ[2, 2]) =
      P.app (op ⦋0⦌) (squareShapeVertex 0 0) := by
    change P.app (op ⦋0⦌) (horn22LeftConeIsoSquare.hom.app (op ⦋0⦌)
      (simplicialLeftConeVertex Λ[2, 2])) = _
    rw [horn22LeftConeIsoSquare_apex_vertex_local]
  rwa [← hApexEq]

/-- In any presentable quasicategory `X : SSet.{u + 1}`, for every cardinal cutoff `κ₀` there
exists an uncountable regular cardinal `τ ≥ κ₀` strictly above an accessibility rank `κ` of `X`
such that `X` is `τ`-accessible and `X^τ` is closed under pullbacks. -/
theorem exists_regular_pullbackClosed_above {X : SSet.{u + 1}} [X.Quasicategory]
    (hPres : IsPresentableQuasicategory.{u, u + 1} X) (κ₀ : Cardinal.{u}) :
    ∃ (κ τ : Cardinal.{u}), κ.IsRegular ∧ τ.IsRegular ∧ κ₀ ≤ τ ∧ κ < τ ∧
      Cardinal.aleph0 < τ ∧
      IsKappaAccessibleQuasicategory.{u + 1, u, u} X κ ∧
      IsKappaAccessibleQuasicategory.{u + 1, u, u} X τ ∧
      IsPullbackClosedCompactObjects X τ := by
  obtain ⟨⟨_, κ, hAcc⟩, _⟩ := hPres
  have hAcc' := hAcc
  obtain ⟨hCol, B, hBq, hSmallB, f, hf, hComp, hGen⟩ := hAcc'
  let : B.Quasicategory := hBq
  let : FunctorToTypes.Small.{u} B := hSmallB
  obtain ⟨σB, _, _, hBsmall⟩ := exists_isKappaSmall_of_small B
  let μ : Cardinal.{u} := max Cardinal.aleph0 (max κ₀ (max κ σB))
  let τ : Cardinal.{u} := Order.succ (2 ^ μ)
  have hμ₀ : Cardinal.aleph0 ≤ μ := le_max_left _ _
  have hτReg : τ.IsRegular := Cardinal.isRegular_succ (le_trans hμ₀ (Cardinal.cantor μ).le)
  have hκ₀τ : κ₀ ≤ τ :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
      (le_trans (Cardinal.cantor μ).le (Order.le_succ _))
  have hκμ : κ ≤ μ := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hκτ : κ < τ := lt_of_le_of_lt (le_trans hκμ (Cardinal.cantor μ).le) (Order.lt_succ _)
  have hτ₀ : Cardinal.aleph0 < τ :=
    lt_of_le_of_lt (le_trans hμ₀ (Cardinal.cantor μ).le) (Order.lt_succ _)
  have hSharp : HasSharpCardinalBound κ τ := hasSharpCardinalBound_succ_two_pow hκμ hμ₀
  have hσBτ : σB ≤ τ :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
      (le_trans (Cardinal.cantor μ).le (Order.le_succ _))
  have hBτ : IsKappaSmall B τ := lt_of_lt_of_le hBsmall (Cardinal.lift_le.2 hσBτ)
  exact ⟨κ, τ, hCol.isRegular, hτReg, hκ₀τ, hκτ, hτ₀, hAcc,
    hAcc.of_hasSharpCardinalBound hτReg hSharp,
    isPullbackClosedCompactObjects_of_sharp hCol hτReg hτ₀ hSharp hBτ f hf hComp hGen⟩

/-! ### Section 2: Small coproduct stability of `S_τ` -/

/-- Two Cartesian edges over the same base edge with the same target have isomorphic sources in
the homotopy category. -/
private theorem nonempty_iso_source_of_two_cartesianEdges {E S : SSet.{u + 1}}
    [E.Quasicategory] [S.Quasicategory] {p : E ⟶ S} [InnerFibration p]
    {e₁ e₂ : (Δ[1] : SSet.{u + 1}) ⟶ E}
    (h₁ : IsCartesianEdge p e₁) (h₂ : IsCartesianEdge p e₂)
    (hTgt : stdSimplex.δ (0 : Fin 2) ≫ e₁ = stdSimplex.δ (0 : Fin 2) ≫ e₂)
    (hBase : e₁ ≫ p = e₂ ≫ p) :
    Nonempty (HomotopyCategory.mk (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e₁)) ≅
      HomotopyCategory.mk (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e₂))) := by
  obtain ⟨t, ht₀, ht₁, htp⟩ := exists_triangle_of_isCartesianEdge p h₂ hTgt.symm hBase.symm
  have hLast : IsCartesianEdge p (stdSimplex.δ (0 : Fin 3) ≫ t) := ht₀.symm ▸ h₂
  have hLong : IsCartesianEdge p (stdSimplex.δ (1 : Fin 3) ≫ t) := ht₁.symm ▸ h₁
  have hFirst : IsCartesianEdge p (stdSimplex.δ (2 : Fin 3) ≫ t) :=
    (isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last p t hLast).2 hLong
  let f := Edge.mk' (SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ t))
  have hinv : Nonempty f.InvStruct := by
    refine LeanFormalizations.Quasicategories.invStruct_of_cartesian_of_map p f ?_ ?_
    · rw [← isCartesianEdge_iff_shared]
      simpa only [f, Edge.mk'_edge, Equiv.symm_apply_apply] using hFirst
    · refine ⟨(Edge.InvStruct.invStructId
        (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e₁ ≫ p))).ofEq ?_⟩
      rw [Edge.id_edge, Edge.map_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_comp, Category.assoc,
        htp, ← Category.assoc (stdSimplex.δ (2 : Fin 3)), stdSimplex_δ_two_comp_σ_zero,
        Category.assoc, stdSimplex.yonedaEquiv_σ_comp]
  have hfIso : IsIso (HomotopyCategory.homMk f) :=
    (isIso_homMk_iff_nonempty_invStruct f).2 hinv
  have hSrcEq : E.δ (1 : Fin 2) (SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ t)) =
      SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e₁) := by
    have hδ : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
        (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[2]) := by
      change stdSimplex.map (SimplexCategory.δ 1) ≫ stdSimplex.map (SimplexCategory.δ 2) =
        stdSimplex.map (SimplexCategory.δ 1) ≫ stdSimplex.map (SimplexCategory.δ 1)
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg stdSimplex.map (by ext i; fin_cases i; rfl)
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hδ, Category.assoc, ht₁]
  have hTgtEq : E.δ (0 : Fin 2) (SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ t)) =
      SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e₂) := by
    have hδ : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
        (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[2]) := by
      change stdSimplex.map (SimplexCategory.δ 0) ≫ stdSimplex.map (SimplexCategory.δ 2) =
        stdSimplex.map (SimplexCategory.δ 1) ≫ stdSimplex.map (SimplexCategory.δ 0)
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg stdSimplex.map (by ext i; fin_cases i; rfl)
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hδ, Category.assoc, ht₀]
  exact ⟨eqToIso (congrArg HomotopyCategory.mk hSrcEq.symm) ≪≫
    asIso (HomotopyCategory.homMk f) ≪≫ eqToIso (congrArg HomotopyCategory.mk hTgtEq)⟩

/-- Generic lifting of a `coherentIso`-cylinder along a monomorphism `j : A ⟶ B` and a
categorical fibration `p : E ⟶ S`. -/
private theorem exists_coherentCylinder_lift_over {A B E S : SSet.{u + 1}}
    (j : A ⟶ B) [Mono j] (p : E ⟶ S) (hp : SSet.categoricalFibrations p)
    (top0 : B ⟶ E) (sideA : A ⊗ SSet.coherentIso.{u + 1} ⟶ E)
    (hCompat0 : j ≫ top0 =
      CartesianMonoidalCategory.lift (𝟙 A) (SSet.const SSet.coherentIso.x₀) ≫ sideA)
    (base : B ⊗ SSet.coherentIso.{u + 1} ⟶ S)
    (hBase0 : CartesianMonoidalCategory.lift (𝟙 B) (SSet.const SSet.coherentIso.x₀) ≫ base =
      top0 ≫ p)
    (hBaseA : (j ▷ SSet.coherentIso.{u + 1}) ≫ base = sideA ≫ p) :
    ∃ L : B ⊗ SSet.coherentIso.{u + 1} ⟶ E,
      CartesianMonoidalCategory.lift (𝟙 B) (SSet.const SSet.coherentIso.x₀) ≫ L = top0 ∧
      (j ▷ SSet.coherentIso.{u + 1}) ≫ L = sideA ∧
      L ≫ p = base := by
  let sq := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) j
    SSet.coherentIso.sourceInclusion.{u + 1}
  have hAnod : categoricalAnodyneExtensions sq.ι :=
    categoricalAnodyneExtensions_coherentSource_pushoutProduct sq
  let topMap : B ⊗ (Δ[0] : SSet.{u + 1}) ⟶ E := CartesianMonoidalCategory.fst _ _ ≫ top0
  have hCompat : (j ▷ (Δ[0] : SSet.{u + 1})) ≫ topMap =
      (A ◁ SSet.coherentIso.sourceInclusion.{u + 1}) ≫ sideA := by
    dsimp only [topMap]
    rw [CartesianMonoidalCategory.whiskerRight_fst_assoc, hCompat0]
    have hEq : CartesianMonoidalCategory.fst A (Δ[0] : SSet.{u + 1}) ≫
        CartesianMonoidalCategory.lift (𝟙 A) (SSet.const SSet.coherentIso.x₀) =
        A ◁ SSet.coherentIso.sourceInclusion.{u + 1} := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp [SSet.coherentIso.sourceInclusion_eq_const, SSet.comp_const]
    rw [← hEq, Category.assoc]
  let descMap : sq.pt ⟶ E := sq.isPushout.desc topMap sideA hCompat
  have hInl : sq.inl ≫ sq.ι = B ◁ SSet.coherentIso.sourceInclusion.{u + 1} := sq.inl_ι
  have hInr : sq.inr ≫ sq.ι = j ▷ SSet.coherentIso.{u + 1} := sq.inr_ι
  have hSqComm : descMap ≫ p = sq.ι ≫ base := by
    apply sq.isPushout.hom_ext
    · rw [sq.isPushout.inl_desc_assoc, ← Category.assoc, hInl]
      have hEq : B ◁ SSet.coherentIso.sourceInclusion.{u + 1} =
          CartesianMonoidalCategory.fst B (Δ[0] : SSet.{u + 1}) ≫
            CartesianMonoidalCategory.lift (𝟙 B) (SSet.const SSet.coherentIso.x₀) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · simp [SSet.coherentIso.sourceInclusion_eq_const, SSet.comp_const]
      rw [hEq, Category.assoc]
      exact (congrArg (CartesianMonoidalCategory.fst B (Δ[0] : SSet.{u + 1}) ≫ ·) hBase0).symm
    · rw [sq.isPushout.inr_desc_assoc, ← Category.assoc, hInr, hBaseA]
  have hLiftProp : HasLiftingProperty sq.ι p := hp sq.ι hAnod
  obtain ⟨l⟩ := (hLiftProp.sq_hasLift ⟨hSqComm⟩).exists_lift
  refine ⟨l.l, ?_, ?_, l.fac_right⟩
  · have h0 : CartesianMonoidalCategory.lift (𝟙 B) (SSet.const SSet.coherentIso.x₀) =
        CartesianMonoidalCategory.lift (𝟙 B) (stdSimplex.isTerminalObj₀.from B) ≫
          (B ◁ SSet.coherentIso.sourceInclusion.{u + 1}) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp [SSet.coherentIso.sourceInclusion_eq_const, SSet.comp_const]
    have hL : (B ◁ SSet.coherentIso.sourceInclusion.{u + 1}) ≫ l.l = topMap := by
      rw [← hInl, Category.assoc, l.fac_left]
      exact sq.isPushout.inl_desc topMap sideA hCompat
    rw [h0, Category.assoc, hL]
    simp [topMap]
  · rw [← hInr, Category.assoc, l.fac_left]
    exact sq.isPushout.inr_desc topMap sideA hCompat

/-- Lifting a `coherentIso`-homotopy in the base along a categorical fibration `p : E ⟶ S`. -/
private theorem exists_coherentCylinder_lift_total {B E S : SSet.{u + 1}}
    (p : E ⟶ S) (hp : SSet.categoricalFibrations p)
    (top0 : B ⟶ E) (base : B ⊗ SSet.coherentIso.{u + 1} ⟶ S)
    (hBase0 : CartesianMonoidalCategory.lift (𝟙 B) (SSet.const SSet.coherentIso.x₀) ≫ base =
      top0 ≫ p) :
    ∃ L : B ⊗ SSet.coherentIso.{u + 1} ⟶ E,
      CartesianMonoidalCategory.lift (𝟙 B) (SSet.const SSet.coherentIso.x₀) ≫ L = top0 ∧
      L ≫ p = base := by
  let A : SSet.{u + 1} := (⊥ : B.Subcomplex).toSSet
  let j : A ⟶ B := (⊥ : B.Subcomplex).ι
  have hInitA : Limits.IsInitial A := Subcomplex.isInitialBot
  have hInitProd : Limits.IsInitial (A ⊗ SSet.coherentIso.{u + 1}) := by
    refine Limits.IsInitial.ofUniqueHom (fun Y ↦ ?_) (fun Y m ↦ ?_)
    · exact { app d := TypeCat.ofHom fun x ↦ False.elim x.1.property
              naturality _ _ _ := by ext x; exact False.elim x.1.property }
    · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
      exact False.elim x.1.property
  obtain ⟨L, hL0, _, hLp⟩ := exists_coherentCylinder_lift_over j p hp top0 (hInitProd.to E)
    (hInitA.hom_ext _ _) base hBase0 (hInitProd.hom_ext _ _)
  exact ⟨L, hL0, hLp⟩

private theorem small_smallSubcomplex_local (L : SSet.{u + 1}) [FunctorToTypes.Small.{u} L]
    (τ : Cardinal.{u}) : Small.{u} (SmallSubcomplex L τ) := by
  have hSmallSub : Small.{u} L.Subcomplex := by
    let : ∀ n : ℕ, Small.{u} (Set (L _⦋n⦌)) := fun n ↦ by
      let : Small.{u} (L _⦋n⦌) := inferInstance
      exact small_of_injective (f := fun s : Set (L _⦋n⦌) ↦ (equivShrink.{u} (L _⦋n⦌)) '' s)
        (Set.image_injective.2 (equivShrink.{u} (L _⦋n⦌)).injective)
    refine small_of_injective (f := fun (A : L.Subcomplex) (n : ℕ) ↦ A.obj (op ⦋n⦌)) ?_
    intro A B h
    apply CategoryTheory.Subfunctor.ext
    funext ⟨d⟩
    induction d using SimplexCategory.rec with
    | _ n => exact congrFun h n
  exact small_of_injective (f := Subtype.val) Subtype.val_injective

private theorem small_nerve_smallSubcomplex_local (L : SSet.{u + 1}) [FunctorToTypes.Small.{u} L]
    (τ : Cardinal.{u}) : FunctorToTypes.Small.{u} (nerve (SmallSubcomplex L τ)) := by
  let : Small.{u} (SmallSubcomplex L τ) := small_smallSubcomplex_local L τ
  rintro ⟨d⟩
  induction d using SimplexCategory.rec with
  | _ n =>
    change Small.{u} (ComposableArrows (SmallSubcomplex L τ) n)
    refine small_of_injective
      (f := fun (x : ComposableArrows (SmallSubcomplex L τ) n) (i : Fin (n + 1)) ↦ x.obj i) ?_
    intro x y h
    exact ComposableArrows.ext (fun i ↦ congrFun h i) (fun _ _ ↦ Subsingleton.elim _ _)

private theorem trivialKanFibrations_surjective_zero_local {X Y : SSet.{u + 1}} {f : X ⟶ Y}
    (hf : trivialKanFibrations f) (y : Y _⦋0⦌) :
    ∃ x : X _⦋0⦌, f.app (op ⦋0⦌) x = y := by
  have h : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp f := by rwa [SSet.rlp_monomorphisms]
  obtain ⟨s, _, hs, _⟩ := SSet.exists_coherentSection_of_rlp_monomorphisms h
  exact ⟨s.app (op ⦋0⦌) y, congrArg (fun g : Y ⟶ Y ↦ g.app (op ⦋0⦌) y) hs⟩

/-- Evaluating the source or target of `arrowVertexEquiv X v` agrees with `arrowEndpoint X i`. -/
private theorem arrowVertexEquiv_app_zero {X : SSet.{u + 1}}
    (v : ((ihom (Δ[1] : SSet.{u + 1})).obj X) _⦋0⦌) (i : Fin 2) :
    (arrowVertexEquiv X v).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) =
      (arrowEndpoint X i).app (op ⦋0⦌) v := by
  have hEdge : SSet.yonedaEquiv (arrowVertexEquiv X v) = (arrowVertexEdge v).edge :=
    (arrowVertexEdge_edge_eq v).symm
  have hEv : (arrowVertexEquiv X v).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) =
      SSet.yonedaEquiv (stdSimplex.δ i.rev ≫ arrowVertexEquiv X v) := by
    rw [SSet.yonedaEquiv_comp]
    congr 1; apply stdSimplex.obj₀Equiv.injective; fin_cases i <;> rfl
  rw [hEv, stdSimplex.yonedaEquiv_δ_comp, hEdge]
  fin_cases i
  · exact (arrowVertexEdge v).src_eq
  · exact (arrowVertexEdge v).tgt_eq

/-- Pullback square `P` associated to a Cartesian edge `e : Δ[1] ⟶ Fun(Δ[1], X)`. -/
private def cartesianEdgeSquare {X : SSet.{u + 1}}
    (e : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X) :
    (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X :=
  (β_ (Δ[1] : SSet.{u + 1}) Δ[1]).hom ≫ uncurry e

private theorem uncurry_horizontalArrowDiagram_eq_local {X : SSet.{u + 1}}
    (P : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X) :
    uncurry (horizontalArrowDiagram P) = (β_ (Δ[1] : SSet.{u + 1}) Δ[1]).hom ≫ P := by
  rw [← cancel_epi (β_ (Δ[1] : SSet.{u + 1}) Δ[1]).hom, uncurry_horizontalArrowDiagram,
    SymmetricCategory.symmetry_assoc]

private theorem cartesianEdgeSquare_isPullback {X : SSet.{u + 1}} [X.Quasicategory]
    {e : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (he : IsCartesianEdge (arrowEndpoint X 1) e) :
    IsPullbackSquare (cartesianEdgeSquare e) := by
  have hDiag : horizontalArrowDiagram (cartesianEdgeSquare e) = e := by
    apply uncurry_injective
    apply (cancel_epi (β_ (Δ[1] : SSet.{u + 1}) Δ[1]).hom).1
    exact uncurry_horizontalArrowDiagram (cartesianEdgeSquare e)
  rw [← isCartesianEdge_horizontalArrowDiagram_iff, hDiag]
  exact he

private theorem cartesianEdgeSquare_right {X : SSet.{u + 1}}
    (e : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X) :
    leftCylinderEndpoint 1 (Δ[1] : SSet.{u + 1}) ≫ cartesianEdgeSquare e =
      arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ e)) := by
  have hDiag : horizontalArrowDiagram (cartesianEdgeSquare e) = e := by
    apply uncurry_injective
    apply (cancel_epi (β_ (Δ[1] : SSet.{u + 1}) Δ[1]).hom).1
    exact uncurry_horizontalArrowDiagram (cartesianEdgeSquare e)
  have h1 : arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫
      horizontalArrowDiagram (cartesianEdgeSquare e))) =
      leftCylinderEndpoint 1 (Δ[1] : SSet.{u + 1}) ≫ cartesianEdgeSquare e := by
    rw [arrowClassEdge_eq, uncurry_horizontalArrowDiagram_eq_local, ← Category.assoc]
    rfl
  rw [hDiag] at h1
  exact h1.symm

private theorem cartesianEdgeSquare_left {X : SSet.{u + 1}}
    (e : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X) :
    leftCylinderEndpoint 0 (Δ[1] : SSet.{u + 1}) ≫ cartesianEdgeSquare e =
      arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e)) := by
  have hDiag : horizontalArrowDiagram (cartesianEdgeSquare e) = e := by
    apply uncurry_injective
    apply (cancel_epi (β_ (Δ[1] : SSet.{u + 1}) Δ[1]).hom).1
    exact uncurry_horizontalArrowDiagram (cartesianEdgeSquare e)
  have h1 : arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫
      horizontalArrowDiagram (cartesianEdgeSquare e))) =
      leftCylinderEndpoint 0 (Δ[1] : SSet.{u + 1}) ≫ cartesianEdgeSquare e := by
    rw [arrowClassEdge_eq, uncurry_horizontalArrowDiagram_eq_local, ← Category.assoc]
    rfl
  rw [hDiag] at h1
  exact h1.symm

private theorem cartesianEdgeSquare_bottom {X : SSet.{u + 1}}
    (e : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X) :
    SSet.ι₁ ≫ cartesianEdgeSquare e = e ≫ arrowEndpoint X 1 := by
  dsimp only [cartesianEdgeSquare]
  rw [← Category.assoc, ι₁_braiding_eq_leftCylinderEndpoint]
  have h := LeanFormalizations.Quasicategories.curry_arrowEndpoint (1 : Fin 2) (uncurry e)
  rw [curry_uncurry] at h
  exact h.symm

private theorem rightConeLeg_δ_one {K : SSet.{u + 1}} (k : K _⦋0⦌) :
    stdSimplex.δ (1 : Fin 2) ≫ rightConeLeg k =
      SSet.const k ≫ simplicialRightConeDiagram.app K := by
  dsimp only [rightConeLeg]
  rw [← Category.assoc]
  have h1 : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
      simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[0] := by
    apply (Iso.comp_inv_eq _).2
    have hδ : stdSimplex.δ (1 : Fin 2) =
        stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌) :=
      congrArg stdSimplex.map (by ext i; fin_cases i; rfl)
    exact hδ.trans (simplicialJoinStdIso_inl 0 0).symm
  rw [h1, simplicialJoinInl_naturality]
  rfl

private theorem rightConeLeg_δ_zero {K : SSet.{u + 1}} (k : K _⦋0⦌) :
    stdSimplex.δ (0 : Fin 2) ≫ rightConeLeg k = simplicialRightConePoint.app K := by
  dsimp only [rightConeLeg]
  rw [← Category.assoc]
  have h1 : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
      simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[0] := by
    apply (Iso.comp_inv_eq _).2
    have hδ : stdSimplex.δ (0 : Fin 2) =
        stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) :=
      congrArg stdSimplex.map (by ext i; fin_cases i; rfl)
    exact hδ.trans (simplicialJoinStdIso_inr 0 0).symm
  rw [h1, simplicialJoinInr_naturality, Category.id_comp]
  rfl

private theorem isKappaCompactObject_source_of_rel {X : SSet.{u + 1}} [X.Quasicategory]
    {τ : Cardinal.{u}} {f : (Δ[1] : SSet.{u + 1}) ⟶ X}
    (hf : IsRelativelyKappaCompact.{u + 1, u, u} τ f)
    (ht : IsKappaCompactObject.{u + 1, u, u} τ (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) :
    IsKappaCompactObject.{u + 1, u, u} τ (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) := by
  let e : X.Edge (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
      (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) :=
    Edge.mk (SSet.yonedaEquiv f)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, SSet.const_comp,
        SSet.yonedaEquiv_const])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, SSet.const_comp,
        SSet.yonedaEquiv_const])
  have hf' : SSet.yonedaEquiv.symm e.edge = f := Equiv.symm_apply_apply SSet.yonedaEquiv f
  exact IsRelativelyKappaCompact.isKappaCompactObject_source (hf'.symm ▸ hf) ht

private theorem simplicialRightConePoint_naturality {A B : SSet.{u + 1}} (f : A ⟶ B) :
    simplicialRightConePoint.app A ≫ simplicialRightConeFunctor.map f =
      simplicialRightConePoint.app B :=
  (simplicialJoinInr_naturality f (𝟙 (Δ[0] : SSet.{u + 1}))).trans (Category.id_comp _)

private def evalZeroIso (X : SSet.{u + 1}) : (ihom (Δ[0] : SSet.{u + 1})).obj X ≅ X where
  hom := LeanFormalizations.Quasicategories.PointwiseIsomorphisms.evaluation
    (Δ[0] : SSet.{u + 1}) X (stdSimplex.obj₀Equiv.symm 0)
  inv := curry (CartesianMonoidalCategory.snd (Δ[0] : SSet.{u + 1}) X)
  hom_inv_id := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry]
    have hId : uncurry (𝟙 ((ihom (Δ[0] : SSet.{u + 1})).obj X)) =
        (ihom.ev (Δ[0] : SSet.{u + 1})).app X := by
      rw [uncurry_eq, MonoidalCategory.whiskerLeft_id, Category.id_comp]
    rw [hId]
    unfold LeanFormalizations.Quasicategories.PointwiseIsomorphisms.evaluation
    rw [CartesianMonoidalCategory.whiskerLeft_snd]
    have hLift : CartesianMonoidalCategory.snd (Δ[0] : SSet.{u + 1}) _ ≫
        CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm 0))
          (𝟙 ((ihom (Δ[0] : SSet.{u + 1})).obj X)) = 𝟙 _ := by
      apply CartesianMonoidalCategory.hom_ext
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp
    rw [← Category.assoc, hLift, Category.id_comp]
  inv_hom_id := by
    unfold LeanFormalizations.Quasicategories.PointwiseIsomorphisms.evaluation
    have h1 : curry (CartesianMonoidalCategory.snd (Δ[0] : SSet.{u + 1}) X) ≫
        CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm 0))
          (𝟙 ((ihom (Δ[0] : SSet.{u + 1})).obj X)) =
        CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 X) ≫
          ((Δ[0] : SSet.{u + 1}) ◁ curry (CartesianMonoidalCategory.snd (Δ[0] : SSet.{u + 1}) X)) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    rw [← Category.assoc, h1, Category.assoc, ← uncurry_eq, uncurry_curry]
    exact CartesianMonoidalCategory.lift_snd _ _

set_option backward.isDefEq.respectTransparency false in
/-- Every isomorphism `mk x ≅ mk y` in `X.HomotopyCategory` is witnessed by a map
`coherentIso ⟶ X` sending `x₀ ↦ x` and `x₁ ↦ y`. -/
private theorem exists_coherentIso_of_iso {X : SSet.{u + 1}} [X.Quasicategory]
    {x y : X _⦋0⦌} (e : HomotopyCategory.mk x ≅ HomotopyCategory.mk y) :
    ∃ H : SSet.coherentIso.{u + 1} ⟶ X,
      (SSet.const SSet.coherentIso.x₀ : (Δ[0] : SSet.{u + 1}) ⟶ SSet.coherentIso.{u + 1}) ≫ H =
        SSet.const x ∧
      (SSet.const SSet.coherentIso.x₁ : (Δ[0] : SSet.{u + 1}) ⟶ SSet.coherentIso.{u + 1}) ≫ H =
        SSet.const y := by
  have hHom : AreHomotopic (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X) (SSet.const y) := by
    rw [areHomotopic_iff_functionSpaceIsoClass_eq]
    apply Quotient.sound
    let ev0 := (evalZeroIso X).hom
    have hev : SimplicialMap.IsCategoricalEquivalence ev0 :=
      SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
        (categoricalEquivalences.of_isIso (evalZeroIso X).hom)
    let : (SSet.mapHomotopyCategory ev0).IsEquivalence := hev.isEquivalence_mapHomotopyCategory
    have hEval (z : X _⦋0⦌) :
        (SSet.mapHomotopyCategory ev0).obj
          (HomotopyCategory.mk (SSet.functionSpaceVertexEquiv (Δ[0] : SSet.{u + 1}) X
            (SSet.const z))) = HomotopyCategory.mk z :=
      congrArg HomotopyCategory.mk ((evaluation_point_vertex (SSet.const z)).trans
        (SSet.yonedaEquiv_const z))
    exact ⟨(SSet.mapHomotopyCategory ev0).preimageIso
      (eqToIso (hEval x) ≪≫ e ≪≫ eqToIso (hEval y).symm)⟩
  obtain ⟨H0, hH0, hH1⟩ :=
    LeanFormalizations.Quasicategories.exists_coherentCylinder_of_functionSpaceIsoClass_eq
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hHom)
  refine ⟨CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ H0, ?_, ?_⟩
  · rw [← Category.assoc]
    have h0 : (SSet.const SSet.coherentIso.x₀ : (Δ[0] : SSet.{u + 1}) ⟶ SSet.coherentIso.{u + 1}) ≫
        CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from SSet.coherentIso.{u + 1})
          (𝟙 _) =
        CartesianMonoidalCategory.lift (𝟙 (Δ[0] : SSet.{u + 1})) (SSet.const SSet.coherentIso.x₀) := by
      apply CartesianMonoidalCategory.hom_ext
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp
    rw [h0, hH0]
  · rw [← Category.assoc]
    have h1 : (SSet.const SSet.coherentIso.x₁ : (Δ[0] : SSet.{u + 1}) ⟶ SSet.coherentIso.{u + 1}) ≫
        CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from SSet.coherentIso.{u + 1})
          (𝟙 _) =
        CartesianMonoidalCategory.lift (𝟙 (Δ[0] : SSet.{u + 1})) (SSet.const SSet.coherentIso.x₁) := by
      apply CartesianMonoidalCategory.hom_ext
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp
    rw [h1, hH1]

private def coproductDegreeIso {I : Type (u + 1)} (K : I → SSet.{u + 1}) (d : SimplexCategoryᵒᵖ) :
    (∐ K).obj d ≅ (Σ i : I, (K i).obj d) :=
  (PreservesCoproduct.iso ((evaluation SimplexCategoryᵒᵖ (Type (u + 1))).obj d) K) ≪≫
    Types.coproductIso.{u + 1, u + 1} _

private theorem coproductDegreeIso_ι {I : Type (u + 1)} (K : I → SSet.{u + 1})
    (d : SimplexCategoryᵒᵖ) (i : I) (a : (K i).obj d) :
    (coproductDegreeIso K d).hom ((Sigma.ι K i).app d a) = ⟨i, a⟩ := by
  let F := (evaluation SimplexCategoryᵒᵖ (Type (u + 1))).obj d
  have h : F.map (Sigma.ι K i) ≫ (PreservesCoproduct.iso F K).hom =
      Sigma.ι (fun j ↦ F.obj (K j)) i := by
    rw [← cancel_mono (PreservesCoproduct.iso F K).inv, Category.assoc,
      Iso.hom_inv_id, Category.comp_id, PreservesCoproduct.inv_hom]
    simp
  change ((F.map (Sigma.ι K i) ≫ (PreservesCoproduct.iso F K).hom ≫
    (Types.coproductIso.{u + 1, u + 1} _).hom) a) = _
  rw [← Category.assoc, h, Types.coproductIso_ι_comp_hom]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Helper: decompose a `u`-small colimit cone `q : L▷ ⟶ X` over the `τ`-filtered poset
`SmallSubcomplex L τ`. -/
private theorem exists_smallSubcomplexCone_of_colimit
    {X L : SSet.{u + 1}} [X.Quasicategory] [FunctorToTypes.Small.{u} L]
    (hColim : PresheafUniversalProperty.AdmitsSmallColimits.{u} X)
    {τ : Cardinal.{u}} (hτ : τ.IsRegular)
    (q : simplicialRightCone L ⟶ X) (hq : IsColimitDiagram q) :
    let F := DiagramDecomposition.subcomplexDiagram (smallSubcomplexFamily L τ)
    ∃ (r : DiagramDecomposition.decompositionSSet F ⟶ X)
      (qDecomp : simplicialRightCone (DiagramDecomposition.decompositionSSet F) ⟶ X),
      DiagramDecomposition.prefixInclusion F ≫ r = simplicialRightConeDiagram.app L ≫ q ∧
      simplicialRightConeDiagram.app (DiagramDecomposition.decompositionSSet F) ≫ qDecomp = r ∧
      (∀ A : SmallSubcomplex L τ, IsColimitDiagram (DiagramDecomposition.coneMap F A ≫ r)) ∧
      simplicialRightConeFunctor.map (DiagramDecomposition.prefixInclusion F) ≫ qDecomp = q ∧
      IsColimitDiagram (simplicialRightConeFunctor.map (DiagramDecomposition.nerveInclusion F) ≫ qDecomp) := by
  dsimp only
  let p : L ⟶ X := simplicialRightConeDiagram.app L ≫ q
  let P := SmallSubcomplex L τ
  let F := DiagramDecomposition.subcomplexDiagram (smallSubcomplexFamily L τ)
  have hStageSmall (A : P) : FunctorToTypes.Small.{u} (F.obj A).left := fun d ↦
    small_of_injective (β := L.obj d) (f := Subtype.val) Subtype.val_injective
  have hStageEx (A : P) : ∃ c : simplicialRightCone (F.obj A).left ⟶ X,
      simplicialRightConeDiagram.app (F.obj A).left ≫ c = (F.obj A).hom ≫ p ∧ IsColimitDiagram c :=
    @hColim (F.obj A).left (hStageSmall A) ((F.obj A).hom ≫ p)
  choose stage hstageBase hstageColim using hStageEx
  obtain ⟨r, hrPrefix, hrCones⟩ :=
    DiagramDecomposition.exists_decomposition_extension F p stage hstageBase hstageColim
  have hStageColim (A : P) : IsColimitDiagram (DiagramDecomposition.coneMap F A ≫ r) :=
    hrCones A ▸ hstageColim A
  obtain ⟨hnd, hdeg⟩ := smallSubcomplexFamily_simplexLiftConditions L hτ
  have hRightAnod : IsRightAnodyne (DiagramDecomposition.nerveInclusion F) :=
    DiagramDecomposition.isRightAnodyne_nerveInclusion F hnd hdeg
  obtain ⟨hPrefTriv, _⟩ := DiagramDecomposition.trivialKanFibrations_colimitComparison
    F p r hrPrefix hStageColim hRightAnod
  let cP : (simplicialUndercategory p) _⦋0⦌ := (simplicialUndercategoryVertexEquiv p).symm ⟨q, rfl⟩
  have hcPInit : SimplicialMap.IsHInitial cP :=
    (isInfinityColimit_iff_isHInitial p cP).1
      ((isInfinityColimit_iff_isColimitDiagram p cP).2 (by simpa only [cP, Equiv.apply_symm_apply]))
  obtain ⟨cR, hcR⟩ := trivialKanFibrations_surjective_zero_local hPrefTriv cP
  have hCompIff := DiagramDecomposition.isHInitial_colimitComparison_iff
    F p r hrPrefix hStageColim hRightAnod cR
  have hcRInit : SimplicialMap.IsHInitial cR := hCompIff.1.2 (hcR.symm ▸ hcPInit)
  let cNVert := (DiagramDecomposition.nerveUndercategoryRestriction F r).app (op ⦋0⦌) cR
  have hcNInit : SimplicialMap.IsHInitial cNVert := hCompIff.2.1 hcRInit
  let qDecomp : simplicialRightCone (DiagramDecomposition.decompositionSSet F) ⟶ X :=
    (simplicialUndercategoryVertexEquiv r cR).val
  have hqDecomp_prefix : simplicialRightConeFunctor.map (DiagramDecomposition.prefixInclusion F) ≫
      qDecomp = q := by
    have h1 := congrArg (fun v ↦ (simplicialUndercategoryVertexEquiv p v).val) hcR
    rw [DiagramDecomposition.prefixUndercategoryRestriction,
      simplicialUndercategoryVertexEquiv_change, Category.comp_id] at h1
    dsimp only [cP] at h1
    rw [Equiv.apply_symm_apply] at h1
    exact h1
  have hcNColim : IsColimitDiagram
      (simplicialRightConeFunctor.map (DiagramDecomposition.nerveInclusion F) ≫ qDecomp) := by
    have h1 : (simplicialUndercategoryVertexEquiv (DiagramDecomposition.nerveInclusion F ≫ r)
        cNVert).val =
        simplicialRightConeFunctor.map (DiagramDecomposition.nerveInclusion F) ≫ qDecomp := by
      dsimp only [cNVert]
      rw [DiagramDecomposition.nerveUndercategoryRestriction,
        simplicialUndercategoryVertexEquiv_change, Category.comp_id]; rfl
    rw [← h1]
    exact (isInfinityColimit_iff_isColimitDiagram _ cNVert).1
      ((isInfinityColimit_iff_isHInitial _ cNVert).2 hcNInit)
  exact ⟨r, qDecomp, hrPrefix, (simplicialUndercategoryVertexEquiv r cR).property,
    hStageColim, hqDecomp_prefix, hcNColim⟩

set_option backward.isDefEq.respectTransparency false in
private theorem colimitConeApex_comp_local {K A B : SSet.{u + 1}}
    (c : simplicialRightCone K ⟶ A) (g : A ⟶ B) :
    colimitConeApex (c ≫ g) = g.app (op ⦋0⦌) (colimitConeApex c) := by
  change SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c ≫ g) =
    g.app (op ⦋0⦌) (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c))
  rw [← Category.assoc, SSet.yonedaEquiv_comp]

set_option backward.isDefEq.respectTransparency false in
/-- Helper: once the small-subcomplex decomposition cone `qDecomp` and its Cartesian pullback `Γ`
are supplied as opaque parameters, apply HTT Lemma 6.1.6.5 and HTT Corollary 5.3.4.15 to deduce
relative `τ`-compactness of the apex arrow. -/
private theorem isRelativelyKappaCompact_of_decompositionCone
    {X L : SSet.{u + 1}} [X.Quasicategory] [FunctorToTypes.Small.{u} L]
    (hColim : PresheafUniversalProperty.AdmitsSmallColimits.{u} X)
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X)
    {τ : Cardinal.{u}} (hτ : τ.IsRegular)
    (hPull : IsPullbackClosedCompactObjects X τ)
    (β : simplicialRightCone L ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X)
    (hβCart : IsCartesianTransformation β)
    (hBaseRel : ∀ l : L _⦋0⦌, IsRelativelyKappaCompact.{u + 1, u, u} τ
      (arrowVertexEquiv X ((simplicialRightConeDiagram.app L ≫ β).app (op ⦋0⦌) l)))
    (hBaseTgt : ∀ l : L _⦋0⦌, IsKappaCompactObject.{u + 1, u, u} τ
      ((simplicialRightConeDiagram.app L ≫ β ≫ arrowEndpoint X 1).app (op ⦋0⦌) l))
    (r : DiagramDecomposition.decompositionSSet
      (DiagramDecomposition.subcomplexDiagram (smallSubcomplexFamily L τ)) ⟶ X)
    (qDecomp : simplicialRightCone (DiagramDecomposition.decompositionSSet
      (DiagramDecomposition.subcomplexDiagram (smallSubcomplexFamily L τ))) ⟶ X)
    (hqDecomp_base : simplicialRightConeDiagram.app _ ≫ qDecomp = r)
    (hStageColim : ∀ A : SmallSubcomplex L τ,
      IsColimitDiagram (DiagramDecomposition.coneMap
        (DiagramDecomposition.subcomplexDiagram (smallSubcomplexFamily L τ)) A ≫ r))
    (hqDecomp_prefix : simplicialRightConeFunctor.map
      (DiagramDecomposition.prefixInclusion
        (DiagramDecomposition.subcomplexDiagram (smallSubcomplexFamily L τ))) ≫ qDecomp =
      β ≫ arrowEndpoint X 1)
    (hcNColim : IsColimitDiagram (simplicialRightConeFunctor.map
      (DiagramDecomposition.nerveInclusion
        (DiagramDecomposition.subcomplexDiagram (smallSubcomplexFamily L τ))) ≫ qDecomp))
    (Γ : simplicialRightCone (DiagramDecomposition.decompositionSSet
      (DiagramDecomposition.subcomplexDiagram (smallSubcomplexFamily L τ))) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X)
    (hΓCart : IsCartesianTransformation Γ)
    (hΓTgt : Γ ≫ arrowEndpoint X 1 = qDecomp)
    (hΓApex : simplicialRightConePoint.app _ ≫ Γ = simplicialRightConePoint.app L ≫ β) :
    IsRelativelyKappaCompact.{u + 1, u, u} τ
      (arrowVertexEquiv X (β.app (op ⦋0⦌) (simplicialRightConeVertex L))) := by
  let P := SmallSubcomplex L τ
  let F := DiagramDecomposition.subcomplexDiagram (smallSubcomplexFamily L τ)
  let : FunctorToTypes.Small.{u} (nerve P) := small_nerve_smallSubcomplex_local L τ
  have hFiltP : IsKappaFiltered (nerve P) τ := SmallSubcomplex.isKappaFiltered_nerve hτ
  have hStageSmall (A : P) : FunctorToTypes.Small.{u} (F.obj A).left := fun d ↦
    small_of_injective (β := L.obj d) (f := Subtype.val) Subtype.val_injective
  let cN : simplicialRightCone (nerve P) ⟶ X :=
    simplicialRightConeFunctor.map (DiagramDecomposition.nerveInclusion F) ≫ qDecomp
  let fPt : (Δ[0] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X :=
    simplicialRightConePoint.app L ≫ β
  let f : (Δ[1] : SSet.{u + 1}) ⟶ X :=
    arrowVertexEquiv X (β.app (op ⦋0⦌) (simplicialRightConeVertex L))
  have hfEq : arrowVertexEquiv X (SSet.yonedaEquiv fPt) = f := by
    dsimp only [fPt, f]; rw [SSet.yonedaEquiv_comp]; rfl
  have hqDecomp_apex : simplicialRightConePoint.app (DiagramDecomposition.decompositionSSet F) ≫
      qDecomp = simplicialRightConePoint.app L ≫ β ≫ arrowEndpoint X 1 := by
    rw [← simplicialRightConePoint_naturality (DiagramDecomposition.prefixInclusion F),
      Category.assoc, hqDecomp_prefix]
  have hcN_apex : simplicialRightConePoint.app (nerve P) ≫ cN =
      simplicialRightConePoint.app L ≫ β ≫ arrowEndpoint X 1 := by
    dsimp only [cN]
    rw [← Category.assoc, simplicialRightConePoint_naturality, hqDecomp_apex]
  have hfTgt : stdSimplex.δ (0 : Fin 2) ≫ f = simplicialRightConePoint.app (nerve P) ≫ cN := by
    rw [hcN_apex]
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, ← arrowVertexEdge_edge_eq, (arrowVertexEdge _).tgt_eq,
      SSet.yonedaEquiv_comp]
    rfl
  have hp : IsCartesianFibration (arrowEndpoint X 1) := (hUniv L).1
  have : InnerFibration (arrowEndpoint X 1) := hp.innerFibration
  let : ((ihom (Δ[1] : SSet.{u + 1})).obj X).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let γ : simplicialRightCone (nerve P) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X :=
    simplicialRightConeFunctor.map (DiagramDecomposition.nerveInclusion F) ≫ Γ
  have hγCart : IsCartesianTransformation γ :=
    hΓCart.precomp (simplicialRightConeFunctor.map (DiagramDecomposition.nerveInclusion F))
  have hγTgt : γ ≫ arrowEndpoint X 1 = cN := by dsimp only [γ, cN]; rw [Category.assoc, hΓTgt]
  have hγApex : simplicialRightConePoint.app (nerve P) ≫ γ = fPt := by
    dsimp only [γ]; rw [← Category.assoc, simplicialRightConePoint_naturality, hΓApex]
  let ΓL : simplicialRightCone L ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X :=
    simplicialRightConeFunctor.map (DiagramDecomposition.prefixInclusion F) ≫ Γ
  have hΓLCart : IsCartesianTransformation ΓL :=
    hΓCart.precomp (simplicialRightConeFunctor.map (DiagramDecomposition.prefixInclusion F))
  have hΓLTgt : ΓL ≫ arrowEndpoint X 1 = β ≫ arrowEndpoint X 1 := by
    dsimp only [ΓL]; rw [Category.assoc, hΓTgt, hqDecomp_prefix]
  have hΓLApex : simplicialRightConePoint.app L ≫ ΓL = fPt := by
    dsimp only [ΓL]; rw [← Category.assoc, simplicialRightConePoint_naturality, hΓApex]
  have hΓLSrcCompact (l : L _⦋0⦌) :
      IsKappaCompactObject.{u + 1, u, u} τ
        ((simplicialRightConeDiagram.app L ≫ ΓL ≫ arrowEndpoint X 0).app (op ⦋0⦌) l) := by
    have h1 : IsCartesianEdge (arrowEndpoint X 1) (rightConeLeg l ≫ ΓL) :=
      (isCartesianTransformation_iff_cartesianEdges ΓL).1 hΓLCart (rightConeLeg l)
    have h2 : IsCartesianEdge (arrowEndpoint X 1) (rightConeLeg l ≫ β) :=
      (isCartesianTransformation_iff_cartesianEdges β).1 hβCart (rightConeLeg l)
    have hTgtEq : stdSimplex.δ (0 : Fin 2) ≫ rightConeLeg l ≫ ΓL =
        stdSimplex.δ (0 : Fin 2) ≫ rightConeLeg l ≫ β := by
      rw [← Category.assoc, rightConeLeg_δ_zero, hΓLApex, ← Category.assoc, rightConeLeg_δ_zero]
    have hBaseEq : (rightConeLeg l ≫ ΓL) ≫ arrowEndpoint X 1 =
        (rightConeLeg l ≫ β) ≫ arrowEndpoint X 1 := by
      rw [Category.assoc, hΓLTgt, Category.assoc]
    obtain ⟨eArrow⟩ := nonempty_iso_source_of_two_cartesianEdges h1 h2 hTgtEq hBaseEq
    have hSrcIso := (mapHomotopyCategory (arrowEndpoint X 0)).mapIso eArrow
    have hSrcBeta : IsKappaCompactObject.{u + 1, u, u} τ
        ((arrowEndpoint X 0).app (op ⦋0⦌)
          (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ rightConeLeg l ≫ β))) := by
      have hv : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ rightConeLeg l ≫ β) =
          (simplicialRightConeDiagram.app L ≫ β).app (op ⦋0⦌) l := by
        rw [← Category.assoc, rightConeLeg_δ_one, Category.assoc, SSet.const_comp,
          SSet.yonedaEquiv_const]; rfl
      rw [hv, ← arrowVertexEquiv_app_zero]
      exact isKappaCompactObject_source_of_rel (hBaseRel l)
        (by rw [arrowVertexEquiv_app_zero]; exact hBaseTgt l)
    have hSrcGamma : (arrowEndpoint X 0).app (op ⦋0⦌)
        (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ rightConeLeg l ≫ ΓL)) =
        (simplicialRightConeDiagram.app L ≫ ΓL ≫ arrowEndpoint X 0).app (op ⦋0⦌) l := by
      rw [← Category.assoc, rightConeLeg_δ_one, Category.assoc, SSet.const_comp,
        SSet.yonedaEquiv_const]; rfl
    exact hSrcGamma ▸ hSrcBeta.of_iso hSrcIso.symm
  have hColτ : HasSmallKappaFilteredColimits.{u + 1, u, u} X τ :=
    ⟨inferInstance, hτ, fun {_} _ _ d ↦ hColim d⟩
  let R (k : (nerve P) _⦋0⦌) : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X :=
    cartesianEdgeSquare (rightConeLeg k ≫ γ)
  have hR (k : (nerve P) _⦋0⦌) : IsPullbackSquare (R k) :=
    cartesianEdgeSquare_isPullback
      ((isCartesianTransformation_iff_cartesianEdges γ).1 hγCart (rightConeLeg k))
  have hRight (k : (nerve P) _⦋0⦌) : leftCylinderEndpoint 1 (Δ[1] : SSet.{u + 1}) ≫ R k = f := by
    dsimp only [R]
    rw [cartesianEdgeSquare_right, ← Category.assoc, rightConeLeg_δ_zero, hγApex, hfEq]
  have hBase (k : (nerve P) _⦋0⦌) :
      SSet.ι₁ ≫ R k =
        (simplicialJoinStdIso 0 0).inv ≫ simplicialRightConeFunctor.map (SSet.const k) ≫ cN := by
    dsimp only [R]
    rw [cartesianEdgeSquare_bottom, Category.assoc, hγTgt]
    change ((simplicialJoinStdIso 0 0).inv ≫ simplicialRightConeFunctor.map (SSet.const k)) ≫ cN = _
    exact Category.assoc _ _ _
  have hCompact (k : (nerve P) _⦋0⦌) :
      IsRelativelyKappaCompact.{u + 1, u, u} τ (leftCylinderEndpoint 0 (Δ[1] : SSet.{u + 1}) ≫ R k) := by
    dsimp only [R]
    rw [cartesianEdgeSquare_left]
    let A : P := nerveEquiv k
    let δA : simplicialRightCone (F.obj A).left ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X :=
      DiagramDecomposition.coneMap F A ≫
        simplicialRightConeDiagram.app (DiagramDecomposition.decompositionSSet F) ≫ Γ
    have hδACart : IsCartesianTransformation δA :=
      hΓCart.precomp (DiagramDecomposition.coneMap F A ≫
        simplicialRightConeDiagram.app (DiagramDecomposition.decompositionSSet F))
    have hδATgt : δA ≫ arrowEndpoint X 1 = DiagramDecomposition.coneMap F A ≫ r := by
      dsimp only [δA]
      rw [Category.assoc, Category.assoc, hΓTgt, hqDecomp_base]
    have hδATgtColim : IsColimitDiagram (δA ≫ arrowEndpoint X 1) := hδATgt.symm ▸ hStageColim A
    have hδASrcColim : IsColimitDiagram (δA ≫ arrowEndpoint X 0) := by
      let : FunctorToTypes.Small.{u} (F.obj A).left := hStageSmall A
      have hColimA : ∀ d : (F.obj A).left ⟶ X, ∃ c, IsInfinityColimit d c := fun d ↦ by
        obtain ⟨c, hcb, hcc⟩ := hColim d
        exact ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨c, hcb⟩,
          by rwa [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]⟩
      exact (hasUniversalColimitsOfShape_iff_cartesianTransformation hp hColimA).1
        (hUniv (F.obj A).left) δA hδACart hδATgtColim
    have hδABase : simplicialRightConeDiagram.app (F.obj A).left ≫ δA =
        (F.obj A).hom ≫ simplicialRightConeDiagram.app L ≫ ΓL := by
      dsimp only [δA, ΓL]
      rw [← Category.assoc, DiagramDecomposition.simplicialRightConeDiagram_coneMap F A,
        Category.assoc, ← simplicialRightConeDiagram.naturality_assoc]
      rfl
    have hAProp : HasCardinalLT (F.obj A).left.N τ := A.property
    have hδATgtApex : IsKappaCompactObject.{u + 1, u, u} τ
        (colimitConeApex (δA ≫ arrowEndpoint X 1)) := by
      refine IsKappaCompactObject.of_isColimitDiagram_smallCardinal hColτ hAProp
        (δA ≫ arrowEndpoint X 1) hδATgtColim fun l ↦ ?_
      have hVal : (simplicialRightConeDiagram.app (F.obj A).left ≫ δA ≫ arrowEndpoint X 1).app
          (op ⦋0⦌) l =
          (simplicialRightConeDiagram.app L ≫ β ≫ arrowEndpoint X 1).app (op ⦋0⦌) l.val := by
        have hEq : simplicialRightConeDiagram.app (F.obj A).left ≫ δA ≫ arrowEndpoint X 1 =
            (F.obj A).hom ≫ simplicialRightConeDiagram.app L ≫ β ≫ arrowEndpoint X 1 := by
          rw [← Category.assoc, hδABase, Category.assoc, Category.assoc, hΓLTgt]
        exact congrArg (fun m : (F.obj A).left ⟶ X ↦ m.app (op ⦋0⦌) l) hEq
      rw [hVal]; exact hBaseTgt l.val
    have hδASrcApex : IsKappaCompactObject.{u + 1, u, u} τ
        (colimitConeApex (δA ≫ arrowEndpoint X 0)) := by
      refine IsKappaCompactObject.of_isColimitDiagram_smallCardinal hColτ hAProp
        (δA ≫ arrowEndpoint X 0) hδASrcColim fun l ↦ ?_
      have hVal : (simplicialRightConeDiagram.app (F.obj A).left ≫ δA ≫ arrowEndpoint X 0).app
          (op ⦋0⦌) l =
          (simplicialRightConeDiagram.app L ≫ ΓL ≫ arrowEndpoint X 0).app (op ⦋0⦌) l.val := by
        have hEq : simplicialRightConeDiagram.app (F.obj A).left ≫ δA ≫ arrowEndpoint X 0 =
            (F.obj A).hom ≫ simplicialRightConeDiagram.app L ≫ ΓL ≫ arrowEndpoint X 0 := by
          rw [← Category.assoc, hδABase, Category.assoc, Category.assoc]
        exact congrArg (fun m : (F.obj A).left ⟶ X ↦ m.app (op ⦋0⦌) l) hEq
      rw [hVal]; exact hΓLSrcCompact l.val
    have hVertEq : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ rightConeLeg k ≫ γ) =
        colimitConeApex δA := by
      rw [← Category.assoc, rightConeLeg_δ_one, Category.assoc, SSet.const_comp,
        SSet.yonedaEquiv_const]
      have hNerve : (DiagramDecomposition.nerveInclusion F).app (op ⦋0⦌) k =
          (DiagramDecomposition.coneMap F A).app (op ⦋0⦌)
            (simplicialRightConeVertex (F.obj A).left) := by
        rw [DiagramDecomposition.coneMap_vertex F A]
        exact congrArg ((DiagramDecomposition.nerveInclusion F).app (op ⦋0⦌))
          (ComposableArrows.ext₀ rfl)
      have hRHS : colimitConeApex δA =
          Γ.app (op ⦋0⦌) ((simplicialRightConeDiagram.app _).app (op ⦋0⦌)
            ((DiagramDecomposition.coneMap F A).app (op ⦋0⦌)
              (simplicialRightConeVertex (F.obj A).left))) := by
        dsimp only [δA, colimitConeApex]
        rw [← Category.assoc, ← Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp,
          SSet.yonedaEquiv_comp]
        rfl
      have hLHS : (simplicialRightConeDiagram.app (nerve P) ≫ γ).app (op ⦋0⦌) k =
          Γ.app (op ⦋0⦌) ((simplicialRightConeDiagram.app _).app (op ⦋0⦌)
            ((DiagramDecomposition.nerveInclusion F).app (op ⦋0⦌) k)) := by
        dsimp only [γ]
        rw [← Category.assoc, ← simplicialRightConeDiagram.naturality]
        rfl
      exact hLHS.trans ((congrArg (fun v ↦ Γ.app (op ⦋0⦌)
        ((simplicialRightConeDiagram.app _).app (op ⦋0⦌) v)) hNerve).trans hRHS.symm)
    refine isRelativelyKappaCompact_of_compactEndpoints_of_pullbackClosed hPull _ ?_ ?_
    · rw [arrowVertexEquiv_app_zero, hVertEq, ← colimitConeApex_comp_local]; exact hδASrcApex
    · rw [arrowVertexEquiv_app_zero, hVertEq, ← colimitConeApex_comp_local]; exact hδATgtApex
  exact isRelativelyKappaCompact_of_filteredConePullbacks hFiltP cN hcNColim f hfTgt
    R hR hRight hBase hCompact

set_option backward.isDefEq.respectTransparency false in
/-- **Relative compactness of a Cartesian small colimit with compact targets.**
Suppose `X` admits small colimits, small colimits are universal, `X^τ` is closed under pullbacks,
and `β : L▷ ⟶ Fun(Δ¹, X)` is a Cartesian transformation over a `u`-small colimit diagram whose
base arrows are relatively `τ`-compact and whose base targets are `τ`-compact. Then the apex
arrow of `β` is relatively `τ`-compact. -/
theorem isRelativelyKappaCompact_of_cartesianColimit_compactTargets
    {X L : SSet.{u + 1}} [X.Quasicategory] [FunctorToTypes.Small.{u} L]
    (hColim : PresheafUniversalProperty.AdmitsSmallColimits.{u} X)
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X)
    {τ : Cardinal.{u}} (hτ : τ.IsRegular)
    (hPull : IsPullbackClosedCompactObjects X τ)
    (β : simplicialRightCone L ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X)
    (hβCart : IsCartesianTransformation β)
    (hβTgt : IsColimitDiagram (β ≫ arrowEndpoint X 1))
    (hBaseRel : ∀ l : L _⦋0⦌, IsRelativelyKappaCompact.{u + 1, u, u} τ
      (arrowVertexEquiv X ((simplicialRightConeDiagram.app L ≫ β).app (op ⦋0⦌) l)))
    (hBaseTgt : ∀ l : L _⦋0⦌, IsKappaCompactObject.{u + 1, u, u} τ
      ((simplicialRightConeDiagram.app L ≫ β ≫ arrowEndpoint X 1).app (op ⦋0⦌) l)) :
    IsRelativelyKappaCompact.{u + 1, u, u} τ
      (arrowVertexEquiv X (β.app (op ⦋0⦌) (simplicialRightConeVertex L))) := by
  obtain ⟨r, qDecomp, _, hqDecomp_base, hStageColim, hqDecomp_prefix, hcNColim⟩ :=
    exists_smallSubcomplexCone_of_colimit hColim hτ (β ≫ arrowEndpoint X 1) hβTgt
  have hqDecomp_apex : simplicialRightConePoint.app _ ≫ qDecomp =
      simplicialRightConePoint.app L ≫ β ≫ arrowEndpoint X 1 := by
    rw [← simplicialRightConePoint_naturality (DiagramDecomposition.prefixInclusion
      (DiagramDecomposition.subcomplexDiagram (smallSubcomplexFamily L τ))),
      Category.assoc, hqDecomp_prefix]
  obtain ⟨Γ, hΓCart, hΓTgt, hΓApex0⟩ := exists_isCartesianTransformation_of_apex (hUniv L).1 qDecomp
    (simplicialRightConePoint.app L ≫ β)
    (by
      change (simplicialRightConePoint.app L ≫ β) ≫ arrowEndpoint X 1 =
        simplicialRightConePoint.app _ ≫ qDecomp
      rw [hqDecomp_apex]; exact Category.assoc _ _ _)
  exact isRelativelyKappaCompact_of_decompositionCone hColim hUniv hτ hPull β hβCart
    hBaseRel hBaseTgt r qDecomp hqDecomp_base hStageColim hqDecomp_prefix hcNColim
    Γ hΓCart hΓTgt hΓApex0

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- **Small coproduct stability of `S_τ` (first clause of HTT Lemma 6.1.3.7(3) in HTT 6.1.6.7).**
In a presentable quasicategory `X` with universal small colimits that is `κ`-accessible, for every
regular cardinal `τ ≥ κ` such that `X^τ` is closed under pullbacks and every local class `S`,
the restricted class `S_τ = S ∩ relativelyKappaCompactArrows X τ` is stable under `u`-small
coproducts. -/
theorem isStableUnderSmallCoproducts_relativelyKappaCompactLocalClass {X : SSet.{u + 1}}
    [X.Quasicategory]
    (hColim : PresheafUniversalProperty.AdmitsSmallColimits.{u} X)
    {κ τ : Cardinal.{u}} (hAcc : IsKappaAccessibleQuasicategory.{u + 1, u, u} X κ)
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X)
    (hτ : τ.IsRegular) (hκτ : κ ≤ τ)
    (hPull : IsPullbackClosedCompactObjects X τ)
    {S : Set ((Δ[1] : SSet.{u + 1}) ⟶ X)}
    (hS : LocalMorphismClasses.IsLocalMorphismClass.{u + 1, u} S) :
    LocalMorphismClasses.IsStableUnderSmallCoproducts.{u + 1, u}
      (relativelyKappaCompactLocalClass X S τ) := by
  intro I _ α h₀ h₁ hMem
  let D := nerve (Discrete I)
  let : Small.{u} (Discrete I) := small_of_injective (f := Discrete.as) (fun _ _ h ↦ Discrete.ext h)
  let : FunctorToTypes.Small.{u} D := fun ⟨d⟩ ↦ by
    induction d using SimplexCategory.rec with
    | _ n =>
      change Small.{u} (ComposableArrows (Discrete I) n)
      refine small_of_injective (f := fun (x : ComposableArrows (Discrete I) n) (j : Fin (n + 1)) ↦
        (x.obj j).as) ?_
      intro x y h
      exact ComposableArrows.ext (fun j ↦ Discrete.ext (congrFun h j))
        (fun _ _ ↦ Subsingleton.elim _ _)
  -- Step 1: By locality of `S`, `α` is Cartesian and the apex arrow belongs to `S`.
  have hBaseS (k : D _⦋0⦌) : arrowVertexEquiv X
      ((simplicialRightConeDiagram.app D ≫ α).app (op ⦋0⦌) k) ∈ S := by
    obtain ⟨⟨i⟩, rfl⟩ := nerveVertex_surjective k
    exact (hMem i).1
  obtain ⟨hαCart, hfS⟩ := hS.2 D α h₀ h₁
    (LocalMorphismClasses.isCartesianTransformation_of_discreteNerve _) hBaseS
  refine ⟨hfS, ?_⟩
  -- Step 2: Refine each target `Y_i` by a `u`-small colimit of `κ`-compact (hence `τ`-compact) objects.
  obtain ⟨_, B, _, _, gGen, _, hCompGen, hGen⟩ := hAcc
  let q : simplicialRightCone D ⟶ X := α ≫ arrowEndpoint X 1
  let Yi (i : I) : X _⦋0⦌ :=
    (simplicialRightConeDiagram.app D ≫ q).app (op ⦋0⦌) (nerveVertex ⟨i⟩)
  choose K hKSmall _ dK pBar hpBarBase hpBarColim hpBarIso using fun i : I ↦ hGen (Yi i)
  let : ∀ i : I, FunctorToTypes.Small.{u} (K i) := hKSmall
  let p (i : I) : K i ⟶ X := dK i ≫ gGen
  have hCyl (i : I) : ∃ Hi : SSet.coherentIso.{u + 1} ⟶ X,
      (SSet.const SSet.coherentIso.x₀ : (Δ[0] : SSet.{u + 1}) ⟶ SSet.coherentIso.{u + 1}) ≫ Hi =
        SSet.const (Yi i) ∧
      (SSet.const SSet.coherentIso.x₁ : (Δ[0] : SSet.{u + 1}) ⟶ SSet.coherentIso.{u + 1}) ≫ Hi =
        SSet.const (rightConePoint (pBar i)) := by
    obtain ⟨eI⟩ := hpBarIso i
    exact exists_coherentIso_of_iso eI.symm
  choose Hi hHi0 hHi1 using hCyl
  let J := SSet.coherentIso.{u + 1}
  let eCoprod : (∐ fun _ : I ↦ (Δ[0] : SSet.{u + 1})) ⊗ J ≅
      ∐ fun _ : I ↦ ((Δ[0] : SSet.{u + 1}) ⊗ J) :=
    PreservesCoproduct.iso (MonoidalCategory.tensorRight J) (fun _ : I ↦ (Δ[0] : SSet.{u + 1}))
  let H : D ⊗ J ⟶ X :=
    ((discreteNerveIsoCoproduct I).hom ▷ J) ≫ eCoprod.hom ≫
      Sigma.desc (fun i : I ↦ CartesianMonoidalCategory.snd (Δ[0] : SSet.{u + 1}) J ≫ Hi i)
  have hIn (i : I) : (Sigma.ι (fun _ : I ↦ (Δ[0] : SSet.{u + 1})) i ▷ J) ≫ eCoprod.hom =
      Sigma.ι (fun _ : I ↦ ((Δ[0] : SSet.{u + 1}) ⊗ J)) i := by
    let F := MonoidalCategory.tensorRight J
    change F.map (Sigma.ι (fun _ : I ↦ (Δ[0] : SSet.{u + 1})) i) ≫
      (PreservesCoproduct.iso F (fun _ : I ↦ (Δ[0] : SSet.{u + 1}))).hom =
      Sigma.ι (fun _ : I ↦ F.obj (Δ[0] : SSet.{u + 1})) i
    rw [← cancel_mono (PreservesCoproduct.iso F (fun _ : I ↦ (Δ[0] : SSet.{u + 1}))).inv,
      Category.assoc, Iso.hom_inv_id, Category.comp_id, PreservesCoproduct.inv_hom]
    simp
  have hComm (i : I) (xJ : J _⦋0⦌) :
      discreteNerveVertex I i ≫
        CartesianMonoidalCategory.lift (𝟙 D) (SSet.const xJ) ≫
        ((discreteNerveIsoCoproduct I).hom ▷ J) =
      CartesianMonoidalCategory.lift (𝟙 (Δ[0] : SSet.{u + 1})) (SSet.const xJ) ≫
        (Sigma.ι (fun _ : I ↦ (Δ[0] : SSet.{u + 1})) i ▷ J) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, whiskerRight_fst, lift_fst_assoc, Category.id_comp,
        Category.assoc, whiskerRight_fst, lift_fst_assoc, Category.id_comp,
        discreteNerveVertex_comp_hom]
    · rw [Category.assoc, Category.assoc, whiskerRight_snd, lift_snd, Category.assoc,
        whiskerRight_snd, lift_snd, SSet.comp_const]
  have hH0 : CartesianMonoidalCategory.lift (𝟙 D) (SSet.const SSet.coherentIso.x₀) ≫ H =
      simplicialRightConeDiagram.app D ≫ q := by
    apply (cancel_epi (discreteNerveIsoCoproduct I).inv).1
    apply Sigma.hom_ext; intro i
    have hι : Sigma.ι (fun _ : I ↦ (Δ[0] : SSet.{u + 1})) i ≫ (discreteNerveIsoCoproduct I).inv =
        discreteNerveVertex I i := discreteNerveIsoCoproduct_inv_comp_ι I i
    rw [← Category.assoc, ← Category.assoc, hι]
    dsimp only [H]
    rw [Category.assoc (discreteNerveVertex I i), ← Category.assoc (lift _ _),
      ← Category.assoc (discreteNerveVertex I i),
      hComm i SSet.coherentIso.x₀, Category.assoc, ← Category.assoc _ eCoprod.hom, hIn i,
      Sigma.ι_comp_desc, ← Category.assoc, lift_snd, hHi0 i,
      ← Category.assoc (Sigma.ι (fun _ : I ↦ (Δ[0] : SSet.{u + 1})) i), hι]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp]; rfl
  have hH1 : CartesianMonoidalCategory.lift (𝟙 D) (SSet.const SSet.coherentIso.x₁) ≫ H =
      discreteDiagram (fun i ↦ rightConePoint (pBar i)) := by
    apply (cancel_epi (discreteNerveIsoCoproduct I).inv).1
    apply Sigma.hom_ext; intro i
    have hι : Sigma.ι (fun _ : I ↦ (Δ[0] : SSet.{u + 1})) i ≫ (discreteNerveIsoCoproduct I).inv =
        discreteNerveVertex I i := discreteNerveIsoCoproduct_inv_comp_ι I i
    rw [← Category.assoc, ← Category.assoc, hι]
    dsimp only [H]
    rw [Category.assoc (discreteNerveVertex I i), ← Category.assoc (lift _ _),
      ← Category.assoc (discreteNerveVertex I i),
      hComm i SSet.coherentIso.x₁, Category.assoc, ← Category.assoc _ eCoprod.hom, hIn i,
      Sigma.ι_comp_desc, ← Category.assoc, lift_snd, hHi1 i,
      ← Category.assoc (Sigma.ι (fun _ : I ↦ (Δ[0] : SSet.{u + 1})) i), hι,
      discreteNerveVertex_comp_discreteDiagram]
    exact (SSet.yonedaEquiv_symm_zero _).symm
  -- Extend `H` to a `coherentIso`-cylinder `qH : D▷ ⊗ J ⟶ X` starting at `q`.
  let : Mono (simplicialRightConeDiagram.app D) := mono_rightConeInclusion D
  have hTermX : SSet.categoricalFibrations (terminal.from X) :=
    (quasicategory_iff_categoricalFibrations_terminal_from X).1 inferInstance
  obtain ⟨qH, hqH0, hqHBase, _⟩ := exists_coherentCylinder_lift_over
    (simplicialRightConeDiagram.app D) (terminal.from X) hTermX q H hH0.symm
    (terminal.from _) (terminal.hom_ext _ _) (terminal.hom_ext _ _)
  let q' : simplicialRightCone D ⟶ X :=
    CartesianMonoidalCategory.lift (𝟙 (simplicialRightCone D)) (SSet.const SSet.coherentIso.x₁) ≫ qH
  have hq'Hom : AreHomotopic q q' :=
    (areHomotopic_iff_functionSpaceIsoClass_eq q q').2
      (LeanFormalizations.Quasicategories.functionSpaceIsoClass_eq_of_coherentCylinder qH hqH0 rfl)
  let : X.op.Quasicategory := quasicategory_op
  have hq'Colim : IsColimitDiagram q' := (isLimitDiagram_iff_of_areHomotopic (K := D.op)
    (by
      have h1 := hq'Hom.op
      exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
        ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1
          (h1.comp_left (oppositeUnderJoinSimplexIso D ⦋0⦌).inv)))).1
    ((isColimitDiagram_iff_isLimitDiagram_opposite q).1 h₁) |>
      (isColimitDiagram_iff_isLimitDiagram_opposite q').2
  have hq'Base : simplicialRightConeDiagram.app D ≫ q' =
      discreteDiagram (fun i ↦ rightConePoint (pBar i)) := by
    dsimp only [q']
    have hLift : simplicialRightConeDiagram.app D ≫
        CartesianMonoidalCategory.lift (𝟙 (simplicialRightCone D)) (SSet.const SSet.coherentIso.x₁) =
        CartesianMonoidalCategory.lift (𝟙 D) (SSet.const SSet.coherentIso.x₁) ≫
          (simplicialRightConeDiagram.app D ▷ J) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, Category.comp_id, Category.assoc, whiskerRight_fst]
        change simplicialRightConeDiagram.app D =
          CartesianMonoidalCategory.lift (𝟙 D) (SSet.const SSet.coherentIso.x₁) ≫
            CartesianMonoidalCategory.fst D J ≫ simplicialRightConeDiagram.app D
        rw [lift_fst_assoc, Category.id_comp]
      · rw [Category.assoc, lift_snd, Category.assoc, whiskerRight_snd]
        change simplicialRightConeDiagram.app D ≫ SSet.const SSet.coherentIso.x₁ =
          CartesianMonoidalCategory.lift (𝟙 D) (SSet.const SSet.coherentIso.x₁) ≫
            CartesianMonoidalCategory.snd D J
        rw [lift_snd, SSet.comp_const]
    rw [← Category.assoc, hLift, Category.assoc, hqHBase, hH1]
  -- Lift `qH` along the categorical fibration `arrowEndpoint X 1` starting at `α`.
  have hp : IsCartesianFibration (arrowEndpoint X 1) := (hUniv D).1
  have hpCat : SSet.categoricalFibrations (arrowEndpoint X 1) := hp.categoricalFibrations
  obtain ⟨αH, hαH0, hαHTgt⟩ := exists_coherentCylinder_lift_total (arrowEndpoint X 1) hpCat
    α qH hqH0
  let α' : simplicialRightCone D ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X :=
    CartesianMonoidalCategory.lift (𝟙 (simplicialRightCone D)) (SSet.const SSet.coherentIso.x₁) ≫ αH
  have hα'Hom : AreHomotopic α α' :=
    (areHomotopic_iff_functionSpaceIsoClass_eq α α').2
      (LeanFormalizations.Quasicategories.functionSpaceIsoClass_eq_of_coherentCylinder αH hαH0 rfl)
  have hα'Cart : IsCartesianTransformation α' :=
    LocalMorphismClasses.isCartesianTransformation_of_areHomotopic hα'Hom hαCart
  have hα'Tgt : α' ≫ arrowEndpoint X 1 = q' := by
    dsimp only [α', q']; rw [Category.assoc, hαHTgt]
  let : ((ihom (Δ[1] : SSet.{u + 1})).obj X).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have hα'VertIso (v : (simplicialRightCone D) _⦋0⦌) :
      Nonempty (HomotopyCategory.mk (α.app (op ⦋0⦌) v) ≅ HomotopyCategory.mk (α'.app (op ⦋0⦌) v)) := by
    have hpt := LocalMorphismClasses.homotopyCategoryIso_of_areHomotopic_point
      (hα'Hom.comp_left (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ simplicialRightCone D))
    simpa only [SSet.const_comp, SSet.yonedaEquiv_const] using hpt
  -- Reduce relative `τ`-compactness of the apex of `α` to the apex of `α'`.
  obtain ⟨eApex⟩ := hα'VertIso (simplicialRightConeVertex D)
  refine (LocalMorphismClasses.mem_iff_of_homotopyCategory_iso_of_pullbackStable
    (isPullbackStableArrowClass_relativelyKappaCompactArrows τ) eApex).2 ?_
  -- Step 3: Lift `q'` through HTT Proposition 4.4.1.1 (`coproductColimitRightMap pBar`).
  let cQ' : (simplicialUndercategory (discreteDiagram (fun i ↦ rightConePoint (pBar i)))) _⦋0⦌ :=
    (simplicialUndercategoryVertexEquiv _).symm ⟨q', hq'Base⟩
  have hcQ'Coprod : IsCoproduct (fun i ↦ rightConePoint (pBar i)) cQ' :=
    (isInfinityColimit_iff_isColimitDiagram _ cQ').2 (by simpa only [cQ', Equiv.apply_symm_apply])
  obtain ⟨cSpan, hcSpan⟩ := trivialKanFibrations_surjective_zero_local
    (trivialKanFibrations_coproductColimitRightMap pBar) cQ'
  have hcSpanL : IsInfinityColimit (Sigma.desc p)
      ((coproductColimitLeftMap p pBar hpBarBase).app (op ⦋0⦌) cSpan) :=
    (isInfinityColimit_coproductColimitSpan_iff p pBar hpBarBase hpBarColim cSpan).2
      (hcSpan.symm ▸ hcQ'Coprod)
  let M : SSet.{u + 1} := ∐ fun i : I ↦ simplicialJoin (K i) (Δ[0] : SSet.{u + 1})
  let Q : simplicialRightCone M ⟶ X :=
    (simplicialUndercategoryVertexEquiv (Sigma.desc pBar) cSpan).val
  have hQRight : simplicialRightConeFunctor.map
      ((discreteNerveIsoCoproduct I).hom ≫
        Limits.Sigma.map (fun i : I ↦ simplicialJoinInr (K i) (Δ[0] : SSet.{u + 1}))) ≫ Q = q' := by
    have h1 := congrArg (fun v ↦ (simplicialUndercategoryVertexEquiv _ v).val) hcSpan
    rw [coproductColimitRightMap, simplicialUndercategoryVertexEquiv_change, Category.comp_id] at h1
    dsimp only [cQ'] at h1
    rw [Equiv.apply_symm_apply] at h1
    exact h1
  let L : SSet.{u + 1} := ∐ fun i : I ↦ K i
  let cL : simplicialRightCone L ⟶ X :=
    simplicialRightConeFunctor.map
      (Limits.Sigma.map (fun i : I ↦ simplicialJoinInl (K i) (Δ[0] : SSet.{u + 1}))) ≫ Q
  have hcLColim : IsColimitDiagram cL := by
    have h1 : (simplicialUndercategoryVertexEquiv (Sigma.desc p)
        ((coproductColimitLeftMap p pBar hpBarBase).app (op ⦋0⦌) cSpan)).val = cL := by
      rw [coproductColimitLeftMap, simplicialUndercategoryVertexEquiv_change, Category.comp_id]; rfl
    rw [← h1]
    exact (isInfinityColimit_iff_isColimitDiagram _ _).1 hcSpanL
  have hQApex : simplicialRightConePoint.app M ≫ Q = simplicialRightConePoint.app D ≫ q' := by
    rw [← simplicialRightConePoint_naturality
      ((discreteNerveIsoCoproduct I).hom ≫
        Limits.Sigma.map (fun i : I ↦ simplicialJoinInr (K i) (Δ[0] : SSet.{u + 1}))),
      Category.assoc, hQRight]
  -- Pull `α'(apex)` back ONCE along `Q`.
  let fPt' : (Δ[0] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X :=
    simplicialRightConePoint.app D ≫ α'
  obtain ⟨Θ, hΘCart, hΘTgt, hΘApex0⟩ := exists_isCartesianTransformation_of_apex hp Q fPt'
    (by
      change fPt' ≫ arrowEndpoint X 1 = simplicialRightConePoint.app M ≫ Q
      rw [hQApex, ← hα'Tgt]; exact Category.assoc _ _ _)
  have hΘApex : simplicialRightConePoint.app M ≫ Θ = fPt' := hΘApex0
  -- Restrict `Θ` to `L = ∐_i K i`.
  let βL : simplicialRightCone L ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X :=
    simplicialRightConeFunctor.map
      (Limits.Sigma.map (fun i : I ↦ simplicialJoinInl (K i) (Δ[0] : SSet.{u + 1}))) ≫ Θ
  have hβLCart : IsCartesianTransformation βL := hΘCart.precomp _
  have hβLTgt : βL ≫ arrowEndpoint X 1 = cL := by
    dsimp only [βL, cL]; rw [Category.assoc, hΘTgt]
  have hβLApex : βL.app (op ⦋0⦌) (simplicialRightConeVertex L) =
      α'.app (op ⦋0⦌) (simplicialRightConeVertex D) := by
    have h1 : simplicialRightConePoint.app L ≫ βL = fPt' := by
      dsimp only [βL]; rw [← Category.assoc, simplicialRightConePoint_naturality, hΘApex]
    have h2 := congrArg SSet.yonedaEquiv h1
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp] at h2
    exact h2
  -- Show `FunctorToTypes.Small.{u} L` and vertex surjectivity via `coproductDegreeIso`.
  have hLSmall : FunctorToTypes.Small.{u} L := fun d ↦
    small_of_injective (coproductDegreeIso K d).toEquiv.injective
  have hVertexCases (l : L _⦋0⦌) :
      ∃ (i : I) (k : (K i) _⦋0⦌), (Sigma.ι K i).app (op ⦋0⦌) k = l := by
    let eCop := (coproductDegreeIso K (op ⦋0⦌)).toEquiv
    refine ⟨(eCop l).1, (eCop l).2, eCop.injective ?_⟩
    exact coproductDegreeIso_ι K (op ⦋0⦌) (eCop l).1 (eCop l).2
  -- Also restrict `Θ` to `D` to compare `Θ(nerveVertex i)` with `α'(i)`.
  let ΘD : simplicialRightCone D ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X :=
    simplicialRightConeFunctor.map
      ((discreteNerveIsoCoproduct I).hom ≫
        Limits.Sigma.map (fun i : I ↦ simplicialJoinInr (K i) (Δ[0] : SSet.{u + 1}))) ≫ Θ
  have hΘDCart : IsCartesianTransformation ΘD := hΘCart.precomp _
  have hΘDTgt : ΘD ≫ arrowEndpoint X 1 = q' := by
    dsimp only [ΘD]; rw [Category.assoc, hΘTgt, hQRight]
  have hΘDApex : simplicialRightConePoint.app D ≫ ΘD = fPt' := by
    dsimp only [ΘD]; rw [← Category.assoc, simplicialRightConePoint_naturality, hΘApex]
  have hΘDRel (i : I) : IsRelativelyKappaCompact.{u + 1, u, u} τ
      (arrowVertexEquiv X
        ((simplicialRightConeDiagram.app D ≫ ΘD).app (op ⦋0⦌) (nerveVertex ⟨i⟩))) := by
    have : InnerFibration (arrowEndpoint X 1) := hp.innerFibration
    have h1 : IsCartesianEdge (arrowEndpoint X 1) (rightConeLeg (nerveVertex ⟨i⟩) ≫ ΘD) :=
      (isCartesianTransformation_iff_cartesianEdges ΘD).1 hΘDCart _
    have h2 : IsCartesianEdge (arrowEndpoint X 1) (rightConeLeg (nerveVertex ⟨i⟩) ≫ α') :=
      (isCartesianTransformation_iff_cartesianEdges α').1 hα'Cart _
    have hTgtEq : stdSimplex.δ (0 : Fin 2) ≫ rightConeLeg (nerveVertex ⟨i⟩) ≫ ΘD =
        stdSimplex.δ (0 : Fin 2) ≫ rightConeLeg (nerveVertex ⟨i⟩) ≫ α' := by
      rw [← Category.assoc, rightConeLeg_δ_zero, hΘDApex, ← Category.assoc, rightConeLeg_δ_zero]
    have hBaseEq : (rightConeLeg (nerveVertex ⟨i⟩) ≫ ΘD) ≫ arrowEndpoint X 1 =
        (rightConeLeg (nerveVertex ⟨i⟩) ≫ α') ≫ arrowEndpoint X 1 := by
      rw [Category.assoc, hΘDTgt, Category.assoc, hα'Tgt]
    obtain ⟨e1⟩ := nonempty_iso_source_of_two_cartesianEdges h1 h2 hTgtEq hBaseEq
    obtain ⟨e2⟩ := hα'VertIso ((simplicialRightConeDiagram.app D).app (op ⦋0⦌) (nerveVertex ⟨i⟩))
    have hSrc1 : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ rightConeLeg (nerveVertex ⟨i⟩) ≫ ΘD) =
        (simplicialRightConeDiagram.app D ≫ ΘD).app (op ⦋0⦌) (nerveVertex ⟨i⟩) := by
      rw [← Category.assoc, rightConeLeg_δ_one, Category.assoc, SSet.const_comp,
        SSet.yonedaEquiv_const]; rfl
    have hSrc2 : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ rightConeLeg (nerveVertex ⟨i⟩) ≫ α') =
        (simplicialRightConeDiagram.app D ≫ α').app (op ⦋0⦌) (nerveVertex ⟨i⟩) := by
      rw [← Category.assoc, rightConeLeg_δ_one, Category.assoc, SSet.const_comp,
        SSet.yonedaEquiv_const]; rfl
    rw [hSrc1, hSrc2] at e1
    exact (LocalMorphismClasses.mem_iff_of_homotopyCategory_iso_of_pullbackStable
      (isPullbackStableArrowClass_relativelyKappaCompactArrows τ) (e2 ≪≫ e1.symm)).1 (hMem i).2
  -- Apply Lemma 2a (`isRelativelyKappaCompact_of_cartesianColimit_compactTargets`) to `βL`!
  rw [← hβLApex]
  refine isRelativelyKappaCompact_of_cartesianColimit_compactTargets hColim hUniv hτ hPull
    βL hβLCart (hβLTgt.symm ▸ hcLColim) ?_ ?_
  · intro l
    obtain ⟨i, k, rfl⟩ := hVertexCases l
    let eLeg : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X :=
      (rightConeLeg k ≫ Sigma.ι (fun j : I ↦ simplicialJoin (K j) (Δ[0] : SSet.{u + 1})) i ≫
        simplicialRightConeDiagram.app M) ≫ Θ
    have heLegCart : IsCartesianEdge (arrowEndpoint X 1) eLeg :=
      (isCartesianTransformation_iff_cartesianEdges Θ).1 hΘCart _
    have heLeg0 : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ eLeg) =
        (simplicialRightConeDiagram.app D ≫ ΘD).app (op ⦋0⦌) (nerveVertex ⟨i⟩) := by
      dsimp only [eLeg, ΘD]
      have hComp : simplicialJoinInr (K i) (Δ[0] : SSet.{u + 1}) ≫
          Sigma.ι (fun j : I ↦ simplicialJoin (K j) (Δ[0] : SSet.{u + 1})) i =
          discreteNerveVertex I i ≫ (discreteNerveIsoCoproduct I).hom ≫
            Limits.Sigma.map (fun j : I ↦ simplicialJoinInr (K j) (Δ[0] : SSet.{u + 1})) := by
        rw [← Category.assoc, discreteNerveVertex_comp_hom, Limits.Sigma.ι_map]
      have hStep : stdSimplex.δ (0 : Fin 2) ≫
          (rightConeLeg k ≫ Sigma.ι (fun j : I ↦ simplicialJoin (K j) (Δ[0] : SSet.{u + 1})) i ≫
            simplicialRightConeDiagram.app M) ≫ Θ =
          discreteNerveVertex I i ≫ simplicialRightConeDiagram.app D ≫
            simplicialRightConeFunctor.map
              ((discreteNerveIsoCoproduct I).hom ≫
                Limits.Sigma.map (fun j : I ↦ simplicialJoinInr (K j) (Δ[0] : SSet.{u + 1}))) ≫ Θ := by
        rw [← Category.assoc, ← Category.assoc, rightConeLeg_δ_zero]
        change ((simplicialJoinInr (K i) Δ[0] ≫
            Sigma.ι (fun j : I ↦ simplicialJoin (K j) (Δ[0] : SSet.{u + 1})) i) ≫
          simplicialRightConeDiagram.app M) ≫ Θ = _
        rw [hComp, Category.assoc, Category.assoc, Category.assoc,
          ← simplicialRightConeDiagram.naturality_assoc]
        rfl
      rw [hStep, SSet.yonedaEquiv_comp]; rfl
    have heLeg1 : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ eLeg) =
        (simplicialRightConeDiagram.app L ≫ βL).app (op ⦋0⦌) ((Sigma.ι K i).app (op ⦋0⦌) k) := by
      dsimp only [eLeg, βL]
      have hStep : stdSimplex.δ (1 : Fin 2) ≫
          (rightConeLeg k ≫ Sigma.ι (fun j : I ↦ simplicialJoin (K j) (Δ[0] : SSet.{u + 1})) i ≫
            simplicialRightConeDiagram.app M) ≫ Θ =
          SSet.const ((Sigma.ι K i).app (op ⦋0⦌) k) ≫ simplicialRightConeDiagram.app L ≫
            simplicialRightConeFunctor.map
              (Limits.Sigma.map (fun j : I ↦ simplicialJoinInl (K j) (Δ[0] : SSet.{u + 1}))) ≫ Θ := by
        rw [← Category.assoc, ← Category.assoc, rightConeLeg_δ_one]
        change ((SSet.const k ≫ simplicialJoinInl (K i) Δ[0]) ≫
            Sigma.ι (fun j : I ↦ simplicialJoin (K j) (Δ[0] : SSet.{u + 1})) i ≫
            simplicialRightConeDiagram.app M) ≫ Θ = _
        rw [Category.assoc (SSet.const k), ← Category.assoc (simplicialJoinInl (K i) Δ[0]),
          ← Limits.Sigma.ι_map (fun j ↦ simplicialJoinInl (K j) (Δ[0] : SSet.{u + 1})) i,
          Category.assoc, Category.assoc, Category.assoc,
          ← simplicialRightConeDiagram.naturality_assoc, ← Category.assoc (SSet.const k),
          SSet.const_comp]
        rfl
      rw [hStep, SSet.const_comp, SSet.yonedaEquiv_const]
      rfl
    have hPullStep := isPullbackStableArrowClass_relativelyKappaCompactArrows τ eLeg
      ((isCartesianEdge_arrowTarget_iff_isLimitDiagram eLeg).1 heLegCart)
      (heLeg0.symm ▸ hΘDRel i)
    rwa [heLeg1] at hPullStep
  · intro l
    obtain ⟨i, k, rfl⟩ := hVertexCases l
    have hVal : (simplicialRightConeDiagram.app L ≫ βL ≫ arrowEndpoint X 1).app (op ⦋0⦌)
        ((Sigma.ι K i).app (op ⦋0⦌) k) =
        gGen.app (op ⦋0⦌) ((dK i).app (op ⦋0⦌) k) := by
      have hQBase : simplicialRightConeDiagram.app M ≫ Q = Sigma.desc pBar :=
        (simplicialUndercategoryVertexEquiv (Sigma.desc pBar) cSpan).property
      have hBaseL : simplicialRightConeDiagram.app L ≫ cL = Sigma.desc p := by
        dsimp only [cL]
        rw [← Category.assoc, ← simplicialRightConeDiagram.naturality, Category.assoc, hQBase]
        apply Sigma.hom_ext; intro j
        change (Sigma.ι K j ≫ Limits.Sigma.map (fun j ↦ simplicialJoinInl (K j) (Δ[0] : SSet.{u + 1}))) ≫
            Sigma.desc (fun j ↦ (pBar j : simplicialJoin (K j) (Δ[0] : SSet.{u + 1}) ⟶ X)) =
          Sigma.ι K j ≫ Sigma.desc p
        rw [Limits.Sigma.ι_map, Category.assoc, Sigma.ι_comp_desc, Sigma.ι_comp_desc]
        exact hpBarBase j
      have h1 : (Sigma.ι K i ≫ simplicialRightConeDiagram.app L ≫ cL) = p i := by
        rw [hBaseL, Sigma.ι_comp_desc]
      rw [hβLTgt]
      exact congrArg (fun m : K i ⟶ X ↦ m.app (op ⦋0⦌) k) h1
    rw [hVal]
    exact (hCompGen ((dK i).app (op ⦋0⦌) k)).of_le hτ hκτ

end

end HigherToposTheory
