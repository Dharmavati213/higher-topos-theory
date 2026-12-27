module

public import HigherToposTheory.Chapter6.AlgebraicGeometricMorphisms
public import HigherToposTheory.Chapter6.LocalicAlgebraicComparison
public import HigherToposTheory.Chapter6.LocalicCorollaryContract
public import HigherToposTheory.Chapter6.LocalicEnvelopes
public import HigherToposTheory.Chapter6.LocalicPresheafCharacterization
public import Mathlib.CategoryTheory.Groupoid.Grpd.Basic
public import Mathlib.CategoryTheory.Quotient

import all HigherToposTheory.Chapter6.LocalicEnvelopes
import all HigherToposTheory.Chapter6.LocalicTopoi
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.LeftAdjointSpaces
import HigherToposTheory.Chapter5.RightAdjointUniqueness
import HigherToposTheory.Chapter6.RightFibrationLocalizations
import HigherToposTheory.Chapter6.ZeroTopoiGeometricMorphisms
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Basic

/-!
# Localic envelopes, Remark 6.3.6.9 wiring, and the `k = 2` question

This module continues the formalization of
[HTT Remark 6.3.6.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=656)
(April 9, 2017, printed p. 638) in a zero-importer leaf module, wiring the mounted
[HTT Proposition 6.4.5.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=674)
(`IsNTopos.hasInfinityLocalicEnvelope` / `IsNTopos.hasLocalicEnvelope`) and
[HTT Definition 6.4.5.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=674)
(`IsLocalic` / `IsNLocalic`) into the algebraic-comparison bridge and analyzing the `k = 2`
question at the end of Remark 6.3.6.9.

## Main results

### Part 1: Localic envelopes and the wired Remark 6.3.6.9 algebraic comparison (`k > 2`)

- `IsLocalic.of_le`: monotonicity of `IsLocalic` in the localic degree (`n ≤ m`).
- `isLocalic_of_infinityLocalicComparison`, `isNLocalic_of_localicComparison`: the ∞-topos (resp.
  `n`-topos) produced by HTT Proposition 6.4.5.7 is `m`-localic in the sense of Definition 6.4.5.8.
- `exists_localicEnvelopeMorphism`, `exists_nLocalicEnvelopePushforward`:
  for every ∞-topos `X` (resp. `n`-topos `X`) and finite `m` (resp. `m ≤ n`), constructs an
  `m`-localic envelope `Y`, a categorical equivalence `e : τ≤m-1 Y ⟶ τ≤m-1 X`, and the canonical
  geometric morphism `f : X → Y` (unique up to homotopy) inducing categorical equivalences on
  `(m - 1)`-truncated objects (`τ≤m-1 f_*` and `τ≤m-1 f^*`).
- `categoricalEquivalences_of_isLocalic_both`: if `X` and `Y` are both `m`-localic and `f : X → Y`
  induces an equivalence on `τ≤m-1`, then `f^*` and `f_*` are categorical equivalences.
- `exists_twoLocalicEnvelopeMorphism_isAlgebraic_of_satisfiesCorollary6367`: wires any ∞-topos `X`
  satisfying `SatisfiesCorollary6367 X` directly to its `2`-localic envelope `Y` and canonical
  geometric morphism `f : X → Y`, concluding `f.IsAlgebraic`.
- `exists_twoLocalicEnvelopeMorphism_isAlgebraic_of_isLocalic_of_le_two`: **unconditional**
  Remark 6.3.6.9 for `n`-localic `X` with `n ≤ 2` — constructs the `2`-localic envelope `Y` of
  `τ≤1 X` and canonical `f : X → Y`, proving `IsLocalic 2 Y`, `f.IsAlgebraic`, and that `f^*` and
  `f_*` are categorical equivalences.
- `exists_twoLocalicEnvelopeMorphism_isAlgebraic_of_isLocalic_of_hasGerbeDelooping`,
  `exists_twoLocalicEnvelopeMorphism_isAlgebraic_of_isLocalic`: Remark 6.3.6.9 for arbitrary
  `n`-localic `X`, parameterized by `HasGerbeDelooping X` or `TruncatedEssentialSurjectivity`
  (HTT Proposition 6.3.6.6).
- `categoricalEquivalences_of_isLocalic_one_of_essSurj_zero`,
  `exists_oneLocalicEnvelopeMorphism_isAlgebraic_of_isLocalic_one`: the positive `k = 2` regime
  for `1`-localic ∞-topoi — when `X` is `1`-localic, full faithfulness and essential surjectivity
  on discrete (`0`-truncated) objects already forces a geometric morphism out of `X` to be an
  equivalence, so the canonical `1`-localic envelope morphism `X → Y` is algebraic and an
  equivalence.

### Part 2: The `k = 2` question at the end of Remark 6.3.6.9

Lurie asks at the end of Remark 6.3.6.9 whether Proposition 6.3.6.6 remains valid if `f^*` is only
assumed to be essentially surjective on discrete (`0`-truncated) objects. We record two sharp,
complementary results:

1. **Unconditional `2`-topos / groupoid-level `k = 2` failure (`B²(ℤ/2ℤ) → Grpd`)**:
   - `B2Z2Grpd`: the category of `u`-small groupoids equipped with a central involution
     `σ : 𝟭 G ≅ 𝟭 G`, `σ ≫ σ = 𝟙` (modeling the `2`-topos `τ≤1(𝒮_{/K(ℤ/2ℤ, 2)}) = Fun(B²(ℤ/2ℤ), Grpd)`).
   - `kill2ActionFunctor ⊣ trivial2ActionFunctor ⊣ fixed2PointsFunctor`: an explicit adjoint triple
     between `B2Z2Grpd` and `Grpd` whose middle functor `trivial2ActionFunctor` is fully faithful
     (`fullyFaithful_trivial2ActionFunctor`) and preserves all limits and colimits.
   - `discreteEquivalence_b2Z2_grpd`: on discrete (`0`-truncated, i.e. thin) groupoids, the
     adjunction `trivialFixed2Adjunction : trivial2ActionFunctor ⊣ fixed2PointsFunctor` restricts
     to an equivalence of categories.
   - `b2Z2ImageObjects_eq_trivial2ActionProperty`, `Z2Star`, `bZ2Gerbe`,
     `not_mem_b2Z2ImageObjects_bZ2Gerbe`, `not_mem_allSmallLimitsColimitsClosure_bZ2Gerbe`,
     `not_essSurj_trivial2ActionFunctor`, `k_eq_two_groupoid_failure_b2Z2ToGrpd`: the
     trivial-`2`-action subcategory is closed under ALL `u`-small colimits and ALL `u`-small limits
     in `B2Z2Grpd`, yet omits the `1`-truncated `ℤ/2ℤ`-gerbe `bZ2Gerbe = (Z2Star, z2Gen)`. Thus
     `trivial2ActionFunctor ⊣ fixed2PointsFunctor` is neither algebraic nor an equivalence despite
     having fully faithful inverse image and inducing an equivalence on discrete objects.
2. **∞-topos étale contrast (`isAlgebraic_of_isEtale_contrast`)**:
   - At the ∞-topos level, by contrast, every étale geometric morphism (in particular
     `𝒮_{/U} → 𝒮` for any space `U`, including `U = K(ℤ/2ℤ, 2)`) IS algebraic by HTT Proposition
     6.3.6.4(1) (`GeometricMorphism.IsEtale.isAlgebraic`). Consequently, `𝒮_{/K(ℤ/2ℤ, 2)} → 𝒮` is
     NOT a counterexample to the ∞-topos form of Lurie's `k = 2` question (its inverse image fails
     full faithfulness on `2`-truncated objects); a genuine ∞-topos counterexample (such as
     Hoyois's `𝒫(Σ(BG)) → 𝒫(Δ¹)` for a nontrivial acyclic group `G`) requires a non-étale morphism
     and remains open in the Book.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory.LocalicAlgebraicComparison
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

/-! ### Part 1: Localic envelopes and the wired Remark 6.3.6.9 bridge -/

/-- Monotonicity of `IsLocalic` in the localic degree: if `n ≤ m` and `X` is `n`-localic, then `X`
is `m`-localic (by HTT Proposition 6.4.5.7 / 6.4.5.9, `localicPresheafCharacterization`). -/
theorem IsLocalic.of_le {n m : ℕ} (hnm : n ≤ m) {X : SSet.{max (u + 1) v}}
    (hX : IsLocalic.{u, v} n X) : IsLocalic.{u, v} m X := by
  let : X.Quasicategory := hX.isInfinityTopos.quasicategory
  obtain ⟨C, hC, hCn, hCfin, L, hL⟩ := (localicPresheafCharacterization.{u, v} n X).1 hX
  exact (localicPresheafCharacterization.{u, v} m X).2
    ⟨C, hC, hCn.of_le (by exact_mod_cast hnm), hCfin, L, hL⟩

namespace LocalicEnvelopeAlgebraicComparison

section LocalicEnvelopesWiring

private theorem geometricPostcomp_vertex {A X Y : SSet.{w}} [X.Quasicategory] [Y.Quasicategory]
    (e : X ⟶ Y) (he : categoricalEquivalences e) (g : A ⟶ X) (hg : IsGeometricPushforward g) :
    (geometricPostcomp (A := A) e he).app (op ⦋0⦌) (geometricVertex g hg) =
      geometricVertex (g ≫ e) (hg.comp (isGeometricPushforward_of_categoricalEquivalences he)) := by
  apply Subtype.ext
  have h := congrArg (fun φ ↦ φ.app (op ⦋0⦌) (geometricVertex g hg))
    (geometricPostcomp_ι (A := A) e he)
  exact h.trans (functionSpaceVertexEquiv_post g e)

private theorem infinityLocalicComparison_vertex (m : ℕ) {Z X Y : SSet.{max (u + 1) v}}
    (hZ : IsInfinityTopos.{u, v} Z) (hX : IsInfinityTopos.{u, v} X) [Y.Quasicategory]
    (e : (truncatedObjects ((m : ℤ) - 1) X : SSet) ⟶ Y) (he : categoricalEquivalences e)
    (g : Z ⟶ X) (hg : IsGeometricPushforward g) :
    let : X.Quasicategory := hX.quasicategory
    let : (truncatedObjects ((m : ℤ) - 1) X : SSet).Quasicategory := fullSubcategory_quasicategory _
    (infinityLocalicComparison m hZ hX e he).app (op ⦋0⦌) (geometricVertex g hg) =
      geometricVertex
        (truncatedObjectsMap g ((m : ℤ) - 1) (hg.isTruncatedObject_map hZ.admitsFiniteColimits_op _) ≫ e)
        ((hg.restrict_truncatedObjects hZ.admitsFiniteColimits_op hX.admitsFiniteColimits_op _).comp
          (isGeometricPushforward_of_categoricalEquivalences he)) := by
  let : X.Quasicategory := hX.quasicategory
  let : (truncatedObjects ((m : ℤ) - 1) X : SSet).Quasicategory := fullSubcategory_quasicategory _
  change (geometricPostcomp e he).app (op ⦋0⦌)
    ((truncationRestriction hZ.admitsFiniteColimits_op hX.admitsFiniteColimits_op
      ((m : ℤ) - 1)).app (op ⦋0⦌) (geometricVertex g hg)) = _
  rw [truncationRestriction_vertex, geometricPostcomp_vertex]

private theorem localicComparison_vertex {n : ℕ} (m : ℕ) {Z X Y : SSet.{max (u + 1) v}}
    (hZ : IsNTopos.{u, v} n Z) (hX : IsNTopos.{u, v} n X) [Y.Quasicategory]
    (e : (truncatedObjects ((m : ℤ) - 1) X : SSet) ⟶ Y) (he : categoricalEquivalences e)
    (g : Z ⟶ X) (hg : IsGeometricPushforward g) :
    let : X.Quasicategory := hX.quasicategory
    let : (truncatedObjects ((m : ℤ) - 1) X : SSet).Quasicategory := fullSubcategory_quasicategory _
    (localicComparison m hZ hX e he).app (op ⦋0⦌) (geometricVertex g hg) =
      geometricVertex
        (truncatedObjectsMap g ((m : ℤ) - 1) (hg.isTruncatedObject_map hZ.admitsFiniteColimits_op _) ≫ e)
        ((hg.restrict_truncatedObjects hZ.admitsFiniteColimits_op hX.admitsFiniteColimits_op _).comp
          (isGeometricPushforward_of_categoricalEquivalences he)) := by
  let : X.Quasicategory := hX.quasicategory
  let : (truncatedObjects ((m : ℤ) - 1) X : SSet).Quasicategory := fullSubcategory_quasicategory _
  change (geometricPostcomp e he).app (op ⦋0⦌)
    ((truncationRestriction hZ.admitsFiniteColimits_op hX.admitsFiniteColimits_op
      ((m : ℤ) - 1)).app (op ⦋0⦌) (geometricVertex g hg)) = _
  rw [truncationRestriction_vertex, geometricPostcomp_vertex]

/-- The ∞-topos `X` constructed by HTT Proposition 6.4.5.7 (`HasInfinityLocalicEnvelope m Y`) is
`m`-localic in the sense of HTT Definition 6.4.5.8 (`IsLocalic m X`). -/
theorem isLocalic_of_infinityLocalicComparison {m : ℕ} {X Y : SSet.{max (u + 1) v}}
    (hX : IsInfinityTopos.{u, v} X) [Y.Quasicategory]
    (e : (truncatedObjects ((m : ℤ) - 1) X : SSet) ⟶ Y) (he : categoricalEquivalences e)
    (hθ : ∀ (Z : SSet.{max (u + 1) v}) (hZ : IsInfinityTopos.{u, v} Z),
      categoricalEquivalences (infinityLocalicComparison m hZ hX e he)) :
    IsLocalic.{u, v} m X := by
  let : X.Quasicategory := hX.quasicategory
  let : (truncatedObjects ((m : ℤ) - 1) X : SSet).Quasicategory := fullSubcategory_quasicategory _
  refine ⟨hX, fun Z hZ ↦ ?_⟩
  exact categoricalEquivalences.of_postcomp _ _ (categoricalEquivalences_geometricPostcomp e he)
    (hθ Z hZ)

/-- The `n`-topos `X` constructed by HTT Proposition 6.4.5.7 (`HasLocalicEnvelope m n Y`) is
`m`-localic in the sense of HTT Definition 6.4.5.8 (`IsNLocalic m n X`). -/
theorem isNLocalic_of_localicComparison {m n : ℕ} (hmn : m ≤ n) {X Y : SSet.{max (u + 1) v}}
    (hX : IsNTopos.{u, v} n X) [Y.Quasicategory]
    (e : (truncatedObjects ((m : ℤ) - 1) X : SSet) ⟶ Y) (he : categoricalEquivalences e)
    (hθ : ∀ (Z : SSet.{max (u + 1) v}) (hZ : IsNTopos.{u, v} n Z),
      categoricalEquivalences (localicComparison m hZ hX e he)) :
    IsNLocalic.{u, v} m n X := by
  let : X.Quasicategory := hX.quasicategory
  let : (truncatedObjects ((m : ℤ) - 1) X : SSet).Quasicategory := fullSubcategory_quasicategory _
  refine ⟨hmn, hX, fun Z hZ ↦ ?_⟩
  exact categoricalEquivalences.of_postcomp _ _ (categoricalEquivalences_geometricPostcomp e he)
    (hθ Z hZ)

/-- **Canonical `m`-localic envelope morphism of an ∞-topos (HTT Proposition 6.4.5.7 & Definition
6.4.5.8).** For every ∞-topos `X : SSet.{u + 1}` and every finite `m : ℕ`, there exist an
`m`-localic ∞-topos `Y`, a categorical equivalence `e : τ≤m-1 Y ⟶ τ≤m-1 X`, and a geometric
morphism `f : X → Y` such that `τ≤m-1 f_* ≫ e ≈ 𝟙`, both `τ≤m-1 f_*` and `τ≤m-1 f^*` are
categorical equivalences, and `f` is unique up to homotopy with this property. -/
theorem exists_localicEnvelopeMorphism (m : ℕ) {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) :
    letI : X.Quasicategory := hX.quasicategory
    letI : (truncatedObjects ((m : ℤ) - 1) X : SSet.{u + 1}).Quasicategory :=
      fullSubcategory_quasicategory _
    ∃ (Y : SSet.{u + 1}) (_ : IsLocalic.{u, u + 1} m Y)
      (e : (truncatedObjects ((m : ℤ) - 1) Y : SSet.{u + 1}) ⟶
        (truncatedObjects ((m : ℤ) - 1) X : SSet.{u + 1}))
      (_ : categoricalEquivalences e)
      (f : GeometricMorphism.{u, u + 1} X Y),
      AreHomotopic (truncatedPushforward f ((m : ℤ) - 1) ≫ e) (𝟙 _) ∧
      categoricalEquivalences (truncatedPushforward f ((m : ℤ) - 1)) ∧
      categoricalEquivalences (truncatedInverseImage f ((m : ℤ) - 1)) ∧
      ∀ f' : GeometricMorphism.{u, u + 1} X Y,
        AreHomotopic (truncatedPushforward f' ((m : ℤ) - 1) ≫ e) (𝟙 _) →
          AreHomotopic f'.pushforward f.pushforward ∧
          AreHomotopic f'.inverseImage f.inverseImage := by
  let : X.Quasicategory := hX.quasicategory
  let : (truncatedObjects ((m : ℤ) - 1) X : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  have hτX : IsNTopos.{u, u + 1} m (truncatedObjects ((m : ℤ) - 1) X : SSet.{u + 1}) :=
    hX.isNTopos_truncatedObjects m
  obtain ⟨Y, hY, e, he, hθ⟩ := hτX.hasInfinityLocalicEnvelope
  let : Y.Quasicategory := hY.quasicategory
  let : (truncatedObjects ((m : ℤ) - 1) Y : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  have hYloc : IsLocalic.{u, u + 1} m Y := isLocalic_of_infinityLocalicComparison hY e he hθ
  have hθEq : (mapHomotopyCategory (infinityLocalicComparison m hX hY e he)).IsEquivalence :=
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      (hθ X hX)).isEquivalence_mapHomotopyCategory
  have hidG : IsGeometricPushforward (𝟙 (truncatedObjects ((m : ℤ) - 1) X : SSet.{u + 1})) :=
    isGeometricPushforward_of_categoricalEquivalences (categoricalEquivalences.of_isIso _)
  obtain ⟨v, ⟨hvIso⟩⟩ := Functor.EssSurj.mem_essImage
    (F := mapHomotopyCategory (infinityLocalicComparison m hX hY e he))
    (HomotopyCategory.mk (geometricVertex _ hidG))
  induction v using HomotopyCategory.rec with
  | mk v =>
    let g : X ⟶ Y := (functionSpaceVertexEquiv X Y).symm v.val
    have hg : IsGeometricPushforward g := isGeometricPushforward_vertex v
    have hvEq : v = geometricVertex g hg := Subtype.ext (Equiv.apply_symm_apply _ _).symm
    obtain ⟨f, hfg⟩ := (isGeometricPushforward_iff_exists_geometricMorphism hX hY g).1 hg
    have hfG : IsGeometricPushforward f.pushforward := hfg.symm ▸ hg
    have hComp : AreHomotopic (truncatedPushforward f ((m : ℤ) - 1) ≫ e) (𝟙 _) := by
      have hApp : (mapHomotopyCategory (infinityLocalicComparison m hX hY e he)).obj
            (HomotopyCategory.mk (geometricVertex f.pushforward hfG)) =
          HomotopyCategory.mk (geometricVertex (truncatedPushforward f ((m : ℤ) - 1) ≫ e)
            ((hfG.restrict_truncatedObjects hX.admitsFiniteColimits_op hY.admitsFiniteColimits_op
              _).comp (isGeometricPushforward_of_categoricalEquivalences he))) := by
        rw [mapHomotopyCategory_obj_mk, infinityLocalicComparison_vertex]
        rfl
      have hVertEq : v = geometricVertex f.pushforward hfG :=
        Subtype.ext (show v.val = functionSpaceVertexEquiv X Y f.pushforward by
          rw [hfg]
          exact (Equiv.apply_symm_apply _ _).symm)
      exact (nonempty_iso_geometricVertex_iff _ _).1
        ⟨eqToIso hApp.symm ≪≫
          (mapHomotopyCategory (infinityLocalicComparison m hX hY e he)).mapIso
            (eqToIso (congrArg HomotopyCategory.mk hVertEq.symm)) ≪≫ hvIso⟩
    have hPushEq : categoricalEquivalences (truncatedPushforward f ((m : ℤ) - 1)) := by
      have hIdEq : categoricalEquivalences (truncatedPushforward f ((m : ℤ) - 1) ≫ e) :=
        categoricalEquivalences_of_areHomotopic hComp.symm (categoricalEquivalences.of_isIso _)
      exact categoricalEquivalences.of_postcomp _ _ he hIdEq
    have hInvEq : categoricalEquivalences (truncatedInverseImage f ((m : ℤ) - 1)) :=
      categoricalEquivalences_truncatedInverseImage_of_truncatedPushforward f _ hPushEq
    refine ⟨Y, hYloc, e, he, f, hComp, hPushEq, hInvEq, fun f' hf' ↦ ?_⟩
    have hf'G : IsGeometricPushforward f'.pushforward :=
      ⟨f'.inverseImage, f'.adjunction, f'.leftExact⟩
    have hBoth : AreHomotopic (truncatedPushforward f' ((m : ℤ) - 1) ≫ e)
        (truncatedPushforward f ((m : ℤ) - 1) ≫ e) := hf'.trans hComp.symm
    have hIsoImg : Nonempty
        ((mapHomotopyCategory (infinityLocalicComparison m hX hY e he)).obj
            (HomotopyCategory.mk (geometricVertex f'.pushforward hf'G)) ≅
          (mapHomotopyCategory (infinityLocalicComparison m hX hY e he)).obj
            (HomotopyCategory.mk (geometricVertex f.pushforward hfG))) := by
      have h1 : (mapHomotopyCategory (infinityLocalicComparison m hX hY e he)).obj
            (HomotopyCategory.mk (geometricVertex f'.pushforward hf'G)) =
          HomotopyCategory.mk (geometricVertex (truncatedPushforward f' ((m : ℤ) - 1) ≫ e)
            ((hf'G.restrict_truncatedObjects hX.admitsFiniteColimits_op hY.admitsFiniteColimits_op
              _).comp (isGeometricPushforward_of_categoricalEquivalences he))) := by
        rw [mapHomotopyCategory_obj_mk, infinityLocalicComparison_vertex]
        rfl
      have h2 : (mapHomotopyCategory (infinityLocalicComparison m hX hY e he)).obj
            (HomotopyCategory.mk (geometricVertex f.pushforward hfG)) =
          HomotopyCategory.mk (geometricVertex (truncatedPushforward f ((m : ℤ) - 1) ≫ e)
            ((hfG.restrict_truncatedObjects hX.admitsFiniteColimits_op hY.admitsFiniteColimits_op
              _).comp (isGeometricPushforward_of_categoricalEquivalences he))) := by
        rw [mapHomotopyCategory_obj_mk, infinityLocalicComparison_vertex]
        rfl
      obtain ⟨iso⟩ := (nonempty_iso_geometricVertex_iff _ _).2 hBoth
      exact ⟨eqToIso h1 ≪≫ iso ≪≫ eqToIso h2.symm⟩
    have hPushHom : AreHomotopic f'.pushforward f.pushforward := by
      obtain ⟨iso⟩ := hIsoImg
      exact (nonempty_iso_geometricVertex_iff hf'G hfG).1
        ⟨Functor.preimageIso (mapHomotopyCategory (infinityLocalicComparison m hX hY e he)) iso⟩
    have hInvHom : AreHomotopic f'.inverseImage f.inverseImage :=
      (f'.adjunction.of_areHomotopic_right hPushHom).areHomotopic_of_commonRightAdjoint f.adjunction
    exact ⟨hPushHom, hInvHom⟩

/-- **Canonical `m`-localic envelope pushforward of an `n`-topos (HTT Proposition 6.4.5.7 &
Definition 6.4.5.8, finite `m ≤ n`).** For every `n`-topos `X : SSet.{u + 1}` and `m ≤ n`, there
exist an `m`-localic `n`-topos `Y`, a categorical equivalence `e : τ≤m-1 Y ⟶ τ≤m-1 X`, and a
geometric pushforward `g : X ⟶ Y` whose restriction `τ≤m-1 g` satisfies `τ≤m-1 g ≫ e ≈ 𝟙` and is a
categorical equivalence, unique up to homotopy. -/
theorem exists_nLocalicEnvelopePushforward {m n : ℕ} (hmn : m ≤ n) {X : SSet.{u + 1}}
    (hX : IsNTopos.{u, u + 1} n X) :
    letI : X.Quasicategory := hX.quasicategory
    letI : (truncatedObjects ((m : ℤ) - 1) X : SSet.{u + 1}).Quasicategory :=
      fullSubcategory_quasicategory _
    ∃ (Y : SSet.{u + 1}) (_ : IsNLocalic.{u, u + 1} m n Y)
      (e : (truncatedObjects ((m : ℤ) - 1) Y : SSet.{u + 1}) ⟶
        (truncatedObjects ((m : ℤ) - 1) X : SSet.{u + 1}))
      (_ : categoricalEquivalences e)
      (g : X ⟶ Y) (hg : IsGeometricPushforward g),
      AreHomotopic (truncatedObjectsMap g ((m : ℤ) - 1)
        (hg.isTruncatedObject_map hX.admitsFiniteColimits_op _) ≫ e) (𝟙 _) ∧
      categoricalEquivalences (truncatedObjectsMap g ((m : ℤ) - 1)
        (hg.isTruncatedObject_map hX.admitsFiniteColimits_op _)) ∧
      ∀ (g' : X ⟶ Y) (hg' : IsGeometricPushforward g'),
        AreHomotopic (truncatedObjectsMap g' ((m : ℤ) - 1)
          (hg'.isTruncatedObject_map hX.admitsFiniteColimits_op _) ≫ e) (𝟙 _) →
        AreHomotopic g' g := by
  let : X.Quasicategory := hX.quasicategory
  let : (truncatedObjects ((m : ℤ) - 1) X : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  have hτX : IsNTopos.{u, u + 1} m (truncatedObjects ((m : ℤ) - 1) X : SSet.{u + 1}) :=
    hX.truncatedObjects_of_le hmn
  obtain ⟨Y, hY, e, he, hθ⟩ := hτX.hasLocalicEnvelope hmn
  let : Y.Quasicategory := hY.quasicategory
  let : (truncatedObjects ((m : ℤ) - 1) Y : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  have hYloc : IsNLocalic.{u, u + 1} m n Y := isNLocalic_of_localicComparison hmn hY e he hθ
  have hθEq : (mapHomotopyCategory (localicComparison m hX hY e he)).IsEquivalence :=
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      (hθ X hX)).isEquivalence_mapHomotopyCategory
  have hidG : IsGeometricPushforward (𝟙 (truncatedObjects ((m : ℤ) - 1) X : SSet.{u + 1})) :=
    isGeometricPushforward_of_categoricalEquivalences (categoricalEquivalences.of_isIso _)
  obtain ⟨v, ⟨hvIso⟩⟩ := Functor.EssSurj.mem_essImage
    (F := mapHomotopyCategory (localicComparison m hX hY e he))
    (HomotopyCategory.mk (geometricVertex _ hidG))
  induction v using HomotopyCategory.rec with
  | mk v =>
    let g : X ⟶ Y := (functionSpaceVertexEquiv X Y).symm v.val
    have hg : IsGeometricPushforward g := isGeometricPushforward_vertex v
    have hvEq : v = geometricVertex g hg := Subtype.ext (Equiv.apply_symm_apply _ _).symm
    have hComp : AreHomotopic (truncatedObjectsMap g ((m : ℤ) - 1)
        (hg.isTruncatedObject_map hX.admitsFiniteColimits_op _) ≫ e) (𝟙 _) := by
      have hApp : (mapHomotopyCategory (localicComparison m hX hY e he)).obj
            (HomotopyCategory.mk (geometricVertex g hg)) =
          HomotopyCategory.mk (geometricVertex
            (truncatedObjectsMap g ((m : ℤ) - 1)
              (hg.isTruncatedObject_map hX.admitsFiniteColimits_op _) ≫ e)
            ((hg.restrict_truncatedObjects hX.admitsFiniteColimits_op hY.admitsFiniteColimits_op
              _).comp (isGeometricPushforward_of_categoricalEquivalences he))) := by
        rw [mapHomotopyCategory_obj_mk, localicComparison_vertex]
      exact (nonempty_iso_geometricVertex_iff _ _).1
        ⟨eqToIso hApp.symm ≪≫
          (mapHomotopyCategory (localicComparison m hX hY e he)).mapIso
            (eqToIso (congrArg HomotopyCategory.mk hvEq.symm)) ≪≫ hvIso⟩
    have hPushEq : categoricalEquivalences (truncatedObjectsMap g ((m : ℤ) - 1)
        (hg.isTruncatedObject_map hX.admitsFiniteColimits_op _)) :=
      categoricalEquivalences.of_postcomp _ _ he
        (categoricalEquivalences_of_areHomotopic hComp.symm (categoricalEquivalences.of_isIso _))
    refine ⟨Y, hYloc, e, he, g, hg, hComp, hPushEq, fun g' hg' hComp' ↦ ?_⟩
    have hBoth := hComp'.trans hComp.symm
    obtain ⟨iso⟩ := (nonempty_iso_geometricVertex_iff
      ((hg'.restrict_truncatedObjects hX.admitsFiniteColimits_op hY.admitsFiniteColimits_op _).comp
        (isGeometricPushforward_of_categoricalEquivalences he))
      ((hg.restrict_truncatedObjects hX.admitsFiniteColimits_op hY.admitsFiniteColimits_op _).comp
        (isGeometricPushforward_of_categoricalEquivalences he))).2 hBoth
    have h1 : (mapHomotopyCategory (localicComparison m hX hY e he)).obj
          (HomotopyCategory.mk (geometricVertex g' hg')) =
        HomotopyCategory.mk (geometricVertex
          (truncatedObjectsMap g' ((m : ℤ) - 1)
            (hg'.isTruncatedObject_map hX.admitsFiniteColimits_op _) ≫ e)
          ((hg'.restrict_truncatedObjects hX.admitsFiniteColimits_op hY.admitsFiniteColimits_op
            _).comp (isGeometricPushforward_of_categoricalEquivalences he))) := by
      rw [mapHomotopyCategory_obj_mk, localicComparison_vertex]
    have h2 : (mapHomotopyCategory (localicComparison m hX hY e he)).obj
          (HomotopyCategory.mk (geometricVertex g hg)) =
        HomotopyCategory.mk (geometricVertex
          (truncatedObjectsMap g ((m : ℤ) - 1)
            (hg.isTruncatedObject_map hX.admitsFiniteColimits_op _) ≫ e)
          ((hg.restrict_truncatedObjects hX.admitsFiniteColimits_op hY.admitsFiniteColimits_op
            _).comp (isGeometricPushforward_of_categoricalEquivalences he))) := by
      rw [mapHomotopyCategory_obj_mk, localicComparison_vertex]
    exact (nonempty_iso_geometricVertex_iff hg' hg).1
      ⟨Functor.preimageIso (mapHomotopyCategory (localicComparison m hX hY e he))
        (eqToIso h1 ≪≫ iso ≪≫ eqToIso h2.symm)⟩

/-- If `X` and `Y` are both `m`-localic ∞-topoi and `f : X → Y` induces a categorical equivalence
`τ≤m-1 f_* : τ≤m-1 X ⟶ τ≤m-1 Y`, then `f^*` and `f_*` are categorical equivalences. -/
theorem categoricalEquivalences_of_isLocalic_both {m : ℕ} {X Y : SSet.{u + 1}}
    (hX : IsLocalic.{u, u + 1} m X) (hY : IsLocalic.{u, u + 1} m Y)
    (f : GeometricMorphism.{u, u + 1} X Y)
    (hEq : categoricalEquivalences (truncatedPushforward f ((m : ℤ) - 1))) :
    categoricalEquivalences f.inverseImage ∧ categoricalEquivalences f.pushforward := by
  let : X.Quasicategory := hX.isInfinityTopos.quasicategory
  let : Y.Quasicategory := hY.isInfinityTopos.quasicategory
  let : (truncatedObjects ((m : ℤ) - 1) X : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  let : (truncatedObjects ((m : ℤ) - 1) Y : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  have hXfin := hX.isInfinityTopos.admitsFiniteColimits_op
  have hYfin := hY.isInfinityTopos.admitsFiniteColimits_op
  obtain ⟨s, hs₁, hs₂⟩ := (categoricalEquivalences_iff_exists_inverse _).1 hEq
  have hs : categoricalEquivalences s :=
    (categoricalEquivalences_iff_exists_inverse s).2 ⟨_, hs₂, hs₁⟩
  have hs₁' : AreHomotopic (truncatedPushforward f ((m : ℤ) - 1) ≫ s) (𝟙 _) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hs₁
  have hs₂' : AreHomotopic (s ≫ truncatedPushforward f ((m : ℤ) - 1)) (𝟙 _) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hs₂
  have hsG : IsGeometricPushforward s := isGeometricPushforward_of_categoricalEquivalences hs
  -- Lift `s : τ≤m-1 Y ⟶ τ≤m-1 X` along `truncationRestriction : Fun_*(Y, X) ⟶ Fun_*(τ≤m-1 Y, τ≤m-1 X)`.
  have hEqYX : (mapHomotopyCategory (truncationRestriction hYfin hXfin ((m : ℤ) - 1))).IsEquivalence :=
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      (hX.2 Y hY.isInfinityTopos)).isEquivalence_mapHomotopyCategory
  obtain ⟨v, ⟨hvIso⟩⟩ := Functor.EssSurj.mem_essImage
    (F := mapHomotopyCategory (truncationRestriction hYfin hXfin ((m : ℤ) - 1)))
    (HomotopyCategory.mk (geometricVertex s hsG))
  induction v using HomotopyCategory.rec with
  | mk v =>
    let h : Y ⟶ X := (functionSpaceVertexEquiv Y X).symm v.val
    have hhG : IsGeometricPushforward h := isGeometricPushforward_vertex v
    have hvEq : v = geometricVertex h hhG := Subtype.ext (Equiv.apply_symm_apply _ _).symm
    have hResH : AreHomotopic
        (truncatedObjectsMap h ((m : ℤ) - 1) (hhG.isTruncatedObject_map hYfin _)) s := by
      have hApp : (mapHomotopyCategory (truncationRestriction hYfin hXfin ((m : ℤ) - 1))).obj
            (HomotopyCategory.mk v) =
          HomotopyCategory.mk (geometricVertex
            (truncatedObjectsMap h ((m : ℤ) - 1) (hhG.isTruncatedObject_map hYfin _))
            (hhG.restrict_truncatedObjects hYfin hXfin _)) := by
        rw [mapHomotopyCategory_obj_mk, hvEq, truncationRestriction_vertex]
      exact (nonempty_iso_geometricVertex_iff _ _).1 ⟨eqToIso hApp.symm ≪≫ hvIso⟩
    have hfG : IsGeometricPushforward f.pushforward :=
      ⟨f.inverseImage, f.adjunction, f.leftExact⟩
    have hidXG : IsGeometricPushforward (𝟙 X) :=
      isGeometricPushforward_of_categoricalEquivalences (categoricalEquivalences.of_isIso _)
    have hidYG : IsGeometricPushforward (𝟙 Y) :=
      isGeometricPushforward_of_categoricalEquivalences (categoricalEquivalences.of_isIso _)
    have hfhG : IsGeometricPushforward (f.pushforward ≫ h) := hfG.comp hhG
    have hhfG : IsGeometricPushforward (h ≫ f.pushforward) := hhG.comp hfG
    -- `τ≤m-1 (f_* ≫ h) ≈ 𝟙`, hence `f_* ≫ h ≈ 𝟙 X` by `m`-localicity of `X`.
    have hτfh : truncatedObjectsMap (f.pushforward ≫ h) ((m : ℤ) - 1)
        (hfhG.isTruncatedObject_map hXfin _) =
        truncatedPushforward f ((m : ℤ) - 1) ≫
          truncatedObjectsMap h ((m : ℤ) - 1) (hhG.isTruncatedObject_map hYfin _) := by
      apply (cancel_mono (truncatedObjects ((m : ℤ) - 1) X).ι).1
      simp only [truncatedPushforward, Category.assoc, truncatedObjectsMap_ι,
        truncatedObjectsMap_ι_assoc]
    have hτidX : truncatedObjectsMap (𝟙 X) ((m : ℤ) - 1) (hidXG.isTruncatedObject_map hXfin _) =
        𝟙 _ := by
      apply (cancel_mono (truncatedObjects ((m : ℤ) - 1) X).ι).1
      rw [truncatedObjectsMap_ι, Category.id_comp, Category.comp_id]
    have hfh_id : AreHomotopic (f.pushforward ≫ h) (𝟙 X) := by
      have hEqXX : (mapHomotopyCategory
          (truncationRestriction hXfin hXfin ((m : ℤ) - 1))).IsEquivalence :=
        (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
          (hX.2 X hX.isInfinityTopos)).isEquivalence_mapHomotopyCategory
      obtain ⟨iso⟩ := (nonempty_iso_geometricVertex_iff
        (hfhG.restrict_truncatedObjects hXfin hXfin _)
        (hidXG.restrict_truncatedObjects hXfin hXfin _)).2
        (by rw [hτfh, hτidX]; exact (hResH.comp_left _).trans hs₁')
      refine (nonempty_iso_geometricVertex_iff hfhG hidXG).1
        ⟨Functor.preimageIso
          (mapHomotopyCategory (truncationRestriction hXfin hXfin ((m : ℤ) - 1))) ?_⟩
      rw [mapHomotopyCategory_obj_mk, mapHomotopyCategory_obj_mk,
        truncationRestriction_vertex, truncationRestriction_vertex]
      exact iso
    -- `τ≤m-1 (h ≫ f_*) ≈ 𝟙`, hence `h ≫ f_* ≈ 𝟙 Y` by `m`-localicity of `Y`.
    have hτhf : truncatedObjectsMap (h ≫ f.pushforward) ((m : ℤ) - 1)
        (hhfG.isTruncatedObject_map hYfin _) =
        truncatedObjectsMap h ((m : ℤ) - 1) (hhG.isTruncatedObject_map hYfin _) ≫
          truncatedPushforward f ((m : ℤ) - 1) := by
      apply (cancel_mono (truncatedObjects ((m : ℤ) - 1) Y).ι).1
      simp only [truncatedPushforward, Category.assoc, truncatedObjectsMap_ι,
        truncatedObjectsMap_ι_assoc]
    have hτidY : truncatedObjectsMap (𝟙 Y) ((m : ℤ) - 1) (hidYG.isTruncatedObject_map hYfin _) =
        𝟙 _ := by
      apply (cancel_mono (truncatedObjects ((m : ℤ) - 1) Y).ι).1
      rw [truncatedObjectsMap_ι, Category.id_comp, Category.comp_id]
    have hhf_id : AreHomotopic (h ≫ f.pushforward) (𝟙 Y) := by
      have hEqYY : (mapHomotopyCategory
          (truncationRestriction hYfin hYfin ((m : ℤ) - 1))).IsEquivalence :=
        (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
          (hY.2 Y hY.isInfinityTopos)).isEquivalence_mapHomotopyCategory
      obtain ⟨iso⟩ := (nonempty_iso_geometricVertex_iff
        (hhfG.restrict_truncatedObjects hYfin hYfin _)
        (hidYG.restrict_truncatedObjects hYfin hYfin _)).2
        (by rw [hτhf, hτidY]; exact (hResH.comp_right _).trans hs₂')
      refine (nonempty_iso_geometricVertex_iff hhfG hidYG).1
        ⟨Functor.preimageIso
          (mapHomotopyCategory (truncationRestriction hYfin hYfin ((m : ℤ) - 1))) ?_⟩
      rw [mapHomotopyCategory_obj_mk, mapHomotopyCategory_obj_mk,
        truncationRestriction_vertex, truncationRestriction_vertex]
      exact iso
    have hPushEq : categoricalEquivalences f.pushforward :=
      (categoricalEquivalences_iff_exists_inverse f.pushforward).2
        ⟨h, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hfh_id,
          (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hhf_id⟩
    have hInvEq : categoricalEquivalences f.inverseImage := by
      have hAdjH : IsQuasicategoryLeftAdjoint h f.pushforward :=
        isQuasicategoryLeftAdjoint_of_areHomotopic_id hhf_id hfh_id
      have hFH : AreHomotopic f.inverseImage h :=
        f.adjunction.areHomotopic_of_commonRightAdjoint hAdjH
      have hhCat : categoricalEquivalences h :=
        (categoricalEquivalences_iff_exists_inverse h).2
          ⟨f.pushforward, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hhf_id,
            (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hfh_id⟩
      exact categoricalEquivalences_of_areHomotopic hFH.symm hhCat
    exact ⟨hInvEq, hPushEq⟩

/-- **HTT Remark 6.3.6.9 wired to Proposition 6.4.5.7 & Definition 6.4.5.8 (via
`SatisfiesCorollary6367`).** For any ∞-topos `X : SSet.{u + 1}` satisfying Corollary 6.3.6.7, the
`2`-localic ∞-topos `Y` associated to `τ≤1 X` and the canonical geometric morphism `f : X → Y`
exist, are unique up to homotopy, induce equivalences on `τ≤1`, and satisfy `f.IsAlgebraic`. -/
theorem exists_twoLocalicEnvelopeMorphism_isAlgebraic_of_satisfiesCorollary6367
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (h6367 : SatisfiesCorollary6367.{u} X) :
    letI : X.Quasicategory := hX.quasicategory
    letI : (truncatedObjects 1 X : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
    ∃ (Y : SSet.{u + 1}) (_ : IsLocalic.{u, u + 1} 2 Y)
      (e : (truncatedObjects 1 Y : SSet.{u + 1}) ⟶ (truncatedObjects 1 X : SSet.{u + 1}))
      (_ : categoricalEquivalences e)
      (f : GeometricMorphism.{u, u + 1} X Y),
      AreHomotopic (truncatedPushforward f 1 ≫ e) (𝟙 _) ∧
      categoricalEquivalences (truncatedPushforward f 1) ∧
      categoricalEquivalences (truncatedInverseImage f 1) ∧
      f.IsAlgebraic := by
  let : X.Quasicategory := hX.quasicategory
  let : (truncatedObjects 1 X : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨Y, hY, e, he, f, hComp, hPushEq, hInvEq, -⟩ := exists_localicEnvelopeMorphism 2 hX
  have hPush1 : categoricalEquivalences (truncatedPushforward f 1) := by
    simpa using hPushEq
  have hInv1 : categoricalEquivalences (truncatedInverseImage f 1) := by
    simpa using hInvEq
  exact ⟨Y, hY, e, he, f, by simpa using hComp, hPush1, hInv1,
    isAlgebraic_of_truncatedPushforward_one_equiv h6367 f hPush1⟩

/-- **HTT Remark 6.3.6.9 wired to Proposition 6.4.5.7 & Definition 6.4.5.8 (unconditional for
`n ≤ 2`).** Let `X : SSet.{u + 1}` be an `n`-localic ∞-topos with `n ≤ 2`. Then there exist a
`2`-localic ∞-topos `Y` associated to `τ≤1 X`, an equivalence `e : τ≤1 Y ⟶ τ≤1 X`, and a canonical
geometric morphism `f : X → Y` such that `f` is algebraic — and in fact `f^*` and `f_*` are
categorical equivalences (since `X` is itself `2`-localic). -/
theorem exists_twoLocalicEnvelopeMorphism_isAlgebraic_of_isLocalic_of_le_two
    {X : SSet.{u + 1}} {n : ℕ} (hn : n ≤ 2) (hX : IsLocalic.{u, u + 1} n X) :
    letI : X.Quasicategory := hX.isInfinityTopos.quasicategory
    letI : (truncatedObjects 1 X : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
    ∃ (Y : SSet.{u + 1}) (_ : IsLocalic.{u, u + 1} 2 Y)
      (e : (truncatedObjects 1 Y : SSet.{u + 1}) ⟶ (truncatedObjects 1 X : SSet.{u + 1}))
      (_ : categoricalEquivalences e)
      (f : GeometricMorphism.{u, u + 1} X Y),
      AreHomotopic (truncatedPushforward f 1 ≫ e) (𝟙 _) ∧
      categoricalEquivalences (truncatedPushforward f 1) ∧
      f.IsAlgebraic ∧
      categoricalEquivalences f.inverseImage ∧
      categoricalEquivalences f.pushforward := by
  let : X.Quasicategory := hX.isInfinityTopos.quasicategory
  let : (truncatedObjects 1 X : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨Y, hY, e, he, f, hComp, hPushEq, -, hAlg⟩ :=
    exists_twoLocalicEnvelopeMorphism_isAlgebraic_of_satisfiesCorollary6367 hX.isInfinityTopos
      (satisfiesCorollary6367_of_isLocalic_of_le_two hn hX)
  have hX2 : IsLocalic.{u, u + 1} 2 X := hX.of_le hn
  obtain ⟨hInv, hPush⟩ := categoricalEquivalences_of_isLocalic_both hX2 hY f (by simpa using hPushEq)
  exact ⟨Y, hY, e, he, f, hComp, hPushEq, hAlg, hInv, hPush⟩

/-- **HTT Remark 6.3.6.9 wired to Proposition 6.4.5.7 & Definition 6.4.5.8 (arbitrary `n`,
relative to `HasGerbeDelooping X`).** Let `X : SSet.{u + 1}` be an `n`-localic ∞-topos satisfying
`HasGerbeDelooping X`. Then the `2`-localic envelope `Y` of `τ≤1 X` and the canonical geometric
morphism `f : X → Y` satisfy `f.IsAlgebraic`. -/
theorem exists_twoLocalicEnvelopeMorphism_isAlgebraic_of_isLocalic_of_hasGerbeDelooping
    {X : SSet.{u + 1}} {n : ℕ} (hX : IsLocalic.{u, u + 1} n X) (hDeloop : HasGerbeDelooping X) :
    letI : X.Quasicategory := hX.isInfinityTopos.quasicategory
    letI : (truncatedObjects 1 X : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
    ∃ (Y : SSet.{u + 1}) (_ : IsLocalic.{u, u + 1} 2 Y)
      (e : (truncatedObjects 1 Y : SSet.{u + 1}) ⟶ (truncatedObjects 1 X : SSet.{u + 1}))
      (_ : categoricalEquivalences e)
      (f : GeometricMorphism.{u, u + 1} X Y),
      AreHomotopic (truncatedPushforward f 1 ≫ e) (𝟙 _) ∧
      categoricalEquivalences (truncatedPushforward f 1) ∧
      categoricalEquivalences (truncatedInverseImage f 1) ∧
      f.IsAlgebraic :=
  exists_twoLocalicEnvelopeMorphism_isAlgebraic_of_satisfiesCorollary6367 hX.isInfinityTopos
    (satisfiesCorollary6367_of_isLocalic_of_hasGerbeDelooping hX hDeloop)

/-- **HTT Remark 6.3.6.9 wired to Proposition 6.4.5.7 & Definition 6.4.5.8 (arbitrary `n`,
relative to HTT Proposition 6.3.6.6 `TruncatedEssentialSurjectivity`).** -/
theorem exists_twoLocalicEnvelopeMorphism_isAlgebraic_of_isLocalic
    (h6366 : TruncatedEssentialSurjectivity.{u, u + 1})
    {X : SSet.{u + 1}} {n : ℕ} (hX : IsLocalic.{u, u + 1} n X) :
    letI : X.Quasicategory := hX.isInfinityTopos.quasicategory
    letI : (truncatedObjects 1 X : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
    ∃ (Y : SSet.{u + 1}) (_ : IsLocalic.{u, u + 1} 2 Y)
      (e : (truncatedObjects 1 Y : SSet.{u + 1}) ⟶ (truncatedObjects 1 X : SSet.{u + 1}))
      (_ : categoricalEquivalences e)
      (f : GeometricMorphism.{u, u + 1} X Y),
      AreHomotopic (truncatedPushforward f 1 ≫ e) (𝟙 _) ∧
      categoricalEquivalences (truncatedPushforward f 1) ∧
      categoricalEquivalences (truncatedInverseImage f 1) ∧
      f.IsAlgebraic :=
  exists_twoLocalicEnvelopeMorphism_isAlgebraic_of_satisfiesCorollary6367 hX.isInfinityTopos
    (satisfiesCorollary6367_of_isLocalic h6366 hX)

/-- **Positive `k = 2` result in the `1`-localic regime.** If `X` is `1`-localic (`IsLocalic 1 X`)
and `g : X → Z` has fully faithful inverse image essentially surjective on discrete (`0`-truncated)
objects, then `g` is an equivalence of ∞-topoi (by `categoricalEquivalences_of_isLocalic_of_essSurj`
at `n = 1`). -/
theorem categoricalEquivalences_of_isLocalic_one_of_essSurj_zero
    {X Z : SSet.{u + 1}} (hX : IsLocalic.{u, u + 1} 1 X) (g : GeometricMorphism.{u, u + 1} X Z)
    (hFF : SimplicialMap.IsFullyFaithful g.inverseImage)
    (hEss : IsEssSurjOnTruncated 0 g.inverseImage) :
    categoricalEquivalences g.inverseImage ∧ categoricalEquivalences g.pushforward :=
  g.categoricalEquivalences_of_isLocalic_of_essSurj hX hFF fun x hx ↦
    hEss.mem_essImage x (by simpa using hx)

/-- **Positive `k = 2` envelope comparison for `1`-localic ∞-topoi.** If `X` is `1`-localic, the
canonical geometric morphism `f : X → Y` to the `1`-localic envelope `Y` of `τ≤0 X` is algebraic
and a categorical equivalence. -/
theorem exists_oneLocalicEnvelopeMorphism_isAlgebraic_of_isLocalic_one
    {X : SSet.{u + 1}} (hX : IsLocalic.{u, u + 1} 1 X) :
    letI : X.Quasicategory := hX.isInfinityTopos.quasicategory
    letI : (truncatedObjects 0 X : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
    ∃ (Y : SSet.{u + 1}) (_ : IsLocalic.{u, u + 1} 1 Y)
      (e : (truncatedObjects 0 Y : SSet.{u + 1}) ⟶ (truncatedObjects 0 X : SSet.{u + 1}))
      (_ : categoricalEquivalences e)
      (f : GeometricMorphism.{u, u + 1} X Y),
      AreHomotopic (truncatedPushforward f 0 ≫ e) (𝟙 _) ∧
      categoricalEquivalences (truncatedPushforward f 0) ∧
      f.IsAlgebraic ∧
      categoricalEquivalences f.inverseImage ∧
      categoricalEquivalences f.pushforward := by
  let : X.Quasicategory := hX.isInfinityTopos.quasicategory
  let : (truncatedObjects 0 X : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨Y, hY, e, he, f, hComp, hPushEq, -, -⟩ :=
    exists_localicEnvelopeMorphism 1 hX.isInfinityTopos
  obtain ⟨hInv, hPush⟩ := categoricalEquivalences_of_isLocalic_both hX hY f hPushEq
  exact ⟨Y, hY, e, he, f, by simpa using hComp, by simpa using hPushEq,
    GeometricMorphism.isAlgebraic_of_categoricalEquivalences hInv, hInv, hPush⟩

end LocalicEnvelopesWiring

/-! ### Part 2: The `k = 2` question — unconditional `2`-topos / groupoid failure `B²(ℤ/2ℤ) → Grpd` -/

section GroupoidLevelKEqTwo

/-- A `u`-small groupoid equipped with a central involution of its identity functor
(`σ : 𝟭 G ≅ 𝟭 G` with `σ ≫ σ = 𝟙`), modeling an object of the `2`-topos
`τ≤1(𝒮_{/K(ℤ/2ℤ, 2)}) ≃ Fun(B²(ℤ/2ℤ), Grpd)` of groupoids with a `2`-action of `ℤ/2ℤ`. -/
structure B2Z2Grpd : Type (u + 1) where
  /-- The underlying `u`-small groupoid. -/
  carrier : Grpd.{u, u}
  /-- The central involution `σ : 𝟭 carrier ≅ 𝟭 carrier` giving the `2`-action of `z2Gen`. -/
  involution : 𝟭 carrier ≅ 𝟭 carrier
  /-- Involution law `σ ∘ σ = id`. -/
  involution_sq : involution.hom ≫ involution.hom = 𝟙 (𝟭 carrier)

/-- A morphism in `B2Z2Grpd` is a functor between underlying groupoids intertwining the central
involutions. -/
@[ext]
structure B2Z2Grpd.Hom (X Y : B2Z2Grpd.{u}) : Type u where
  /-- The underlying functor of groupoids. -/
  toFunctor : X.carrier ⥤ Y.carrier
  /-- Compatibility with the central involutions. -/
  map_involution : ∀ x : X.carrier,
    toFunctor.map (X.involution.hom.app x) = Y.involution.hom.app (toFunctor.obj x)

instance : LargeCategory.{u} B2Z2Grpd.{u} where
  Hom := B2Z2Grpd.Hom
  id X := ⟨𝟭 X.carrier, fun _ ↦ rfl⟩
  comp F G := ⟨F.toFunctor ⋙ G.toFunctor, fun x ↦
    (congrArg G.toFunctor.map (F.map_involution x)).trans (G.map_involution _)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

@[simp]
theorem B2Z2Grpd.id_toFunctor (X : B2Z2Grpd.{u}) : (𝟙 X : X ⟶ X).toFunctor = 𝟭 X.carrier := rfl

@[simp]
theorem B2Z2Grpd.comp_toFunctor {X Y Z : B2Z2Grpd.{u}} (F : X ⟶ Y) (G : Y ⟶ Z) :
    (F ≫ G).toFunctor = F.toFunctor ⋙ G.toFunctor := rfl

/-- The hom-relation on `X.carrier` generated by identifying `σ_x ≫ f` with `f` (used to construct
the left adjoint `kill2ActionFunctor : B2Z2Grpd ⥤ Grpd`). -/
@[expose] def centralInvRel (X : B2Z2Grpd.{u}) : HomRel X.carrier :=
  fun x _ f g ↦ f = X.involution.hom.app x ≫ g

/-- Two functors out of a quotient category agree once their precompositions with the quotient
functor agree. -/
theorem quotient_functor_ext {C : Type u} [Category.{u} C] (r : HomRel C)
    {D : Type u} [Category.{u} D] {Φ Ψ : CategoryTheory.Quotient r ⥤ D}
    (h : CategoryTheory.Quotient.functor r ⋙ Φ = CategoryTheory.Quotient.functor r ⋙ Ψ) :
    Φ = Ψ := by
  refine Functor.hext (fun ⟨x⟩ ↦ congrArg (fun F ↦ F.obj x) h) (fun ⟨x⟩ ⟨y⟩ f ↦ ?_)
  induction f using Quot.inductionOn with
  | h f =>
    change HEq ((CategoryTheory.Quotient.functor r ⋙ Φ).map f)
      ((CategoryTheory.Quotient.functor r ⋙ Ψ).map f)
    rw [h]

/-- The left adjoint `kill2ActionFunctor : B2Z2Grpd ⥤ Grpd` killing the central involution by
taking the quotient groupoid `CategoryTheory.Quotient (centralInvRel X)`. -/
@[expose] def kill2ActionFunctor : B2Z2Grpd.{u} ⥤ Grpd.{u, u} where
  obj X := Grpd.of (CategoryTheory.Quotient (centralInvRel X))
  map {X Y} F :=
    CategoryTheory.Quotient.lift (centralInvRel X)
      (F.toFunctor ⋙ CategoryTheory.Quotient.functor (centralInvRel Y))
      (fun x y f g h ↦ by
        subst h
        change (CategoryTheory.Quotient.functor (centralInvRel Y)).map
          (F.toFunctor.map (X.involution.hom.app x ≫ g)) =
          (CategoryTheory.Quotient.functor (centralInvRel Y)).map (F.toFunctor.map g)
        rw [F.toFunctor.map_comp, F.map_involution]
        exact CategoryTheory.Quotient.sound (centralInvRel Y) rfl)
  map_id X := quotient_functor_ext (centralInvRel X) rfl
  map_comp {X _ _} _ _ := quotient_functor_ext (centralInvRel X) rfl

/-- The inverse image functor `trivial2ActionFunctor : Grpd ⥤ B2Z2Grpd` equipping a groupoid with
the trivial central involution `Iso.refl (𝟭 G)`. -/
@[expose] def trivial2ActionFunctor : Grpd.{u, u} ⥤ B2Z2Grpd.{u} where
  obj G := ⟨G, Iso.refl (𝟭 G), by simp⟩
  map F := ⟨F, fun x ↦ F.map_id x⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The full subgroupoid of `X.carrier` spanned by objects on which the central involution acts
trivially (`σ_x = 𝟙 x`). -/
abbrev Fixed2PointsObj (X : B2Z2Grpd.{u}) : Type u :=
  { x : X.carrier // X.involution.hom.app x = 𝟙 x }

instance (X : B2Z2Grpd.{u}) : Groupoid.{u} (Fixed2PointsObj X) where
  Hom a b := a.1 ⟶ b.1
  id a := 𝟙 a.1
  comp f g := f ≫ g
  inv f := Groupoid.inv f
  id_comp f := Category.id_comp f
  comp_id f := Category.comp_id f
  assoc f g h := Category.assoc f g h
  inv_comp f := Groupoid.inv_comp f
  comp_inv f := Groupoid.comp_inv f

/-- The pushforward functor `fixed2PointsFunctor : B2Z2Grpd ⥤ Grpd` sending `(X, σ)` to its
subgroupoid of `2`-fixed objects. -/
@[expose] def fixed2PointsFunctor : B2Z2Grpd.{u} ⥤ Grpd.{u, u} where
  obj X := Grpd.of (Fixed2PointsObj X)
  map {X Y} F :=
    { obj := fun a ↦ ⟨F.toFunctor.obj a.1, by
        rw [← F.map_involution, a.2]
        exact F.toFunctor.map_id a.1⟩
      map := fun f ↦ F.toFunctor.map f
      map_id := fun a ↦ F.toFunctor.map_id a.1
      map_comp := fun f g ↦ F.toFunctor.map_comp f g }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Left adjunction `kill2ActionFunctor ⊣ trivial2ActionFunctor`. -/
@[expose] def killTrivial2Adjunction :
    kill2ActionFunctor.{u} ⊣ trivial2ActionFunctor.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X G ↦
        { toFun := fun (H : CategoryTheory.Quotient (centralInvRel X) ⥤ G) ↦
            ⟨CategoryTheory.Quotient.functor (centralInvRel X) ⋙ H, fun x ↦ by
              have hq : (CategoryTheory.Quotient.functor (centralInvRel X)).map
                    (X.involution.hom.app x) =
                  (CategoryTheory.Quotient.functor (centralInvRel X)).map (𝟙 x) :=
                CategoryTheory.Quotient.sound (centralInvRel X) (by simp [centralInvRel])
              change H.map ((CategoryTheory.Quotient.functor (centralInvRel X)).map
                (X.involution.hom.app x)) = 𝟙 _
              exact (congrArg H.map
                (hq.trans ((CategoryTheory.Quotient.functor (centralInvRel X)).map_id x))).trans
                (H.map_id _)⟩
          invFun := fun F ↦
            CategoryTheory.Quotient.lift (centralInvRel X) F.toFunctor (fun x y f g h ↦ by
              subst h
              rw [F.toFunctor.map_comp, F.map_involution]
              change 𝟙 (F.toFunctor.obj x) ≫ F.toFunctor.map g = F.toFunctor.map g
              exact Category.id_comp _)
          left_inv := fun (H : CategoryTheory.Quotient (centralInvRel X) ⥤ G) ↦
            quotient_functor_ext (centralInvRel X) rfl
          right_inv := fun F ↦ B2Z2Grpd.Hom.ext rfl }
      homEquiv_naturality_left_symm := fun {X' _ _} _ _ ↦
        quotient_functor_ext (centralInvRel X') rfl
      homEquiv_naturality_right := fun _ _ ↦ rfl }

/-- Right adjunction `trivial2ActionFunctor ⊣ fixed2PointsFunctor`. -/
@[expose] def trivialFixed2Adjunction :
    trivial2ActionFunctor.{u} ⊣ fixed2PointsFunctor.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun G X ↦
        { toFun := fun F ↦
            { obj := fun g ↦ ⟨F.toFunctor.obj g,
                (F.map_involution g).symm.trans (F.toFunctor.map_id g)⟩
              map := fun α ↦ F.toFunctor.map α
              map_id := fun g ↦ F.toFunctor.map_id g
              map_comp := fun α β ↦ F.toFunctor.map_comp α β }
          invFun := fun H ↦
            ⟨{ obj := fun g ↦ (H.obj g).1
               map := fun α ↦ H.map α
               map_id := fun g ↦ H.map_id g
               map_comp := fun α β ↦ H.map_comp α β },
             fun g ↦ (H.map_id g).trans (H.obj g).2.symm⟩
          left_inv := fun F ↦ by
            apply B2Z2Grpd.Hom.ext
            rfl
          right_inv := fun H ↦ rfl }
      homEquiv_naturality_left_symm := fun _ _ ↦ rfl
      homEquiv_naturality_right := fun _ _ ↦ rfl }

/-- `trivial2ActionFunctor : Grpd ⥤ B2Z2Grpd` is fully faithful. -/
@[expose] def fullyFaithful_trivial2ActionFunctor :
    trivial2ActionFunctor.{u}.FullyFaithful where
  preimage F := F.toFunctor
  map_preimage F := by
    apply B2Z2Grpd.Hom.ext
    rfl
  preimage_map _ := rfl

theorem full_trivial2ActionFunctor : trivial2ActionFunctor.{u}.Full :=
  fullyFaithful_trivial2ActionFunctor.full

theorem faithful_trivial2ActionFunctor : trivial2ActionFunctor.{u}.Faithful :=
  fullyFaithful_trivial2ActionFunctor.faithful

/-- `trivial2ActionFunctor` preserves all limits (since it is a right adjoint). -/
theorem preservesLimitsOfSize_trivial2ActionFunctor :
    PreservesLimitsOfSize.{u, u} trivial2ActionFunctor.{u} :=
  killTrivial2Adjunction.rightAdjoint_preservesLimits

/-- `trivial2ActionFunctor` preserves finite limits. -/
theorem preservesFiniteLimits_trivial2ActionFunctor :
    PreservesFiniteLimits trivial2ActionFunctor.{u} :=
  ⟨fun _ _ _ ↦ killTrivial2Adjunction.rightAdjoint_preservesLimits.preservesLimitsOfShape⟩

/-- `trivial2ActionFunctor` preserves all colimits (since it is a left adjoint). -/
theorem preservesColimitsOfSize_trivial2ActionFunctor :
    PreservesColimitsOfSize.{u, u} trivial2ActionFunctor.{u} :=
  trivialFixed2Adjunction.leftAdjoint_preservesColimits

/-- Predicate asserting that an object `(X, σ) : B2Z2Grpd` carries the trivial `2`-action
(`σ_x = 𝟙 x` for every object `x : X.carrier`). -/
@[expose] def IsTrivial2Action (X : B2Z2Grpd.{u}) : Prop :=
  ∀ x : X.carrier, X.involution.hom.app x = 𝟙 x

/-- The full subcategory of `B2Z2Grpd` spanned by groupoids with trivial `2`-action. -/
abbrev trivial2ActionProperty : ObjectProperty B2Z2Grpd.{u} :=
  IsTrivial2Action

/-- Every object in the image of `trivial2ActionFunctor` carries the trivial `2`-action. -/
theorem isTrivial2Action_trivial2ActionFunctor (G : Grpd.{u, u}) :
    IsTrivial2Action (trivial2ActionFunctor.{u}.obj G) :=
  fun _ ↦ rfl

/-- Every object `X : B2Z2Grpd` with trivial `2`-action is canonically isomorphic to
`trivial2ActionFunctor.obj X.carrier`. -/
@[expose] def isoTrivial2ActionOfIsTrivial {X : B2Z2Grpd.{u}} (hX : IsTrivial2Action X) :
    trivial2ActionFunctor.{u}.obj X.carrier ≅ X where
  hom := ⟨𝟭 X.carrier, fun x ↦ (hX x).symm⟩
  inv := ⟨𝟭 X.carrier, fun x ↦ hX x⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- `IsTrivial2Action` is closed under isomorphisms in `B2Z2Grpd`. -/
theorem isTrivial2Action_of_iso {X Y : B2Z2Grpd.{u}} (i : X ≅ Y) (hX : IsTrivial2Action X) :
    IsTrivial2Action Y := by
  intro y
  have hInv : i.hom.toFunctor.obj (i.inv.toFunctor.obj y) = y := by
    change (i.inv ≫ i.hom).toFunctor.obj y = y
    rw [i.inv_hom_id]
    rfl
  rw [← hInv, ← i.hom.map_involution, hX]
  exact i.hom.toFunctor.map_id _

/-- For an object with trivial `2`-action, the unit of `kill2ActionFunctor ⊣ trivial2ActionFunctor`
is an isomorphism. -/
private theorem isIso_killTrivial2_unit_app {X : B2Z2Grpd.{u}} (hX : IsTrivial2Action X) :
    IsIso (killTrivial2Adjunction.{u}.unit.app X) := by
  have : trivial2ActionFunctor.{u}.Full := full_trivial2ActionFunctor
  have : trivial2ActionFunctor.{u}.Faithful := faithful_trivial2ActionFunctor
  exact killTrivial2Adjunction.{u}.isIso_unit_app_of_iso (isoTrivial2ActionOfIsTrivial hX).symm

/-- For an object with trivial `2`-action, the counit of
`trivial2ActionFunctor ⊣ fixed2PointsFunctor` is an isomorphism. -/
private theorem isIso_trivialFixed2_counit_app {X : B2Z2Grpd.{u}} (hX : IsTrivial2Action X) :
    IsIso (trivialFixed2Adjunction.{u}.counit.app X) := by
  have : trivial2ActionFunctor.{u}.Full := full_trivial2ActionFunctor
  have : trivial2ActionFunctor.{u}.Faithful := faithful_trivial2ActionFunctor
  exact trivialFixed2Adjunction.{u}.isIso_counit_app_of_iso (isoTrivial2ActionOfIsTrivial hX).symm

/-- `trivial2ActionProperty` is stable under ALL `u`-small colimits in `B2Z2Grpd` (proved directly
from the adjoint triple `kill2ActionFunctor ⊣ trivial2ActionFunctor ⊣ fixed2PointsFunctor`). -/
theorem isStableUnderSmallColimits_trivial2ActionProperty :
    IsStableUnderSmallColimitsOrdinary.{u} trivial2ActionProperty.{u} := by
  intro J _ D c hc hD
  let T : B2Z2Grpd.{u} ⥤ B2Z2Grpd.{u} := kill2ActionFunctor.{u} ⋙ trivial2ActionFunctor.{u}
  have : PreservesColimitsOfShape J kill2ActionFunctor.{u} :=
    killTrivial2Adjunction.leftAdjoint_preservesColimits.preservesColimitsOfShape
  have : PreservesColimitsOfShape J trivial2ActionFunctor.{u} :=
    trivialFixed2Adjunction.leftAdjoint_preservesColimits.preservesColimitsOfShape
  have hTc : IsColimit (T.mapCocone c) := isColimitOfPreserves T hc
  have : ∀ j : J, IsIso ((Functor.whiskerLeft D killTrivial2Adjunction.{u}.unit).app j) :=
    fun j ↦ isIso_killTrivial2_unit_app (hD j)
  have : IsIso (Functor.whiskerLeft D killTrivial2Adjunction.{u}.unit) :=
    NatIso.isIso_of_isIso_app _
  let α : D ≅ D ⋙ T := asIso (Functor.whiskerLeft D killTrivial2Adjunction.{u}.unit)
  let c' : Cocone D := (Cocone.precompose α.hom).obj (T.mapCocone c)
  have hc' : IsColimit c' := (IsColimit.precomposeHomEquiv α (T.mapCocone c)).symm hTc
  let e : c.pt ≅ T.obj c.pt := hc.coconePointUniqueUpToIso hc'
  exact isTrivial2Action_of_iso e.symm (isTrivial2Action_trivial2ActionFunctor _)

/-- `trivial2ActionProperty` is stable under ALL `u`-small limits in `B2Z2Grpd` (dual proof from
the adjoint triple `kill2ActionFunctor ⊣ trivial2ActionFunctor ⊣ fixed2PointsFunctor`). -/
theorem isStableUnderSmallLimits_trivial2ActionProperty :
    IsStableUnderSmallLimitsOrdinary.{u} trivial2ActionProperty.{u} := by
  intro J _ D c hc hD
  let S : B2Z2Grpd.{u} ⥤ B2Z2Grpd.{u} := fixed2PointsFunctor.{u} ⋙ trivial2ActionFunctor.{u}
  have : PreservesLimitsOfShape J fixed2PointsFunctor.{u} :=
    trivialFixed2Adjunction.rightAdjoint_preservesLimits.preservesLimitsOfShape
  have : PreservesLimitsOfShape J trivial2ActionFunctor.{u} :=
    killTrivial2Adjunction.rightAdjoint_preservesLimits.preservesLimitsOfShape
  have hSc : IsLimit (S.mapCone c) := isLimitOfPreserves S hc
  have : ∀ j : J, IsIso ((Functor.whiskerLeft D trivialFixed2Adjunction.{u}.counit).app j) :=
    fun j ↦ isIso_trivialFixed2_counit_app (hD j)
  have : IsIso (Functor.whiskerLeft D trivialFixed2Adjunction.{u}.counit) :=
    NatIso.isIso_of_isIso_app _
  let β : D ⋙ S ≅ D := asIso (Functor.whiskerLeft D trivialFixed2Adjunction.{u}.counit)
  let c' : Cone D := (Cone.postcompose β.hom).obj (S.mapCone c)
  have hc' : IsLimit c' := (IsLimit.postcomposeHomEquiv β (S.mapCone c)).symm hSc
  let e : S.obj c.pt ≅ c.pt := hc'.conePointUniqueUpToIso hc
  exact isTrivial2Action_of_iso e (isTrivial2Action_trivial2ActionFunctor _)

/-- `trivial2ActionProperty` is stable under finite limits in `B2Z2Grpd`. -/
theorem isStableUnderFiniteLimits_trivial2ActionProperty :
    IsStableUnderFiniteLimitsOrdinary trivial2ActionProperty.{u} :=
  isStableUnderSmallLimits_trivial2ActionProperty.isStableUnderFiniteLimits

/-- The algebraic image of `trivial2ActionFunctor : Grpd ⥤ B2Z2Grpd`: the smallest full
subcategory of `B2Z2Grpd` containing `trivial2ActionFunctor(Grpd)` and stable under `u`-small
colimits and finite limits. -/
@[expose] def b2Z2ImageObjects : ObjectProperty B2Z2Grpd.{u} := fun X ↦
  ∀ P : ObjectProperty B2Z2Grpd.{u},
    (∀ G : Grpd.{u, u}, P (trivial2ActionFunctor.{u}.obj G)) →
    IsStableUnderSmallColimitsOrdinary.{u} P →
    IsStableUnderFiniteLimitsOrdinary P →
    P X

/-- The algebraic image of `trivial2ActionFunctor` coincides with `trivial2ActionProperty`. -/
theorem b2Z2ImageObjects_eq_trivial2ActionProperty :
    b2Z2ImageObjects.{u} = trivial2ActionProperty.{u} := by
  ext X
  constructor
  · intro hX
    exact hX trivial2ActionProperty isTrivial2Action_trivial2ActionFunctor
      isStableUnderSmallColimits_trivial2ActionProperty
      isStableUnderFiniteLimits_trivial2ActionProperty
  · intro hX P hIm hCol _
    exact hCol.prop_of_iso (isoTrivial2ActionOfIsTrivial hX) (hIm X.carrier)

/-- A groupoid `G : Grpd.{u, u}` is *discrete* (`0`-truncated, i.e. thin) if every hom-set
`x ⟶ y` is a subsingleton. -/
@[expose] def IsDiscreteGroupoid (G : Grpd.{u, u}) : Prop :=
  ∀ (x y : G), Subsingleton (x ⟶ y)

/-- The object property of discrete (`0`-truncated) groupoids in `Grpd`. -/
abbrev DiscreteGroupoidProperty : ObjectProperty Grpd.{u, u} :=
  IsDiscreteGroupoid

/-- An object `(X, σ) : B2Z2Grpd` is *discrete* (`0`-truncated) if its underlying groupoid is
discrete. -/
@[expose] def IsDiscreteB2Z2 (X : B2Z2Grpd.{u}) : Prop :=
  IsDiscreteGroupoid X.carrier

/-- The object property of discrete (`0`-truncated) objects in `B2Z2Grpd`. -/
abbrev DiscreteB2Z2Property : ObjectProperty B2Z2Grpd.{u} :=
  IsDiscreteB2Z2

/-- Every discrete (`0`-truncated) object of `B2Z2Grpd` automatically carries the trivial
`2`-action. -/
theorem isTrivial2Action_of_isDiscreteB2Z2 {X : B2Z2Grpd.{u}} (hX : IsDiscreteB2Z2 X) :
    IsTrivial2Action X :=
  fun x ↦ (hX x x).elim _ _

/-- `fixed2PointsFunctor` and `trivial2ActionFunctor` restrict to an equivalence of categories on
discrete (`0`-truncated) objects. -/
@[expose] def discreteEquivalence_b2Z2_grpd :
    DiscreteB2Z2Property.{u}.FullSubcategory ≌ DiscreteGroupoidProperty.{u}.FullSubcategory where
  functor :=
    { obj := fun X ↦ ⟨fixed2PointsFunctor.obj X.obj, fun a b ↦ X.property a.1 b.1⟩
      map := fun f ↦ ObjectProperty.homMk (fixed2PointsFunctor.map f.hom)
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  inverse :=
    { obj := fun G ↦ ⟨trivial2ActionFunctor.obj G.obj, G.property⟩
      map := fun f ↦ ObjectProperty.homMk (trivial2ActionFunctor.map f.hom)
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  unitIso := NatIso.ofComponents (fun X ↦
    ObjectProperty.isoMk _
      { hom :=
          ⟨{ obj := fun x ↦ ⟨x, isTrivial2Action_of_isDiscreteB2Z2 X.property x⟩
             map := fun α ↦ α
             map_id := fun _ ↦ rfl
             map_comp := fun _ _ ↦ rfl },
           fun x ↦ isTrivial2Action_of_isDiscreteB2Z2 X.property x⟩
        inv :=
          ⟨{ obj := fun a ↦ a.1
             map := fun α ↦ α
             map_id := fun _ ↦ rfl
             map_comp := fun _ _ ↦ rfl },
           fun a ↦ a.2.symm⟩
        hom_inv_id := rfl
        inv_hom_id := rfl })
    (fun {X Y} f ↦ by
      ext1
      apply B2Z2Grpd.Hom.ext
      rfl)
  counitIso := NatIso.ofComponents (fun G ↦
    ObjectProperty.isoMk _
      { hom :=
          { obj := fun a ↦ a.1
            map := fun α ↦ α
            map_id := fun _ ↦ rfl
            map_comp := fun _ _ ↦ rfl }
        inv :=
          { obj := fun g ↦ ⟨g, rfl⟩
            map := fun α ↦ α
            map_id := fun _ ↦ rfl
            map_comp := fun _ _ ↦ rfl }
        hom_inv_id := rfl
        inv_hom_id := rfl })
    (fun {G H} f ↦ by
      ext1
      rfl)
  functor_unitIso_comp := fun _ ↦ rfl

/-- The classifying groupoid `B(ℤ/2ℤ)` with a single object in universe `u` and automorphism group
`Z2.{u}`. -/
inductive Z2Star : Type u where
  | star : Z2Star

instance : Groupoid.{u} Z2Star.{u} where
  Hom _ _ := Z2.{u}
  id _ := (1 : Z2.{u})
  comp g h := h * g
  inv g := g⁻¹
  id_comp g := mul_one g
  comp_id g := one_mul g
  assoc f g h := (mul_assoc h g f).symm
  inv_comp g := mul_inv_cancel g
  comp_inv g := inv_mul_cancel g

/-- The nontrivial `1`-truncated `ℤ/2ℤ`-gerbe `bZ2Gerbe : B2Z2Grpd`: the classifying groupoid
`Z2Star` (`B(ℤ/2ℤ)` in universe `u`) equipped with the nontrivial central involution
`σ_* = z2Gen`. -/
@[expose] def bZ2Gerbe : B2Z2Grpd.{u} where
  carrier := Grpd.of Z2Star.{u}
  involution :=
    NatIso.ofComponents
      (fun x ↦ match x with
        | .star =>
          { hom := (z2Gen.{u} : Z2Star.star ⟶ Z2Star.star)
            inv := (z2Gen.{u} : Z2Star.star ⟶ Z2Star.star)
            hom_inv_id := z2Gen_mul_self
            inv_hom_id := z2Gen_mul_self })
      (fun {x y} g ↦ by
        rcases x with ⟨⟩
        rcases y with ⟨⟩
        let g' : Z2.{u} := g
        exact mul_comm z2Gen.{u} g')
  involution_sq := by
    ext x
    cases x
    exact z2Gen_mul_self

/-- `bZ2Gerbe` does NOT carry the trivial `2`-action. -/
theorem not_isTrivial2Action_bZ2Gerbe : ¬ IsTrivial2Action bZ2Gerbe.{u} := by
  intro h
  exact z2Gen_ne_one (h Z2Star.star)

/-- `bZ2Gerbe` is NOT discrete (`0`-truncated): it has two distinct automorphisms `1 ≠ z2Gen`. -/
theorem not_isDiscreteB2Z2_bZ2Gerbe : ¬ IsDiscreteB2Z2 bZ2Gerbe.{u} :=
  fun h ↦ not_isTrivial2Action_bZ2Gerbe (isTrivial2Action_of_isDiscreteB2Z2 h)

/-- `bZ2Gerbe` has no `2`-fixed points (`fixed2PointsFunctor.obj bZ2Gerbe` is empty). -/
theorem isEmpty_fixed2Points_bZ2Gerbe : IsEmpty (fixed2PointsFunctor.{u}.obj bZ2Gerbe.{u}) :=
  ⟨fun p ↦ by rcases p with ⟨⟨⟩, hp⟩; exact z2Gen_ne_one hp⟩

/-- `bZ2Gerbe` does NOT belong to the algebraic image of `trivial2ActionFunctor`. -/
theorem not_mem_b2Z2ImageObjects_bZ2Gerbe : ¬ b2Z2ImageObjects.{u} bZ2Gerbe.{u} := by
  rw [b2Z2ImageObjects_eq_trivial2ActionProperty]
  exact not_isTrivial2Action_bZ2Gerbe

/-- Even closing `trivial2ActionFunctor(Grpd)` under ALL `u`-small colimits AND ALL `u`-small
limits never reaches `bZ2Gerbe`. -/
theorem not_mem_allSmallLimitsColimitsClosure_bZ2Gerbe :
    ¬ (∀ P : ObjectProperty B2Z2Grpd.{u},
        (∀ G : Grpd.{u, u}, P (trivial2ActionFunctor.{u}.obj G)) →
        IsStableUnderSmallColimitsOrdinary.{u} P →
        IsStableUnderSmallLimitsOrdinary.{u} P →
        P bZ2Gerbe.{u}) :=
  fun h ↦ not_isTrivial2Action_bZ2Gerbe
    (h trivial2ActionProperty isTrivial2Action_trivial2ActionFunctor
      isStableUnderSmallColimits_trivial2ActionProperty
      isStableUnderSmallLimits_trivial2ActionProperty)

/-- `trivial2ActionFunctor` is NOT essentially surjective. -/
theorem not_essSurj_trivial2ActionFunctor : ¬ trivial2ActionFunctor.{u}.EssSurj := by
  intro h
  obtain ⟨G, ⟨i⟩⟩ := h.mem_essImage bZ2Gerbe.{u}
  exact not_isTrivial2Action_bZ2Gerbe
    (isTrivial2Action_of_iso i (isTrivial2Action_trivial2ActionFunctor G))

/-- `trivial2ActionFunctor` is NOT an equivalence of categories. -/
theorem not_isEquivalence_trivial2ActionFunctor :
    ¬ trivial2ActionFunctor.{u}.IsEquivalence :=
  fun h ↦ not_essSurj_trivial2ActionFunctor h.essSurj

/-- `fixed2PointsFunctor` is NOT an equivalence of categories. -/
theorem not_isEquivalence_fixed2PointsFunctor :
    ¬ fixed2PointsFunctor.{u}.IsEquivalence := by
  intro h
  have hIso : trivial2ActionFunctor.{u} ≅ fixed2PointsFunctor.{u}.inv :=
    trivialFixed2Adjunction.{u}.leftAdjointUniq
      fixed2PointsFunctor.{u}.asEquivalence.symm.toAdjunction
  have : trivial2ActionFunctor.{u}.IsEquivalence := Functor.isEquivalence_of_iso hIso.symm
  exact not_isEquivalence_trivial2ActionFunctor this

/-- **Unconditional `2`-topos / groupoid-level `k = 2` failure theorem (HTT Remark 6.3.6.9).**
The geometric morphism `B²(ℤ/2ℤ) → Grpd` (`trivial2ActionFunctor ⊣ fixed2PointsFunctor`, with
`trivial2ActionFunctor` preserving all limits and colimits via `killTrivial2Adjunction`) has
fully faithful inverse image and induces an equivalence on discrete (`0`-truncated) objects, yet is
neither algebraic nor an equivalence (witnessed by the `1`-truncated `ℤ/2ℤ`-gerbe `bZ2Gerbe` lying
outside the closure under all small limits and colimits). -/
theorem k_eq_two_groupoid_failure_b2Z2ToGrpd :
    trivial2ActionFunctor.{u}.Full ∧
    trivial2ActionFunctor.{u}.Faithful ∧
    Nonempty (DiscreteB2Z2Property.{u}.FullSubcategory ≌
      DiscreteGroupoidProperty.{u}.FullSubcategory) ∧
    ¬ (∀ X : B2Z2Grpd.{u}, b2Z2ImageObjects.{u} X) ∧
    ¬ trivial2ActionFunctor.{u}.EssSurj :=
  ⟨full_trivial2ActionFunctor,
   faithful_trivial2ActionFunctor,
   ⟨discreteEquivalence_b2Z2_grpd⟩,
   fun h ↦ not_mem_b2Z2ImageObjects_bZ2Gerbe (h bZ2Gerbe.{u}),
   not_essSurj_trivial2ActionFunctor⟩

end GroupoidLevelKEqTwo

/-! ### Part 3: ∞-topos étale contrast (why `𝒮_{/K(ℤ/2ℤ, 2)} → 𝒮` is algebraic in ∞-topoi) -/

section EtaleContrast

/-- **∞-topos étale contrast for Remark 6.3.6.9.** Unlike its `2`-topos truncation
`B²(ℤ/2ℤ) → Grpd` (which has fully faithful inverse image and is non-algebraic), every étale
geometric morphism of ∞-topoi `π : X_{/U} → X` (in particular `𝒮_{/U} → 𝒮` for any object `U`,
such as `U = K(ℤ/2ℤ, 2)`) IS algebraic by HTT Proposition 6.3.6.4(1)
(`GeometricMorphism.IsEtale.isAlgebraic`). Consequently, `𝒮_{/K(ℤ/2ℤ, 2)} → 𝒮` does not refute
the ∞-topos form of Lurie's `k = 2` question; a genuine ∞-topos counterexample requires a
non-étale morphism. -/
theorem isAlgebraic_of_isEtale_contrast {X Y : SSet.{u + 1}}
    (π : GeometricMorphism.{u, u + 1} X Y) (hπ : π.IsEtale) : π.IsAlgebraic :=
  hπ.isAlgebraic

end EtaleContrast

end LocalicEnvelopeAlgebraicComparison

end

end HigherToposTheory
