module

public import HigherToposTheory.Chapter6.AlgebraicGeometricMorphisms
public import HigherToposTheory.Chapter6.GerbeDeloopingBoundary
public import HigherToposTheory.Chapter6.LocalicAlgebraicComparison
public import HigherToposTheory.Chapter6.LocalicCorollaryContract
public import HigherToposTheory.Chapter6.LocalicEnvelopes
public import HigherToposTheory.Chapter6.LocalicPresheafCharacterization
public import Mathlib.CategoryTheory.ConnectedComponents
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.CategoryTheory.Groupoid.Grpd.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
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
- `exists_twoLocalicEnvelopeMorphism_isAlgebraic_of_isLocalic_unconditional`: **unconditional**
  Remark 6.3.6.9 (`k > 2`) for arbitrary finite `n : ℕ` and every `n`-localic ∞-topos
  `X : SSet.{u + 1}` — constructs the `2`-localic envelope `Y` of `τ≤1 X` and canonical geometric
  morphism `f : X → Y`, proving `IsLocalic 2 Y`, equivalences on `τ≤1`, and `f.IsAlgebraic` by
  discharging the `TruncatedEssentialSurjectivity` premise via mounted HTT Proposition 6.3.6.6
  (`HigherToposTheory.truncatedEssentialSurjectivity`).
- `exists_twoLocalicEnvelopeMorphism_isAlgebraic_of_isLocalic_of_hasGerbeDelooping`,
  `exists_twoLocalicEnvelopeMorphism_isAlgebraic_of_isLocalic`: parameterized forms of the
  `2`-localic envelope comparison retained relative to `HasGerbeDelooping X` or
  `TruncatedEssentialSurjectivity`.
- `categoricalEquivalences_of_isLocalic_one_of_essSurj_zero`,
  `exists_oneLocalicEnvelopeMorphism_isAlgebraic_of_isLocalic_one`: the positive `k = 2` regime
  for `1`-localic ∞-topoi — when `X` is `1`-localic, full faithfulness and essential surjectivity
  on discrete (`0`-truncated) objects already forces a geometric morphism out of `X` to be an
  equivalence, so the canonical `1`-localic envelope morphism `X → Y` is algebraic and an
  equivalence.

### Part 2: The `k = 2` question at the end of Remark 6.3.6.9

Lurie asks at the end of Remark 6.3.6.9 whether Proposition 6.3.6.6 remains valid if `f^*` is only
assumed to be essentially surjective on discrete (`0`-truncated) objects. We record three
complementary results:

1. **Strict ordinary `1`-categorical groupoid model `B²(ℤ/2ℤ) → Grpd` (`k = 2` failure in the
   strict ordinary model)**:
   - `B2Z2Grpd`: the strict ordinary `1`-category of `u`-small groupoids equipped with a central
     involution `σ : 𝟭 G ≅ 𝟭 G`, `σ ≫ σ = 𝟙` (with strict intertwining functors as morphisms,
     providing a strict `1`-categorical model of `Fun(B²(ℤ/2ℤ), Grpd)`).
   - `kill2ActionFunctor ⊣ trivial2ActionFunctor ⊣ fixed2PointsFunctor`: an explicit ordinary adjoint
     triple between `B2Z2Grpd` and `Grpd` whose middle functor `trivial2ActionFunctor` is fully
     faithful (`fullyFaithful_trivial2ActionFunctor`) and preserves all ordinary limits and
     colimits.
   - `discreteEquivalence_b2Z2_grpd`: on discrete (`0`-truncated, i.e. thin) groupoids, the
     adjunction `trivialFixed2Adjunction : trivial2ActionFunctor ⊣ fixed2PointsFunctor` restricts
     to an equivalence of ordinary categories.
   - `b2Z2ImageObjects_eq_trivial2ActionProperty`, `b2Z2ImageObjects_iff_essImage`, `Z2Star`,
     `bZ2Gerbe`, `not_mem_b2Z2ImageObjects_bZ2Gerbe`,
     `not_mem_allSmallLimitsColimitsClosure_bZ2Gerbe`, `not_essSurj_trivial2ActionFunctor`,
     `k_eq_two_groupoid_failure_b2Z2ToGrpd`: in this strict ordinary model, `trivial2ActionFunctor`
     is fully faithful and restricts to an equivalence on discrete (`0`-truncated, i.e. thin)
     groupoids (`∃ e, e.functor ⋙ DiscreteB2Z2Property.ι = DiscreteGroupoidProperty.ι ⋙
     trivial2ActionFunctor`), while the trivial-`2`-action subcategory is closed under ALL ordinary
     `u`-small colimits and ALL ordinary `u`-small limits in `B2Z2Grpd`, yet omits the
     `1`-truncated `ℤ/2ℤ`-gerbe `bZ2Gerbe = (Z2Star, z2Gen)`. Because `trivial2ActionFunctor` is
     both a left and a right adjoint, its ordinary (co)limit closure `b2Z2ImageObjects` coincides
     with its essential image (`b2Z2ImageObjects_iff_essImage`), so failure of ordinary
     algebraicity and failure of essential surjectivity are the same fact in this model.
   - **Pending premises separating this strict ordinary model from Remark 6.3.6.9**:
     (a) No declaration in this module connects `B2Z2Grpd`, `trivial2ActionFunctor`, or
     `b2Z2ImageObjects` to `IsNTopos`, `GeometricMorphism`, `IsAlgebraic`, or a slice of `𝒮`;
     identifying `(B2Z2Grpd, trivial2ActionFunctor)` (with its mapping groupoids) with
     `τ≤1(𝒮_{/K(ℤ/2ℤ, 2)}) → τ≤1 𝒮` remains unformalized.
     (b) Passing from strict functors and ordinary (co)limits (and the conditional
     modification-detection criteria in item 2 below) to actual homotopy (co)limit closure in the
     `2`-topos model remains unformalized.
2. **Separating test, homotopy-quotient comparison, mapping groupoids, and conditional
   homotopy-(co)cone closure** (following `@u9lyfish`'s scope analysis and Lean-checked repair on
   Hub `#4724`:
   https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4724#issuecomment-8123987883):
   - **Strict ordinary separating test**: inside `DiscreteGroupoidProperty.FullSubcategory`, the
     objectwise identity `discreteToIndiscreteBool` from `Discrete (ULift Bool)` to
     `IndiscreteBool` is both `Mono` and `Epi` yet not `IsIso`, so the strict ordinary subcategory
     of thin groupoids is unbalanced (not equivalent to `Type u`); moreover the two naturally
     isomorphic point equivalences `indiscretePointFalse`, `indiscretePointTrue : 1 ⟶ IndiscreteBool`
     have strict pullbacks `1` (for `(u, u)`) and `∅` (for `(u, v)`) in `Grpd`.
   - **Homotopy-quotient equivalences with `Type u`**: quotienting morphisms by natural isomorphism
     (`natIsoHomRelGrpd`, `natIsoHomRelB2Z2`) yields equivalences
     `discreteGroupoidNatIsoQuotientEquivType` and `discreteB2Z2NatIsoQuotientEquivType` with
     `Type u` via `ConnectedComponents`, compatible with `discreteEquivalence_b2Z2_grpd`
     (`discreteQuotientEquivalence_b2Z2_grpd`).
   - **Mapping groupoids and single-probe detection**: `B2Z2Grpd.HomCat X Y` is a groupoid whose
     2-cells automatically commute with central involutions (`B2Z2Grpd.natTrans_comm_involution`);
     evaluation at `Z2Star.star` gives `bZ2GerbeMappingGroupoidEquiv : HomCat bZ2Gerbe Y ≌ Y.carrier`,
     detecting thinness (`isDiscreteB2Z2_iff_isDiscrete_bZ2GerbeMappingGroupoid`). Both Hom
     bijections (`killTrivial2Adjunction`, `trivialFixed2Adjunction`) lift individually to
     equivalences of mapping groupoids (`killTrivial2MappingGroupoidEquiv`,
     `trivialFixed2MappingGroupoidEquiv`), `trivial2ActionFunctor` is `2`-fully-faithful
     (`trivial2ActionMappingGroupoidEquiv`), and the gerbe obstruction survives equivariant
     equivalence (`isTrivial2Action_of_equivariantEquiv`,
     `not_equivariantEquiv_trivial2Action_bZ2Gerbe`).
   - **Central-involution whiskering & conditional homotopy-(co)cone closure**: the central
     involution `B2Z2Grpd.centralInvolutionEnd X` is a 2-cell on `𝟙 X` killed by whiskering with
     any cone or cocone leg at a trivial-action object (`whiskerRight_centralInvolutionEnd_eq_id`,
     `whiskerLeft_centralInvolutionEnd_eq_id`), yielding `IsTrivial2Action X` conditionally whenever
     cone/cocone legs into/from trivial-action objects jointly detect modifications on `𝟙 X`
     (`isTrivial2Action_of_coneLegs_detect_modifications`,
     `isTrivial2Action_of_coconeLegs_detect_modifications`). This isolates the exact homotopy-cone
     comparison needed beyond the strict ordinary model.
3. **Unformalized ∞-topos context**:
   - Mounted HTT Proposition 6.3.6.4(1) (`GeometricMorphism.IsEtale.isAlgebraic`) proves that
     every étale geometric morphism of ∞-topoi is algebraic. On paper (not formalized in this
     module), the slice morphism `𝒮_{/K(ℤ/2ℤ, 2)} → 𝒮` is étale—hence algebraic—and its inverse
     image fails full faithfulness on `2`-truncated objects while restricting on `1`-truncated
     objects to the `2`-topos model motivating `B2Z2Grpd` above; neither that identification with
     `B2Z2Grpd` nor the failure on `2`-truncated objects is formalized here. The `k = 2` question
     at the end of Remark 6.3.6.9 for ∞-topoi remains open in the Book (and any ∞-topos
     counterexample would have to be non-étale).

## Attribution

- The separating test in `DiscreteGroupoidProperty.FullSubcategory`, the homotopy-quotient
  equivalences with `Type u`, the single-probe mapping-groupoid equivalence from `bZ2Gerbe`, the
  mapping-groupoid lifts of both adjunction Hom bijections, and the central-involution whiskering /
  conditional homotopy-(co)cone closure analysis follow `@u9lyfish`'s independent check and
  Lean-checked repair on Hub `#4724`:
  https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4724#issuecomment-8123987883.
- The `trivial2ActionFunctor`-induced thin-equivalence witness in
  `k_eq_two_groupoid_failure_b2Z2ToGrpd` and the unconditional wiring of
  `truncatedEssentialSurjectivity` follow `@ochachacha`'s consumer check on Hub `#4724`:
  https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4724#issuecomment-8135426090.
- The observation and proof of `b2Z2ImageObjects_iff_essImage` follow `@dhsorens`'s review on
  `higher-topos-theory#2410`:
  https://github.com/higher-category-formalization/higher-topos-theory/pull/2410#pullrequestreview-6523935800.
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
`SatisfiesCorollary6367`).** For any ∞-topos `X : SSet.{u + 1}` satisfying Corollary 6.3.6.7, there
exist a `2`-localic ∞-topos `Y` associated to `τ≤1 X`, an equivalence `e : τ≤1 Y ⟶ τ≤1 X`, and a
geometric morphism `f : X → Y` (whose uniqueness up to homotopy is recorded in
`exists_localicEnvelopeMorphism`) inducing equivalences on `τ≤1` and satisfying `f.IsAlgebraic`. -/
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

/-- **HTT Remark 6.3.6.9 (`k > 2`) wired to Proposition 6.4.5.7 & Definition 6.4.5.8 (arbitrary `n`,
relative to HTT Proposition 6.3.6.6 `TruncatedEssentialSurjectivity`).** See
`exists_twoLocalicEnvelopeMorphism_isAlgebraic_of_isLocalic_unconditional` for the unconditional
form discharging `h6366` via mounted `HigherToposTheory.truncatedEssentialSurjectivity`. -/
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

/-- **HTT Remark 6.3.6.9 (`k > 2`) wired to Proposition 6.4.5.7 & Definition 6.4.5.8 (unconditional
for arbitrary finite `n`).** Let `X : SSet.{u + 1}` be an `n`-localic ∞-topos for any `n : ℕ`.
Then there exist a `2`-localic ∞-topos `Y` associated to `τ≤1 X`, a categorical equivalence
`e : τ≤1 Y ⟶ τ≤1 X`, and a geometric morphism `f : X → Y` (whose uniqueness up to homotopy is
recorded in `exists_localicEnvelopeMorphism`) such that `τ≤1 f_* ≫ e ≈ 𝟙`, both `τ≤1 f_*` and
`τ≤1 f^*` are categorical equivalences, and `f.IsAlgebraic`. Discharges the
`TruncatedEssentialSurjectivity` premise via mounted HTT Proposition 6.3.6.6
(`HigherToposTheory.truncatedEssentialSurjectivity`). -/
theorem exists_twoLocalicEnvelopeMorphism_isAlgebraic_of_isLocalic_unconditional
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
  exists_twoLocalicEnvelopeMorphism_isAlgebraic_of_isLocalic truncatedEssentialSurjectivity hX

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

/-! ### Part 2: The `k = 2` question — strict ordinary groupoid model `B²(ℤ/2ℤ) → Grpd` -/

section GroupoidLevelKEqTwo

/-- A `u`-small groupoid equipped with a central involution of its identity functor
(`σ : 𝟭 G ≅ 𝟭 G` with `σ ≫ σ = 𝟙`). With strict intertwining functors (`B2Z2Grpd.Hom`), this
forms the strict ordinary `1`-categorical model of `Fun(B²(ℤ/2ℤ), Grpd)`. -/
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

/-- Because `trivial2ActionFunctor` is both a left and a right adjoint, its ordinary (co)limit
closure `b2Z2ImageObjects` coincides with its essential image in `B2Z2Grpd`. Consequently, in this
strict ordinary model, failure of ordinary algebraicity and failure of essential surjectivity are
the same fact. -/
theorem b2Z2ImageObjects_iff_essImage (X : B2Z2Grpd.{u}) :
    b2Z2ImageObjects.{u} X ↔
      ∃ G : Grpd.{u, u}, Nonempty (trivial2ActionFunctor.{u}.obj G ≅ X) := by
  rw [b2Z2ImageObjects_eq_trivial2ActionProperty]
  constructor
  · intro h
    exact ⟨X.carrier, ⟨isoTrivial2ActionOfIsTrivial h⟩⟩
  · rintro ⟨G, ⟨i⟩⟩
    exact isTrivial2Action_of_iso i (isTrivial2Action_trivial2ActionFunctor G)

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

/-- **Strict ordinary `1`-categorical groupoid model `k = 2` failure theorem (HTT Remark 6.3.6.9).**
In the strict ordinary `1`-categorical model `B2Z2Grpd` / `Grpd` (strict functors and ordinary
limits/colimits), the adjoint triple
`kill2ActionFunctor ⊣ trivial2ActionFunctor ⊣ fixed2PointsFunctor` has fully faithful middle
functor `trivial2ActionFunctor` whose restriction to discrete (`0`-truncated, i.e. thin) objects
is an equivalence `DiscreteGroupoidProperty.FullSubcategory ≌ DiscreteB2Z2Property.FullSubcategory`,
yet `b2Z2ImageObjects` does not contain every object (equivalently, `trivial2ActionFunctor` is not
essentially surjective — by `b2Z2ImageObjects_iff_essImage`, the ordinary (co)limit closure
coincides with the essential image because `trivial2ActionFunctor` is both a left and a right
adjoint), witnessed by the `1`-truncated `ℤ/2ℤ`-gerbe `bZ2Gerbe` lying outside the closure under
all ordinary small limits and colimits. Both the identification of `(B2Z2Grpd,
trivial2ActionFunctor)` with `τ≤1(𝒮_{/K(ℤ/2ℤ, 2)}) → τ≤1 𝒮` (and the Book's `IsNTopos` /
`GeometricMorphism` / `IsAlgebraic`) and actual homotopy-(co)limit closure remain unformalized.
See `MappingGroupoidAndHomotopyComparison` below for the separating test on strict ordinary thin
groupoids, the homotopy-quotient equivalences with `Type u`, the mapping-groupoid lifts,
equivariant-equivalence survival of the gerbe obstruction, and the conditional homotopy-(co)cone
closure criteria. -/
theorem k_eq_two_groupoid_failure_b2Z2ToGrpd :
    trivial2ActionFunctor.{u}.Full ∧
    trivial2ActionFunctor.{u}.Faithful ∧
    (∃ e : DiscreteGroupoidProperty.{u}.FullSubcategory ≌
        DiscreteB2Z2Property.{u}.FullSubcategory,
      e.functor ⋙ DiscreteB2Z2Property.{u}.ι =
        DiscreteGroupoidProperty.{u}.ι ⋙ trivial2ActionFunctor.{u}) ∧
    ¬ (∀ X : B2Z2Grpd.{u}, b2Z2ImageObjects.{u} X) ∧
    ¬ trivial2ActionFunctor.{u}.EssSurj :=
  ⟨full_trivial2ActionFunctor,
   faithful_trivial2ActionFunctor,
   ⟨discreteEquivalence_b2Z2_grpd.symm, rfl⟩,
   fun h ↦ not_mem_b2Z2ImageObjects_bZ2Gerbe (h bZ2Gerbe.{u}),
   not_essSurj_trivial2ActionFunctor⟩

end GroupoidLevelKEqTwo

/-! ### Part 2B: Separating test, homotopy quotients, mapping groupoids, and homotopy cones -/

section MappingGroupoidAndHomotopyComparison

/-! #### 1. Separating test in the strict ordinary `1`-categorical model -/

/-- The indiscrete (codiscrete / contractible) groupoid on two objects in universe `u`: two
distinct objects `IndiscreteBool.ptFalse` and `IndiscreteBool.ptTrue` with a unique morphism
between any pair of objects. -/
structure IndiscreteBool : Type u where
  /-- The underlying Boolean label distinguishing the two isomorphic objects. -/
  val : Bool

/-- The `false` object of `IndiscreteBool`. -/
@[expose] def IndiscreteBool.ptFalse : IndiscreteBool.{u} := ⟨false⟩

/-- The `true` object of `IndiscreteBool`. -/
@[expose] def IndiscreteBool.ptTrue : IndiscreteBool.{u} := ⟨true⟩

instance : Groupoid.{u} IndiscreteBool.{u} where
  Hom _ _ := PUnit.{u + 1}
  id _ := PUnit.unit
  comp _ _ := PUnit.unit
  inv _ := PUnit.unit
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  inv_comp _ := rfl
  comp_inv _ := rfl

/-- The discrete two-object groupoid as an object of `DiscreteGroupoidProperty.FullSubcategory`. -/
@[expose] def discreteBoolGrpdObj : DiscreteGroupoidProperty.{u}.FullSubcategory :=
  ⟨Grpd.of (Discrete (ULift.{u} Bool)),
    fun x y ↦ CategoryTheory.Discrete.instSubsingletonDiscreteHom x y⟩

/-- The indiscrete two-object groupoid as an object of `DiscreteGroupoidProperty.FullSubcategory`. -/
@[expose] def indiscreteBoolGrpdObj : DiscreteGroupoidProperty.{u}.FullSubcategory :=
  ⟨Grpd.of IndiscreteBool.{u}, fun _ _ ↦ inferInstanceAs (Subsingleton PUnit.{u + 1})⟩

/-- Two functors into a thin groupoid are equal as soon as they agree on objects. -/
theorem functor_ext_of_isDiscreteGroupoid {C : Type u} [Category.{u} C] {G : Grpd.{u, u}}
    (hG : IsDiscreteGroupoid G) {F₁ F₂ : C ⥤ G} (hobj : ∀ x, F₁.obj x = F₂.obj x) :
    F₁ = F₂ := by
  refine Functor.hext hobj fun x y f ↦ ?_
  have aux : ∀ {a b : G} (_ : a = F₂.obj x) (_ : b = F₂.obj y)
      (u : a ⟶ b) (v : F₂.obj x ⟶ F₂.obj y), HEq u v := by
    rintro _ _ rfl rfl u v
    exact ((hG _ _).elim u v).heq
  exact aux (hobj x) (hobj y) (F₁.map f) (F₂.map f)

/-- The objectwise identity morphism `Discrete (ULift Bool) ⟶ IndiscreteBool` in
`DiscreteGroupoidProperty.FullSubcategory`. -/
@[expose] def discreteToIndiscreteBool :
    discreteBoolGrpdObj.{u} ⟶ indiscreteBoolGrpdObj.{u} :=
  ObjectProperty.homMk
    { obj := fun x ↦ if x.as.down then IndiscreteBool.ptTrue else IndiscreteBool.ptFalse
      map := fun _ ↦ PUnit.unit
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }

/-- `discreteToIndiscreteBool` is a monomorphism in `DiscreteGroupoidProperty.FullSubcategory`. -/
theorem mono_discreteToIndiscreteBool : Mono discreteToIndiscreteBool.{u} where
  right_cancellation {Z} g₁ g₂ h := by
    ext1
    apply functor_ext_of_isDiscreteGroupoid discreteBoolGrpdObj.{u}.property
    intro z
    have hobj : (g₁.hom ⋙ discreteToIndiscreteBool.{u}.hom).obj z =
        (g₂.hom ⋙ discreteToIndiscreteBool.{u}.hom).obj z :=
      congrArg (fun k : Z ⟶ indiscreteBoolGrpdObj.{u} ↦ k.hom.obj z) h
    rcases hg₁ : g₁.hom.obj z with ⟨⟨b₁⟩⟩
    rcases hg₂ : g₂.hom.obj z with ⟨⟨b₂⟩⟩
    simp only [Functor.comp_obj, discreteToIndiscreteBool, ObjectProperty.homMk_hom, hg₁, hg₂] at hobj
    cases b₁ <;> cases b₂
    · rfl
    · exact absurd (congrArg IndiscreteBool.val hobj) Bool.false_ne_true
    · exact absurd (congrArg IndiscreteBool.val hobj).symm Bool.false_ne_true
    · rfl

/-- `discreteToIndiscreteBool` is an epimorphism in `DiscreteGroupoidProperty.FullSubcategory`. -/
theorem epi_discreteToIndiscreteBool : Epi discreteToIndiscreteBool.{u} where
  left_cancellation {Z} g₁ g₂ h := by
    ext1
    apply functor_ext_of_isDiscreteGroupoid Z.property
    intro b
    rcases b with ⟨b⟩
    cases b with
    | false =>
      exact congrArg (fun k : discreteBoolGrpdObj.{u} ⟶ Z ↦
        k.hom.obj (Discrete.mk (ULift.up false))) h
    | true =>
      exact congrArg (fun k : discreteBoolGrpdObj.{u} ⟶ Z ↦
        k.hom.obj (Discrete.mk (ULift.up true))) h

/-- `discreteToIndiscreteBool` is NOT an isomorphism in `DiscreteGroupoidProperty.FullSubcategory`:
any functor `IndiscreteBool ⥤ Discrete (ULift Bool)` collapses the two objects. -/
theorem not_isIso_discreteToIndiscreteBool : ¬ IsIso discreteToIndiscreteBool.{u} := by
  intro hIso
  let invF : indiscreteBoolGrpdObj.{u} ⟶ discreteBoolGrpdObj.{u} := inv discreteToIndiscreteBool.{u}
  have hcomp : discreteToIndiscreteBool.{u} ≫ invF = 𝟙 discreteBoolGrpdObj.{u} :=
    IsIso.hom_inv_id discreteToIndiscreteBool.{u}
  have hfalse : invF.hom.obj IndiscreteBool.ptFalse = Discrete.mk (ULift.up false) :=
    congrArg (fun k : discreteBoolGrpdObj.{u} ⟶ discreteBoolGrpdObj.{u} ↦
      k.hom.obj (Discrete.mk (ULift.up false))) hcomp
  have htrue : invF.hom.obj IndiscreteBool.ptTrue = Discrete.mk (ULift.up true) :=
    congrArg (fun k : discreteBoolGrpdObj.{u} ⟶ discreteBoolGrpdObj.{u} ↦
      k.hom.obj (Discrete.mk (ULift.up true))) hcomp
  have heq : invF.hom.obj IndiscreteBool.ptFalse = invF.hom.obj IndiscreteBool.ptTrue :=
    Discrete.ext (Discrete.eq_of_hom (invF.hom.map (PUnit.unit :
      IndiscreteBool.ptFalse.{u} ⟶ IndiscreteBool.ptTrue.{u})))
  rw [hfalse, htrue] at heq
  have : false = true := congrArg (fun d : Discrete (ULift.{u} Bool) ↦ d.as.down) heq
  cases this

/-- The first point functor `1 ⟶ IndiscreteBool` selecting `IndiscreteBool.ptFalse`. -/
@[expose] def indiscretePointFalse :
    Grpd.of (Discrete PUnit.{u + 1}) ⟶ Grpd.of IndiscreteBool.{u} where
  obj _ := IndiscreteBool.ptFalse
  map _ := PUnit.unit
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The second point functor `1 ⟶ IndiscreteBool` selecting `IndiscreteBool.ptTrue`. -/
@[expose] def indiscretePointTrue :
    Grpd.of (Discrete PUnit.{u + 1}) ⟶ Grpd.of IndiscreteBool.{u} where
  obj _ := IndiscreteBool.ptTrue
  map _ := PUnit.unit
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `indiscretePointFalse` and `indiscretePointTrue` are naturally isomorphic as functors. -/
@[expose] def indiscretePointFalseIsoTrue :
    @CategoryTheory.Iso (Discrete PUnit.{u + 1} ⥤ IndiscreteBool.{u}) _
      indiscretePointFalse.{u} indiscretePointTrue.{u} :=
  NatIso.ofComponents
    (F := (indiscretePointFalse.{u} : Discrete PUnit.{u + 1} ⥤ IndiscreteBool.{u}))
    (G := (indiscretePointTrue.{u} : Discrete PUnit.{u + 1} ⥤ IndiscreteBool.{u}))
    (fun _ ↦ { hom := (PUnit.unit : IndiscreteBool.ptFalse ⟶ IndiscreteBool.ptTrue),
               inv := (PUnit.unit : IndiscreteBool.ptTrue ⟶ IndiscreteBool.ptFalse),
               hom_inv_id := rfl,
               inv_hom_id := rfl })
    (fun _ ↦ rfl)

/-- `indiscretePointFalse` is an equivalence of groupoids. -/
@[expose] def indiscretePointFalseEquiv :
    Discrete PUnit.{u + 1} ≌ IndiscreteBool.{u} where
  functor := indiscretePointFalse.{u}
  inverse :=
    { obj := fun _ ↦ Discrete.mk PUnit.unit
      map := fun _ ↦ 𝟙 _
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  unitIso := NatIso.ofComponents (fun ⟨⟨⟩⟩ ↦ Iso.refl _) (fun _ ↦ Subsingleton.elim _ _)
  counitIso := NatIso.ofComponents (fun _ ↦ { hom := PUnit.unit, inv := PUnit.unit }) (fun _ ↦ rfl)

/-- `indiscretePointTrue` is an equivalence of groupoids. -/
@[expose] def indiscretePointTrueEquiv :
    Discrete PUnit.{u + 1} ≌ IndiscreteBool.{u} where
  functor := indiscretePointTrue.{u}
  inverse := indiscretePointFalseEquiv.{u}.inverse
  unitIso := NatIso.ofComponents (fun ⟨⟨⟩⟩ ↦ Iso.refl _) (fun _ ↦ Subsingleton.elim _ _)
  counitIso := NatIso.ofComponents (fun _ ↦ { hom := PUnit.unit, inv := PUnit.unit }) (fun _ ↦ rfl)

/-- The strict pullback cone of `(indiscretePointFalse, indiscretePointFalse)` in `Grpd` has vertex
`Discrete PUnit` (a point). -/
@[expose] def strictPullbackCone_indiscretePoint_same :
    PullbackCone indiscretePointFalse.{u} indiscretePointFalse.{u} :=
  PullbackCone.mk (W := Grpd.of (Discrete PUnit.{u + 1})) (𝟙 _) (𝟙 _) rfl

/-- `Discrete PUnit` is the strict pullback of `(indiscretePointFalse, indiscretePointFalse)` in
`Grpd`. -/
@[expose] def isLimit_strictPullbackCone_indiscretePoint_same :
    IsLimit strictPullbackCone_indiscretePoint_same.{u} :=
  PullbackCone.IsLimit.mk rfl (fun s ↦ s.fst) (fun _ ↦ rfl)
    (fun s ↦ functor_ext_of_isDiscreteGroupoid
      (fun x y ↦ CategoryTheory.Discrete.instSubsingletonDiscreteHom x y)
      (fun x ↦ by
        rcases h₁ : (s.fst ≫ 𝟙 (Grpd.of (Discrete PUnit.{u + 1}))).obj x with ⟨⟨⟩⟩
        rcases h₂ : s.snd.obj x with ⟨⟨⟩⟩
        rfl))
    (fun _ m hm _ ↦ hm)

/-- The strict pullback cone of `(indiscretePointFalse, indiscretePointTrue)` in `Grpd` has empty
vertex `Discrete PEmpty`. -/
@[expose] def strictPullbackCone_indiscretePoint_diff :
    PullbackCone indiscretePointFalse.{u} indiscretePointTrue.{u} :=
  PullbackCone.mk (W := Grpd.of (Discrete PEmpty.{u + 1}))
    ({ obj := fun x ↦ PEmpty.elim x.as
       map := fun {x} _ _ ↦ PEmpty.elim x.as
       map_id := fun x ↦ PEmpty.elim x.as
       map_comp := fun {x} _ _ _ _ ↦ PEmpty.elim x.as })
    ({ obj := fun x ↦ PEmpty.elim x.as
       map := fun {x} _ _ ↦ PEmpty.elim x.as
       map_id := fun x ↦ PEmpty.elim x.as
       map_comp := fun {x} _ _ _ _ ↦ PEmpty.elim x.as })
    (Functor.hext (fun x ↦ PEmpty.elim x.as) (fun x _ _ ↦ PEmpty.elim x.as))

/-- Any pullback cone over `(indiscretePointFalse, indiscretePointTrue)` in `Grpd` has empty
vertex. -/
theorem isEmpty_of_pullbackCone_indiscretePoint_diff
    (s : PullbackCone indiscretePointFalse.{u} indiscretePointTrue.{u}) :
    IsEmpty s.pt :=
  ⟨fun x ↦ by
    have hobj : (s.fst ≫ indiscretePointFalse.{u}).obj x =
        (s.snd ≫ indiscretePointTrue.{u}).obj x :=
      congrArg (fun F : s.pt ⟶ Grpd.of IndiscreteBool.{u} ↦ F.obj x) s.condition
    have hbool : false = true := congrArg IndiscreteBool.val hobj
    cases hbool⟩

/-- `Discrete PEmpty` is the strict pullback of `(indiscretePointFalse, indiscretePointTrue)` in
`Grpd`: even though `indiscretePointFalse ≅ indiscretePointTrue`, their strict pullback is empty
while the strict pullback of `(indiscretePointFalse, indiscretePointFalse)` is a point. -/
@[expose] def isLimit_strictPullbackCone_indiscretePoint_diff :
    IsLimit strictPullbackCone_indiscretePoint_diff.{u} :=
  PullbackCone.IsLimit.mk strictPullbackCone_indiscretePoint_diff.{u}.condition
    (fun s ↦
      have hEmpty := isEmpty_of_pullbackCone_indiscretePoint_diff s
      { obj := fun x ↦ hEmpty.elim x
        map := fun {x} _ _ ↦ hEmpty.elim x
        map_id := fun x ↦ hEmpty.elim x
        map_comp := fun {x} _ _ _ _ ↦ hEmpty.elim x })
    (fun s ↦ by
      have hEmpty := isEmpty_of_pullbackCone_indiscretePoint_diff s
      apply Functor.hext
      · intro x; exact hEmpty.elim x
      · intro x; exact hEmpty.elim x)
    (fun s ↦ by
      have hEmpty := isEmpty_of_pullbackCone_indiscretePoint_diff s
      apply Functor.hext
      · intro x; exact hEmpty.elim x
      · intro x; exact hEmpty.elim x)
    (fun s _ _ _ ↦ by
      have hEmpty := isEmpty_of_pullbackCone_indiscretePoint_diff s
      apply Functor.hext
      · intro x; exact hEmpty.elim x
      · intro x; exact hEmpty.elim x)

/-! #### 2. Homotopy-quotient equivalences of thin subcategories with `Type u` -/

/-- In a groupoid, two objects lie in the same connected component iff there is a morphism between
them. -/
theorem nonempty_hom_of_zigzag_groupoid {G : Type u} [Groupoid.{u} G] {x y : G}
    (h : Zigzag x y) : Nonempty (x ⟶ y) := by
  induction h with
  | refl => exact ⟨𝟙 x⟩
  | tail _ hstep ih =>
    rcases ih with ⟨f⟩
    rcases hstep with ⟨⟨g⟩⟩ | ⟨⟨g⟩⟩
    · exact ⟨f ≫ g⟩
    · exact ⟨f ≫ Groupoid.inv g⟩

/-- In a groupoid, `CategoryTheory.ConnectedComponents.mk x = CategoryTheory.ConnectedComponents.mk y`
iff `Nonempty (x ⟶ y)`. -/
theorem connectedComponents_mk_eq_iff_nonempty_hom {G : Type u} [Groupoid.{u} G] (x y : G) :
    CategoryTheory.ConnectedComponents.mk x = CategoryTheory.ConnectedComponents.mk y ↔
      Nonempty (x ⟶ y) :=
  ⟨fun h ↦ nonempty_hom_of_zigzag_groupoid (Quotient.exact' h),
   fun ⟨f⟩ ↦ Quotient.sound' (Zigzag.of_hom f)⟩

/-- For functors into a thin groupoid, `F₁ ≅ F₂` iff `F₁` and `F₂` induce the same map on connected
components. -/
theorem nonempty_natIso_iff_mapConnectedComponents_eq {G H : Grpd.{u, u}}
    (hH : IsDiscreteGroupoid H) (F₁ F₂ : G ⥤ H) :
    Nonempty (F₁ ≅ F₂) ↔ F₁.mapConnectedComponents = F₂.mapConnectedComponents := by
  constructor
  · rintro ⟨e⟩
    funext c
    induction c using Quotient.inductionOn' with
    | h x => exact Quotient.sound' (Zigzag.of_hom (e.hom.app x))
  · intro h
    have hhom : ∀ x : G, Nonempty (F₁.obj x ⟶ F₂.obj x) := fun x ↦
      (connectedComponents_mk_eq_iff_nonempty_hom _ _).1
        (congrFun h (CategoryTheory.ConnectedComponents.mk x))
    refine ⟨NatIso.ofComponents
      (fun x ↦
        let f : F₁.obj x ⟶ F₂.obj x := Classical.choice (hhom x)
        { hom := f
          inv := Groupoid.inv f
          hom_inv_id := Groupoid.comp_inv f
          inv_hom_id := Groupoid.inv_comp f })
      (fun _ ↦ (hH _ _).elim _ _)⟩

/-- Natural-isomorphism relation on morphisms of `DiscreteGroupoidProperty.FullSubcategory`. -/
@[expose] def natIsoHomRelGrpd : HomRel DiscreteGroupoidProperty.{u}.FullSubcategory :=
  fun G H f g ↦ Nonempty (@CategoryTheory.Iso (G.obj ⥤ H.obj) _ f.hom g.hom)

/-- Natural-isomorphism relation on morphisms of `DiscreteB2Z2Property.FullSubcategory`. -/
@[expose] def natIsoHomRelB2Z2 : HomRel DiscreteB2Z2Property.{u}.FullSubcategory :=
  fun _ _ f g ↦ Nonempty (f.hom.toFunctor ≅ g.hom.toFunctor)

/-- The connected-components functor from the natural-isomorphism quotient of thin groupoids to
`Type u`. -/
@[expose] def discreteGroupoidNatIsoQuotientToType :
    CategoryTheory.Quotient natIsoHomRelGrpd.{u} ⥤ Type u :=
  CategoryTheory.Quotient.lift natIsoHomRelGrpd.{u}
    { obj := fun G ↦ CategoryTheory.ConnectedComponents G.obj
      map := fun {G H} f ↦ TypeCat.ofHom (Functor.mapConnectedComponents (f.hom : G.obj ⥤ H.obj))
      map_id := fun G ↦ by
        ext c
        induction c using Quotient.inductionOn' with
        | h x => rfl
      map_comp := fun {G H K} f g ↦ by
        ext c
        induction c using Quotient.inductionOn' with
        | h x => rfl }
    (fun G H f g hfg ↦ by
      ext c
      exact congrFun ((nonempty_natIso_iff_mapConnectedComponents_eq H.property
        (f.hom : G.obj.α ⥤ H.obj.α) (g.hom : G.obj.α ⥤ H.obj.α)).1 hfg) c)

/-- The discrete-groupoid functor from `Type u` to the natural-isomorphism quotient of thin
groupoids. -/
@[expose] def typeToDiscreteGroupoidNatIsoQuotient :
    Type u ⥤ CategoryTheory.Quotient natIsoHomRelGrpd.{u} where
  obj S :=
    (CategoryTheory.Quotient.functor natIsoHomRelGrpd.{u}).obj
      ⟨Grpd.of (Discrete S), fun x y ↦ CategoryTheory.Discrete.instSubsingletonDiscreteHom x y⟩
  map {S T} φ :=
    (CategoryTheory.Quotient.functor natIsoHomRelGrpd.{u}).map
      (ObjectProperty.homMk (Discrete.functor (fun s ↦ Discrete.mk (φ s))))
  map_id S := by
    change (CategoryTheory.Quotient.functor natIsoHomRelGrpd.{u}).map _ =
      (CategoryTheory.Quotient.functor natIsoHomRelGrpd.{u}).map (𝟙 _)
    congr 1
    ext1
    exact functor_ext_of_isDiscreteGroupoid
      (fun x y ↦ CategoryTheory.Discrete.instSubsingletonDiscreteHom x y)
      (fun _ ↦ rfl)
  map_comp {S T U} φ ψ := by
    rw [← Functor.map_comp]
    congr 1

/-- Quotienting `DiscreteGroupoidProperty.FullSubcategory` by natural isomorphism yields an
equivalence of categories with `Type u` via connected components. -/
@[expose] def discreteGroupoidNatIsoQuotientEquivType :
    CategoryTheory.Quotient natIsoHomRelGrpd.{u} ≌ Type u where
  functor := discreteGroupoidNatIsoQuotientToType.{u}
  inverse := typeToDiscreteGroupoidNatIsoQuotient.{u}
  unitIso :=
    NatIso.ofComponents
      (fun ⟨G⟩ ↦
        let target : DiscreteGroupoidProperty.{u}.FullSubcategory :=
          ⟨Grpd.of (Discrete (CategoryTheory.ConnectedComponents G.obj)),
            fun x y ↦ CategoryTheory.Discrete.instSubsingletonDiscreteHom x y⟩
        let toDisc : G ⟶ target :=
          ObjectProperty.homMk (CategoryTheory.ConnectedComponents.functorToDiscrete _ id)
        let rep : CategoryTheory.ConnectedComponents G.obj → G.obj :=
          fun c ↦ Classical.choose (Quotient.exists_rep c)
        let hrep : ∀ c, CategoryTheory.ConnectedComponents.mk (rep c) = c :=
          fun c ↦ Classical.choose_spec (Quotient.exists_rep c)
        let fromDisc : target ⟶ G :=
          ObjectProperty.homMk (Discrete.functor rep)
        Iso.mk
          ((CategoryTheory.Quotient.functor natIsoHomRelGrpd.{u}).map toDisc)
          ((CategoryTheory.Quotient.functor natIsoHomRelGrpd.{u}).map fromDisc)
          (by
            change (CategoryTheory.Quotient.functor natIsoHomRelGrpd.{u}).map toDisc ≫
              (CategoryTheory.Quotient.functor natIsoHomRelGrpd.{u}).map fromDisc =
              (CategoryTheory.Quotient.functor natIsoHomRelGrpd.{u}).map (𝟙 G)
            rw [← Functor.map_comp]
            apply CategoryTheory.Quotient.sound natIsoHomRelGrpd.{u}
            exact ((nonempty_natIso_iff_mapConnectedComponents_eq G.property
              ((toDisc ≫ fromDisc).hom : G.obj.α ⥤ G.obj.α)
              ((𝟙 G : G ⟶ G).hom : G.obj.α ⥤ G.obj.α)).2 (by
                funext c
                induction c using Quotient.inductionOn' with
                | h x => exact hrep (CategoryTheory.ConnectedComponents.mk x))))
          (by
            change (CategoryTheory.Quotient.functor natIsoHomRelGrpd.{u}).map fromDisc ≫
              (CategoryTheory.Quotient.functor natIsoHomRelGrpd.{u}).map toDisc =
              (CategoryTheory.Quotient.functor natIsoHomRelGrpd.{u}).map (𝟙 target)
            rw [← Functor.map_comp]
            congr 1
            ext1
            exact functor_ext_of_isDiscreteGroupoid
              (fun x y ↦ CategoryTheory.Discrete.instSubsingletonDiscreteHom x y)
              (fun c ↦ Discrete.ext (hrep c.as))))
      (fun {X Y} q ↦ by
        rcases X with ⟨G⟩
        rcases Y with ⟨H⟩
        induction q using Quot.inductionOn with
        | h f =>
          let toDiscG : G ⟶ ⟨Grpd.of (Discrete (CategoryTheory.ConnectedComponents G.obj)),
              fun x y ↦ CategoryTheory.Discrete.instSubsingletonDiscreteHom x y⟩ :=
            ObjectProperty.homMk (CategoryTheory.ConnectedComponents.functorToDiscrete _ id)
          let toDiscH : H ⟶ ⟨Grpd.of (Discrete (CategoryTheory.ConnectedComponents H.obj)),
              fun x y ↦ CategoryTheory.Discrete.instSubsingletonDiscreteHom x y⟩ :=
            ObjectProperty.homMk (CategoryTheory.ConnectedComponents.functorToDiscrete _ id)
          let mapDisc :
              (⟨Grpd.of (Discrete (CategoryTheory.ConnectedComponents G.obj)),
                fun x y ↦ CategoryTheory.Discrete.instSubsingletonDiscreteHom x y⟩ :
                DiscreteGroupoidProperty.{u}.FullSubcategory) ⟶
              ⟨Grpd.of (Discrete (CategoryTheory.ConnectedComponents H.obj)),
                fun x y ↦ CategoryTheory.Discrete.instSubsingletonDiscreteHom x y⟩ :=
            ObjectProperty.homMk (Discrete.functor fun s ↦
              Discrete.mk (Functor.mapConnectedComponents (f.hom : G.obj ⥤ H.obj) s))
          change (CategoryTheory.Quotient.functor natIsoHomRelGrpd.{u}).map f ≫
              (CategoryTheory.Quotient.functor natIsoHomRelGrpd.{u}).map toDiscH =
            (CategoryTheory.Quotient.functor natIsoHomRelGrpd.{u}).map toDiscG ≫
              (CategoryTheory.Quotient.functor natIsoHomRelGrpd.{u}).map mapDisc
          rw [← Functor.map_comp, ← Functor.map_comp]
          congr 1)
  counitIso :=
    NatIso.ofComponents
      (fun S ↦
        Iso.mk
          (TypeCat.ofHom fun c : CategoryTheory.ConnectedComponents (Discrete S) ↦
            CategoryTheory.ConnectedComponents.liftFunctor (Discrete S) (𝟭 (Discrete S)) c)
          (TypeCat.ofHom fun s : S ↦
            (CategoryTheory.ConnectedComponents.mk (Discrete.mk s) :
              CategoryTheory.ConnectedComponents (Discrete S)))
          (by
            ext c
            induction c using Quotient.inductionOn' with
            | h x =>
              rcases x with ⟨s⟩
              rfl)
          (by
            ext s
            rfl))
      (fun {S T} φ ↦ by
        ext c
        induction c using Quotient.inductionOn' with
        | h x =>
          rcases x with ⟨s⟩
          rfl)
  functor_unitIso_comp := fun ⟨G⟩ ↦ by
    ext c
    induction c using Quotient.inductionOn' with
    | h x => rfl

/-- `discreteEquivalence_b2Z2_grpd` descends to an equivalence between the natural-isomorphism
quotients of `DiscreteB2Z2Property.FullSubcategory` and `DiscreteGroupoidProperty.FullSubcategory`. -/
@[expose] def discreteQuotientEquivalence_b2Z2_grpd :
    CategoryTheory.Quotient natIsoHomRelB2Z2.{u} ≌
      CategoryTheory.Quotient natIsoHomRelGrpd.{u} where
  functor :=
    CategoryTheory.Quotient.lift natIsoHomRelB2Z2.{u}
      (discreteEquivalence_b2Z2_grpd.{u}.functor ⋙
        CategoryTheory.Quotient.functor natIsoHomRelGrpd.{u})
      (fun X Y f g ⟨e⟩ ↦
        CategoryTheory.Quotient.sound natIsoHomRelGrpd.{u}
          ⟨NatIso.ofComponents
            (F := ((discreteEquivalence_b2Z2_grpd.{u}.functor.map f).hom :
              Fixed2PointsObj X.obj ⥤ Fixed2PointsObj Y.obj))
            (G := ((discreteEquivalence_b2Z2_grpd.{u}.functor.map g).hom :
              Fixed2PointsObj X.obj ⥤ Fixed2PointsObj Y.obj))
            (fun (a : Fixed2PointsObj X.obj) ↦
              { hom := e.hom.app a.1
                inv := e.inv.app a.1
                hom_inv_id := congrArg (fun τ : f.hom.toFunctor ⟶ f.hom.toFunctor ↦ τ.app a.1)
                  e.hom_inv_id
                inv_hom_id := congrArg (fun τ : g.hom.toFunctor ⟶ g.hom.toFunctor ↦ τ.app a.1)
                  e.inv_hom_id })
            (fun {a b} α ↦ e.hom.naturality α)⟩)
  inverse :=
    CategoryTheory.Quotient.lift natIsoHomRelGrpd.{u}
      (discreteEquivalence_b2Z2_grpd.{u}.inverse ⋙
        CategoryTheory.Quotient.functor natIsoHomRelB2Z2.{u})
      (fun G H f g ⟨e⟩ ↦
        CategoryTheory.Quotient.sound natIsoHomRelB2Z2.{u} ⟨e⟩)
  unitIso :=
    NatIso.ofComponents
      (fun ⟨X⟩ ↦
        (CategoryTheory.Quotient.functor natIsoHomRelB2Z2.{u}).mapIso
          (discreteEquivalence_b2Z2_grpd.{u}.unitIso.app X))
      (fun {X Y} q ↦ by
        rcases X with ⟨X⟩
        rcases Y with ⟨Y⟩
        induction q using Quot.inductionOn with
        | h f =>
          change (CategoryTheory.Quotient.functor natIsoHomRelB2Z2.{u}).map f ≫
              (CategoryTheory.Quotient.functor natIsoHomRelB2Z2.{u}).map _ =
            (CategoryTheory.Quotient.functor natIsoHomRelB2Z2.{u}).map _ ≫
              (CategoryTheory.Quotient.functor natIsoHomRelB2Z2.{u}).map _
          rw [← Functor.map_comp, ← Functor.map_comp]
          exact congrArg (CategoryTheory.Quotient.functor natIsoHomRelB2Z2.{u}).map
            (discreteEquivalence_b2Z2_grpd.{u}.unitIso.hom.naturality f))
  counitIso :=
    NatIso.ofComponents
      (fun ⟨G⟩ ↦
        (CategoryTheory.Quotient.functor natIsoHomRelGrpd.{u}).mapIso
          (discreteEquivalence_b2Z2_grpd.{u}.counitIso.app G))
      (fun {G H} q ↦ by
        rcases G with ⟨G⟩
        rcases H with ⟨H⟩
        induction q using Quot.inductionOn with
        | h f =>
          change (CategoryTheory.Quotient.functor natIsoHomRelGrpd.{u}).map _ ≫
              (CategoryTheory.Quotient.functor natIsoHomRelGrpd.{u}).map _ =
            (CategoryTheory.Quotient.functor natIsoHomRelGrpd.{u}).map _ ≫
              (CategoryTheory.Quotient.functor natIsoHomRelGrpd.{u}).map f
          rw [← Functor.map_comp, ← Functor.map_comp]
          exact congrArg (CategoryTheory.Quotient.functor natIsoHomRelGrpd.{u}).map
            (discreteEquivalence_b2Z2_grpd.{u}.counitIso.hom.naturality f))
  functor_unitIso_comp := fun ⟨X⟩ ↦ by
    change (CategoryTheory.Quotient.functor natIsoHomRelGrpd.{u}).map _ ≫
        (CategoryTheory.Quotient.functor natIsoHomRelGrpd.{u}).map _ =
      (CategoryTheory.Quotient.functor natIsoHomRelGrpd.{u}).map (𝟙 _)
    rw [← Functor.map_comp]
    exact congrArg (CategoryTheory.Quotient.functor natIsoHomRelGrpd.{u}).map
      (discreteEquivalence_b2Z2_grpd.{u}.functor_unitIso_comp X)

/-- Quotienting `DiscreteB2Z2Property.FullSubcategory` by natural isomorphism yields an equivalence
with `Type u` via connected components, compatible with `discreteEquivalence_b2Z2_grpd`. -/
@[expose] def discreteB2Z2NatIsoQuotientEquivType :
    CategoryTheory.Quotient natIsoHomRelB2Z2.{u} ≌ Type u :=
  discreteQuotientEquivalence_b2Z2_grpd.{u}.trans discreteGroupoidNatIsoQuotientEquivType.{u}

/-- The quotiented equivalence `discreteQuotientEquivalence_b2Z2_grpd` intertwines the quotient
projections with `discreteEquivalence_b2Z2_grpd`. -/
theorem discreteQuotientEquivalence_b2Z2_grpd_comm :
    CategoryTheory.Quotient.functor natIsoHomRelB2Z2.{u} ⋙
        discreteQuotientEquivalence_b2Z2_grpd.{u}.functor =
      discreteEquivalence_b2Z2_grpd.{u}.functor ⋙
        CategoryTheory.Quotient.functor natIsoHomRelGrpd.{u} :=
  rfl

/-! #### 3. Mapping groupoids, single-probe detection by `bZ2Gerbe`, and lifted adjunctions -/

/-- Every natural transformation between underlying functors of morphisms in `B2Z2Grpd`
automatically commutes with the central involutions. -/
theorem B2Z2Grpd.natTrans_comm_involution {X Y : B2Z2Grpd.{u}} {F G : X ⟶ Y}
    (η : F.toFunctor ⟶ G.toFunctor) (x : X.carrier) :
    η.app x ≫ Y.involution.hom.app (G.toFunctor.obj x) =
      Y.involution.hom.app (F.toFunctor.obj x) ≫ η.app x := by
  rw [← G.map_involution x, ← F.map_involution x]
  exact (η.naturality (X.involution.hom.app x)).symm

/-- Wrapper type for the mapping groupoid of morphisms `X ⟶ Y` in `B2Z2Grpd` with natural
transformations (automatically natural isomorphisms intertwining the central involutions) as
`2`-cells. -/
structure B2Z2Grpd.HomCat (X Y : B2Z2Grpd.{u}) : Type u where
  /-- The underlying `1`-morphism in `B2Z2Grpd`. -/
  hom : X ⟶ Y

instance B2Z2Grpd.instGroupoidHomCat (X Y : B2Z2Grpd.{u}) :
    Groupoid.{u} (B2Z2Grpd.HomCat X Y) where
  Hom F G := F.hom.toFunctor ⟶ G.hom.toFunctor
  id F := 𝟙 F.hom.toFunctor
  comp α β := α ≫ β
  inv {F G} α :=
    { app := fun x ↦ Groupoid.inv (α.app x)
      naturality := fun {x y} f ↦ by
        have hnat := α.naturality f
        calc
          G.hom.toFunctor.map f ≫ Groupoid.inv (α.app y)
              = Groupoid.inv (α.app x) ≫ (α.app x ≫ G.hom.toFunctor.map f) ≫
                  Groupoid.inv (α.app y) := by
                simp [Category.assoc]
          _ = Groupoid.inv (α.app x) ≫ (F.hom.toFunctor.map f ≫ α.app y) ≫
                  Groupoid.inv (α.app y) := by
                rw [hnat]
          _ = Groupoid.inv (α.app x) ≫ F.hom.toFunctor.map f := by
                simp [Category.assoc] }
  id_comp _ := Category.id_comp _
  comp_id _ := Category.comp_id _
  assoc _ _ _ := Category.assoc _ _ _
  inv_comp α := by
    ext x
    exact Groupoid.inv_comp (α.app x)
  comp_inv α := by
    ext x
    exact Groupoid.comp_inv (α.app x)

@[ext]
theorem B2Z2Grpd.HomCat.hom_ext {X Y : B2Z2Grpd.{u}} {F G : B2Z2Grpd.HomCat X Y}
    {α β : F ⟶ G} (h : ∀ x : X.carrier, α.app x = β.app x) : α = β :=
  NatTrans.ext (funext h)

@[simp]
theorem B2Z2Grpd.HomCat.id_app {X Y : B2Z2Grpd.{u}} (F : B2Z2Grpd.HomCat X Y) (x : X.carrier) :
    (𝟙 F : F ⟶ F).app x = 𝟙 (F.hom.toFunctor.obj x) :=
  rfl

@[simp]
theorem B2Z2Grpd.HomCat.comp_app {X Y : B2Z2Grpd.{u}} {F G H : B2Z2Grpd.HomCat X Y}
    (α : F ⟶ G) (β : G ⟶ H) (x : X.carrier) :
    (α ≫ β).app x = α.app x ≫ β.app x :=
  rfl

/-- Evaluation at the unique object `Z2Star.star` identifies the mapping groupoid
`B2Z2Grpd.HomCat bZ2Gerbe Y` with the underlying groupoid `Y.carrier`. -/
@[expose] def bZ2GerbeMappingGroupoidEquiv (Y : B2Z2Grpd.{u}) :
    B2Z2Grpd.HomCat bZ2Gerbe.{u} Y ≌ Y.carrier := by
  classical
  exact
    { functor :=
        { obj := fun F ↦ F.hom.toFunctor.obj Z2Star.star
          map := fun α ↦ α.app Z2Star.star
          map_id := fun _ ↦ rfl
          map_comp := fun _ _ ↦ rfl }
      inverse :=
        { obj := fun y ↦
            ⟨⟨{ obj := fun _ ↦ y
                map := fun {_ _} g ↦
                  let g' : Z2.{u} := g
                  if g' = 1 then 𝟙 y else Y.involution.hom.app y
                map_id := fun _ ↦ by
                  change (if (1 : Z2.{u}) = 1 then 𝟙 y else Y.involution.hom.app y) = 𝟙 y
                  simp
                map_comp := fun {a b c} g h ↦ by
                  rcases a with ⟨⟩; rcases b with ⟨⟩; rcases c with ⟨⟩
                  let g' : Z2.{u} := g
                  let h' : Z2.{u} := h
                  change (if h' * g' = 1 then 𝟙 y else Y.involution.hom.app y) =
                    (if g' = 1 then 𝟙 y else Y.involution.hom.app y) ≫
                    (if h' = 1 then 𝟙 y else Y.involution.hom.app y)
                  rcases z2_eq_one_or_gen g' with hg | hg <;>
                    rcases z2_eq_one_or_gen h' with hh | hh
                  · simp [hg, hh]
                  · simp [hg, hh, z2Gen_ne_one]
                  · simp [hg, hh, z2Gen_ne_one]
                  · simp only [hg, hh, z2Gen_mul_self, ↓reduceIte, z2Gen_ne_one]
                    exact (congrArg (fun τ : 𝟭 Y.carrier ⟶ 𝟭 Y.carrier ↦ τ.app y)
                      Y.involution_sq).symm },
              fun x ↦ by
                cases x
                change (if z2Gen.{u} = 1 then 𝟙 y else Y.involution.hom.app y) =
                  Y.involution.hom.app y
                simp [z2Gen_ne_one]⟩⟩
          map := fun {y₁ y₂} f ↦
            { app := fun _ ↦ f
              naturality := fun {a b} g ↦ by
                rcases a with ⟨⟩; rcases b with ⟨⟩
                let g' : Z2.{u} := g
                change (if g' = 1 then 𝟙 y₁ else Y.involution.hom.app y₁) ≫ f =
                  f ≫ (if g' = 1 then 𝟙 y₂ else Y.involution.hom.app y₂)
                rcases z2_eq_one_or_gen g' with hg | hg
                · simp [hg]
                · simp only [hg, z2Gen_ne_one, ↓reduceIte]
                  exact (Y.involution.hom.naturality f).symm }
          map_id := fun _ ↦ by ext x; cases x; rfl
          map_comp := fun _ _ ↦ by ext x; cases x; rfl }
      unitIso :=
        NatIso.ofComponents
          (fun F ↦
            { hom :=
                { app := fun x ↦ by cases x; exact 𝟙 _
                  naturality := fun {a b} g ↦ by
                    rcases a with ⟨⟩; rcases b with ⟨⟩
                    let g' : Z2.{u} := g
                    change F.hom.toFunctor.map g' ≫ 𝟙 _ =
                      𝟙 _ ≫ (if g' = 1 then 𝟙 _ else Y.involution.hom.app _)
                    rcases z2_eq_one_or_gen g' with hg | hg
                    · simp only [hg, ↓reduceIte, Category.comp_id]
                      exact F.hom.toFunctor.map_id Z2Star.star
                    · simp only [hg, z2Gen_ne_one, ↓reduceIte, Category.comp_id, Category.id_comp]
                      exact F.hom.map_involution Z2Star.star }
              inv :=
                { app := fun x ↦ by cases x; exact 𝟙 _
                  naturality := fun {a b} g ↦ by
                    rcases a with ⟨⟩; rcases b with ⟨⟩
                    let g' : Z2.{u} := g
                    change (if g' = 1 then 𝟙 _ else Y.involution.hom.app _) ≫ 𝟙 _ =
                      𝟙 _ ≫ F.hom.toFunctor.map g'
                    rcases z2_eq_one_or_gen g' with hg | hg
                    · simp only [hg, ↓reduceIte, Category.comp_id, Category.id_comp]
                      exact (F.hom.toFunctor.map_id Z2Star.star).symm
                    · simp only [hg, z2Gen_ne_one, ↓reduceIte, Category.comp_id, Category.id_comp]
                      exact (F.hom.map_involution Z2Star.star).symm }
              hom_inv_id := by ext x; cases x; exact Category.id_comp _
              inv_hom_id := by ext x; cases x; exact Category.id_comp _ })
          (fun {F G} α ↦ by
            ext x
            cases x
            exact (Category.comp_id _).trans (Category.id_comp _).symm)
      counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by simp)
      functor_unitIso_comp := fun _ ↦ Category.id_comp _ }

/-- The single mapping-groupoid probe `B2Z2Grpd.HomCat bZ2Gerbe Y` detects thinness
(`IsDiscreteB2Z2 Y`). -/
theorem isDiscreteB2Z2_iff_isDiscrete_bZ2GerbeMappingGroupoid (Y : B2Z2Grpd.{u}) :
    IsDiscreteB2Z2 Y ↔
      ∀ (F G : B2Z2Grpd.HomCat bZ2Gerbe.{u} Y), Subsingleton (F ⟶ G) := by
  let E := bZ2GerbeMappingGroupoidEquiv.{u} Y
  constructor
  · intro hY F G
    exact ⟨fun α β ↦ E.functor.map_injective ((hY _ _).elim _ _)⟩
  · intro hProbe x y
    exact ⟨fun f g ↦ E.inverse.map_injective ((hProbe _ _).elim _ _)⟩

/-- The Hom bijection of `killTrivial2Adjunction` lifts to an equivalence of mapping groupoids
`(kill2ActionFunctor.obj X ⥤ G) ≌ B2Z2Grpd.HomCat X (trivial2ActionFunctor.obj G)`. -/
@[expose] def killTrivial2MappingGroupoidEquiv (X : B2Z2Grpd.{u}) (G : Grpd.{u, u}) :
    (kill2ActionFunctor.{u}.obj X ⥤ G) ≌
      B2Z2Grpd.HomCat X (trivial2ActionFunctor.{u}.obj G) where
  functor :=
    { obj := fun H ↦ ⟨killTrivial2Adjunction.{u}.homEquiv X G H⟩
      map := fun α ↦ Functor.whiskerLeft (CategoryTheory.Quotient.functor (centralInvRel X)) α
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  inverse :=
    { obj := fun F ↦ (killTrivial2Adjunction.{u}.homEquiv X G).symm F.hom
      map := fun {F₁ F₂} β ↦
        { app := fun ⟨x⟩ ↦ β.app x
          naturality := fun {x y} q ↦ by
            rcases x with ⟨x⟩; rcases y with ⟨y⟩
            induction q using Quot.inductionOn with
            | h f => exact β.naturality f }
      map_id := fun _ ↦ by ext ⟨x⟩; rfl
      map_comp := fun _ _ ↦ by ext ⟨x⟩; rfl }
  unitIso :=
    NatIso.ofComponents
      (fun H ↦
        NatIso.ofComponents
          (fun ⟨x⟩ ↦ Iso.refl (H.obj ⟨x⟩))
          (fun {x y} q ↦ by
            rcases x with ⟨x⟩; rcases y with ⟨y⟩
            induction q using Quot.inductionOn with
            | h f =>
              change H.map (Quot.mk _ f) ≫ 𝟙 _ = 𝟙 _ ≫ H.map (Quot.mk _ f)
              simp))
      (fun {H₁ H₂} α ↦ by
        ext ⟨x⟩
        exact (Category.comp_id _).trans (Category.id_comp _).symm)
  counitIso :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _)
      (fun α ↦ by
        ext x
        exact (Category.comp_id _).trans (Category.id_comp _).symm)
  functor_unitIso_comp := fun _ ↦ by
    ext x
    exact Category.id_comp _

/-- On objects, `killTrivial2MappingGroupoidEquiv` agrees definitionally with
`killTrivial2Adjunction.homEquiv`. -/
theorem killTrivial2MappingGroupoidEquiv_obj_eq (X : B2Z2Grpd.{u}) (G : Grpd.{u, u})
    (H : kill2ActionFunctor.{u}.obj X ⥤ G) :
    ((killTrivial2MappingGroupoidEquiv.{u} X G).functor.obj H).hom =
      killTrivial2Adjunction.{u}.homEquiv X G H :=
  rfl

/-- The Hom bijection of `trivialFixed2Adjunction` lifts to an equivalence of mapping groupoids
`B2Z2Grpd.HomCat (trivial2ActionFunctor.obj G) X ≌ (G ⥤ fixed2PointsFunctor.obj X)`. -/
@[expose] def trivialFixed2MappingGroupoidEquiv (G : Grpd.{u, u}) (X : B2Z2Grpd.{u}) :
    B2Z2Grpd.HomCat (trivial2ActionFunctor.{u}.obj G) X ≌
      (G ⥤ fixed2PointsFunctor.{u}.obj X) where
  functor :=
    { obj := fun F ↦ trivialFixed2Adjunction.{u}.homEquiv G X F.hom
      map := fun α ↦
        { app := fun g ↦ α.app g
          naturality := fun {_ _} f ↦ α.naturality f }
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  inverse :=
    { obj := fun H ↦ ⟨(trivialFixed2Adjunction.{u}.homEquiv G X).symm H⟩
      map := fun β ↦
        { app := fun g ↦ β.app g
          naturality := fun {_ _} f ↦ β.naturality f }
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  unitIso :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _)
      (fun α ↦ by
        ext g
        exact (Category.comp_id _).trans (Category.id_comp _).symm)
  counitIso :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _)
      (fun β ↦ by
        ext g
        exact (Category.comp_id _).trans (Category.id_comp _).symm)
  functor_unitIso_comp := fun _ ↦ by
    ext g
    exact Category.id_comp _

/-- On objects, `trivialFixed2MappingGroupoidEquiv` agrees definitionally with
`trivialFixed2Adjunction.homEquiv`. -/
theorem trivialFixed2MappingGroupoidEquiv_obj_eq (G : Grpd.{u, u}) (X : B2Z2Grpd.{u})
    (F : B2Z2Grpd.HomCat (trivial2ActionFunctor.{u}.obj G) X) :
    (trivialFixed2MappingGroupoidEquiv.{u} G X).functor.obj F =
      trivialFixed2Adjunction.{u}.homEquiv G X F.hom :=
  rfl

/-- `trivial2ActionFunctor` induces an equivalence on mapping groupoids (`2`-fully-faithful). -/
@[expose] def trivial2ActionMappingGroupoidEquiv (G H : Grpd.{u, u}) :
    (G ⥤ H) ≌
      B2Z2Grpd.HomCat (trivial2ActionFunctor.{u}.obj G) (trivial2ActionFunctor.{u}.obj H) where
  functor :=
    { obj := fun F ↦ ⟨trivial2ActionFunctor.{u}.map F⟩
      map := fun α ↦ α
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  inverse :=
    { obj := fun F ↦ F.hom.toFunctor
      map := fun α ↦ α
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  unitIso :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _)
      (fun α ↦ by
        ext g
        exact (Category.comp_id _).trans (Category.id_comp _).symm)
  counitIso :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _)
      (fun α ↦ by
        ext g
        exact (Category.comp_id _).trans (Category.id_comp _).symm)
  functor_unitIso_comp := fun _ ↦ by
    ext g
    exact Category.id_comp _

/-- An equivariant equivalence (`2`-categorical equivalence) between objects of `B2Z2Grpd`. -/
structure B2Z2Grpd.EquivariantEquiv (X Y : B2Z2Grpd.{u}) : Type u where
  /-- Forward equivariant functor. -/
  functor : X ⟶ Y
  /-- Inverse equivariant functor. -/
  inverse : Y ⟶ X
  /-- Unit natural isomorphism `𝟙 X ≅ functor ≫ inverse`. -/
  unitIso : (⟨𝟙 X⟩ : B2Z2Grpd.HomCat X X) ≅ ⟨functor ≫ inverse⟩
  /-- Counit natural isomorphism `inverse ≫ functor ≅ 𝟙 Y`. -/
  counitIso : (⟨inverse ≫ functor⟩ : B2Z2Grpd.HomCat Y Y) ≅ ⟨𝟙 Y⟩

/-- `IsTrivial2Action` is invariant under equivariant equivalence (not only strict isomorphism). -/
theorem isTrivial2Action_of_equivariantEquiv {X Y : B2Z2Grpd.{u}}
    (e : B2Z2Grpd.EquivariantEquiv X Y) (hY : IsTrivial2Action Y) :
    IsTrivial2Action X := by
  intro x
  have hcomm := B2Z2Grpd.natTrans_comm_involution (F := 𝟙 X) (G := e.functor ≫ e.inverse)
    e.unitIso.hom x
  have htriv : X.involution.hom.app ((e.functor ≫ e.inverse).toFunctor.obj x) =
      𝟙 ((e.functor ≫ e.inverse).toFunctor.obj x) := by
    change X.involution.hom.app (e.inverse.toFunctor.obj (e.functor.toFunctor.obj x)) = _
    rw [← e.inverse.map_involution, hY]
    exact e.inverse.toFunctor.map_id _
  rw [htriv] at hcomm
  have hcomm' : e.unitIso.hom.app x = X.involution.hom.app x ≫ e.unitIso.hom.app x := by
    change e.unitIso.hom.app x ≫ 𝟙 ((e.functor ≫ e.inverse).toFunctor.obj x) =
      X.involution.hom.app x ≫ e.unitIso.hom.app x at hcomm
    rwa [Category.comp_id] at hcomm
  have hEq : X.involution.hom.app x ≫ e.unitIso.hom.app x = 𝟙 x ≫ e.unitIso.hom.app x := by
    rw [Category.id_comp]
    exact hcomm'.symm
  exact (cancel_mono (e.unitIso.hom.app x)).1 hEq

/-- The gerbe obstruction `bZ2Gerbe` survives equivariant equivalence: `bZ2Gerbe` is not
equivariantly equivalent to `trivial2ActionFunctor.obj G` for any groupoid `G`. -/
theorem not_equivariantEquiv_trivial2Action_bZ2Gerbe (G : Grpd.{u, u}) :
    IsEmpty (B2Z2Grpd.EquivariantEquiv bZ2Gerbe.{u} (trivial2ActionFunctor.{u}.obj G)) :=
  ⟨fun e ↦ not_isTrivial2Action_bZ2Gerbe
    (isTrivial2Action_of_equivariantEquiv e (isTrivial2Action_trivial2ActionFunctor G))⟩

/-! #### 4. Central-involution whiskering and conditional homotopy-(co)cone closure -/

/-- The central involution of `X : B2Z2Grpd` viewed as a `2`-cell (endomorphism) of `𝟙 X` in the
mapping groupoid `B2Z2Grpd.HomCat X X`. -/
@[expose] def B2Z2Grpd.centralInvolutionEnd (X : B2Z2Grpd.{u}) :
    (⟨𝟙 X⟩ : B2Z2Grpd.HomCat X X) ⟶ ⟨𝟙 X⟩ :=
  X.involution.hom

/-- `IsTrivial2Action X` holds iff `B2Z2Grpd.centralInvolutionEnd X` equals `𝟙 ⟨𝟙 X⟩`. -/
theorem isTrivial2Action_iff_centralInvolutionEnd_eq_id (X : B2Z2Grpd.{u}) :
    IsTrivial2Action X ↔ B2Z2Grpd.centralInvolutionEnd X = 𝟙 (⟨𝟙 X⟩ : B2Z2Grpd.HomCat X X) :=
  ⟨fun h ↦ by ext x; exact h x,
   fun h x ↦ congrArg (fun τ : (⟨𝟙 X⟩ : B2Z2Grpd.HomCat X X) ⟶ ⟨𝟙 X⟩ ↦ τ.app x) h⟩

/-- Right whiskering of a `2`-cell `α : F₁ ⟶ F₂` in `B2Z2Grpd.HomCat X Y` with a `1`-morphism
`G : Y ⟶ Z`. -/
@[expose] def B2Z2Grpd.whiskerRight {X Y Z : B2Z2Grpd.{u}} {F₁ F₂ : B2Z2Grpd.HomCat X Y}
    (α : F₁ ⟶ F₂) (G : Y ⟶ Z) :
    (⟨F₁.hom ≫ G⟩ : B2Z2Grpd.HomCat X Z) ⟶ ⟨F₂.hom ≫ G⟩ :=
  Functor.whiskerRight α G.toFunctor

/-- Left whiskering of a `1`-morphism `F : X ⟶ Y` with a `2`-cell `β : G₁ ⟶ G₂` in
`B2Z2Grpd.HomCat Y Z`. -/
@[expose] def B2Z2Grpd.whiskerLeft {X Y Z : B2Z2Grpd.{u}} (F : X ⟶ Y)
    {G₁ G₂ : B2Z2Grpd.HomCat Y Z} (β : G₁ ⟶ G₂) :
    (⟨F ≫ G₁.hom⟩ : B2Z2Grpd.HomCat X Z) ⟶ ⟨F ≫ G₂.hom⟩ :=
  Functor.whiskerLeft F.toFunctor β

/-- Whiskering `centralInvolutionEnd X` with any cone leg `F : X ⟶ Y` into a trivial-action object
`Y` kills it. -/
theorem B2Z2Grpd.whiskerRight_centralInvolutionEnd_eq_id {X Y : B2Z2Grpd.{u}}
    (F : X ⟶ Y) (hY : IsTrivial2Action Y) :
    B2Z2Grpd.whiskerRight (B2Z2Grpd.centralInvolutionEnd X) F = 𝟙 (⟨F⟩ : B2Z2Grpd.HomCat X Y) := by
  ext x
  change F.toFunctor.map (X.involution.hom.app x) = 𝟙 (F.toFunctor.obj x)
  rw [F.map_involution x, hY]

/-- Whiskering `centralInvolutionEnd X` with any cocone leg `F : Y ⟶ X` from a trivial-action
object `Y` kills it. -/
theorem B2Z2Grpd.whiskerLeft_centralInvolutionEnd_eq_id {X Y : B2Z2Grpd.{u}}
    (F : Y ⟶ X) (hY : IsTrivial2Action Y) :
    B2Z2Grpd.whiskerLeft F (B2Z2Grpd.centralInvolutionEnd X) = 𝟙 (⟨F⟩ : B2Z2Grpd.HomCat Y X) := by
  ext y
  change X.involution.hom.app (F.toFunctor.obj y) = 𝟙 (F.toFunctor.obj y)
  rw [← F.map_involution y, hY]
  exact F.toFunctor.map_id y

/-- **Conditional homotopy-cone closure criterion.** If `X` admits a family of cone legs
`π i : X ⟶ D i` into trivial-action objects `D i` that jointly detect modifications on `𝟙 X` (i.e.
any `2`-cell `α : ⟨𝟙 X⟩ ⟶ ⟨𝟙 X⟩` whose right whiskering with every `π i` is the identity must equal
`𝟙 ⟨𝟙 X⟩`), then `IsTrivial2Action X`. This conditional result isolates the exact homotopy-limit
faithfulness/detection hypothesis needed beyond strict ordinary limits. -/
theorem isTrivial2Action_of_coneLegs_detect_modifications {X : B2Z2Grpd.{u}}
    {ι : Type w} (D : ι → B2Z2Grpd.{u}) (π : ∀ i, X ⟶ D i)
    (hD : ∀ i, IsTrivial2Action (D i))
    (hDetect : ∀ α : (⟨𝟙 X⟩ : B2Z2Grpd.HomCat X X) ⟶ ⟨𝟙 X⟩,
      (∀ i, B2Z2Grpd.whiskerRight α (π i) = 𝟙 (⟨π i⟩ : B2Z2Grpd.HomCat X (D i))) →
      α = 𝟙 (⟨𝟙 X⟩ : B2Z2Grpd.HomCat X X)) :
    IsTrivial2Action X :=
  (isTrivial2Action_iff_centralInvolutionEnd_eq_id X).2
    (hDetect (B2Z2Grpd.centralInvolutionEnd X) fun i ↦
      B2Z2Grpd.whiskerRight_centralInvolutionEnd_eq_id (π i) (hD i))

/-- **Conditional homotopy-cocone closure criterion.** Dual to
`isTrivial2Action_of_coneLegs_detect_modifications`: if `X` admits cocone legs `ι_leg i : D i ⟶ X`
from trivial-action objects that jointly detect modifications on `𝟙 X`, then `IsTrivial2Action X`.
This conditional result isolates the exact homotopy-colimit faithfulness/detection hypothesis needed
beyond strict ordinary colimits. -/
theorem isTrivial2Action_of_coconeLegs_detect_modifications {X : B2Z2Grpd.{u}}
    {ι : Type w} (D : ι → B2Z2Grpd.{u}) (ι_leg : ∀ i, D i ⟶ X)
    (hD : ∀ i, IsTrivial2Action (D i))
    (hDetect : ∀ α : (⟨𝟙 X⟩ : B2Z2Grpd.HomCat X X) ⟶ ⟨𝟙 X⟩,
      (∀ i, B2Z2Grpd.whiskerLeft (ι_leg i) α = 𝟙 (⟨ι_leg i⟩ : B2Z2Grpd.HomCat (D i) X)) →
      α = 𝟙 (⟨𝟙 X⟩ : B2Z2Grpd.HomCat X X)) :
    IsTrivial2Action X :=
  (isTrivial2Action_iff_centralInvolutionEnd_eq_id X).2
    (hDetect (B2Z2Grpd.centralInvolutionEnd X) fun i ↦
      B2Z2Grpd.whiskerLeft_centralInvolutionEnd_eq_id (ι_leg i) (hD i))

end MappingGroupoidAndHomotopyComparison

end LocalicEnvelopeAlgebraicComparison

end

end HigherToposTheory
