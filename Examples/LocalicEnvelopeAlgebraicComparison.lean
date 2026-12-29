module

import HigherToposTheory.Chapter2.NCategories
import HigherToposTheory.Chapter6.LocalicEnvelopeAlgebraicComparison
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter7.OrdinaryNerveFilteredColimits
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.CategoryTheory.Groupoid.Discrete
import Mathlib.CategoryTheory.Limits.Lattice

/-!
# Examples for `LocalicEnvelopeAlgebraicComparison` (HTT Remark 6.3.6.9 & 6.4.5.7/6.4.5.8)

Concrete positive and negative witnesses exercising
`HigherToposTheory.Chapter6.LocalicEnvelopeAlgebraicComparison`:

1. **Unconditional `2`-localic envelope wiring on `spaces.{0}` (`𝒮`) and arbitrary finite `n`**:
   constructs the `2`-localic envelope `Y` of `τ≤1 𝒮` and the canonical geometric morphism
   `f : 𝒮 → Y` unconditionally via
   `exists_twoLocalicEnvelopeMorphism_isAlgebraic_of_satisfiesCorollary6367` and
   `satisfiesCorollary6367_spaces`, and exercises
   `exists_twoLocalicEnvelopeMorphism_isAlgebraic_of_isLocalic_unconditional` for every finite
   `n : ℕ` and any `n`-localic ∞-topos `X : SSet.{1}` (discharging `TruncatedEssentialSurjectivity`
   via mounted HTT Proposition 6.3.6.6).
2. **Unconditional `n ≤ 2` and `1`-localic envelope wiring on a 4-object `0`-localic sheaf topos**:
   for any Grothendieck topology `J` on `nerve (Set (Fin 2))` (the opens of the two-point discrete
   space), `siteSheaves J` is unconditionally `0`-localic, hence `1`-localic (`IsLocalic.of_le`),
   so both `exists_twoLocalicEnvelopeMorphism_isAlgebraic_of_isLocalic_of_le_two` (at `n = 0`) and
   `exists_oneLocalicEnvelopeMorphism_isAlgebraic_of_isLocalic_one` (positive `k = 2` regime) apply
   unconditionally, yielding algebraic equivalences to the `2`-localic and `1`-localic envelopes.
3. **Finite `m ≤ n` envelope pushforward on `τ≤2 𝒮` (`m = 2 ≤ n = 3`)**: applies
   `exists_nLocalicEnvelopePushforward` to the `3`-topos `τ≤2 𝒮` to produce a `2`-localic `3`-topos
   `Y` (`IsNLocalic 2 3 Y`) and a unique-up-to-homotopy geometric pushforward `τ≤2 𝒮 ⟶ Y` inducing
   an equivalence on `1`-truncated objects.
4. **Concrete `k = 2` strict ordinary groupoid-model witnesses and mapping-groupoid /
   homotopy-quotient comparison in `B2Z2Grpd.{0}`** (following `@u9lyfish`'s analysis on
   Hub `#4724`:
   https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4724#issuecomment-8123987883):
   - Positive discrete witness `discreteBoolB2Z2`: the discrete 2-object groupoid `Discrete Bool`
     with trivial `2`-action satisfies `IsDiscreteB2Z2`, `IsTrivial2Action`, and belongs to
     `b2Z2ImageObjects`.
   - Non-single-object moving negative witness `boolTimesBZ2Gerbe`: the 2-component groupoid
     `Discrete Bool × Z2Star` equipped with the nontrivial central involution `(𝟙, z2Gen)`
     has two distinct objects, no `2`-fixed points, and lies outside `b2Z2ImageObjects` (alongside
     `bZ2Gerbe`), separating `B²(ℤ/2ℤ)` from `Grpd` in the strict ordinary model.
   - Strict ordinary separating test: `discreteToIndiscreteBool` is both `Mono` and `Epi` yet not
     `IsIso` in `DiscreteGroupoidProperty.FullSubcategory`, and the naturally isomorphic point
     equivalences `indiscretePointFalse`, `indiscretePointTrue` have strict pullbacks `1` vs `∅`.
   - Homotopy-quotient equivalences with `Type u` (`discreteGroupoidNatIsoQuotientEquivType`,
     `discreteB2Z2NatIsoQuotientEquivType`), single-probe mapping-groupoid detection
     (`bZ2GerbeMappingGroupoidEquiv`, `isDiscreteB2Z2_iff_isDiscrete_bZ2GerbeMappingGroupoid`),
     lifted adjunction mapping-groupoid equivalences (`killTrivial2MappingGroupoidEquiv`,
     `trivialFixed2MappingGroupoidEquiv`, `trivial2ActionMappingGroupoidEquiv`), and
     equivariant-equivalence survival of the gerbe obstruction
     (`not_equivariantEquiv_trivial2Action_bZ2Gerbe`).
   - Central-involution whiskering and conditional homotopy-cone closure
     (`whiskerRight_centralInvolutionEnd_eq_id`, `isTrivial2Action_of_coneLegs_detect_modifications`),
     including a non-trivial pair of projection legs on `Z2Star × Z2Star` that jointly detect
     modifications on `𝟙 X` while neither projection detects modifications individually.
   - Mounted ∞-topos étale algebraicity via `GeometricMorphism.IsEtale.isAlgebraic` (HTT
     Proposition 6.3.6.4(1)).
-/

open CategoryTheory Limits Opposite SSet
open HigherToposTheory
open HigherToposTheory.LocalicAlgebraicComparison
open HigherToposTheory.LocalicEnvelopeAlgebraicComparison
open scoped Simplicial

namespace HigherToposTheory.Examples.LocalicEnvelopeAlgebraicComparison

noncomputable section

/-! ### 1. Unconditional `2`-localic envelope wiring on `spaces.{0}` (`𝒮`) -/

/-- The ∞-topos of spaces `𝒮` unconditionally admits a `2`-localic envelope `Y` for `τ≤1 𝒮` and
an algebraic canonical geometric morphism `f : 𝒮 → Y` inducing equivalences on `τ≤1`. -/
example :
    let : (truncatedObjects 1 spaces.{0} : SSet.{1}).Quasicategory :=
      fullSubcategory_quasicategory _
    ∃ (Y : SSet.{1}) (_ : IsLocalic.{0, 1} 2 Y)
      (e : (truncatedObjects 1 Y : SSet.{1}) ⟶ (truncatedObjects 1 spaces.{0} : SSet.{1}))
      (_ : categoricalEquivalences e)
      (f : GeometricMorphism.{0, 1} spaces.{0} Y),
      AreHomotopic (truncatedPushforward f 1 ≫ e) (𝟙 _) ∧
      categoricalEquivalences (truncatedPushforward f 1) ∧
      categoricalEquivalences (truncatedInverseImage f 1) ∧
      f.IsAlgebraic :=
  exists_twoLocalicEnvelopeMorphism_isAlgebraic_of_satisfiesCorollary6367
    isInfinityTopos_spaces.{0} satisfiesCorollary6367_spaces.{0}

/-- Every `n`-localic ∞-topos `X : SSet.{1}` (for arbitrary finite `n : ℕ`, including `n ≥ 3`)
unconditionally admits a `2`-localic envelope `Y` for `τ≤1 X` and an algebraic canonical geometric
morphism `f : X → Y` inducing equivalences on `τ≤1`. -/
example {X : SSet.{1}} {n : ℕ} (hX : IsLocalic.{0, 1} n X) :
    letI : X.Quasicategory := hX.isInfinityTopos.quasicategory
    letI : (truncatedObjects 1 X : SSet.{1}).Quasicategory := fullSubcategory_quasicategory _
    ∃ (Y : SSet.{1}) (_ : IsLocalic.{0, 1} 2 Y)
      (e : (truncatedObjects 1 Y : SSet.{1}) ⟶ (truncatedObjects 1 X : SSet.{1}))
      (_ : categoricalEquivalences e)
      (f : GeometricMorphism.{0, 1} X Y),
      AreHomotopic (truncatedPushforward f 1 ≫ e) (𝟙 _) ∧
      categoricalEquivalences (truncatedPushforward f 1) ∧
      categoricalEquivalences (truncatedInverseImage f 1) ∧
      f.IsAlgebraic :=
  exists_twoLocalicEnvelopeMorphism_isAlgebraic_of_isLocalic_unconditional hX

/-! ### 2. Unconditional `n ≤ 2` and `1`-localic envelope wiring on `Shv(Set (Fin 2), J)` -/

/-- For any Grothendieck topology `J` on `nerve (Set (Fin 2))`, `siteSheaves J` is `0`-localic,
hence `1`-localic by `IsLocalic.of_le`; its canonical `2`-localic and `1`-localic envelope
morphisms are unconditionally algebraic and categorical equivalences. -/
example (J : InfinityGrothendieckTopology (nerve (Set (Fin 2)))) :
    let X : SSet.{1} := (siteSheaves J : SSet.{1})
    have hX0 : IsLocalic.{0, 1} 0 X :=
      isLocalic_siteSheaves (isNCategory_zero_nerve (Set (Fin 2)))
        (FunctorFilteredColimits.admitsFiniteColimits_op_nerve (A := Set (Fin 2))) J
    let : X.Quasicategory := hX0.isInfinityTopos.quasicategory
    let : (truncatedObjects 1 X : SSet.{1}).Quasicategory := fullSubcategory_quasicategory _
    let : (truncatedObjects 0 X : SSet.{1}).Quasicategory := fullSubcategory_quasicategory _
    (∃ (Y : SSet.{1}) (_ : IsLocalic.{0, 1} 2 Y)
        (e : (truncatedObjects 1 Y : SSet.{1}) ⟶ (truncatedObjects 1 X : SSet.{1}))
        (_ : categoricalEquivalences e)
        (f : GeometricMorphism.{0, 1} X Y),
        f.IsAlgebraic ∧ categoricalEquivalences f.inverseImage ∧
          categoricalEquivalences f.pushforward) ∧
    (∃ (Y₁ : SSet.{1}) (_ : IsLocalic.{0, 1} 1 Y₁)
        (e₁ : (truncatedObjects 0 Y₁ : SSet.{1}) ⟶ (truncatedObjects 0 X : SSet.{1}))
        (_ : categoricalEquivalences e₁)
        (f₁ : GeometricMorphism.{0, 1} X Y₁),
        f₁.IsAlgebraic ∧ categoricalEquivalences f₁.inverseImage ∧
          categoricalEquivalences f₁.pushforward) := by
  let X : SSet.{1} := (siteSheaves J : SSet.{1})
  have hX0 : IsLocalic.{0, 1} 0 X :=
    isLocalic_siteSheaves (isNCategory_zero_nerve (Set (Fin 2)))
      (FunctorFilteredColimits.admitsFiniteColimits_op_nerve (A := Set (Fin 2))) J
  have hX1 : IsLocalic.{0, 1} 1 X := hX0.of_le (by omega)
  let : X.Quasicategory := hX0.isInfinityTopos.quasicategory
  let : (truncatedObjects 1 X : SSet.{1}).Quasicategory := fullSubcategory_quasicategory _
  let : (truncatedObjects 0 X : SSet.{1}).Quasicategory := fullSubcategory_quasicategory _
  constructor
  · obtain ⟨Y, hY, e, he, f, -, -, hAlg, hInv, hPush⟩ :=
      exists_twoLocalicEnvelopeMorphism_isAlgebraic_of_isLocalic_of_le_two (by omega) hX0
    exact ⟨Y, hY, e, he, f, hAlg, hInv, hPush⟩
  · obtain ⟨Y₁, hY₁, e₁, he₁, f₁, -, -, hAlg₁, hInv₁, hPush₁⟩ :=
      exists_oneLocalicEnvelopeMorphism_isAlgebraic_of_isLocalic_one hX1
    exact ⟨Y₁, hY₁, e₁, he₁, f₁, hAlg₁, hInv₁, hPush₁⟩

/-! ### 3. Finite `m ≤ n` envelope pushforward (`m = 2 ≤ n = 3` on `τ≤2 𝒮`) -/

/-- For the `3`-topos `X = τ≤2 𝒮`, `exists_nLocalicEnvelopePushforward` produces a `2`-localic
`3`-topos `Y` (`IsNLocalic 2 3 Y`) and a canonical geometric pushforward `X ⟶ Y` inducing an
equivalence on `1`-truncated objects. -/
example :
    let X : SSet.{1} := (truncatedObjects (((3 : ℕ) : ℤ) - 1) spaces.{0} : SSet.{1})
    let : X.Quasicategory := fullSubcategory_quasicategory _
    let : (truncatedObjects (((2 : ℕ) : ℤ) - 1) X : SSet.{1}).Quasicategory :=
      fullSubcategory_quasicategory _
    ∃ (Y : SSet.{1}) (_ : IsNLocalic.{0, 1} 2 3 Y)
      (e : (truncatedObjects (((2 : ℕ) : ℤ) - 1) Y : SSet.{1}) ⟶
        (truncatedObjects (((2 : ℕ) : ℤ) - 1) X : SSet.{1}))
      (_ : categoricalEquivalences e)
      (g : X ⟶ Y) (hg : IsGeometricPushforward g),
      categoricalEquivalences (truncatedObjectsMap g (((2 : ℕ) : ℤ) - 1)
        (hg.isTruncatedObject_map
          (isInfinityTopos_spaces.{0}.isNTopos_truncatedObjects 3).admitsFiniteColimits_op _)) := by
  obtain ⟨Y, hY, e, he, g, hg, -, hEq, -⟩ :=
    exists_nLocalicEnvelopePushforward (by omega : 2 ≤ 3)
      (isInfinityTopos_spaces.{0}.isNTopos_truncatedObjects 3)
  exact ⟨Y, hY, e, he, g, hg, hEq⟩

/-! ### 4. Concrete `k = 2` groupoid-level positive and negative witnesses in `B2Z2Grpd.{0}` -/

/-- Positive discrete witness: the 2-object discrete groupoid `Discrete Bool` equipped with the
trivial `2`-action. -/
def discreteBoolB2Z2 : B2Z2Grpd.{0} :=
  trivial2ActionFunctor.{0}.obj (Grpd.of (Discrete Bool))

/-- `discreteBoolB2Z2` is discrete (`0`-truncated), has trivial `2`-action, and lies in
`b2Z2ImageObjects`. -/
theorem discreteBoolB2Z2_mem_image :
    IsDiscreteB2Z2 discreteBoolB2Z2 ∧
    IsTrivial2Action discreteBoolB2Z2 ∧
    b2Z2ImageObjects.{0} discreteBoolB2Z2 := by
  refine ⟨fun (x y : Discrete Bool) ↦ CategoryTheory.Discrete.instSubsingletonDiscreteHom x y,
    isTrivial2Action_trivial2ActionFunctor _, ?_⟩
  rw [b2Z2ImageObjects_eq_trivial2ActionProperty]
  exact isTrivial2Action_trivial2ActionFunctor _

/-- Non-single-object negative witness: the 2-component groupoid `Discrete Bool × Z2Star`
equipped with the nontrivial central involution `(𝟙, z2Gen)`. -/
def boolTimesBZ2Gerbe : B2Z2Grpd.{0} where
  carrier := Grpd.of (Discrete Bool × Z2Star.{0})
  involution :=
    NatIso.ofComponents
      (fun x ↦
        { hom := (𝟙 x.1, (z2Gen.{0} : Z2Star.star ⟶ Z2Star.star))
          inv := (𝟙 x.1, (z2Gen.{0} : Z2Star.star ⟶ Z2Star.star))
          hom_inv_id := Prod.ext (Category.id_comp _) z2Gen_mul_self
          inv_hom_id := Prod.ext (Category.id_comp _) z2Gen_mul_self })
      (fun {x y} f ↦ by
        rcases x with ⟨b₁, ⟨⟩⟩
        rcases y with ⟨b₂, ⟨⟩⟩
        apply Prod.ext
        · exact (Category.comp_id f.1).trans (Category.id_comp f.1).symm
        · let g : Z2.{0} := f.2
          exact mul_comm z2Gen.{0} g)
  involution_sq := by
    ext x
    rcases x with ⟨b, ⟨⟩⟩
    exact Prod.ext (Category.id_comp _) z2Gen_mul_self

/-- `boolTimesBZ2Gerbe` has no `2`-fixed points and lies outside `b2Z2ImageObjects`. -/
theorem boolTimesBZ2Gerbe_not_mem_image :
    IsEmpty (fixed2PointsFunctor.{0}.obj boolTimesBZ2Gerbe) ∧
    ¬ b2Z2ImageObjects.{0} boolTimesBZ2Gerbe := by
  refine ⟨⟨fun p ↦ by
    rcases p with ⟨⟨b, ⟨⟩⟩, hp⟩
    exact z2Gen_ne_one (congrArg Prod.snd hp)⟩, ?_⟩
  rw [b2Z2ImageObjects_eq_trivial2ActionProperty]
  intro h
  exact z2Gen_ne_one (congrArg Prod.snd (h (Discrete.mk false, Z2Star.star)))

/-- Combined strict ordinary `1`-categorical `k = 2` groupoid-model summary witness in universe
`0`: fully faithful `trivial2ActionFunctor` whose restriction to strict ordinary thin groupoids is
an equivalence, reaching `discreteBoolB2Z2` while omitting both `bZ2Gerbe` and the 2-component
gerbe `boolTimesBZ2Gerbe`. -/
example :
    trivial2ActionFunctor.{0}.Full ∧
    trivial2ActionFunctor.{0}.Faithful ∧
    (∃ e : DiscreteGroupoidProperty.{0}.FullSubcategory ≌
        DiscreteB2Z2Property.{0}.FullSubcategory,
      e.functor ⋙ DiscreteB2Z2Property.{0}.ι =
        DiscreteGroupoidProperty.{0}.ι ⋙ trivial2ActionFunctor.{0}) ∧
    b2Z2ImageObjects.{0} discreteBoolB2Z2 ∧
    ¬ b2Z2ImageObjects.{0} bZ2Gerbe.{0} ∧
    ¬ b2Z2ImageObjects.{0} boolTimesBZ2Gerbe ∧
    ¬ trivial2ActionFunctor.{0}.EssSurj ∧
    ¬ fixed2PointsFunctor.{0}.IsEquivalence :=
  ⟨k_eq_two_groupoid_failure_b2Z2ToGrpd.1,
   k_eq_two_groupoid_failure_b2Z2ToGrpd.2.1,
   k_eq_two_groupoid_failure_b2Z2ToGrpd.2.2.1,
   discreteBoolB2Z2_mem_image.2.2,
   not_mem_b2Z2ImageObjects_bZ2Gerbe,
   boolTimesBZ2Gerbe_not_mem_image.2,
   k_eq_two_groupoid_failure_b2Z2ToGrpd.2.2.2.2,
   not_isEquivalence_fixed2PointsFunctor⟩

/-- Strict ordinary separating test witness at symbolic universe `u`: `discreteToIndiscreteBool` is
both `Mono` and `Epi` yet not `IsIso`, and the naturally isomorphic point equivalences
`indiscretePointFalse`, `indiscretePointTrue` have strict pullbacks `Discrete PUnit` (nonempty) vs
`Discrete PEmpty` (empty). -/
example :
    Mono discreteToIndiscreteBool.{u} ∧
    Epi discreteToIndiscreteBool.{u} ∧
    ¬ IsIso discreteToIndiscreteBool.{u} ∧
    Nonempty (@CategoryTheory.Iso (Discrete PUnit.{u + 1} ⥤ IndiscreteBool.{u}) _
      indiscretePointFalse.{u} indiscretePointTrue.{u}) ∧
    Nonempty (IsLimit strictPullbackCone_indiscretePoint_same.{u}) ∧
    Nonempty (IsLimit strictPullbackCone_indiscretePoint_diff.{u}) ∧
    Nonempty (strictPullbackCone_indiscretePoint_same.{u}.pt) ∧
    IsEmpty (strictPullbackCone_indiscretePoint_diff.{u}.pt) :=
  ⟨mono_discreteToIndiscreteBool,
   epi_discreteToIndiscreteBool,
   not_isIso_discreteToIndiscreteBool,
   ⟨indiscretePointFalseIsoTrue⟩,
   ⟨isLimit_strictPullbackCone_indiscretePoint_same⟩,
   ⟨isLimit_strictPullbackCone_indiscretePoint_diff⟩,
   ⟨Discrete.mk PUnit.unit⟩,
   ⟨fun x ↦ PEmpty.elim x.as⟩⟩

/-- Homotopy-quotient equivalences with `Type u`, single-probe mapping-groupoid detection, lifted
adjunction equivalences, equivariant-equivalence survival of `bZ2Gerbe`, and central-involution
whiskering at symbolic universe `u` (and on `boolTimesBZ2Gerbe` / `discreteBoolB2Z2`). -/
example (G : Grpd.{u, u}) (X : B2Z2Grpd.{u}) :
    Nonempty (CategoryTheory.Quotient natIsoHomRelGrpd.{u} ≌ Type u) ∧
    Nonempty (CategoryTheory.Quotient natIsoHomRelB2Z2.{u} ≌ Type u) ∧
    Nonempty (B2Z2Grpd.HomCat bZ2Gerbe.{u} X ≌ X.carrier) ∧
    Nonempty ((kill2ActionFunctor.{u}.obj X ⥤ G) ≌
      B2Z2Grpd.HomCat X (trivial2ActionFunctor.{u}.obj G)) ∧
    Nonempty (B2Z2Grpd.HomCat (trivial2ActionFunctor.{u}.obj G) X ≌
      (G ⥤ fixed2PointsFunctor.{u}.obj X)) ∧
    Nonempty ((G ⥤ G) ≌
      B2Z2Grpd.HomCat (trivial2ActionFunctor.{u}.obj G) (trivial2ActionFunctor.{u}.obj G)) ∧
    IsEmpty (B2Z2Grpd.EquivariantEquiv bZ2Gerbe.{u} (trivial2ActionFunctor.{u}.obj G)) :=
  ⟨⟨discreteGroupoidNatIsoQuotientEquivType⟩,
   ⟨discreteB2Z2NatIsoQuotientEquivType⟩,
   ⟨bZ2GerbeMappingGroupoidEquiv X⟩,
   ⟨killTrivial2MappingGroupoidEquiv X G⟩,
   ⟨trivialFixed2MappingGroupoidEquiv G X⟩,
   ⟨trivial2ActionMappingGroupoidEquiv G G⟩,
   not_equivariantEquiv_trivial2Action_bZ2Gerbe G⟩

/-- Concrete whiskering and single-probe detection check in universe `0`: the central involution on
`boolTimesBZ2Gerbe` is non-identity (`¬ IsTrivial2Action`), vanishes upon whiskering with any
morphism into `discreteBoolB2Z2`, and `bZ2GerbeMappingGroupoidEquiv` separates discrete
`discreteBoolB2Z2` from non-discrete `boolTimesBZ2Gerbe`. -/
example (F : boolTimesBZ2Gerbe ⟶ discreteBoolB2Z2) :
    B2Z2Grpd.whiskerRight (B2Z2Grpd.centralInvolutionEnd boolTimesBZ2Gerbe) F =
      𝟙 (⟨F⟩ : B2Z2Grpd.HomCat boolTimesBZ2Gerbe discreteBoolB2Z2) ∧
    (∀ (H₁ H₂ : B2Z2Grpd.HomCat bZ2Gerbe.{0} discreteBoolB2Z2), Subsingleton (H₁ ⟶ H₂)) ∧
    IsEmpty (B2Z2Grpd.EquivariantEquiv boolTimesBZ2Gerbe discreteBoolB2Z2) :=
  ⟨B2Z2Grpd.whiskerRight_centralInvolutionEnd_eq_id F discreteBoolB2Z2_mem_image.2.1,
   (isDiscreteB2Z2_iff_isDiscrete_bZ2GerbeMappingGroupoid discreteBoolB2Z2).1
     discreteBoolB2Z2_mem_image.1,
   ⟨fun e ↦ boolTimesBZ2Gerbe_not_mem_image.2 (by
     rw [b2Z2ImageObjects_eq_trivial2ActionProperty]
     exact isTrivial2Action_of_equivariantEquiv e discreteBoolB2Z2_mem_image.2.1)⟩⟩

/-- Non-trivial jointly-detecting cone-leg family for
`isTrivial2Action_of_coneLegs_detect_modifications`: on the non-discrete groupoid
`X = trivial2ActionFunctor (Z2Star × Z2Star)`, the two coordinate projections
`π false, π true : X ⟶ trivial2ActionFunctor Z2Star` jointly detect modifications on `𝟙 X`
(so `isTrivial2Action_of_coneLegs_detect_modifications` recovers `IsTrivial2Action X`), whereas
neither projection detects modifications individually. -/
example :
    let X : B2Z2Grpd.{0} := trivial2ActionFunctor.{0}.obj (Grpd.of (Z2Star.{0} × Z2Star.{0}))
    let Y : B2Z2Grpd.{0} := trivial2ActionFunctor.{0}.obj (Grpd.of Z2Star.{0})
    let π : Bool → (X ⟶ Y) := fun b ↦
      match b with
      | false => trivial2ActionFunctor.{0}.map (CategoryTheory.Prod.fst Z2Star.{0} Z2Star.{0})
      | true => trivial2ActionFunctor.{0}.map (CategoryTheory.Prod.snd Z2Star.{0} Z2Star.{0})
    (∃ α : (⟨𝟙 X⟩ : B2Z2Grpd.HomCat X X) ⟶ ⟨𝟙 X⟩,
      B2Z2Grpd.whiskerRight α (π false) = 𝟙 (⟨π false⟩ : B2Z2Grpd.HomCat X Y) ∧
      α ≠ 𝟙 (⟨𝟙 X⟩ : B2Z2Grpd.HomCat X X)) ∧
    (∃ α : (⟨𝟙 X⟩ : B2Z2Grpd.HomCat X X) ⟶ ⟨𝟙 X⟩,
      B2Z2Grpd.whiskerRight α (π true) = 𝟙 (⟨π true⟩ : B2Z2Grpd.HomCat X Y) ∧
      α ≠ 𝟙 (⟨𝟙 X⟩ : B2Z2Grpd.HomCat X X)) ∧
    IsTrivial2Action X := by
  let X : B2Z2Grpd.{0} := trivial2ActionFunctor.{0}.obj (Grpd.of (Z2Star.{0} × Z2Star.{0}))
  let Y : B2Z2Grpd.{0} := trivial2ActionFunctor.{0}.obj (Grpd.of Z2Star.{0})
  let π : Bool → (X ⟶ Y) := fun b ↦
    match b with
    | false => trivial2ActionFunctor.{0}.map (CategoryTheory.Prod.fst Z2Star.{0} Z2Star.{0})
    | true => trivial2ActionFunctor.{0}.map (CategoryTheory.Prod.snd Z2Star.{0} Z2Star.{0})
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨{ app := fun _ ↦ ((1 : Z2.{0}), z2Gen.{0})
              naturality := fun {x y} f ↦ by
                rcases x with ⟨⟨⟩, ⟨⟩⟩; rcases y with ⟨⟨⟩, ⟨⟩⟩
                let g₁ : Z2.{0} := f.1
                let g₂ : Z2.{0} := f.2
                apply Prod.ext
                · exact (one_mul g₁).trans (mul_one g₁).symm
                · exact mul_comm z2Gen.{0} g₂ }, ?_, ?_⟩
    · ext x; rfl
    · intro h
      have h0 := congrArg (fun τ : (⟨𝟙 X⟩ : B2Z2Grpd.HomCat X X) ⟶ ⟨𝟙 X⟩ ↦
        (τ.app (Z2Star.star, Z2Star.star)).2) h
      exact z2Gen_ne_one h0
  · refine ⟨{ app := fun _ ↦ (z2Gen.{0}, (1 : Z2.{0}))
              naturality := fun {x y} f ↦ by
                rcases x with ⟨⟨⟩, ⟨⟩⟩; rcases y with ⟨⟨⟩, ⟨⟩⟩
                let g₁ : Z2.{0} := f.1
                let g₂ : Z2.{0} := f.2
                apply Prod.ext
                · exact mul_comm z2Gen.{0} g₁
                · exact (one_mul g₂).trans (mul_one g₂).symm }, ?_, ?_⟩
    · ext x; rfl
    · intro h
      have h0 := congrArg (fun τ : (⟨𝟙 X⟩ : B2Z2Grpd.HomCat X X) ⟶ ⟨𝟙 X⟩ ↦
        (τ.app (Z2Star.star, Z2Star.star)).1) h
      exact z2Gen_ne_one h0
  · exact isTrivial2Action_of_coneLegs_detect_modifications (fun _ : Bool ↦ Y) π
      (fun _ ↦ isTrivial2Action_trivial2ActionFunctor _) fun α hα ↦ by
        ext x
        apply Prod.ext
        · exact congrArg (fun τ : (⟨π false⟩ : B2Z2Grpd.HomCat X Y) ⟶ ⟨π false⟩ ↦ τ.app x)
            (hα false)
        · exact congrArg (fun τ : (⟨π true⟩ : B2Z2Grpd.HomCat X Y) ⟶ ⟨π true⟩ ↦ τ.app x)
            (hα true)

/-- Mounted ∞-topos étale algebraicity (HTT Proposition 6.3.6.4(1)): every étale geometric
morphism `π : X → Y` of ∞-topoi is algebraic. -/
example {X Y : SSet.{1}} (π : GeometricMorphism.{0, 1} X Y) (hπ : π.IsEtale) :
    π.IsAlgebraic :=
  hπ.isAlgebraic

end

end HigherToposTheory.Examples.LocalicEnvelopeAlgebraicComparison
