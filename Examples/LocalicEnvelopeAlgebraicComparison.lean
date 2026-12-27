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

1. **Unconditional `2`-localic envelope wiring on `spaces.{0}` (`𝒮`)**: constructs the `2`-localic
   envelope `Y` of `τ≤1 𝒮` and the canonical geometric morphism `f : 𝒮 → Y` unconditionally via
   `exists_twoLocalicEnvelopeMorphism_isAlgebraic_of_satisfiesCorollary6367` and
   `satisfiesCorollary6367_spaces`, proving `IsLocalic 2 Y`, equivalence on `τ≤1`, and
   `f.IsAlgebraic`.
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
4. **Concrete `k = 2` groupoid-level positive and negative witnesses in `B2Z2Grpd.{0}`**:
   - Positive discrete witness `discreteBoolB2Z2`: the discrete 2-object groupoid `Discrete Bool`
     with trivial `2`-action satisfies `IsDiscreteB2Z2`, `IsTrivial2Action`, and belongs to
     `b2Z2ImageObjects`.
   - Non-single-object moving negative witness `boolTimesBZ2Gerbe`: the 2-component groupoid
     `Discrete Bool × Z2Star` equipped with the nontrivial central involution `(𝟙, z2Gen)`
     has two distinct objects, no `2`-fixed points, and lies outside `b2Z2ImageObjects` (alongside
     `bZ2Gerbe`), separating `B²(ℤ/2ℤ)` from `Grpd` even though the two have equivalent discrete
     subcategories (`discreteEquivalence_b2Z2_grpd`).
   - ∞-topos étale contrast via `isAlgebraic_of_isEtale_contrast`.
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

/-- Combined `k = 2` groupoid-level summary witness in universe `0`: fully faithful inverse image
inducing an equivalence on discrete objects, reaching `discreteBoolB2Z2` while omitting both
`bZ2Gerbe` and the 2-component gerbe `boolTimesBZ2Gerbe`. -/
example :
    trivial2ActionFunctor.{0}.Full ∧
    trivial2ActionFunctor.{0}.Faithful ∧
    Nonempty (DiscreteB2Z2Property.{0}.FullSubcategory ≌
      DiscreteGroupoidProperty.{0}.FullSubcategory) ∧
    b2Z2ImageObjects.{0} discreteBoolB2Z2 ∧
    ¬ b2Z2ImageObjects.{0} bZ2Gerbe.{0} ∧
    ¬ b2Z2ImageObjects.{0} boolTimesBZ2Gerbe ∧
    ¬ trivial2ActionFunctor.{0}.EssSurj ∧
    ¬ fixed2PointsFunctor.{0}.IsEquivalence :=
  ⟨full_trivial2ActionFunctor,
   faithful_trivial2ActionFunctor,
   ⟨discreteEquivalence_b2Z2_grpd⟩,
   discreteBoolB2Z2_mem_image.2.2,
   not_mem_b2Z2ImageObjects_bZ2Gerbe,
   boolTimesBZ2Gerbe_not_mem_image.2,
   not_essSurj_trivial2ActionFunctor,
   not_isEquivalence_fixed2PointsFunctor⟩

/-- ∞-topos étale contrast: every étale geometric morphism `π : X → Y` (in particular
`𝒮_{/U} → 𝒮`) is algebraic in ∞-topoi, contrasting with the non-algebraic `2`-topos morphism
`B²(ℤ/2ℤ) → Grpd`. -/
example {X Y : SSet.{1}} (π : GeometricMorphism.{0, 1} X Y) (hπ : π.IsEtale) :
    π.IsAlgebraic :=
  isAlgebraic_of_isEtale_contrast π hπ

end

end HigherToposTheory.Examples.LocalicEnvelopeAlgebraicComparison
