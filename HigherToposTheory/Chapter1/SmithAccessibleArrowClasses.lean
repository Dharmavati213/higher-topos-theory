module

public import HigherToposTheory.Chapter1.AccessibleSubcategories
public import HigherToposTheory.Chapter3.MarkedAnodyne
public import Mathlib.AlgebraicTopology.ModelCategory.Basic
public import Mathlib.CategoryTheory.Presentable.LocallyPresentable

import HigherToposTheory.Chapter1.AccessibleSubcategoryInverseImage
import all HigherToposTheory.Chapter1.CardinalAccessibleSurjectivity
import HigherToposTheory.Chapter1.OrdinaryLiftingTestFunctor
import HigherToposTheory.Chapter1.SmallObjectPreservation
import Mathlib.AlgebraicTopology.ModelCategory.Instances
import Mathlib.CategoryTheory.Presentable.Comma
import Mathlib.CategoryTheory.Presentable.SharplyLT.Lemmas

/-!
# Smith accessibility of model-category arrow classes

[HTT Corollary A.2.6.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=838)
(April 2017, printed pp. 820–821). The lifting tests for the two generating
sets give the full subcategories of fibrations and trivial fibrations.
The weak equivalences are the inverse image of the trivial fibrations
under the right factor of the generating trivial-cofibration factorization.
-/

@[expose] public section

open CategoryTheory Limits Cardinal MorphismProperty HomotopicalAlgebra

universe w v u

namespace HigherToposTheory

variable {C : Type u} [Category.{v} C]

private theorem isAccessibleSubcategory_rlp
    [HasColimitsOfSize.{w, w} C] {ρ : Cardinal.{w}} [Fact ρ.IsRegular]
    [IsCardinalAccessibleCategory C ρ] (K : MorphismProperty C) [IsSmall.{w} K]
    (hA : ∀ a : K.toSet, IsCardinalPresentable a.1.left ρ)
    (hB : ∀ a : K.toSet, IsCardinalPresentable a.1.right ρ) :
    IsAccessibleSubcategory.{w} (fun f : Arrow C ↦ K.rlp f.hom) := by
  -- Only the Hom types in the lifting tests are resized to the colimit universe.
  let e := ShrinkHoms.equivalence.{w} C
  let : HasColimitsOfSize.{w, w} (ShrinkHoms C) :=
    Adjunction.has_colimits_of_equivalence e.inverse
  let index : K.toSet ≃ Shrink.{w} K.toSet := equivShrink _
  let a (k : Shrink.{w} K.toSet) : K.toSet := index.symm k
  let T (k : Shrink.{w} K.toSet) :=
    e.functor.mapArrow ⋙ OrdinaryLiftingTest.functor (e.functor.map (K.homFamily (a k)))
  let F (k : Shrink.{w} K.toSet) := T k ⋙ Arrow.leftFunc
  let G (k : Shrink.{w} K.toSet) := T k ⋙ Arrow.rightFunc
  let α (k : Shrink.{w} K.toSet) : F k ⟶ G k :=
    Functor.whiskerLeft (T k) Arrow.leftToRight
  let (k : Shrink.{w} K.toSet) : (T k).IsCardinalAccessible ρ := by
    let := hA (a k)
    let := hB (a k)
    let := OrdinaryLiftingTest.isCardinalAccessible (e.functor.map (K.homFamily (a k))) ρ
    dsimp only [T]
    infer_instance
  let (k : Shrink.{w} K.toSet) : (F k).IsCardinalAccessible ρ := by
    dsimp only [F]
    infer_instance
  let (k : Shrink.{w} K.toSet) : (G k).IsCardinalAccessible ρ := by
    dsimp only [G]
    infer_instance
  have test_iff (f : Arrow C) (k : Shrink.{w} K.toSet) :
      Function.Surjective ((α k).app f) ↔ HasLiftingProperty (K.homFamily (a k)) f.hom :=
    (OrdinaryLiftingTest.surjective_iff_hasLiftingProperty _ _).trans
      (e.functor.hasLiftingProperty_iff_of_isEquivalence _ _)
  have hEq : (fun f : Arrow C ↦ K.rlp f.hom) =
      (fun f : Arrow C ↦ ∀ k, Function.Surjective ((α k).app f)) := by
    funext f
    apply propext
    refine ⟨fun h k ↦ (test_iff f k).2 (h _ (a k).property), ?_⟩
    intro h X Y i hi
    let k := index ⟨Arrow.mk i, hi⟩
    have hk : a k = ⟨Arrow.mk i, hi⟩ := index.symm_apply_apply _
    have hLift := (test_iff f k).1 (h k)
    rw [hk] at hLift
    exact hLift
  rw [hEq]
  exact isAccessibleSubcategory_of_cardinalFilteredColimitSurjectivity F G α (ρ := ρ)

/-- The final edge of a composable pair, with its actual commutative squares. -/
private def rightEdge : ComposableArrows C 2 ⥤ Arrow C where
  obj D := Arrow.mk (D.map' 1 2)
  map m := Arrow.homMk (m.app 1) (m.app 2)
    (m.naturality (homOfLE (by decide : (1 : Fin 3) ≤ 2))).symm

private instance {J : Type w} [SmallCategory J] [HasColimitsOfShape J C] :
    PreservesColimitsOfShape J (rightEdge (C := C)) where
  preservesColimit := ⟨fun hc ↦ ⟨
    Comma.fstSndJointlyReflectColimit (L := 𝟭 C) (R := 𝟭 C)
      (isColimitOfPreserves ((evaluation _ C).obj 1) hc)
      (isColimitOfPreserves ((evaluation _ C).obj 2) hc)⟩⟩

private theorem isKappaAccessibleSubcategory_enlarge
    {D : Type*} [Category* D] [HasColimitsOfSize.{w, w} D]
    {P : ObjectProperty D} {κ τ : Cardinal.{w}} [Fact κ.IsRegular] [Fact τ.IsRegular]
    [HasCardinalFilteredGenerator D τ] (hP : IsKappaAccessibleSubcategory P κ)
    (hle : κ ≤ τ) (hLocal : ContainsSmallFilteredSubcolimits P κ τ) :
    IsKappaAccessibleSubcategory P τ := by
  obtain ⟨_, hGenerators⟩ :=
    isKappaAccessibleSubcategory_of_containsSmallFilteredSubcolimits hle hP.closedUnderColimits hLocal
  exact ⟨fun J _ _ ↦ by
    let := IsCardinalFiltered.of_le J hle
    exact hP.closedUnderColimits J, hGenerators⟩

/-- HTT Corollary A.2.6.8 (Smith). The full subcategories of fibrations, trivial
fibrations, and weak equivalences in the original arrow category are accessible
at one regular cardinal. The generating sets are those of the given model
structure. -/
theorem smith_accessible_arrowClasses [ModelCategory C] [IsLocallyPresentable.{w} C]
    (I J : MorphismProperty C) [IsSmall.{w} I] [IsSmall.{w} J]
    (hI : cofibrations C = weakSaturation.{w} I)
    (hJ : trivialCofibrations C = weakSaturation.{w} J) :
    ∃ (τ : Cardinal.{w}) (_ : Fact τ.IsRegular),
      IsKappaAccessibleSubcategory (fun f : Arrow C ↦ fibrations C f.hom) τ ∧
      IsKappaAccessibleSubcategory (fun f : Arrow C ↦ trivialFibrations C f.hom) τ ∧
      IsKappaAccessibleSubcategory (fun f : Arrow C ↦ weakEquivalences C f.hom) τ := by
  let : HasColimitsOfSize.{w, w} (Arrow C) := ⟨fun _ _ ↦ Arrow.hasColimitsOfShape⟩
  obtain ⟨σ, _, hσ⟩ := IsLocallyPresentable.exists_cardinal.{w} C
  let : IsCardinalLocallyPresentable (Arrow C) σ := {}
  let : IsLocallyPresentable.{w} (Arrow C) := ⟨σ, inferInstance, inferInstance⟩
  let endpoints : (I.toSet ⊕ I.toSet) ⊕ (J.toSet ⊕ J.toSet) → C :=
    Sum.elim (Sum.elim (fun a ↦ a.1.left) (fun a ↦ a.1.right))
      (Sum.elim (fun a ↦ a.1.left) (fun a ↦ a.1.right))
  obtain ⟨β, _, hβ⟩ := (ObjectProperty.ofObj endpoints).le_isCardinalPresentable.{w}
  obtain ⟨ρ, _, hσρ, hβρ⟩ := SharplyLT.exists_of_pair σ β
  let : IsCardinalAccessibleCategory C ρ := hσρ.isCardinalAccessibleCategory C
  have hEndpoints (i : _) : IsCardinalPresentable (endpoints i) ρ :=
    isCardinalPresentable_monotone C hβρ.le _ (hβ _ ⟨i⟩)
  have hAI (i : I.toSet) : IsCardinalPresentable i.1.left ρ := hEndpoints (.inl (.inl i))
  have hBI (i : I.toSet) : IsCardinalPresentable i.1.right ρ := hEndpoints (.inl (.inr i))
  have hAJ (j : J.toSet) : IsCardinalPresentable j.1.left ρ := hEndpoints (.inr (.inl j))
  have hBJ (j : J.toSet) : IsCardinalPresentable j.1.right ρ := hEndpoints (.inr (.inr j))
  have hF : J.rlp = fibrations C := by rw [← rlp_weakSaturation, ← hJ, trivialCofibrations_rlp]
  have hTF : I.rlp = trivialFibrations C := by rw [← rlp_weakSaturation, ← hI, cofibrations_rlp]
  obtain ⟨κF, _, hκF⟩ := hF ▸ isAccessibleSubcategory_rlp J hAJ hBJ
  obtain ⟨κTF, _, hκTF⟩ := hTF ▸ isAccessibleSubcategory_rlp I hAI hBI
  obtain ⟨θF, hκFθF, hLocalF⟩ := hκF.eventually_containsSmallFilteredSubcolimits
  obtain ⟨θTF, hκTFθTF, hLocalTF⟩ := hκTF.eventually_containsSmallFilteredSubcolimits
  let μ := max ρ (max θF θTF)
  have hρμ : ρ ≤ μ := le_max_left _ _
  have hFμ : θF ≤ μ := (le_max_left _ _).trans (le_max_right _ _)
  have hTFμ : θTF ≤ μ := (le_max_right _ _).trans (le_max_right _ _)
  have hμ : ℵ₀ ≤ μ := (Fact.out : ρ.IsRegular).aleph0_le.trans hρμ
  let τ : Cardinal.{w} := Order.succ (2 ^ μ)
  have hμτ : μ < τ := (cantor μ).trans (Order.lt_succ _)
  let : Fact τ.IsRegular := ⟨isRegular_succ (hμ.trans (cantor μ).le)⟩
  let : IsCardinalAccessibleCategory C τ :=
    (SharplyLT.succ_two_pow_of_le hρμ hμ).isCardinalAccessibleCategory C
  have hEnlargeF := isKappaAccessibleSubcategory_enlarge hκF
    (hκFθF.trans (hFμ.trans hμτ.le))
    (hLocalF τ (hFμ.trans_lt hμτ) (hasSharpCardinalBound_succ_two_pow (hκFθF.trans hFμ) hμ))
  have hEnlargeTF := isKappaAccessibleSubcategory_enlarge hκTF
    (hκTFθTF.trans (hTFμ.trans hμτ.le))
    (hLocalTF τ (hTFμ.trans_lt hμτ) (hasSharpCardinalBound_succ_two_pow (hκTFθTF.trans hTFμ) hμ))
  let data := smallObjectFactorization J ρ hAJ
  let T := factorizationDiagram data ⋙ rightEdge
  let : (factorizationDiagram data).IsCardinalAccessible ρ :=
    isCardinalAccessible_smallObjectFactorizationFunctor J ρ hAJ hBJ
  let : (rightEdge (C := C)).IsCardinalAccessible ρ := ⟨fun _ _ _ ↦ inferInstance⟩
  let : T.IsCardinalAccessible ρ := by dsimp only [T]; infer_instance
  let : T.IsCardinalAccessible τ := T.isCardinalAccessible_of_le (hρμ.trans hμτ.le)
  refine ⟨τ, inferInstance, hEnlargeF, hEnlargeTF, ?_⟩
  have hEq : (fun f : Arrow C ↦ weakEquivalences C f.hom) =
      ObjectProperty.inverseImage (fun f : Arrow C ↦ trivialFibrations C f.hom) T := by
    funext f
    apply propext
    change weakEquivalences C f.hom ↔ trivialFibrations C (data.p.app f)
    have hi : weakEquivalences C (data.i.app f) := trivialCofibrations_sub_weakEquivalences C _
      (hJ.symm ▸ data.hi f)
    have hp : fibrations C (data.p.app f) := hF ▸ data.hp f
    rw [← data.fac_app (f := f)]
    exact ⟨fun h ↦ ⟨hp, (weakEquivalences C).of_precomp _ _ hi h⟩,
      fun h ↦ (weakEquivalences C).comp_mem _ _ hi h.2⟩
  rw [hEq]
  exact hEnlargeTF.inverseImage T

end HigherToposTheory
