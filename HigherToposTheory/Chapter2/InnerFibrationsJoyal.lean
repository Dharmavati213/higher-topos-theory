module

public import HigherToposTheory.Chapter1.NerveHornFillers
public import HigherToposTheory.Chapter2.SimplicialFactorizations
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
public import Mathlib.AlgebraicTopology.SimplicialSet.ProdStdSimplex
public import Mathlib.AlgebraicTopology.SimplicialSet.PushoutProduct

import HigherToposTheory.Chapter2.HornPrismRetracts
import LeanFormalizations.Quasicategories.InnerAnodyneRestriction
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
import Mathlib.CategoryTheory.LiftingProperties.PushoutProduct
import Mathlib.CategoryTheory.Monoidal.Closed.Braided

/-!

# Inner fibrations over nerves and Joyal's generators for inner anodyne maps

HTT Proposition 2.3.1.5 identifies the inner fibrations into the nerve of an
ordinary category: they are the maps whose source is a quasicategory. Inner
horns into a nerve have unique fillers, so a filler in the source is
automatically compatible with the base.

HTT Proposition 2.3.2.1 (Joyal) compares three families of monomorphisms:
the inner horns, the inner prisms `(Δᵐ × Λ²₁) ∪ (∂Δᵐ × Δ²) ⊆ Δᵐ × Δ²`, and
the relative prisms `(S′ × Λ²₁) ∪ (S × Δ²) ⊆ S′ × Δ²` for a simplicial
subset `S ⊆ S′`. All three families have the inner fibrations as right
orthogonal and generate the inner anodyne maps. Mathlib shows that the
relative prisms are inner anodyne; the source treats the prisms with an
explicit filtration by inner horns. Conversely, an inner horn inclusion is a
retract of the relative prism built on the horn, with the section and
retraction of the source proof. Lifting against all prisms gives lifting
against all relative prisms through the pullback-hom adjunction and Mathlib's
boundary criterion for trivial Kan fibrations. This replaces the
cell-by-cell induction of the source.

The corollaries follow: Joyal's characterization of quasicategories by the
restriction `Fun(Δ², C) ⟶ Fun(Λ²₁, C)` (2.3.2.2), and the stability of inner
anodyne maps and inner fibrations under pushout-products and pullback-homs
(2.3.2.4, 2.3.2.5), which Mathlib and the shared library already prove.

-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed MorphismProperty
  Opposite SSet
open scoped Simplicial

universe u v

namespace HigherToposTheory

/-! ### Proposition 2.3.1.5 -/

/-- A map into the nerve of an ordinary category is an inner fibration exactly
when its source is a quasicategory (HTT Proposition 2.3.1.5). -/
theorem innerFibration_nerve_iff_quasicategory {C : Type u} [Category.{v} C]
    {X : SSet.{max u v}} (p : X ⟶ nerve C) : InnerFibration p ↔ Quasicategory X := by
  constructor
  · intro _
    exact quasicategory_of_innerFibration p
  · intro _
    constructor
    rintro _ _ _ ⟨i, h₀, hₙ⟩
    constructor
    intro top bottom sq
    obtain ⟨g, hg⟩ := Quasicategory.hornFilling h₀ hₙ top
    have image : g ≫ p = bottom :=
      (existsUnique_innerHornFiller_of_iso_nerve (Iso.refl _) h₀ hₙ (top ≫ p)).unique
        (by rw [← Category.assoc, ← hg]) sq.w.symm
    exact CommSq.HasLift.mk' ⟨g, hg.symm, image⟩

/-- The same criterion over any simplicial set isomorphic to the nerve of an
ordinary category. -/
theorem innerFibration_iff_quasicategory_of_iso_nerve {C : Type u} [Category.{v} C]
    {X Y : SSet.{max u v}} (e : Y ≅ nerve C) (p : X ⟶ Y) :
    InnerFibration p ↔ Quasicategory X := by
  rw [← innerFibration_nerve_iff_quasicategory (p ≫ e.hom), innerFibration_iff,
    innerFibration_iff, innerFibrations.cancel_right_of_respectsIso]

/-! ### Proposition 2.3.2.1 -/

/-- The source `(Δᵐ × Λ²₁) ∪ (∂Δᵐ × Δ²)` of an inner prism inclusion. -/
@[expose] def innerPrism (m : ℕ) : (Δ[m] ⊗ Δ[2] : SSet.{u}).Subcomplex :=
  (boundary m).unionProd (horn 2 1)

/-- The inner prism inclusions, the class `A₂` of HTT Proposition 2.3.2.1. -/
@[expose] def innerPrismInclusions : MorphismProperty SSet.{u} :=
  .ofHoms fun m : ℕ => (innerPrism.{u} m).ι

/-- The relative inner prism inclusions `(S′ × Λ²₁) ∪ (S × Δ²) ⊆ S′ × Δ²` for
all simplicial subsets `S ⊆ S′`, the class `A₃` of HTT Proposition 2.3.2.1. -/
@[expose] def relativeInnerPrismInclusions : MorphismProperty SSet.{u} :=
  .ofHoms fun S : Σ X : SSet.{u}, X.Subcomplex => (S.2.unionProd (horn.{u} 2 1)).ι

/-- The vertical coordinate of the section `[n] → [n] × [2]` used for the
horn at `i`: bottom row before `i`, middle row at `i`, top row after `i`. -/
private def innerSectionLevel {n : ℕ} (i : Fin (n + 1)) : Fin (n + 1) →o Fin 3 where
  toFun j := if j.val < i.val then 0 else if j.val = i.val then 1 else 2
  monotone' a b hab := by
    have hab : a.val ≤ b.val := hab
    dsimp only
    split_ifs <;> first | decide | (exfalso; omega)

private theorem innerSectionLevel_apply {n : ℕ} (i : Fin (n + 1)) (j : Fin (n + 1)) :
    innerSectionLevel i j = if j.val < i.val then 0 else if j.val = i.val then 1 else 2 :=
  rfl

/-- The retraction `[n] × [2] → [n]` for the horn at `i`: it keeps the first
coordinate on the bottom row before `i` and on the top row after `i`, and
collapses every other point to `i`. -/
private def innerHornFold {n : ℕ} (i : Fin (n + 1)) : Fin (n + 1) × Fin 3 →o Fin (n + 1) where
  toFun a := if a.1.val < i.val ∧ a.2.val = 0 then a.1
    else if i.val < a.1.val ∧ a.2.val = 2 then a.1 else i
  monotone' a b hab := by
    have h₁ : a.1.val ≤ b.1.val := hab.1
    have h₂ : a.2.val ≤ b.2.val := hab.2
    have hb := b.2.isLt
    dsimp only
    split_ifs <;> first | exact le_rfl | (rw [Fin.le_def]; omega)

private theorem innerHornFold_apply {n : ℕ} (i : Fin (n + 1)) (a : Fin (n + 1) × Fin 3) :
    innerHornFold i a = if a.1.val < i.val ∧ a.2.val = 0 then a.1
      else if i.val < a.1.val ∧ a.2.val = 2 then a.1 else i :=
  rfl

private theorem innerHornFold_section {n : ℕ} (i j : Fin (n + 1)) :
    innerHornFold i (j, innerSectionLevel i j) = j := by
  rw [innerHornFold_apply, innerSectionLevel_apply]
  apply Fin.ext
  dsimp only
  split_ifs <;> simp_all
  exact congrArg Fin.val (le_antisymm ‹i ≤ j› ‹j ≤ i›)

private theorem innerHornFold_eq_or {n : ℕ} (i : Fin (n + 1)) (a : Fin (n + 1) × Fin 3) :
    innerHornFold i a = a.1 ∨ innerHornFold i a = i := by
  rw [innerHornFold_apply]
  split_ifs <;> simp

/-- A simplex of `Λ²₁` misses the vertex `0` or `2` of `Δ²`, so the retraction
sends it to a simplex missing the vertex `0` or `n` of `Δⁿ`. -/
private theorem exists_innerHornFold_ne {n : ℕ} {i : Fin (n + 1)} (h₀ : 0 < i)
    (hₙ : i < Fin.last n) ⦃d : ℕ⦄ (y : (Δ[2] : SSet.{u}) _⦋d⦌)
    (hy : y ∈ (horn 2 1).obj (op ⦋d⦌)) :
    ∃ b ≠ i, ∀ a t, innerHornFold i (a, y t) ≠ b := by
  have h₀' : 0 < i.val := h₀
  have hₙ' : i.val < n := hₙ
  obtain ⟨k, hk, hmiss⟩ := (mem_horn_iff_notMem_range y _).1 hy
  have hk' : k.val ≠ 1 := fun e => hk (Fin.ext e)
  have hk₃ := k.isLt
  have hmiss' (t : Fin (d + 1)) : (y t).val ≠ k.val := fun e => hmiss ⟨t, Fin.ext e⟩
  by_cases hk₀ : k.val = 0
  · refine ⟨0, fun e => by have := congrArg Fin.val e; simp at this; omega, fun a t ht => ?_⟩
    have ht' := congrArg Fin.val ht
    have := hmiss' t
    rw [innerHornFold_apply] at ht'
    dsimp only at ht'
    split_ifs at ht' <;> simp at ht' <;> omega
  · refine ⟨Fin.last n, fun e => by have := congrArg Fin.val e; simp at this; omega,
      fun a t ht => ?_⟩
    have ht' := congrArg Fin.val ht
    have := hmiss' t
    have := a.isLt
    rw [innerHornFold_apply] at ht'
    dsimp only at ht'
    split_ifs at ht' <;> simp at ht' <;> omega

/-- Every inner horn inclusion `Λⁿᵢ ⊆ Δⁿ` is a retract of the relative inner
prism inclusion `(Δⁿ × Λ²₁) ∪ (Λⁿᵢ × Δ²) ⊆ Δⁿ × Δ²`, as in the proof of HTT
Proposition 2.3.2.1. -/
noncomputable def innerHornPrismRetract {n : ℕ} {i : Fin (n + 1)}
    (h₀ : 0 < i) (hₙ : i < Fin.last n) :
    RetractArrow (horn n i).ι ((horn n i).unionProd (horn.{u} 2 1)).ι :=
  HornPrism.retractArrowOfSection (HornPrism.section_retraction (innerHornFold_section i))
    (HornPrism.range_le_unionProd _ _ (HornPrism.section_fst _))
    (HornPrism.range_retraction_le _ (innerHornFold_eq_or i) (exists_innerHornFold_ne h₀ hₙ))

private theorem innerAnodyneExtensions_horn_two_one :
    innerAnodyneExtensions (horn.{u} 2 1).ι :=
  innerAnodyneExtensions.horn_ι (by decide) (by decide)

/-- The pushout-products of all monomorphisms with `Λ²₁ ⊆ Δ²` detect inner
fibrations (HTT Proposition 2.3.2.1, classes `A₁` and `A₃`). -/
theorem innerFibration_iff_innerHorn_pushoutProduct {X Y : SSet.{u}} (p : X ⟶ Y) :
    InnerFibration p ↔
      ∀ {A B : SSet.{u}} (f : A ⟶ B) [Mono f],
        HasLiftingProperty (f □ (horn.{u} 2 1).ι).hom p := by
  constructor
  · intro _ A B f _
    exact innerAnodyneExtensions_pushoutObjObjι
      (Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) f (horn.{u} 2 1).ι)
      innerAnodyneExtensions_horn_two_one p (mem_innerFibrations p)
  · intro hp
    constructor
    rintro _ _ _ ⟨i, h₀, hₙ⟩
    let H := horn.{u} _ i
    have := (HasLiftingProperty.iff_of_arrow_iso_left
      (Subcomplex.unionProd.ιIso H (horn.{u} 2 1)) p).2 (hp H.ι)
    exact (innerHornPrismRetract h₀ hₙ).leftLiftingProperty p

/-- The inner prism inclusions detect inner fibrations (HTT Proposition
2.3.2.1, classes `A₁` and `A₂`). -/
theorem innerFibration_iff_innerPrism {X Y : SSet.{u}} (p : X ⟶ Y) :
    InnerFibration p ↔ ∀ m : ℕ, HasLiftingProperty (innerPrism.{u} m).ι p := by
  constructor
  · intro _ m
    exact innerAnodyneExtensions_unionProd_ι (boundary m) (horn 2 1)
      innerAnodyneExtensions_horn_two_one p (mem_innerFibrations p)
  · intro hp
    exact (innerFibration_iff_innerHorn_pushoutProduct p).2
      (fun f _ => HornPrism.pushoutProduct_hasLiftingProperty (horn 2 1) hp f)

/-- The inner fibrations are the right orthogonal of the inner prism
inclusions (HTT Proposition 2.3.2.1). -/
theorem innerFibrations_eq_rlp_innerPrismInclusions :
    innerFibrations.{u} = innerPrismInclusions.{u}.rlp := by
  ext X Y p
  rw [← innerFibration_iff, innerFibration_iff_innerPrism]
  constructor
  · rintro h _ _ _ ⟨m⟩
    exact h m
  · intro h m
    exact h _ ⟨m⟩

/-- The inner fibrations are the right orthogonal of the relative inner prism
inclusions (HTT Proposition 2.3.2.1). -/
theorem innerFibrations_eq_rlp_relativeInnerPrismInclusions :
    innerFibrations.{u} = relativeInnerPrismInclusions.{u}.rlp := by
  ext X Y p
  rw [← innerFibration_iff, innerFibration_iff_innerHorn_pushoutProduct]
  constructor
  · rintro h _ _ _ ⟨⟨S', S⟩⟩
    exact (HasLiftingProperty.iff_of_arrow_iso_left
      (Subcomplex.unionProd.ιIso S (horn.{u} 2 1)) p).2 (h S.ι)
  · intro h A B f _
    let F := Subcomplex.range f
    let ef : Arrow.mk f ≅ Arrow.mk F.ι :=
      Arrow.isoMk (asIso (Subcomplex.toRange f)) (Iso.refl _) (by simp [F])
    let e : Arrow.mk (Arrow.mk f □ Arrow.mk (horn.{u} 2 1).ι).hom ≅
        Arrow.mk (F.unionProd (horn.{u} 2 1)).ι :=
      (Arrow.pushoutProduct.mapIso ef).app (Arrow.mk (horn.{u} 2 1).ι) ≪≫
        (Subcomplex.unionProd.ιIso F (horn.{u} 2 1)).symm
    exact (HasLiftingProperty.iff_of_arrow_iso_left e p).2
      (h _ ⟨(⟨B, F⟩ : Σ X : SSet.{u}, X.Subcomplex)⟩)

private theorem hasSmallObjectArgument_innerPrismInclusions :
    HasSmallObjectArgument.{u} innerPrismInclusions.{u} := by
  have : IsSmall.{u} innerPrismInclusions.{u} := isSmall_ofHoms _
  apply hasSmallObjectArgument_of_finite_domains
  rintro _ _ _ ⟨m⟩
  infer_instance

/-- The inner prism inclusions generate the inner anodyne maps: these are the
retracts of transfinite compositions of pushouts of coproducts of inner prism
inclusions (HTT Proposition 2.3.2.1). -/
theorem innerAnodyneExtensions_eq_saturation_innerPrismInclusions :
    innerAnodyneExtensions.{u} =
      (transfiniteCompositions.{u}
        (coproducts.{u} innerPrismInclusions.{u}).pushouts).retracts := by
  have := hasSmallObjectArgument_innerPrismInclusions.{u}
  rw [← llp_rlp_of_hasSmallObjectArgument, ← innerFibrations_eq_rlp_innerPrismInclusions]
  rfl

/-- The relative inner prism inclusions generate the inner anodyne maps
(HTT Proposition 2.3.2.1). -/
theorem innerAnodyneExtensions_eq_saturation_relativeInnerPrismInclusions :
    innerAnodyneExtensions.{u} =
      (transfiniteCompositions.{u}
        (coproducts.{u} relativeInnerPrismInclusions.{u}).pushouts).retracts := by
  apply le_antisymm
  · rw [innerAnodyneExtensions_eq_saturation_innerPrismInclusions]
    apply retracts_monotone (transfiniteCompositions_monotone (pushouts_monotone
      (coproducts_monotone ?_)))
    rintro _ _ _ ⟨m⟩
    exact ⟨(⟨Δ[m], boundary m⟩ : Σ X : SSet.{u}, X.Subcomplex)⟩
  · refine retracts_le_iff.mpr (transfiniteCompositions_le_iff.mpr
      (pushouts_le_iff.mpr (coproducts_le_iff.mpr ?_)))
    rintro _ _ _ ⟨⟨X, S⟩⟩
    exact innerAnodyneExtensions_unionProd_ι S (horn 2 1) innerAnodyneExtensions_horn_two_one

/-! ### Corollary 2.3.2.2 -/

/-- A simplicial set `C` is a quasicategory exactly when restriction
`Fun(Δ², C) ⟶ Fun(Λ²₁, C)` is a trivial Kan fibration (HTT Corollary
2.3.2.2). -/
theorem quasicategory_iff_trivialKanFibrations_pre_horn (C : SSet.{u}) :
    Quasicategory C ↔ trivialKanFibrations ((MonoidalClosed.pre (horn.{u} 2 1).ι).app C) := by
  rw [quasicategory_iff_of_isTerminal (terminalIsTerminal.from C) terminalIsTerminal,
    innerFibration_iff_innerPrism, trivialKanFibrations_iff]
  refine forall_congr' fun m => ?_
  exact (HasLiftingProperty.iff_of_arrow_iso_left
    (Subcomplex.unionProd.ιIso (boundary m) (horn 2 1)) _).trans
      ((HasLiftingProperty.iff_of_arrow_iso_left (Arrow.PushoutProduct.braiding _ _) _).trans
        (Arrow.PushoutProduct.hasLiftingProperty_mk_isTerminal_iff terminalIsTerminal))

/-! ### Corollary 2.3.2.4 -/

/-- The pushout-product of an inner anodyne map with a monomorphism is inner
anodyne (HTT Corollary 2.3.2.4). -/
theorem innerAnodyneExtensions_pushoutProduct {A A' B B' : SSet.{u}} {i : A ⟶ A'}
    (hi : innerAnodyneExtensions i) (j : B ⟶ B') [Mono j] :
    innerAnodyneExtensions (Arrow.mk i □ Arrow.mk j).hom :=
  innerAnodyneExtensions_pushoutObjObjι'
    (Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) i j) hi

/-! ### Corollary 2.3.2.5 -/

/-- The pullback-hom `X^B ⟶ X^A ×_{S^A} S^B` of a monomorphism and an inner
fibration is an inner fibration (HTT Corollary 2.3.2.5). -/
theorem innerFibration_pullbackHom {A B X S : SSet.{u}} (i : A ⟶ B) [Mono i]
    (p : X ⟶ S) [InnerFibration p] :
    InnerFibration ((op (Arrow.mk i)) ⋔ Arrow.mk p).hom :=
  innerFibration_pullbackObjObjπ (Functor.PullbackObjObj.ofHasPullback internalHom i p)

/-- The pullback-hom of an inner anodyne map and an inner fibration is a
trivial Kan fibration (HTT Corollary 2.3.2.5). -/
theorem trivialKanFibrations_pullbackHom_of_innerAnodyne {A B X S : SSet.{u}} {i : A ⟶ B}
    (hi : innerAnodyneExtensions i) (p : X ⟶ S) [InnerFibration p] :
    trivialKanFibrations ((op (Arrow.mk i)) ⋔ Arrow.mk p).hom := by
  change SSet.modelCategoryQuillen.I.rlp _
  rw [← SSet.rlp_monomorphisms]
  exact hi.rlp_pullbackObjObjπ (Functor.PullbackObjObj.ofHasPullback internalHom i p)

/-- Every function complex `X^B` into a quasicategory is a quasicategory (HTT
Corollary 2.3.2.5). -/
theorem quasicategory_ihom (B X : SSet.{u}) [Quasicategory X] :
    Quasicategory ((ihom B).obj X) :=
  inferInstance

end HigherToposTheory
