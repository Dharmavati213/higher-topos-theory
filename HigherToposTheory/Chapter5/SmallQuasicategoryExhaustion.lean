module

public import HigherToposTheory.Chapter5.SmallInnerHornMaps
public import Mathlib.CategoryTheory.Presentable.IsCardinalFiltered

import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexEvaluation

/-!
# Exhaustion by small quasicategories

In the proof of (5) ⇒ (1) of HTT Proposition 5.4.1.2 (April 9, 2017,
printed p. 420, [PDF p. 438](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=438)),
the `κ`-small quasicategorical subcomplexes are cofinal among the `κ`-small
subcomplexes of a quasicategory `C`. We construct a containing subcomplex by
adding ambient fillers for all inner horns at each successor stage.
-/

public section

open CategoryTheory Limits Opposite
open LeanFormalizations.Quasicategories (IsKappaSmall)
open scoped Simplicial

universe u v

namespace HigherToposTheory

private noncomputable def ambientFiller {C : SSet.{u}} [C.Quasicategory]
    {A : C.Subcomplex} (σ : InnerHornMap A.toSSet) : (Δ[σ.1 + 2] : SSet.{u}) ⟶ C :=
  (SSet.Quasicategory.hornFilling σ.2.1.2.1 σ.2.1.2.2 (σ.2.2 ≫ A.ι)).choose

private theorem ambientFiller_spec {C : SSet.{u}} [C.Quasicategory]
    {A : C.Subcomplex} (σ : InnerHornMap A.toSSet) :
    σ.2.2 ≫ A.ι = Λ[σ.1 + 2, σ.2.1.1].ι ≫ ambientFiller σ :=
  (SSet.Quasicategory.hornFilling σ.2.1.2.1 σ.2.1.2.2 (σ.2.2 ≫ A.ι)).choose_spec

/-- One stage adjoins the images of chosen ambient fillers to the old
subcomplex. -/
private noncomputable def addInnerFillers {C : SSet.{u}} [C.Quasicategory]
    (A : C.Subcomplex) : C.Subcomplex :=
  A ⊔ ⨆ σ : InnerHornMap A.toSSet, SSet.Subcomplex.range (ambientFiller σ)

private theorem le_addInnerFillers {C : SSet.{u}} [C.Quasicategory] (A : C.Subcomplex) :
    A ≤ addInnerFillers A :=
  le_sup_left

private theorem isKappaSmall_addInnerFillers {C : SSet.{u}} [C.Quasicategory]
    {κ : Cardinal.{v}} [Fact κ.IsRegular] (hκ : Cardinal.aleph0 < κ)
    {A : C.Subcomplex} (hA : IsKappaSmall A.toSSet κ) :
    IsKappaSmall (addInnerFillers A).toSSet κ := by
  let B : C.Subcomplex := ⨆ σ : InnerHornMap A.toSSet,
    SSet.Subcomplex.range (ambientFiller σ)
  have hB : IsKappaSmall B.toSSet κ :=
    IsKappaSmall.iSup _ (hasCardinalLT_innerHornMaps hκ hA) fun σ ↦
      hasCardinalLT_of_finite (SSet.Subcomplex.range (ambientFiller σ)).toSSet.N κ hκ.le
  let stages : Bool → C.Subcomplex := fun b ↦ cond b A B
  have hstages : (⨆ b, stages b) = A ⊔ B := by simp [stages, iSup_bool_eq]
  change IsKappaSmall (A ⊔ B).toSSet κ
  rw [← hstages]
  exact IsKappaSmall.iSup _ (hasCardinalLT_of_finite Bool κ hκ.le) (by
    intro b
    cases b
    · exact hB
    · exact hA)

private noncomputable def innerFillerStage {C : SSet.{u}} [C.Quasicategory]
    (A : C.Subcomplex) : ℕ → C.Subcomplex
  | 0 => A
  | n + 1 => addInnerFillers (innerFillerStage A n)

/-- A finite simplicial set mapping into an increasing union factors
through one constituent by Mathlib's finite presentability theorem. -/
private theorem finite_factors_through_stage {C K : SSet.{u}} [K.Finite]
    (A : ℕ → C.Subcomplex) (hA : Monotone A)
    (f : K ⟶ (⨆ i, A i : C.Subcomplex).toSSet) :
    ∃ (i : ℕ) (g : K ⟶ (A i).toSSet),
      g ≫ SSet.Subcomplex.homOfLE (le_iSup A i) = f := by
  let F := hA.functor
  let c := Preorder.colimitCoconeOfIsLUB F (isLUB_iSup (f := A))
  let : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  let : IsCardinalFiltered ℕ Cardinal.aleph0.{u} :=
    (isCardinalFiltered_aleph0_iff ℕ).mpr inferInstance
  exact IsCardinalPresentable.exists_hom_of_isColimit Cardinal.aleph0.{u}
    (isColimitOfPreserves SSet.Subcomplex.toSSetFunctor c.isColimit) f

/-- Every `κ`-small subcomplex `A` of a quasicategory `C` is contained in a
`κ`-small quasicategorical subcomplex of the same ambient `C`, for uncountable
regular `κ`. This is upward cofinality in the inclusion poset. -/
theorem exists_isKappaSmall_quasicategory_subcomplex {C : SSet.{u}} [C.Quasicategory]
    {κ : Cardinal.{v}} (hκreg : κ.IsRegular) (hκ : Cardinal.aleph0 < κ)
    (A : C.Subcomplex) (hA : IsKappaSmall A.toSSet κ) :
    ∃ B : C.Subcomplex, A ≤ B ∧ IsKappaSmall B.toSSet κ ∧ B.toSSet.Quasicategory := by
  let : Fact κ.IsRegular := ⟨hκreg⟩
  let stages := innerFillerStage A
  let B : C.Subcomplex := ⨆ i, stages i
  have hmono : Monotone stages :=
    monotone_nat_of_le_succ fun n ↦ le_addInnerFillers (stages n)
  have hsmall (n : ℕ) : IsKappaSmall (stages n).toSSet κ := by
    induction n with
    | zero => exact hA
    | succ n ih => exact isKappaSmall_addInnerFillers hκ ih
  refine ⟨B, le_iSup stages 0, IsKappaSmall.iSup stages (by simpa [HasCardinalLT] using hκ)
    hsmall, ⟨?_⟩⟩
  intro n i f hi₀ hiₙ
  obtain ⟨m, g, hg⟩ := finite_factors_through_stage stages hmono f
  let σ : InnerHornMap (stages m).toSSet := ⟨n, ⟨i, hi₀, hiₙ⟩, g⟩
  have hle : SSet.Subcomplex.range (ambientFiller σ) ≤ B :=
    (le_iSup (fun σ ↦ SSet.Subcomplex.range (ambientFiller σ)) σ).trans
      (le_sup_right.trans (le_iSup stages (m + 1)))
  refine ⟨SSet.Subcomplex.lift (ambientFiller σ) hle, ?_⟩
  rw [← cancel_mono B.ι, Category.assoc]
  exact (congrArg (· ≫ B.ι) hg).symm.trans (ambientFiller_spec σ)

/-- The inclusion poset of `κ`-small quasicategorical subcomplexes is
`κ`-filtered. Take the union of the subcomplexes in a small diagram and then
extend it to a quasicategorical subcomplex. -/
theorem isCardinalFiltered_small_quasicategory_subcomplex (C : SSet.{u}) [C.Quasicategory]
    (κ : Cardinal.{v}) [Fact κ.IsRegular] (hκ : Cardinal.aleph0 < κ) :
    IsCardinalFiltered {B : C.Subcomplex // IsKappaSmall B.toSSet κ ∧ B.toSSet.Quasicategory} κ where
  nonempty_cocone F hF := by
    let A := fun i ↦ (F.obj i).val
    have hA := IsKappaSmall.iSup A (hasCardinalLT_of_hasCardinalLT_arrow hF)
      (fun i ↦ (F.obj i).property.1)
    obtain ⟨B, hB, hs, hq⟩ :=
      exists_isKappaSmall_quasicategory_subcomplex Fact.out hκ _ hA
    exact ⟨{ pt := ⟨B, hs, hq⟩
             ι.app i := homOfLE ((le_iSup A i).trans hB) }⟩

/-- The `κ`-small quasicategorical subcomplexes cover every simplex of `C`. -/
theorem iSup_small_quasicategory_subcomplex_eq_top (C : SSet.{u}) [C.Quasicategory]
    {κ : Cardinal.{v}} (hκreg : κ.IsRegular) (hκ : Cardinal.aleph0 < κ) :
    (⨆ B : {B : C.Subcomplex // IsKappaSmall B.toSSet κ ∧ B.toSSet.Quasicategory}, B.val) = ⊤ := by
  rw [eq_top_iff, ← SSet.N.iSup_subcomplex_eq_top C]
  refine iSup_le fun s ↦ ?_
  have hs : IsKappaSmall s.subcomplex.toSSet κ := by
    change IsKappaSmall (SSet.Subcomplex.ofSimplex s.simplex).toSSet κ
    exact hasCardinalLT_of_finite _ κ hκ.le
  obtain ⟨B, hB, hsmall, hq⟩ :=
    exists_isKappaSmall_quasicategory_subcomplex hκreg hκ s.subcomplex hs
  exact hB.trans (le_iSup (fun B : {B : C.Subcomplex //
    IsKappaSmall B.toSSet κ ∧ B.toSSet.Quasicategory} ↦ B.val) ⟨B, hsmall, hq⟩)

end HigherToposTheory
