/-
The proof of `isKappaSmall_iSup` adapts `SSet.finite_iSup_iff` from Mathlib at
fc4f59e577feb1a4956671bc04ac18aaaf8cd842:
https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicTopology/SimplicialSet/Finite.lean
Copyright (c) 2025 Joël Riou. Used under Apache-2.0.
-/
module

public import LeanFormalizations.Quasicategories.CardinalSmallness
public import Mathlib.AlgebraicTopology.Quasicategory.Basic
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

universe u v w

namespace HigherToposTheory

/-- A union of fewer than `κ` many `κ`-small subcomplexes is `κ`-small when
`κ` is regular. As in Mathlib's finite-union lemma `SSet.finite_iSup_iff`,
a nondegenerate simplex in the union is nondegenerate in a summand. -/
private theorem isKappaSmall_iSup {C : SSet.{u}} {κ : Cardinal.{v}} [Fact κ.IsRegular]
    {ι : Type w} (A : ι → C.Subcomplex) (hι : HasCardinalLT ι κ)
    (hA : ∀ i, IsKappaSmall (A i : SSet.{u}) κ) :
    IsKappaSmall ((⨆ i, A i : C.Subcomplex) : SSet.{u}) κ := by
  refine (hasCardinalLT_sigma (fun i ↦ (A i).toSSet.N) κ hι hA).of_surjective
    (fun ⟨i, s⟩ ↦ SSet.N.mk ((SSet.Subcomplex.homOfLE (le_iSup A i)).app _ s.simplex)
      ((SSet.nonDegenerate_iff_of_mono _ _).2 s.nonDegenerate)) ?_
  intro s
  obtain ⟨d, ⟨⟨s, hs⟩, hnd⟩, rfl⟩ := s.mk_surjective
  simp only [Subfunctor.iSup_obj, Set.mem_iUnion] at hs
  obtain ⟨i, hi⟩ := hs
  rw [SSet.Subcomplex.mem_nonDegenerate_iff] at hnd
  exact ⟨⟨i, SSet.N.mk ⟨s, hi⟩ (by rwa [SSet.Subcomplex.mem_nonDegenerate_iff])⟩, rfl⟩

/-- In a fixed degree every simplex is a restriction of a nondegenerate
simplex along a simplex-category morphism. -/
private theorem hasCardinalLT_simplices {X : SSet.{u}} {κ : Cardinal.{v}}
    [Fact κ.IsRegular] (hX : IsKappaSmall X κ) (n : ℕ) :
    HasCardinalLT (X _⦋n⦌) κ := by
  have hκ := (Fact.out : κ.IsRegular).aleph0_le
  refine (hasCardinalLT_sigma (fun s : X.N ↦ ⦋n⦌ ⟶ ⦋s.dim⦌) κ hX
    (fun _ ↦ hasCardinalLT_of_finite _ κ hκ)).of_surjective
      (fun ⟨s, f⟩ ↦ X.map f.op s.simplex) ?_
  intro x
  obtain ⟨m, f, _, y, hy⟩ := X.exists_nonDegenerate x
  exact ⟨⟨SSet.N.mk y.1 y.2, f⟩, hy.symm⟩

/-- An assignment of values to a finite set has cardinality at most the
larger of the cardinality of the value type and `ℵ₀`. -/
private theorem hasCardinalLT_finiteAssignments {α : Type} [Fintype α]
    {β : Type u} {κ : Cardinal.{v}} (hκ : Cardinal.aleph0 < κ)
    (hβ : HasCardinalLT β κ) : HasCardinalLT (α → β) κ := by
  simp only [HasCardinalLT, Cardinal.mk_arrow, Cardinal.lift_uzero, Cardinal.lift_power,
    Cardinal.mk_fintype α, Cardinal.lift_natCast]
  apply Cardinal.power_nat_le_max.trans_lt
  exact max_lt hβ (by simpa using hκ)

/-- A horn map is determined by its values on its finitely many
codimension-one faces. -/
private theorem hasCardinalLT_hornMaps {X : SSet.{u}} {κ : Cardinal.{v}}
    [Fact κ.IsRegular] (hκ : Cardinal.aleph0 < κ) (hX : IsKappaSmall X κ)
    (n : ℕ) (i : Fin (n + 3)) :
    HasCardinalLT ((Λ[n + 2, i] : SSet.{u}) ⟶ X) κ := by
  classical
  refine (hasCardinalLT_finiteAssignments (α := {j : Fin (n + 3) // j ≠ i}) hκ
    (hasCardinalLT_simplices hX (n + 1))).of_injective
      (fun f j ↦ f.app _ (SSet.horn.face i j.1 j.2)) ?_
  intro f g h
  exact SSet.horn.hom_ext f g fun j hj ↦ congrFun h ⟨j, hj⟩

private abbrev InnerHornMap (X : SSet.{u}) :=
  Σ n : ℕ, Σ i : {i : Fin (n + 3) // 0 < i ∧ i < Fin.last (n + 2)},
    (Λ[n + 2, i.1] : SSet.{u}) ⟶ X

private theorem hasCardinalLT_innerHornMaps {X : SSet.{u}} {κ : Cardinal.{v}}
    [Fact κ.IsRegular] (hκ : Cardinal.aleph0 < κ) (hX : IsKappaSmall X κ) :
    HasCardinalLT (InnerHornMap X) κ :=
  hasCardinalLT_sigma _ κ (by simpa [HasCardinalLT] using hκ) fun n ↦
    hasCardinalLT_sigma _ κ (hasCardinalLT_of_finite _ κ hκ.le) fun i ↦
      hasCardinalLT_hornMaps hκ hX n i.1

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
    isKappaSmall_iSup _ (hasCardinalLT_innerHornMaps hκ hA) fun σ ↦
      hasCardinalLT_of_finite (SSet.Subcomplex.range (ambientFiller σ)).toSSet.N κ hκ.le
  let stages : Bool → C.Subcomplex := fun b ↦ cond b A B
  have hstages : (⨆ b, stages b) = A ⊔ B := by simp [stages, iSup_bool_eq]
  change IsKappaSmall (A ⊔ B).toSSet κ
  rw [← hstages]
  exact isKappaSmall_iSup _ (hasCardinalLT_of_finite Bool κ hκ.le) (by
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
  refine ⟨B, le_iSup stages 0, isKappaSmall_iSup stages (by simpa [HasCardinalLT] using hκ)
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
    have hA := isKappaSmall_iSup A (hasCardinalLT_of_hasCardinalLT_arrow hF)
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
