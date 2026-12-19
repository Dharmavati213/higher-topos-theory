/-
Copyright (c) 2026 The Higher Category Formalization Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.Presentable.SharplyLT.Basic
public import Mathlib.CategoryTheory.Limits.Types.Filtered

/-!
# Small filtered subposets

The cardinal-power condition of HTT Definition A.2.6.3 (April 2017,
printed p. 819, PDF p. 837) gives the filtered exhaustion of
Lemma 5.4.2.8 (printed pp. 425–426, PDF pp. 443–444).
-/

@[expose] public section

open CategoryTheory Limits Set

universe u v

namespace HigherToposTheory

/-- The cardinal-power relation of HTT Definition A.2.6.3, on regular cardinals
`κ` and `τ`. It allows equality of the two cardinals. -/
def HasSharpCardinalBound (κ τ : Cardinal.{u}) : Prop :=
  ∀ a < τ, ∀ b < κ, a ^ b < τ

theorem HasSharpCardinalBound.le {κ τ : Cardinal.{u}} [Fact τ.IsRegular]
    (h : HasSharpCardinalBound κ τ) : κ ≤ τ := by
  have hτ : (2 : Cardinal.{u}) < τ :=
    (by exact Cardinal.natCast_lt_aleph0 : (2 : Cardinal.{u}) < Cardinal.aleph0) |>.trans_le (Fact.out : τ.IsRegular).aleph0_le
  exact le_of_not_gt fun hlt ↦ (Cardinal.cantor τ).not_gt (h 2 hτ τ hlt)

theorem HasSharpCardinalBound.lift {κ τ : Cardinal.{u}}
    (h : HasSharpCardinalBound κ τ) :
    HasSharpCardinalBound (Cardinal.lift.{v} κ) (Cardinal.lift.{v} τ) := by
  intro a ha b hb
  obtain ⟨a', ha', rfl⟩ := Cardinal.lt_lift_iff.mp ha
  obtain ⟨b', hb', rfl⟩ := Cardinal.lt_lift_iff.mp hb
  rw [← Cardinal.lift_power, Cardinal.lift_lt]
  exact h a' ha' b' hb'

/-- The strict case of the HTT power bound implies Mathlib's sharp inequality.
Every small subset is the range of a map whose domain represents its cardinal. -/
theorem HasSharpCardinalBound.sharplyLT {κ τ : Cardinal.{u}} [Fact κ.IsRegular]
    [Fact τ.IsRegular] (h : HasSharpCardinalBound κ τ) (hlt : κ < τ) :
    Cardinal.SharplyLT κ τ := by
  classical
  apply Cardinal.SharplyLT.of_exists_cofinal hlt
  intro X hX
  have hIndex : HasCardinalLT (Iio κ) τ :=
    by
      change Cardinal.lift.{u} (Cardinal.mk (Iio κ)) < Cardinal.lift.{u+1} τ
      rw [Cardinal.lift_id'.{u, u+1}]
      exact (Cardinal.mk_Iio_le_lift κ).trans_lt (Cardinal.lift_lt.mpr hlt)
  have hMaps (b : Iio κ) : HasCardinalLT (b.1.out → X) τ := by
    rw [hasCardinalLT_iff_cardinal_mk_lt, Cardinal.mk_arrow, Cardinal.mk_out]
    simpa only [Cardinal.lift_id] using
      h (Cardinal.mk X) ((hasCardinalLT_iff_cardinal_mk_lt _ _).mp hX) b.1 b.2
  let toSubset : (Σ b : Iio κ, b.1.out → X) →
      CardinalDirectedPoset.SetCardinalLT κ X := fun ⟨b, f⟩ ↦
    ⟨range f, ((hasCardinalLT_iff_cardinal_mk_lt _ _).mpr (Cardinal.mk_out _ ▸ b.2)).of_surjective
      (rangeFactorization f) rangeFactorization_surjective⟩
  have hs : Function.Surjective toSubset := by
    intro A
    let f := Cardinal.outMkEquiv (α := (A : Set X))
    refine ⟨⟨⟨Cardinal.mk (A : Set X), (hasCardinalLT_iff_cardinal_mk_lt _ _).mp A.2⟩,
      fun x ↦ (f x).1⟩, ?_⟩
    apply Subtype.ext
    exact (f.surjective.range_comp Subtype.val).trans Subtype.range_coe
  exact ⟨univ, (hasCardinalLT_sigma _ _ hIndex hMaps).of_surjective
    (fun f ↦ ⟨toSubset f, mem_univ _⟩) (fun A ↦ by
      obtain ⟨f, hf⟩ := hs A.1
      exact ⟨f, Subtype.ext hf⟩), fun A ↦ ⟨A, mem_univ _, le_rfl⟩⟩

private theorem isCardinalFiltered_of_upperBounds {I : Type v} [Preorder I]
    {κ : Cardinal.{u}} [Fact κ.IsRegular]
    (h : ∀ {A : Type u} (f : A → I), HasCardinalLT A κ → ∃ i, ∀ a, f a ≤ i) :
    IsCardinalFiltered I κ where
  nonempty_cocone F hF := by
    obtain ⟨i, hi⟩ := h F.obj (hasCardinalLT_of_hasCardinalLT_arrow hF)
    exact ⟨{ pt := i, ι.app a := homOfLE (hi a) }⟩

private theorem exists_small_filtered_superset_of_eq {I : Type v} [PartialOrder I]
    {τ : Cardinal.{u}} [Fact τ.IsRegular] [IsCardinalFiltered I τ]
    (A : Set I) (hA : HasCardinalLT A τ) :
    ∃ B : Set I, A ⊆ B ∧ IsCardinalFiltered B τ ∧ HasCardinalLT B τ := by
  let i := IsCardinalFiltered.max Subtype.val hA
  have hi : ∀ a : A, a.1 ≤ i := fun a ↦
    leOfHom (IsCardinalFiltered.toMax Subtype.val hA a)
  refine ⟨insert i A, subset_insert i A, ?_, ?_⟩
  · refine isCardinalFiltered_of_upperBounds fun f _ ↦ ⟨⟨i, mem_insert _ _⟩, fun a ↦ ?_⟩
    change (f a).1 ≤ i
    obtain (heq | hm) := mem_insert_iff.mp (f a).2
    · exact heq.le
    · exact hi ⟨_, hm⟩
  · rw [insert_eq]
    exact hasCardinalLT_union (Fact.out : τ.IsRegular).aleph0_le
      (hasCardinalLT_of_finite _ _ (Fact.out : τ.IsRegular).aleph0_le) hA

/-- Any `τ`-small subset of a `κ`-filtered poset is contained in a
`τ`-small `κ`-filtered subset, under the HTT cardinal-power bound. -/
theorem exists_small_filtered_superset {I : Type v} [PartialOrder I]
    {κ τ : Cardinal.{u}} [Fact κ.IsRegular] [Fact τ.IsRegular] [IsCardinalFiltered I κ]
    (h : HasSharpCardinalBound κ τ) (A : Set I) (hA : HasCardinalLT A τ) :
    ∃ B : Set I, A ⊆ B ∧ IsCardinalFiltered B κ ∧ HasCardinalLT B τ := by
  obtain hlt | rfl := h.le.lt_or_eq
  · let A' : Set (ULift.{u} I) := ULift.down ⁻¹' A
    let eA : A ≃ A' :=
      { toFun a := ⟨ULift.up a.1, a.2⟩
        invFun a := ⟨a.1.down, a.2⟩
        left_inv _ := rfl
        right_inv _ := rfl }
    have hA' : HasCardinalLT A' (Cardinal.lift.{v} τ) := by
      simpa using (hasCardinalLT_iff_of_equiv eA τ).mp hA
    let : Fact (Cardinal.lift.{v} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
    let : Fact (Cardinal.lift.{v} τ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
    let : IsCardinalFiltered (ULift.{u} I) (Cardinal.lift.{v} κ) :=
      isCardinalFiltered_of_upperBounds fun f hf ↦ by
        let g := ULift.down ∘ f
        have hg := (hasCardinalLT_lift_iff _ κ).mp hf
        refine ⟨ULift.up (IsCardinalFiltered.max g hg), fun a ↦ ?_⟩
        change g a ≤ IsCardinalFiltered.max g hg
        exact leOfHom (IsCardinalFiltered.toMax g hg a)
    obtain ⟨B', hAB', hB'κ, hB'τ⟩ :=
      Cardinal.SharplyLT.exists_isCardinalFiltered_set
        (h.lift.sharplyLT (Cardinal.lift_lt.mpr hlt)) A' hA'
    let B : Set I := ULift.up ⁻¹' B'
    let eB : B ≃o B' :=
      { toFun b := ⟨ULift.up b.1, b.2⟩
        invFun b := ⟨b.1.down, b.2⟩
        left_inv _ := rfl
        right_inv _ := rfl
        map_rel_iff' := Iff.rfl }
    refine ⟨B, fun _ ha ↦ hAB' ha, ?_, ?_⟩
    · refine isCardinalFiltered_of_upperBounds ?_
      intro D f hf
      let g := eB ∘ f
      have hg : HasCardinalLT D (Cardinal.lift.{v} κ) := by simpa using hf
      exact ⟨eB.symm (IsCardinalFiltered.max g hg), fun a ↦ by
        rw [← eB.le_iff_le, OrderIso.apply_symm_apply]
        exact leOfHom (IsCardinalFiltered.toMax g hg a)⟩
    · exact (hasCardinalLT_iff_of_equiv eB.toEquiv τ).mpr
        ((hasCardinalLT_lift_iff _ τ).mp hB'τ)
  · exact exists_small_filtered_superset_of_eq A hA

/-- The inclusion poset of all `τ`-small `κ`-filtered subsets of `I`. -/
abbrev SmallFilteredSubposet (I : Type v) [PartialOrder I] (κ τ : Cardinal.{u})
    [Fact κ.IsRegular] :=
  {A : Set I // IsCardinalFiltered A κ ∧ HasCardinalLT A τ}

section

variable {I : Type v} [PartialOrder I] {κ τ : Cardinal.{u}} [Fact κ.IsRegular]
  [Fact τ.IsRegular] [IsCardinalFiltered I κ]

theorem isCardinalFiltered_smallFilteredSubposet (h : HasSharpCardinalBound κ τ) :
    IsCardinalFiltered (SmallFilteredSubposet I κ τ) τ := by
  refine isCardinalFiltered_of_upperBounds fun f hf ↦ ?_
  obtain ⟨A, hA, hκ, hτ⟩ := exists_small_filtered_superset h (⋃ a, (f a).1)
    (hasCardinalLT_iUnion _ hf fun a ↦ (f a).2.2)
  exact ⟨⟨A, hκ, hτ⟩, fun a _ hx ↦ hA (mem_iUnion_of_mem a hx)⟩

theorem iUnion_smallFilteredSubposet (h : HasSharpCardinalBound κ τ) :
    (⋃ A : SmallFilteredSubposet I κ τ, A.1) = univ := by
  refine eq_univ_of_forall fun i ↦ ?_
  obtain ⟨A, hA, hκ, hτ⟩ := exists_small_filtered_superset h ({i} : Set I)
    (hasCardinalLT_of_finite _ _ (Fact.out : τ.IsRegular).aleph0_le)
  exact mem_iUnion_of_mem ⟨A, hκ, hτ⟩ (hA (mem_singleton _))

end

/-- HTT Lemma 5.4.2.8 with its printed hypothesis on the ambient poset. -/
theorem smallFilteredSubposet_exhaustion_of_isCardinalFiltered {I : Type v} [PartialOrder I]
    {κ τ : Cardinal.{u}} [Fact κ.IsRegular] [Fact τ.IsRegular] [IsCardinalFiltered I τ]
    (h : HasSharpCardinalBound κ τ) :
    IsCardinalFiltered (SmallFilteredSubposet I κ τ) τ ∧
      (⋃ A : SmallFilteredSubposet I κ τ, A.1) = univ := by
  let : IsCardinalFiltered I κ := IsCardinalFiltered.of_le _ h.le
  exact ⟨isCardinalFiltered_smallFilteredSubposet h, iUnion_smallFilteredSubposet h⟩

variable (I : Type v) [PartialOrder I] (κ τ : Cardinal.{u}) [Fact κ.IsRegular]

/-- The diagram taking each small filtered subset to its underlying type,
with the actual inclusion maps as transitions. -/
def smallFilteredSubposetDiagram : SmallFilteredSubposet I κ τ ⥤ Type v where
  obj A := A.1
  map f := TypeCat.ofHom fun a ↦ ⟨a.1, leOfHom f a.2⟩

/-- The inclusion cocone of the small filtered subsets in the underlying type of `I`. -/
def smallFilteredSubposetCocone : Cocone (smallFilteredSubposetDiagram I κ τ) where
  pt := I
  ι.app _ := TypeCat.ofHom Subtype.val

/-- The underlying type of the poset is the colimit of the actual inclusion diagram. -/
noncomputable def isColimit_smallFilteredSubposetCocone [Fact τ.IsRegular]
    [IsCardinalFiltered I κ] (h : HasSharpCardinalBound κ τ) :
    IsColimit (smallFilteredSubposetCocone I κ τ) := by
  letI := isCardinalFiltered_smallFilteredSubposet (I := I) h
  letI := isFiltered_of_isCardinalFiltered (SmallFilteredSubposet I κ τ) τ
  refine Types.FilteredColimit.isColimitOf' _ _ (fun x ↦ ?_) (fun A x y heq ↦ ?_)
  · have hx : x ∈ (univ : Set I) := Set.mem_univ x
    rw [← iUnion_smallFilteredSubposet (I := I) h] at hx
    obtain ⟨A, hxA⟩ := mem_iUnion.mp hx
    exact ⟨A, ⟨x, hxA⟩, rfl⟩
  · have : x = y := Subtype.ext heq
    subst y
    exact ⟨A, 𝟙 A, rfl⟩

end HigherToposTheory
