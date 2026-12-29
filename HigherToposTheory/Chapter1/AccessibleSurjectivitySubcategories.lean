module

public import HigherToposTheory.Chapter1.AccessibleSubcategories
public import Mathlib.CategoryTheory.Limits.Preserves.Filtered
public import Mathlib.CategoryTheory.Presentable.LocallyPresentable

import Mathlib.CategoryTheory.Presentable.SharplyLT.Lemmas
import Mathlib.CategoryTheory.Presentable.Type
import Mathlib.CategoryTheory.Limits.Types.Filtered

/-!
# Accessible full subcategories detected by surjectivity

A small family of natural maps between filtered-colimit-preserving set-valued
functors defines a full subcategory by requiring each map to be surjective.
For a finitely accessible ambient category, an uncountable regular bound
controls the sets of tests on finitely presentable stages. In a filtered
presentation of an object satisfying the tests, close small subsets of stages
under pairwise upper bounds and the required lift witnesses. The resulting
small subdiagrams still form a cofinal directed system and their colimits
satisfy the same surjectivity tests.
-/

public section

open CategoryTheory Limits ConcreteCategory
open Cardinal.SharplyLT
open Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT

universe u v w

namespace HigherToposTheory

noncomputable section

variable {C : Type v} [Category.{w} C] {I : Type u}
  (F G : I → C ⥤ Type u) (α : ∀ i, F i ⟶ G i)
  [∀ i, PreservesFilteredColimitsOfSize.{u, u} (F i)]
  [∀ i, PreservesFilteredColimitsOfSize.{u, u} (G i)]

private theorem exists_stage_surjectivity_witness {J : Type u} [PartialOrder J] [IsFiltered J]
    {D : J ⥤ C} {c : Cocone D} (hc : IsColimit c)
    (h : ∀ i, Function.Surjective ((α i).app c.pt))
    (j : J) (i : I) (y : (G i).obj (D.obj j)) :
    ∃ (k : J) (e : j ⟶ k) (x : (F i).obj (D.obj k)),
      (α i).app (D.obj k) x = (G i).map (D.map e) y := by
  obtain ⟨x, hx⟩ := h i ((G i).map (c.ι.app j) y)
  obtain ⟨l, z, hz⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves (F i) hc) x
  have hz' : (F i).map (c.ι.app l) z = x := hz
  have heq : (G i).map (c.ι.app l) ((α i).app (D.obj l) z) =
      (G i).map (c.ι.app j) y :=
    (congr_hom ((α i).naturality (c.ι.app l)) z).symm.trans
      ((congrArg ((α i).app c.pt) hz').trans hx)
  obtain ⟨k, a, b, hk⟩ := (Types.FilteredColimit.isColimit_eq_iff
    (D ⋙ G i) (isColimitOfPreserves (G i) hc)).1 heq
  exact ⟨k, b, (F i).map (D.map a) z,
    (congr_hom ((α i).naturality (D.map a)) z).trans hk⟩

private theorem small_stage_superset {κ : Cardinal.{u}} [Fact κ.IsRegular]
    (hκ : Cardinal.aleph0 < κ) (hI : HasCardinalLT I κ)
    {J : Type u} [PartialOrder J] [IsFiltered J] {D : J ⥤ C} {c : Cocone D}
    (hc : IsColimit c) (h : ∀ i, Function.Surjective ((α i).app c.pt))
    (hG : ∀ j i, HasCardinalLT ((G i).obj (D.obj j)) κ)
    (A : Set J) (hA : HasCardinalLT A κ) :
    ∃ B : Set J, A ⊆ B ∧ HasCardinalLT B κ ∧ IsFiltered B ∧
      ∀ j : B, ∀ i : I, ∀ y : (G i).obj (D.obj j.val),
        ∃ (k : B) (e : j.val ⟶ k.val) (x : (F i).obj (D.obj k.val)),
          (α i).app (D.obj k.val) x = (G i).map (D.map e) y := by
  classical
  let liftAt (j : J) (i : I) (y : (G i).obj (D.obj j)) :=
    (exists_stage_surjectivity_witness F G α hc h j i y).choose
  let seed := Classical.choice (IsFiltered.nonempty (C := J))
  let witnesses (B : Set J) := Σ j : B, Σ i : I, (G i).obj (D.obj j.val)
  let common (B : Set J) : B × B → J := fun t ↦ IsFiltered.max t.1.val t.2.val
  let next (B : Set J) : Set J :=
    (B ∪ Set.range (common B)) ∪
      Set.range (fun t : witnesses B ↦ liftAt t.1.val t.2.1 t.2.2)
  have hnext B : B ⊆ next B := fun _ hx ↦ Or.inl (Or.inl hx)
  have smallNext (B : Set J) (hB : HasCardinalLT B κ) : HasCardinalLT (next B) κ := by
    have hrange (T : Type u) (f : T → J) (hT : HasCardinalLT T κ) :
        HasCardinalLT (Set.range f) κ :=
      hT.of_surjective (Set.rangeFactorization f) (Set.rangeFactorization_surjective (f := f))
    refine hasCardinalLT_union hκ.le (hasCardinalLT_union hκ.le hB
      (hrange _ _ (hasCardinalLT_prod hκ.le hB hB))) (hrange _ _ ?_)
    exact hasCardinalLT_sigma _ _ hB fun j ↦ hasCardinalLT_sigma _ _ hI (hG j.val)
  let stages : ℕ → Set J := fun n ↦ next^[n] ({seed} ∪ A)
  have hstep (n : ℕ) : stages (n + 1) = next (stages n) :=
    Function.iterate_succ_apply' next n _
  have hmono : Monotone stages :=
    monotone_nat_of_le_succ fun n j hj ↦ (hstep n).symm ▸ (hnext _ hj)
  have hsmall (n : ℕ) : HasCardinalLT (stages n) κ := by
    induction n with
    | zero => exact hasCardinalLT_union hκ.le (hasCardinalLT_of_finite _ _ hκ.le) hA
    | succ n ih =>
        rw [hstep]
        exact smallNext _ ih
  let B := ⋃ n, stages n
  have hin (n : ℕ) {j : J} (hj : j ∈ stages n) : j ∈ B := Set.mem_iUnion.2 ⟨n, hj⟩
  have hdir : IsDirectedOrder B := ⟨fun x y ↦ by
    obtain ⟨n, hx⟩ := Set.mem_iUnion.1 x.property
    obtain ⟨m, hy⟩ := Set.mem_iUnion.1 y.property
    let k := max n m
    have hx' := hmono (le_max_left n m) hx
    have hy' := hmono (le_max_right n m) hy
    refine ⟨⟨IsFiltered.max x.val y.val, hin (k + 1) ?_⟩,
      leOfHom (IsFiltered.leftToMax x.val y.val),
      leOfHom (IsFiltered.rightToMax x.val y.val)⟩
    rw [hstep]
    exact Or.inl (Or.inr ⟨(⟨x.val, hx'⟩, ⟨y.val, hy'⟩), rfl⟩)⟩
  let : IsDirectedOrder B := hdir
  let : Nonempty B := ⟨⟨seed, hin 0 (Or.inl (Set.mem_singleton _))⟩⟩
  refine ⟨B, fun j hj ↦ hin 0 (Or.inr hj),
    hasCardinalLT_iUnion _ (by simpa [HasCardinalLT] using hκ) hsmall, inferInstance, ?_⟩
  intro j i y
  obtain ⟨n, hn⟩ := Set.mem_iUnion.1 j.property
  have hk : liftAt j.val i y ∈ B := hin (n + 1) (by
    rw [hstep]
    exact Or.inr ⟨⟨⟨j.val, hn⟩, i, y⟩, rfl⟩)
  obtain ⟨e, x, hx⟩ := (exists_stage_surjectivity_witness F G α hc h j.val i y).choose_spec
  exact ⟨⟨liftAt j.val i y, hk⟩, e, x, hx⟩

omit [∀ i, PreservesFilteredColimitsOfSize.{u, u} (F i)] in
private theorem surjective_of_isColimit_of_later_lifts {J : Type u} [SmallCategory J] [IsFiltered J]
    {D : J ⥤ C} {c : Cocone D} (hc : IsColimit c)
    (h : ∀ (j : J) (i : I) (y : (G i).obj (D.obj j)),
      ∃ (k : J) (e : j ⟶ k) (x : (F i).obj (D.obj k)),
        (α i).app (D.obj k) x = (G i).map (D.map e) y) :
    ∀ i, Function.Surjective ((α i).app c.pt) := by
  intro i y
  obtain ⟨j, z, hz⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves (G i) hc) y
  obtain ⟨k, e, x, hx⟩ := h j i z
  refine ⟨(F i).map (c.ι.app k) x, ?_⟩
  calc
    _ = (G i).map (c.ι.app k) ((α i).app (D.obj k) x) :=
      congr_hom ((α i).naturality (c.ι.app k)) x
    _ = (G i).map (c.ι.app j) z := by
      rw [hx]
      exact congr_hom (((G i).map_comp (D.map e) (c.ι.app k)).symm.trans
        ((G i).congr_map (c.w e))) z
    _ = y := hz

attribute [local instance] Cardinal.fact_isRegular_aleph0

private theorem exists_small_surjectivity_presentation
    [IsCardinalAccessibleCategory C Cardinal.aleph0.{u}]
    {κ : Cardinal.{u}} [Fact κ.IsRegular] (hκ : Cardinal.aleph0.{u}.SharplyLT κ)
    (hI : HasCardinalLT I κ)
    (hG : ∀ {X : C}, IsFinitelyPresentable.{u} X → ∀ i, HasCardinalLT ((G i).obj X) κ)
    {X : C} (hX : ∀ i, Function.Surjective ((α i).app X)) :
    ∃ (J : Type u) (_ : PartialOrder J) (_ : IsCardinalFiltered J κ),
      ((isCardinalPresentable C κ) ⊓
        (fun Y : C ↦ ∀ i, Function.Surjective ((α i).app Y))).colimitsOfShape J X := by
  classical
  let P : ObjectProperty C := fun Y ↦ ∀ i, Function.Surjective ((α i).app Y)
  obtain ⟨J₀, _, _, ⟨p₀⟩⟩ :=
    (isCardinalFilteredGenerator_isCardinalPresentable C Cardinal.aleph0.{u}).exists_colimitsOfShape X
  obtain ⟨J, _, hJ, e, _⟩ := IsCardinalFiltered.exists_cardinal_directed J₀ Cardinal.aleph0.{u}
  let : IsFiltered J := isFiltered_of_isCardinalFiltered J Cardinal.aleph0.{u}
  let p := p₀.reindex e
  let K := Subtype (IsCardinalFilteredAndHasCardinalLT Cardinal.aleph0.{u} κ J)
  let L : K ⥤ C := functor Cardinal.aleph0.{u} κ p
  let good := {A : K // P (L.obj A)}
  have exists_good (A : Set J) (hA : HasCardinalLT A κ) :
      ∃ B : good, A ⊆ B.val.val := by
    obtain ⟨B, hAB, hBsmall, hBfilt, hB⟩ :=
      small_stage_superset F G α hκ.lt hI p.isColimit hX
        (fun j ↦ hG (p.prop_diag_obj j)) A hA
    let B' : K := ⟨B, (isCardinalFiltered_aleph0_iff B).2 hBfilt, hBsmall⟩
    have hB' : P (L.obj B') := by
      let : IsCardinalFiltered B'.val Cardinal.aleph0.{u} := B'.prop.1
      let : IsFiltered B'.val := hBfilt
      let : HasColimitsOfShape B'.val C :=
        HasCardinalFilteredColimits.hasColimitsOfShape C Cardinal.aleph0.{u} B'.val
      apply surjective_of_isColimit_of_later_lifts F G α
        (colimit.isColimit (B'.val.mono_coe.functor ⋙ p.diag))
      intro j i y
      obtain ⟨k, e', x, hx⟩ := hB j i y
      exact ⟨k, homOfLE (leOfHom e'), x, hx⟩
    exact ⟨⟨B', hB'⟩, hAB⟩
  let : IsCardinalFiltered good κ := isCardinalFiltered_preorder good κ
    (fun Z A hA ↦ by
      obtain ⟨B, hB⟩ := exists_good (⋃ z, (A z).val.val)
        (hasCardinalLT_iUnion _ ((hasCardinalLT_iff_cardinal_mk_lt _ _).2 hA)
          (fun z ↦ (A z).val.prop.2))
      exact ⟨B, fun z ↦ (Set.subset_iUnion (fun z ↦ (A z).val.val) z).trans hB⟩)
  let : IsFiltered good := isFiltered_of_isCardinalFiltered good κ
  let : IsDirectedOrder good := IsFiltered.isDirectedOrder good
  let hmon : Monotone (Subtype.val : good → K) := fun _ _ h ↦ h
  let : hmon.functor.Final := (Monotone.final_functor_iff hmon).2 fun B ↦
    exists_good B.val B.prop.2
  let D : good ⥤ C := hmon.functor ⋙ L
  let c : Cocone D := (cocone Cardinal.aleph0.{u} κ p).whisker hmon.functor
  have hc : IsColimit c := (Functor.Final.isColimitWhiskerEquiv _ _).symm
    (isColimit Cardinal.aleph0.{u} κ p)
  refine ⟨good, inferInstance, inferInstance, ⟨⟨D, c.ι, hc⟩, fun B ↦ ⟨?_, B.prop⟩⟩⟩
  let E := B.val.val.mono_coe.functor ⋙ p.diag
  let (b : B.val.val) : IsCardinalPresentable (E.obj b) κ := by
    let : IsFinitelyPresentable.{u} (E.obj b) := p.prop_diag_obj b.val
    exact isCardinalPresentable_of_le _ hκ.le
  exact isCardinalPresentable_of_isColimit _ (colimit.isColimit E) κ
    ((hasCardinalLT_arrow_iff_of_isThin _ _ hκ.le).2 B.val.prop.2)

/-- A full subcategory of a finitely accessible category defined by a small
family of surjectivity tests between finitary set-valued functors is
accessible. -/
theorem isAccessibleSubcategory_of_filteredColimitSurjectivity
    [IsCardinalAccessibleCategory C Cardinal.aleph0.{u}] :
    IsAccessibleSubcategory.{u} (fun X : C ↦ ∀ i, Function.Surjective ((α i).app X)) := by
  let P : ObjectProperty C := fun X ↦ ∀ i, Function.Surjective ((α i).app X)
  let R := ⨆ i, (isCardinalPresentable C Cardinal.aleph0.{u}).map (G i)
  obtain ⟨κ₁, hκ₁, h₁⟩ := HasCardinalLT.exists_regular_cardinal.{u} I
  obtain ⟨κ₂, _, h₂⟩ := ObjectProperty.le_isCardinalPresentable.{u} R
  let : Fact κ₁.IsRegular := ⟨hκ₁⟩
  obtain ⟨κ, _, hκ, hκI, hκG⟩ := Cardinal.SharplyLT.exists_of_triple Cardinal.aleph0.{u} κ₁ κ₂
  let : IsCardinalAccessibleCategory C κ := hκ.isCardinalAccessibleCategory C
  let Q := isCardinalPresentable C κ ⊓ P
  let : ObjectProperty.EssentiallySmall.{u} Q := ObjectProperty.EssentiallySmall.of_le inf_le_left
  obtain ⟨Q₀, hQ₀, hQP, hQ⟩ := ObjectProperty.EssentiallySmall.exists_small_le Q
  refine ⟨κ, inferInstance, ⟨?_, Q₀, hQ₀, hQP.trans inf_le_right, ?_⟩⟩
  · intro J _ _
    let : IsFiltered J := isFiltered_of_isCardinalFiltered J κ
    refine ⟨fun X ⟨p⟩ ↦ surjective_of_isColimit_of_later_lifts F G α p.isColimit
      (fun j i y ↦ ?_)⟩
    obtain ⟨x, hx⟩ := p.prop_diag_obj j i y
    exact ⟨j, 𝟙 _, x, hx.trans (by simp)⟩
  · intro X hX
    have hsmall {Y : C} (hY : IsFinitelyPresentable.{u} Y) (i : I) :
        HasCardinalLT ((G i).obj Y) κ := by
      let : IsCardinalPresentable ((G i).obj Y) κ₂ :=
        h₂ _ ((le_iSup (fun i ↦ (isCardinalPresentable C Cardinal.aleph0.{u}).map (G i)) i) _
          (ObjectProperty.prop_map_obj _ _ hY))
      exact (Types.isCardinalPresentable_iff κ).1 (isCardinalPresentable_of_le _ hκG.le)
    obtain ⟨J, hJ, hJκ, hp⟩ := exists_small_surjectivity_presentation F G α
      hκ (h₁.of_le hκI.le) @hsmall hX
    let : PartialOrder J := hJ
    refine ⟨J, inferInstance, hJκ, ?_⟩
    rw [← ObjectProperty.colimitsOfShape_isoClosure]
    exact (ObjectProperty.colimitsOfShape_monotone _ hQ) _ hp

end

end HigherToposTheory
