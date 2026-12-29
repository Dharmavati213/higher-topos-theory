module

import HigherToposTheory.Chapter1.AccessibleSubcategories
import Mathlib.CategoryTheory.Presentable.SharplyLT.Lemmas
import Mathlib.CategoryTheory.Presentable.Type
import Mathlib.CategoryTheory.Limits.Types.Filtered

open CategoryTheory Limits ConcreteCategory
open Cardinal.SharplyLT Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT

universe u v w

namespace HigherToposTheory
noncomputable section

set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

/- The stage and presentation arguments adapt
`HigherToposTheory.Chapter1.AccessibleSurjectivitySubcategories`.
At a general regular cardinal the stage closure is transfinite. -/

variable {C : Type v} [Category.{w} C] {I : Type u}
  (F G : I → C ⥤ Type u) (α : ∀ i, F i ⟶ G i)
  {ρ : Cardinal.{u}} [Fact ρ.IsRegular]
  [∀ i, (F i).IsCardinalAccessible ρ]
  [∀ i, (G i).IsCardinalAccessible ρ]

private theorem exists_stage_surjectivity_witness {J : Type u} [PartialOrder J] [IsCardinalFiltered J ρ]
    {D : J ⥤ C} {c : Cocone D} (hc : IsColimit c)
    (h : ∀ i, Function.Surjective ((α i).app c.pt))
    (j : J) (i : I) (y : (G i).obj (D.obj j)) :
    ∃ (k : J) (e : j ⟶ k) (x : (F i).obj (D.obj k)),
      (α i).app (D.obj k) x = (G i).map (D.map e) y := by
  let : IsFiltered J := isFiltered_of_isCardinalFiltered J ρ
  let : PreservesColimitsOfShape J (F i) := Functor.preservesColimitsOfShape_of_isCardinalAccessible _ ρ J
  let : PreservesColimitsOfShape J (G i) := Functor.preservesColimitsOfShape_of_isCardinalAccessible _ ρ J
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
    (hκ : ρ.SharplyLT κ) (hI : HasCardinalLT I κ)
    {J : Type u} [PartialOrder J] [IsCardinalFiltered J ρ] {D : J ⥤ C} {c : Cocone D}
    (hc : IsColimit c) (h : ∀ i, Function.Surjective ((α i).app c.pt))
    (hG : ∀ j i, HasCardinalLT ((G i).obj (D.obj j)) κ)
    (A : Set J) (hA : HasCardinalLT A κ) :
    ∃ B : Set J, A ⊆ B ∧ HasCardinalLT B κ ∧ IsCardinalFiltered B ρ ∧
      ∀ j : B, ∀ i : I, ∀ y : (G i).obj (D.obj j.val),
        ∃ (k : B) (e : j.val ⟶ k.val) (x : (F i).obj (D.obj k.val)),
          (α i).app (D.obj k.val) x = (G i).map (D.map e) y := by
  classical
  let liftAt (j : J) (i : I) (y : (G i).obj (D.obj j)) :=
    (exists_stage_surjectivity_witness F G α (ρ := ρ) hc h j i y).choose
  let witnesses (B : Set J) := Σ j : B, Σ i : I, (G i).obj (D.obj j.val)
  let enlarged (B : Set J) : Set J :=
    B ∪ Set.range (fun t : witnesses B ↦ liftAt t.1.val t.2.1 t.2.2)
  have smallEnlarged (B : Set J) (hB : HasCardinalLT B κ) : HasCardinalLT (enlarged B) κ := by
    have hW : HasCardinalLT (witnesses B) κ :=
      hasCardinalLT_sigma _ _ hB fun j ↦ hasCardinalLT_sigma _ _ hI (hG j.val)
    exact hasCardinalLT_union (Fact.out : κ.IsRegular).aleph0_le hB
      (hW.of_surjective _ Set.rangeFactorization_surjective)
  choose close hsub hfiltered hsmall using fun (B : Set J) hB ↦
    hκ.exists_isCardinalFiltered_set (enlarged B) (smallEnlarged B hB)
  let step (B : Set J) : Set J := if hB : HasCardinalLT B κ then close B hB else B
  have hstep (B : Set J) (hB : HasCardinalLT B κ) : step B = close B hB := dite_eq_left hB
  have hle (B : Set J) : B ≤ step B := by
    by_cases hB : HasCardinalLT B κ
    · rw [hstep B hB]
      exact Set.subset_union_left.trans (hsub _ _)
    · rw [show step B = B from dite_eq_right hB]
  let L := ρ.ord.ToType
  let : Nonempty L := Cardinal.nonempty_ord_toType (c := ρ) (Fact.out : ρ.IsRegular).ne_zero
  let : OrderBot L := WellFoundedLT.toOrderBot L
  let : NoMaxOrder L := Cardinal.noMaxOrder (Fact.out : ρ.IsRegular).aleph0_le
  let stage (j : L) : Set J := supTransfiniteIterate step j A
  have hm : Monotone stage := supTransfiniteIterate_monotone _ hle
  have hs (j : L) : HasCardinalLT (stage j) κ := by
    induction j using SuccOrder.limitRecOn with
    | isMin j hj => simpa [stage, hj.eq_bot] using hA
    | succ j hj ih =>
      change HasCardinalLT (supTransfiniteIterate step (Order.succ j) A : Set J) κ
      rw [supTransfiniteIterate_succ_of_not_isMax _ _ hj, hstep _ ih]
      exact hsmall _ _
    | isSuccLimit j hj ih =>
      change HasCardinalLT (supTransfiniteIterate step j A : Set J) κ
      rw [supTransfiniteIterate_limit _ _ hj, Set.iSup_eq_iUnion]
      have hL : HasCardinalLT L κ := by
        simpa [L, hasCardinalLT_iff_cardinal_mk_lt] using hκ.lt
      exact hasCardinalLT_iUnion _ (hL.of_injective Subtype.val Subtype.val_injective)
        (fun k ↦ ih k.val k.property)
  have hsucc (j : L) : stage (Order.succ j) = close (stage j) (hs j) :=
    (supTransfiniteIterate_succ _ _ j).trans (hstep _ _)
  let B := ⋃ j : L, stage j
  have hin (j : L) {x : J} (hx : x ∈ stage j) : x ∈ B := Set.mem_iUnion.2 ⟨j, hx⟩
  refine ⟨B, fun j hj ↦ hin ⊥ (by simpa [stage] using hj), ?_, ?_, ?_⟩
  · exact hasCardinalLT_iUnion _ (by simpa [L, hasCardinalLT_iff_cardinal_mk_lt] using hκ.lt) hs
  · apply isCardinalFiltered_preorder B ρ
    intro T f hf
    have hT := (hasCardinalLT_iff_cardinal_mk_lt _ _).2 hf
    choose j hj using fun t ↦ Set.mem_iUnion.1 (f t).property
    let m := IsCardinalFiltered.max j hT
    let m' := Order.succ m
    let : IsCardinalFiltered (stage m') ρ := (hsucc m).symm ▸ hfiltered _ _
    let f' (t : T) : stage m' :=
      ⟨(f t).val, hm ((leOfHom (IsCardinalFiltered.toMax j hT t)).trans
        (Order.le_succ _)) (hj t)⟩
    let b := IsCardinalFiltered.max f' hT
    exact ⟨⟨b.val, hin m' b.property⟩, fun t ↦ leOfHom (IsCardinalFiltered.toMax f' hT t)⟩
  · intro j i y
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 j.property
    have hk : liftAt j.val i y ∈ B := hin (Order.succ n) (by
      rw [hsucc n]
      exact hsub _ _ (Or.inr ⟨⟨⟨j.val, hn⟩, i, y⟩, rfl⟩))
    obtain ⟨e, x, hx⟩ := (exists_stage_surjectivity_witness F G α (ρ := ρ) hc h j.val i y).choose_spec
    exact ⟨⟨liftAt j.val i y, hk⟩, e, x, hx⟩

omit [∀ i, (F i).IsCardinalAccessible ρ] in
private theorem surjective_of_isColimit_of_later_lifts {J : Type u} [SmallCategory J] [IsCardinalFiltered J ρ]
    {D : J ⥤ C} {c : Cocone D} (hc : IsColimit c)
    (h : ∀ (j : J) (i : I) (y : (G i).obj (D.obj j)),
      ∃ (k : J) (e : j ⟶ k) (x : (F i).obj (D.obj k)),
        (α i).app (D.obj k) x = (G i).map (D.map e) y) :
    ∀ i, Function.Surjective ((α i).app c.pt) := by
  intro i y
  let : PreservesColimitsOfShape J (G i) := Functor.preservesColimitsOfShape_of_isCardinalAccessible _ ρ J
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

private theorem exists_small_surjectivity_presentation
    [IsCardinalAccessibleCategory C ρ]
    {κ : Cardinal.{u}} [Fact κ.IsRegular] (hκ : ρ.SharplyLT κ)
    (hI : HasCardinalLT I κ)
    (hG : ∀ {X : C}, IsCardinalPresentable X ρ → ∀ i, HasCardinalLT ((G i).obj X) κ)
    {X : C} (hX : ∀ i, Function.Surjective ((α i).app X)) :
    ∃ (J : Type u) (_ : PartialOrder J) (_ : IsCardinalFiltered J κ),
      ((isCardinalPresentable C κ) ⊓
        (fun Y : C ↦ ∀ i, Function.Surjective ((α i).app Y))).colimitsOfShape J X := by
  classical
  let P : ObjectProperty C := fun Y ↦ ∀ i, Function.Surjective ((α i).app Y)
  obtain ⟨J₀, _, _, ⟨p₀⟩⟩ :=
    (isCardinalFilteredGenerator_isCardinalPresentable C ρ).exists_colimitsOfShape X
  obtain ⟨J, _, hJ, e, _⟩ := IsCardinalFiltered.exists_cardinal_directed J₀ ρ
  let : IsFiltered J := isFiltered_of_isCardinalFiltered J ρ
  let p := p₀.reindex e
  let K := Subtype (IsCardinalFilteredAndHasCardinalLT ρ κ J)
  let L : K ⥤ C := functor ρ κ p
  let good := {A : K // P (L.obj A)}
  have exists_good (A : Set J) (hA : HasCardinalLT A κ) :
      ∃ B : good, A ⊆ B.val.val := by
    obtain ⟨B, hAB, hBsmall, hBfilt, hB⟩ :=
      small_stage_superset F G α hκ hI p.isColimit hX
        (fun j ↦ hG (p.prop_diag_obj j)) A hA
    let B' : K := ⟨B, hBfilt, hBsmall⟩
    have hB' : P (L.obj B') := by
      let : IsCardinalFiltered B'.val ρ := B'.prop.1
      let : HasColimitsOfShape B'.val C :=
        HasCardinalFilteredColimits.hasColimitsOfShape C ρ B'.val
      apply surjective_of_isColimit_of_later_lifts F G α (ρ := ρ)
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
  let c : Cocone D := (cocone ρ κ p).whisker hmon.functor
  have hc : IsColimit c := (Functor.Final.isColimitWhiskerEquiv _ _).symm
    (isColimit ρ κ p)
  refine ⟨good, inferInstance, inferInstance, ⟨⟨D, c.ι, hc⟩, fun B ↦ ⟨?_, B.prop⟩⟩⟩
  let E := B.val.val.mono_coe.functor ⋙ p.diag
  let (b : B.val.val) : IsCardinalPresentable (E.obj b) κ := by
    let : IsCardinalPresentable (E.obj b) ρ := p.prop_diag_obj b.val
    exact isCardinalPresentable_of_le _ hκ.le
  exact isCardinalPresentable_of_isColimit _ (colimit.isColimit E) κ
    ((hasCardinalLT_arrow_iff_of_isThin _ _ (Fact.out : κ.IsRegular).aleph0_le).2 B.val.prop.2)

/-- A small family of surjectivity tests between accessible set-valued
functors defines an accessible full subcategory. -/
theorem isAccessibleSubcategory_of_cardinalFilteredColimitSurjectivity
    [IsCardinalAccessibleCategory C ρ] :
    IsAccessibleSubcategory.{u} (fun X : C ↦ ∀ i, Function.Surjective ((α i).app X)) := by
  let P : ObjectProperty C := fun X ↦ ∀ i, Function.Surjective ((α i).app X)
  let R := ⨆ i, (isCardinalPresentable C ρ).map (G i)
  obtain ⟨κ₁, hκ₁, h₁⟩ := HasCardinalLT.exists_regular_cardinal.{u} I
  obtain ⟨κ₂, _, h₂⟩ := ObjectProperty.le_isCardinalPresentable.{u} R
  let : Fact κ₁.IsRegular := ⟨hκ₁⟩
  obtain ⟨κ, _, hκ, hκI, hκG⟩ := Cardinal.SharplyLT.exists_of_triple ρ κ₁ κ₂
  let : IsCardinalAccessibleCategory C κ := hκ.isCardinalAccessibleCategory C
  let Q := isCardinalPresentable C κ ⊓ P
  let : ObjectProperty.EssentiallySmall.{u} Q := ObjectProperty.EssentiallySmall.of_le inf_le_left
  obtain ⟨Q₀, hQ₀, hQP, hQ⟩ := ObjectProperty.EssentiallySmall.exists_small_le Q
  refine ⟨κ, inferInstance, ⟨?_, Q₀, hQ₀, hQP.trans inf_le_right, ?_⟩⟩
  · intro J _ _
    let : IsCardinalFiltered J ρ :=
      IsCardinalFiltered.of_le J hκ.le
    refine ⟨fun X ⟨p⟩ ↦ surjective_of_isColimit_of_later_lifts F G α (ρ := ρ) p.isColimit
      (fun j i y ↦ ?_)⟩
    obtain ⟨x, hx⟩ := p.prop_diag_obj j i y
    exact ⟨j, 𝟙 _, x, hx.trans (by simp)⟩
  · intro X hX
    have hsmall {Y : C} (hY : IsCardinalPresentable Y ρ) (i : I) :
        HasCardinalLT ((G i).obj Y) κ := by
      let : IsCardinalPresentable ((G i).obj Y) κ₂ :=
        h₂ _ ((le_iSup (fun i ↦ (isCardinalPresentable C ρ).map (G i)) i) _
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
