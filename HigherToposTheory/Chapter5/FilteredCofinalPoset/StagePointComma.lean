module

public import HigherToposTheory.Chapter5.Filtered
public import LeanFormalizations.Quasicategories.SmallFinalSubcomplexes
import HigherToposTheory.Chapter2.Bifibrations
import HigherToposTheory.Chapter2.InitialFinalObjects
import LeanFormalizations.Quasicategories.SimplicialJoinAssociativity
import LeanFormalizations.Quasicategories.SimplicialJoinSmallness
import LeanFormalizations.Quasicategories.StrongFinalUndercategories

/-!
# The point-comma of the small-final stage map

For HTT Proposition 5.3.1.18 (April 2017, printed pp. 386–387), the
join attached to a small diagram in the point-comma and all stages
encountered by that diagram fit in one small stage with a strongly
final vertex. A relative cone extension inside that stage preserves
the diagram strictly, including its maps to the nerve and the point
undercategory.

The proof of `mono_joinInr` adapts the private `mono_inr` proof by the
lean-formalizations contributors. [Pinned source](https://github.com/higher-category-formalization/lean-formalizations/blob/add9228c0df77a23adcc9653d123929c556bdde1/LeanFormalizations/Quasicategories/SimplicialJoinQuasicategory.lean#L74-L82)

Copyright (c) 2026 The lean-formalizations contributors.
The adaptation uses Apache-2.0. See `LICENSES/lean-formalizations-Apache-2.0.txt`.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open scoped Simplicial CategoryTheory.Prod
open LeanFormalizations.Quasicategories
  (SmallFinalSubcomplex IsKappaSmall exists_lift_nerveSubset nerveSubsetInclusion
    exists_rightCone_of_isFinal exists_extend_rightCone_at_isFinal leftFibrations
    leftFibrations_le_innerFibrations)

universe u

namespace HigherToposTheory

noncomputable section

local notation "P" => Δ[0]

/-- The strict comma object over a point, with its actual Book undercategory projection. -/
abbrev stagePointComma {K N : SSet.{u}} (j : N ⟶ K) (x : P ⟶ K) :=
  pullback j (simplicialUndercategoryProjection x)

/-- The right join inclusion factors through the left unit. -/
private theorem mono_joinInr (L R : SSet.{u}) : Mono (simplicialJoinInr L R) := by
  let i : (⊥_ SSet.{u}) ⟶ L := initial.to L
  have : Mono i := inferInstanceAs (Mono (initial.to L))
  have : IsIso (simplicialJoinInr (⊥_ SSet.{u}) R) :=
    LeanFormalizations.Quasicategories.isIso_simplicialJoinInr_initial R
  have : Mono (simplicialJoinBifunctor.map (i ×ₘ 𝟙 R)) :=
    LeanFormalizations.Quasicategories.simplicialJoin_map_mono i (𝟙 R)
  have hn := simplicialJoinInr_naturality i (𝟙 R)
  rw [Category.id_comp] at hn
  rw [← hn]
  infer_instance

private theorem exists_posetCone_in_downset {A : Type u} [PartialOrder A] {L : SSet.{u}}
    (f : L ⟶ nerve A) (b : A) (hf : ∀ t : L _⦋0⦌, (f.app (op ⦋0⦌) t).obj 0 ≤ b) :
    ∃ G : simplicialRightCone L ⟶ nerve (↥(Set.Iic b)),
      simplicialRightConeDiagram.app L ≫ (G ≫ nerveSubsetInclusion _) = f ∧
      simplicialRightConePoint.app L ≫ (G ≫ nerveSubsetInclusion _) =
        SSet.const (ComposableArrows.mk₀ b) := by
  obtain ⟨g, hg⟩ := exists_lift_nerveSubset (Set.Iic b) f hf
  let top : Set.Iic b := ⊤
  have ht := (isFinal_nerve_iff_nonempty_isTerminal top).2 ⟨Limits.isTerminalTop⟩
  obtain ⟨G, hG, hGpt⟩ := exists_rightCone_of_isFinal _ ht g
  refine ⟨G, ?_, ?_⟩
  · change LeanFormalizations.Quasicategories.simplicialJoinInl L P ≫ G ≫ _ = f
    rw [← Category.assoc, hG, hg]
  · change LeanFormalizations.Quasicategories.simplicialJoinInr L P ≫ G ≫ _ = _
    have hGpt' : LeanFormalizations.Quasicategories.simplicialJoinInr L P ≫ G =
        SSet.const (ComposableArrows.mk₀ top) := hGpt
    rw [← Category.assoc, hGpt']
    refine (SSet.const_comp (ComposableArrows.mk₀ top) (nerveSubsetInclusion (Set.Iic b))).trans ?_
    apply congrArg (SSet.const (X := P))
    refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
    exact (LeanFormalizations.Quasicategories.nerveSubsetInclusion_app_obj (Set.Iic b)
      (d := op ⦋0⦌) (ComposableArrows.mk₀ top) i).trans rfl

section AssociatedJoins

local notation "J" => LeanFormalizations.Quasicategories.simplicialJoin
local notation "jl" => LeanFormalizations.Quasicategories.simplicialJoinInl
local notation "jr" => LeanFormalizations.Quasicategories.simplicialJoinInr
local notation "jmap" => LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map

private theorem extend_joined_stage_cone {L K : SSet.{u}} {x : P ⟶ K} {B : K.Subcomplex}
    {v : (B : SSet.{u}) _⦋0⦌} (hv : LeanFormalizations.Quasicategories.IsFinal B v)
    (a : J P L ⟶ K) (ha : Subcomplex.range a ≤ B)
    (p : J L P ⟶ K) (hp : Subcomplex.range p ≤ B)
    (haPoint : jl P L ≫ a = x)
    (hbase : jr P L ≫ a = jl L P ≫ p)
    (hpt : jr L P ≫ p = SSet.const v.val) :
    ∃ e : J P (J L P) ⟶ K,
      jl P (J L P) ≫ e = x ∧ jr P (J L P) ≫ e = p ∧
        jmap (𝟙 P ×ₘ jl L P) ≫ e = a := by
  let aB := Subcomplex.lift a ha
  let pB := Subcomplex.lift p hp
  have haB : jl L P ≫ pB = jr P L ≫ aB := by
    apply (cancel_mono B.ι).1
    simpa only [aB, pB, Category.assoc, Subcomplex.lift_ι] using hbase.symm
  have hpB : jr L P ≫ pB = SSet.const v := by
    apply (cancel_mono B.ι).1
    rw [Category.assoc, show pB ≫ B.ι = p from Subcomplex.lift_ι _ hp, SSet.const_comp]
    exact hpt
  have : Mono (jr P L) := mono_joinInr _ _
  obtain ⟨q, hqBase, _, hqOld⟩ := exists_extend_rightCone_at_isFinal (jr P L) aB hv pB haB hpB
  let assoc := LeanFormalizations.Quasicategories.simplicialJoinAssociator P L P
  let e := assoc.inv ≫ q ≫ B.ι
  have hOld : jmap (𝟙 P ×ₘ jl L P) ≫ e = a := by
    have h : jl (J P L) P ≫ assoc.hom = jmap (𝟙 P ×ₘ jl L P) :=
      LeanFormalizations.Quasicategories.simplicialJoinInl_comp_associator P L P
    rw [← h, show e = assoc.inv ≫ q ≫ B.ι from rfl, Category.assoc,
      Iso.hom_inv_id_assoc, ← Category.assoc, hqBase]
    exact Subcomplex.lift_ι _ ha
  have hRight : jr P (J L P) ≫ e = p := by
    have h : jmap (jr P L ×ₘ 𝟙 P) ≫ assoc.hom = jr P (J L P) :=
      LeanFormalizations.Quasicategories.simplicialJoinMapInr_comp_associator P L P
    rw [← h, show e = assoc.inv ≫ q ≫ B.ι from rfl, Category.assoc,
      Iso.hom_inv_id_assoc, ← Category.assoc, hqOld]
    exact Subcomplex.lift_ι _ hp
  refine ⟨e, ?_, hRight, hOld⟩
  calc
    jl P (J L P) ≫ e = (jl P L ≫ jmap (𝟙 P ×ₘ jl L P)) ≫ e := by
      rw [LeanFormalizations.Quasicategories.simplicialJoinInl_naturality, Category.id_comp]
    _ = x := by rw [Category.assoc, hOld, haPoint]

end AssociatedJoins

set_option backward.isDefEq.respectTransparency false in
/-- For every stage-compatible map, the actual strict point-comma has right cones
on all small diagrams. Stage compatibility uses the last vertex of each simplex
and fixes each chosen strongly final vertex. -/
theorem isKappaFiltered_stagePointComma
    {C : SSet.{u}} {D : Type u} {κ : Cardinal.{u}} (hC : IsKappaFiltered C κ)
    (hD : κ ≤ Cardinal.mk D)
    {j : nerve (SmallFinalSubcomplex (C ⊗ nerve (Codiscrete D)) κ) ⟶ C ⊗ nerve (Codiscrete D)}
    (v : ∀ b : SmallFinalSubcomplex (C ⊗ nerve (Codiscrete D)) κ,
      (b.val : SSet.{u}) _⦋0⦌)
    (hv : ∀ b, LeanFormalizations.Quasicategories.IsFinal b.val (v b))
    (hjVertex : ∀ b, j.app (op ⦋0⦌) (ComposableArrows.mk₀ b) = (v b).val)
    (hjStage : ∀ (n : ℕ) (t : (nerve (SmallFinalSubcomplex (C ⊗ nerve (Codiscrete D)) κ)) _⦋n⦌),
      j.app (op ⦋n⦌) t ∈ (t.obj (Fin.last n)).val.obj (op ⦋n⦌))
    (x : P ⟶ C ⊗ nerve (Codiscrete D)) :
    IsKappaFiltered (stagePointComma j x) κ := by
  let K := C ⊗ nerve (Codiscrete D)
  let A := SmallFinalSubcomplex K κ
  let π := simplicialUndercategoryProjection x
  let : C.Quasicategory := hC.1
  let : K.Quasicategory := SSet.quasicategory_of_innerFibration (snd C (nerve (Codiscrete D)))
  have hπ := (isLeftFibration_iff_leftFibrations π).1
    (isLeftFibration_simplicialUndercategoryProjection x)
  let : SSet.InnerFibration (pullback.fst j π) :=
    ⟨leftFibrations_le_innerFibrations _ (leftFibrations.pullback_fst j π hπ)⟩
  refine ⟨SSet.quasicategory_of_innerFibration (pullback.fst j π), hC.2.1, ?_⟩
  intro L hL d
  let f : L ⟶ nerve A := d ≫ pullback.fst j π
  let s : L ⟶ simplicialUndercategory x := d ≫ pullback.snd j π
  let a : simplicialLeftCone L ⟶ K := (simplicialUndercategoryHomEquiv x L s).val
  have haPoint : simplicialJoinInl P L ≫ a = x :=
    (simplicialUndercategoryHomEquiv x L s).property
  have haBase : simplicialJoinInr P L ≫ a = f ≫ j := by
    rw [← simplicialUndercategoryProjection_homEquiv x s]
    simpa only [s, f, Category.assoc] using
      congrArg (d ≫ ·) (pullback.condition (f := j) (g := π)).symm
  have hL' : IsKappaSmall L κ := hL
  let : Fact κ.IsRegular := ⟨hC.2.1⟩
  have hPoint : IsKappaSmall P κ :=
    ((LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff _).2 inferInstance).of_le
      hC.2.1.aleph0_le
  have hLeft : IsKappaSmall (simplicialLeftCone L) κ :=
    IsKappaSmall.join hC.2.1.aleph0_le hPoint hL'
  have hRange : IsKappaSmall (Subcomplex.range a : SSet.{u}) κ :=
    hasCardinalLT_nonDegenerate_of_epi (Subcomplex.toRange a) hLeft
  let vertex (t : L _⦋0⦌) : A := (f.app (op ⦋0⦌) t).obj 0
  let pieces (i : Option (L _⦋0⦌)) : K.Subcomplex :=
    i.elim (Subcomplex.range a) fun t ↦ (vertex t).val
  have hPieces (i : Option (L _⦋0⦌)) : IsKappaSmall (pieces i : SSet.{u}) κ := by
    cases i with
    | none => exact hRange
    | some t => exact (vertex t).property.1
  have hIndex : HasCardinalLT (Option (L _⦋0⦌)) κ :=
    (hasCardinalLT_option_iff _ _ hC.2.1.aleph0_le).2 hL'.vertices
  obtain ⟨B, hB⟩ := ((isKappaFiltered_iff_shared C κ).1 hC).exists_le_smallFinalSubcomplex hD
    (⨆ i, pieces i) (IsKappaSmall.iSup pieces hIndex hPieces)
  have ha : Subcomplex.range a ≤ B.val := (le_iSup pieces none).trans hB
  have hf (t : L _⦋0⦌) : vertex t ≤ B := (le_iSup pieces (some t)).trans hB
  obtain ⟨G, hG, hGpt⟩ := exists_posetCone_in_downset f B hf
  let g : simplicialRightCone L ⟶ nerve A := G ≫ nerveSubsetInclusion (Set.Iic B)
  let p := g ≫ j
  have hp : Subcomplex.range p ≤ B.val := by
    intro n y hy
    obtain ⟨w, rfl⟩ := hy
    rcases n with ⟨⟨n⟩⟩
    change j.app (op ⦋n⦌) ((nerveSubsetInclusion (Set.Iic B)).app _ (G.app _ w)) ∈ _
    have hh := hjStage n ((nerveSubsetInclusion (Set.Iic B)).app _ (G.app _ w))
    rw [LeanFormalizations.Quasicategories.nerveSubsetInclusion_app_obj] at hh
    exact ((G.app _ w).obj (Fin.last n)).property _ hh
  have hpBase : simplicialRightConeDiagram.app L ≫ p = f ≫ j := by
    rw [← Category.assoc]
    exact congrArg (· ≫ j) hG
  have hpPoint : simplicialRightConePoint.app L ≫ p = SSet.const (v B).val := by
    rw [← Category.assoc, show simplicialRightConePoint.app L ≫ g =
      SSet.const (ComposableArrows.mk₀ B) from hGpt, SSet.const_comp, hjVertex]
  obtain ⟨e, hePoint, heRight, heOld⟩ := extend_joined_stage_cone (hv B) a ha p hp
    haPoint (haBase.trans hpBase.symm) hpPoint
  let s' := (simplicialUndercategoryHomEquiv x (simplicialRightCone L)).symm ⟨e, hePoint⟩
  have he : (simplicialUndercategoryHomEquiv x (simplicialRightCone L) s').val = e :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hs' : s' ≫ π = g ≫ j := by
    rw [simplicialUndercategoryProjection_homEquiv, he]
    exact heRight
  have hsOld : simplicialRightConeDiagram.app L ≫ s' = s := by
    apply (simplicialUndercategoryHomEquiv x L).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_naturality, he]
    exact heOld
  refine ⟨pullback.lift g s' hs'.symm, ?_⟩
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst]
    exact hG
  · rw [Category.assoc, pullback.lift_snd]
    exact hsOld

end

end HigherToposTheory
