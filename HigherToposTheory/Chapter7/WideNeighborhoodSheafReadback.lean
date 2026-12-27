module

public import HigherToposTheory.Chapter7.SpectralQuotientSheafDescent

import Mathlib.CategoryTheory.Limits.Types.Filtered

/-!
# Wide-neighborhood readback and specialization of stalks

On a calibrated rational chart, containing the whole fiber of every rank-one point of
a domain is the geometric wide-neighborhood condition. For a closed map it is equivalent
to containing a saturated open neighborhood of the domain. On a compact prespectral space
a compact domain also admits the equivalent description by a compact open complementary
member of a cover.

The readback is the restriction cocone on the original opens. The criterion uses its being
a colimit for a basis of domains. This is the section condition of de Jong and van der Put,
[Étale Cohomology of Rigid Analytic Spaces, §2.3](https://ems.press/content/serial-article-files/25781#page=7),
in its wide-neighborhood formulation. Comparison with their particular rational
enlargements requires identifying the enlargement family on the chart.
-/

public section

open CategoryTheory Limits Opposite Set TopCat TopologicalSpace Topology

universe u

namespace HigherToposTheory.SpectralQuotientSheafDescent

variable {X Y : TopCat.{u}} (p : X ⟶ Y)

/-- Every point over a rank-one point of `K` belongs to `V`. -/
@[expose] def IsWideNeighborhood (K V : Opens X) : Prop :=
  p ⁻¹' (p '' (K : Set X)) ⊆ (V : Set X)

theorem IsWideNeighborhood.le {K V : Opens X} (h : IsWideNeighborhood p K V) : K ≤ V :=
  fun x hx ↦ h ⟨x, hx, rfl⟩

/-- The original neighborhoods with their original inclusions. -/
abbrev WideNeighborhoods (K : Opens X) := {V : Opens X // IsWideNeighborhood p K V}

private instance (K : Opens X) : IsCodirectedOrder (WideNeighborhoods p K) where
  directed U V := by
    refine ⟨⟨U.val ⊓ V.val, fun _ hx ↦ ⟨U.property hx, V.property hx⟩⟩, ?_, ?_⟩
    · exact (inf_le_left : U.val ⊓ V.val ≤ U.val)
    · exact (inf_le_right : U.val ⊓ V.val ≤ V.val)

private instance (K : Opens X) : IsCofilteredOrEmpty (WideNeighborhoods p K) :=
  isCofilteredOrEmpty_of_directed_ge _

instance (K : Opens X) : IsFilteredOrEmpty (WideNeighborhoods p K)ᵒᵖ := inferInstance

/-- The actual restriction diagram on the wide neighborhoods of a domain. -/
abbrev wideNeighborhoodDiagram (F : X.Presheaf (Type u)) (K : Opens X) :
    (WideNeighborhoods p K)ᵒᵖ ⥤ Type u :=
  (Monotone.functor (f := fun V : WideNeighborhoods p K ↦ V.val) (fun _ _ h ↦ h)).op ⋙ F

/-- Restriction from the wide neighborhoods to the original domain. -/
abbrev wideNeighborhoodReadback (F : X.Presheaf (Type u)) (K : Opens X) :
    Cocone (wideNeighborhoodDiagram p F K) where
  pt := F.obj (op K)
  ι.app V := F.map (homOfLE (V.unop.property.le p)).op
  ι.naturality U V f := by
    dsimp [wideNeighborhoodDiagram]
    rw [Category.comp_id, ← F.map_comp]
    congr 1

/-- The wide-neighborhood condition is equivalent to having an intermediate open
pulled back from the rank-one space. -/
theorem isWideNeighborhood_iff_exists_preimage (hc : IsClosedMap p) {K V : Opens X} :
    IsWideNeighborhood p K V ↔
      ∃ W : Opens Y, K ≤ (Opens.map p).obj W ∧ (Opens.map p).obj W ≤ V := by
  constructor
  · intro h
    let W : Opens Y := ⟨Set.kernImage p V, isClosedMap_iff_kernImage.1 hc V.isOpen⟩
    exact ⟨W, fun _ hx _ he ↦ h ⟨_, hx, he.symm⟩, fun _ hx ↦ hx rfl⟩
  · rintro ⟨W, hKW, hWV⟩ x ⟨z, hz, he⟩
    exact hWV (show p x ∈ W by rw [← he]; exact hKW hz)

/-- On the compact chart the wide condition says that `V` and a compact open whose
rank-one image avoids the domain form a cover. -/
theorem isWideNeighborhood_iff_compact_cover [CompactSpace X] [PrespectralSpace X]
    [T2Space Y] {K V : Opens X} (hK : IsCompact (K : Set X)) :
    IsWideNeighborhood p K V ↔
      ∃ C : Opens X, IsCompact (C : Set X) ∧ V ⊔ C = ⊤ ∧
        Disjoint (p '' (K : Set X)) (p '' (C : Set X)) := by
  constructor
  · intro h
    have ho : IsOpen (p ⁻¹' (p '' (K : Set X))ᶜ) :=
      (hK.image p.hom.continuous).isClosed.isOpen_compl.preimage p.hom.continuous
    have hsub : (V : Set X)ᶜ ⊆ p ⁻¹' (p '' (K : Set X))ᶜ :=
      fun _ hx hk ↦ hx (h hk)
    obtain ⟨C, hCc, hCo, hVC, hC⟩ :=
      PrespectralSpace.exists_isCompact_and_isOpen_between
        V.isOpen.isClosed_compl.isCompact ho hsub
    refine ⟨⟨C, hCo⟩, hCc, top_le_iff.mp (fun x _ ↦ ?_), ?_⟩
    · exact or_iff_not_imp_left.mpr (fun hx ↦ hVC hx)
    · refine Set.disjoint_left.mpr ?_
      rintro y hy ⟨x, hx, rfl⟩
      exact hC hx hy
  · rintro ⟨C, _, hcover, hd⟩ x hx
    have hx' : x ∈ V ⊔ C := hcover ▸ Opens.mem_top x
    exact hx'.resolve_right (fun hC ↦ Set.disjoint_left.mp hd hx ⟨x, hC, rfl⟩)

variable (η : Y → X) (hgen : ∀ x : X, η (p x) ⤳ x) (hη : ∀ y, p (η y) = y)

include hη in
set_option backward.isDefEq.respectTransparency false in
/-- Readback from wide neighborhoods on a basis implies that the actual generization
maps of stalks are bijective. The basis may be taken to be the original rational domains
when they present the chart topology. -/
theorem overconvergent_of_wideNeighborhoodReadback (hc : IsClosedMap p)
    {B : Set (Opens X)} (hB : Opens.IsBasis B) (F : X.Sheaf (Type u))
    (hF : ∀ K ∈ B, Nonempty (IsColimit (wideNeighborhoodReadback p F.presheaf K))) :
    Overconvergent p η hgen F := by
  rw [overconvergent_iff_bijective]
  intro x
  have extendGerm (z : X) (g : F.presheaf.stalk z) :
      ∃ (V : Opens Y) (hz : p z ∈ V) (s : F.presheaf.obj (op ((Opens.map p).obj V))),
        F.presheaf.germ _ z hz s = g := by
    obtain ⟨K, hz, hKB, s, rfl⟩ :=
      TopCat.Presheaf.exists_mem_germ_eq_of_isBasis hB F.presheaf z g
    obtain ⟨W, t, ht⟩ := Types.jointly_surjective_of_isColimit (hF K hKB).some s
    change F.presheaf.map (homOfLE (W.unop.property.le p)).op t = s at ht
    obtain ⟨V, hKV, hVW⟩ := (isWideNeighborhood_iff_exists_preimage p hc).1 W.unop.property
    refine ⟨V, hKV hz, F.presheaf.map (homOfLE hVW).op t, ?_⟩
    rw [F.presheaf.germ_res_apply, ← ht]
    exact (F.presheaf.germ_res_apply (homOfLE (W.unop.property.le p)) z hz t).symm
  constructor
  · intro a b hab
    obtain ⟨V, hxV, s, rfl⟩ := extendGerm x a
    obtain ⟨W, hxW, t, rfl⟩ := extendGerm x b
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      F.presheaf.germ_stalkSpecializes, F.presheaf.germ_stalkSpecializes] at hab
    obtain ⟨U, hηU, i, j, hst⟩ := F.presheaf.germ_eq _ _ _ s t hab
    obtain ⟨K, hKB, hηK, hKU⟩ := Opens.isBasis_iff_nbhd.mp hB hηU
    let R : Opens X := (Opens.map p).obj (V ⊓ W)
    have rV : R ≤ (Opens.map p).obj V := fun _ hz ↦ hz.1
    have rW : R ≤ (Opens.map p).obj W := fun _ hz ↦ hz.2
    have hKR : K ≤ R := fun _ hz ↦ ⟨i.le (hKU hz), j.le (hKU hz)⟩
    have hWide : IsWideNeighborhood p K R := fun z ⟨z', hz', he⟩ ↦
      show p z ∈ V ⊓ W by rw [← he]; exact hKR hz'
    let r : WideNeighborhoods p K := ⟨R, hWide⟩
    let s' := F.presheaf.map (homOfLE rV).op s
    let t' := F.presheaf.map (homOfLE rW).op t
    have he : (wideNeighborhoodReadback p F.presheaf K).ι.app (op r) s' =
        (wideNeighborhoodReadback p F.presheaf K).ι.app (op r) t' := by
      change F.presheaf.map (homOfLE hKR).op s' = F.presheaf.map (homOfLE hKR).op t'
      dsimp only [s', t']
      simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
      calc
        _ = F.presheaf.map (homOfLE hKU).op (F.presheaf.map i.op s) := by
          rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
          rfl
        _ = F.presheaf.map (homOfLE hKU).op (F.presheaf.map j.op t) := congrArg _ hst
        _ = _ := by rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]; rfl
    obtain ⟨J, f, g, hfg⟩ :=
      (Types.FilteredColimit.isColimit_eq_iff _ (hF K hKB).some).1 he
    have hxJ : x ∈ J.unop.val := J.unop.property ⟨η (p x), hηK, hη (p x)⟩
    have hf : J.unop.val ≤ R := f.unop.le
    have hg : J.unop.val ≤ R := g.unop.le
    have hfg' : F.presheaf.map (homOfLE hf).op s' = F.presheaf.map (homOfLE hg).op t' := hfg
    have h := F.presheaf.germ_ext (hxU := hf hxJ) (hxV := hg hxJ) _ hxJ (homOfLE hf) (homOfLE hg) hfg'
    rwa [F.presheaf.germ_res_apply, F.presheaf.germ_res_apply] at h
  · intro g
    obtain ⟨V, hηV, s, rfl⟩ := extendGerm (η (p x)) g
    have hxV : p x ∈ V := hη (p x) ▸ hηV
    refine ⟨F.presheaf.germ _ x hxV s, ?_⟩
    rw [← ConcreteCategory.comp_apply, F.presheaf.germ_stalkSpecializes]

end HigherToposTheory.SpectralQuotientSheafDescent
