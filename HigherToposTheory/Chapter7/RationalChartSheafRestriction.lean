module

public import HigherToposTheory.Chapter7.CalibratedRationalOverconvergence

/-!
# Restriction of set-valued overconvergence to a rational chart

The smaller map has source the original open chart and target its literal rank-one image.
A generization of a point of the chart still lies in the chart, even when some of the
point's other refinements lie outside. Mathlib's stalk comparison identifies the local
test with the original stalk maps at the points of the chart. For a compact chart, the
mounted wide-neighborhood theorem applies to the smaller map.
-/

public section

open CategoryTheory Limits Opposite Set TopCat TopologicalSpace Topology

universe u

namespace HigherToposTheory.SpectralQuotientSheafDescent

variable {X Y : TopCat.{u}} (p : X ⟶ Y) (U : Opens X)

/-- The restriction to an open chart with the literal image as target. -/
@[expose] def openChartMap : (Opens.toTopCat X).obj U ⟶ TopCat.of (p '' (U : Set X)) :=
  TopCat.ofHom ⟨fun x ↦ ⟨p x.val, x.val, x.property, rfl⟩,
    (p.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

variable (η : Y → X) (hgen : ∀ x : X, η (p x) ⤳ x) (hη : ∀ y, p (η y) = y)

/-- The original chosen generic point lies in every open containing one of its
specializations. This lifts the section to the actual image of the chart. -/
@[expose] def openChartGeneric (y : p '' (U : Set X)) : U :=
  ⟨η y.val, by
    obtain ⟨x, hx, he⟩ := y.property
    rw [← he]
    exact (hgen x).mem_open U.isOpen hx⟩

theorem openChartGeneric_specializes (x : U) :
    openChartGeneric p U η hgen (openChartMap p U x) ⤳ x :=
  (subtype_specializes_iff _ _).2 (hgen x.val)

include hη in
theorem openChartMap_generic (y : p '' (U : Set X)) :
    openChartMap p U (openChartGeneric p U η hgen y) = y :=
  Subtype.ext (hη y.val)

/-- Restriction computed on the original opens, via the open embedding. -/
noncomputable abbrev openChartRestriction (F : X.Sheaf (Type u)) :=
  (U.isOpenEmbedding.sheafPullback (Type u)).obj F

set_option backward.isDefEq.respectTransparency false in
/-- On the genuine smaller map, the stalk condition is precisely the original
generization-stalk test at points belonging to the chart. -/
theorem overconvergent_chartPullback_iff (F : X.Sheaf (Type u)) :
    Overconvergent (openChartMap p U) (openChartGeneric p U η hgen)
      (openChartGeneric_specializes p U η hgen)
      ((TopCat.Sheaf.pullback (Type u) U.inclusion').obj F) ↔
    ∀ x : U, IsIso (F.presheaf.stalkSpecializes (hgen x.val)) := by
  unfold Overconvergent
  refine forall_congr' fun x ↦ ?_
  let z := openChartGeneric p U η hgen (openChartMap p U x)
  let g : z ⤳ x := openChartGeneric_specializes p U η hgen x
  let a := stalkComparison U.inclusion' F x
  let b := stalkComparison U.inclusion' F z
  let r := ((TopCat.Sheaf.pullback (Type u) U.inclusion').obj F).presheaf.stalkSpecializes g
  let s := F.presheaf.stalkSpecializes (hgen x.val)
  have : IsIso a := isIso_stalkComparison U.inclusion' F x
  have : IsIso b := isIso_stalkComparison U.inclusion' F z
  have h : a ≫ r = s ≫ b := stalkComparison_specializes U.inclusion' F g
  change IsIso r ↔ IsIso s
  constructor
  · intro hr
    have : IsIso (s ≫ b) := h ▸ inferInstanceAs (IsIso (a ≫ r))
    exact IsIso.of_isIso_comp_right s b
  · intro hs
    have : IsIso (a ≫ r) := h.symm ▸ inferInstanceAs (IsIso (s ≫ b))
    exact IsIso.of_isIso_comp_left a r

/-- The same stalk test for restriction evaluated by the actual images of opens. -/
theorem overconvergent_chartRestriction_iff (F : X.Sheaf (Type u)) :
    Overconvergent (openChartMap p U) (openChartGeneric p U η hgen)
      (openChartGeneric_specializes p U η hgen) (openChartRestriction U F) ↔
    ∀ x : U, IsIso (F.presheaf.stalkSpecializes (hgen x.val)) := by
  let e := (U.isOpenEmbedding.sheafPullbackIso (Type u)).app F
  exact (⟨Overconvergent.of_iso _ _ _ e.inv, Overconvergent.of_iso _ _ _ e.hom⟩ :
    _ ↔ _).trans (overconvergent_chartPullback_iff p U η hgen F)

include hη in
set_option backward.isDefEq.respectTransparency false in
/-- Intrinsic readback on the compact smaller chart detects the ambient stalk
condition restricted to that chart. -/
theorem chartWideReadback_iff [PrespectralSpace X] [QuasiSeparatedSpace X] [T2Space Y]
    (hU : IsCompact (U : Set X)) (F : X.Sheaf (Type u)) :
    (∀ V : Opens U, IsCompact (V : Set U) →
      Nonempty (IsColimit (wideNeighborhoodReadback (openChartMap p U)
        (openChartRestriction U F).presheaf V))) ↔
    ∀ x : U, IsIso (F.presheaf.stalkSpecializes (hgen x.val)) := by
  let q := openChartMap p U
  let η' := openChartGeneric p U η hgen
  let hg := openChartGeneric_specializes p U η hgen
  let hs := openChartMap_generic p U η hgen hη
  let G := openChartRestriction U F
  let : CompactSpace ↑((Opens.toTopCat X).obj U) := isCompact_iff_compactSpace.mp hU
  let : CompactSpace ↑(TopCat.of (p '' (U : Set X))) :=
    isCompact_iff_compactSpace.mp (hU.image p.hom.continuous)
  let : PrespectralSpace ↑((Opens.toTopCat X).obj U) := U.isOpenEmbedding.prespectralSpace
  let : QuasiSeparatedSpace ↑((Opens.toTopCat X).obj U) := U.isOpenEmbedding.quasiSeparatedSpace
  have hc : IsClosedMap q := q.hom.continuous.isClosedMap
  rw [← overconvergent_chartRestriction_iff p U η hgen F]
  exact ⟨fun h ↦ overconvergent_of_wideNeighborhoodReadback q η' hg hs hc
      (PrespectralSpace.isBasis_opens ↑((Opens.toTopCat X).obj U)) G h,
    fun h V hV ↦ wideNeighborhoodReadback_of_overconvergent q η' hg hs G hc h V hV⟩

end HigherToposTheory.SpectralQuotientSheafDescent
