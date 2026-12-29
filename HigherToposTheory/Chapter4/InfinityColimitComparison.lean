module

public import HigherToposTheory.Chapter1.EnrichedFinality
public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter4.InitialObjectDuality
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences

/-!
# Colimits and limits in the printed sense of Definition 1.2.13.4

[HTT §1.2.13, printed pp. 47–48](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=65)
(April 9, 2017, PDF pp. 65–66).

`HigherToposTheory.Chapter2.InfinityColimits` defines `IsInfinityColimit p c` as strong
initiality of `c` in the Book undercategory `C_{p/}` (the shared `IsInitial`, dual to
Definition 1.2.12.3), and `IsInfinityLimit p c` as strong finality in `C_{/p}`. The source asks
instead for an initial object of `C_{p/}` in the sense of the dual of Definition 1.2.12.1
(`SimplicialMap.IsHInitial`, Remark 1.2.12.6), and for a final object of `C_{/p}` in the sense
of Definition 1.2.12.1 (`SimplicialMap.IsHFinal`), with `C` an ∞-category.

For a quasicategory `C` both slices are quasicategories (`quasicategory_simplicialUndercategory`,
`quasicategory_simplicialOvercategory`). So Corollary 1.2.12.5 and its dual identify the two
notions there (`isInfinityColimit_iff_isHInitial`, `isInfinityLimit_iff_isHFinal`). For an
arbitrary simplicial set `C` only one direction is proved: a Book colimit is initial in the
printed sense, by the first assertion of the dual of Corollary 1.2.12.5.

The rest of the module restates the results of §1.2.13 for colimits in the printed sense.

* Remark 1.2.13.5, for a quasicategory `C`: a map `K ⋆ Δ⁰ ⟶ C` is a colimit diagram in the
  Book sense if and only if it is one in the printed sense (`isColimitDiagram_iff_isHInitial`),
  and likewise for limit diagrams `Δ⁰ ⋆ K ⟶ C` (`isLimitDiagram_iff_isHFinal`). The full
  subcategory of `C_{p/}` spanned by the colimits of `p` in the printed sense (`hInitial`) is
  empty or a Kan complex whose terminal map is a trivial Kan fibration.
* Remark 1.2.13.7: a colimit in the printed sense that lies in a full subcategory `C⁰` is a
  colimit there (`isHInitial_of_fullSubcategory`, `exists_isHInitial_of_fullSubcategory`).
* Proposition 1.2.13.8, both assertions, for colimits in the printed sense
  (`exists_isHInitial_of_exists_isHInitial_postcomp`, `isHInitial_iff_isHInitial_postcomp`),
  and (2) for extensions over `K ⋆ Δ⁰` (`isHInitial_iff_isHInitial_comp_projection`).

Each restatement rewrites along the comparison and applies the strong form. The comparisons for
quasicategories rest on Proposition 2.2.4.1, which the Book proves by a non-source route (see
`HigherToposTheory.Chapter4.RightMappingComparisonConsequences`). This module is a leaf, so
`HigherToposTheory.Chapter2.InfinityColimits` does not import that proof.

All simplicial sets lie in one universe `u`, as in `HigherToposTheory.Chapter2.InfinityColimits`.
-/

public section

open CategoryTheory Limits Opposite
open scoped Simplicial

universe u

namespace HigherToposTheory

/-! ### Definition 1.2.13.4 -/

/-- A Book colimit is a colimit in the printed sense for every simplicial set `C`: a strongly
initial vertex of `C_{p/}` is initial in the sense of the dual of Definition 1.2.12.1, by the first
assertion of the dual of Corollary 1.2.12.5. -/
theorem IsInfinityColimit.isHInitial {K C : SSet.{u}} {p : K ⟶ C}
    {c : (simplicialUndercategory p) _⦋0⦌} (hc : IsInfinityColimit p c) :
    SimplicialMap.IsHInitial c :=
  SimplicialMap.IsHInitial.of_isInitial hc

/-- A Book limit is a limit in the printed sense for every simplicial set `C`: a strongly final
vertex of `C_{/p}` is final in the sense of Definition 1.2.12.1, by the first assertion of
Corollary 1.2.12.5. -/
theorem IsInfinityLimit.isHFinal {K C : SSet.{u}} {p : K ⟶ C}
    {c : (simplicialOvercategory p) _⦋0⦌} (hc : IsInfinityLimit p c) :
    SimplicialMap.IsHFinal c :=
  SimplicialMap.isHFinal_of_isFinal hc

/-- **HTT Definition 1.2.13.4, colimits.** Let `C` be a quasicategory and `p : K ⟶ C`. A vertex
of the Book undercategory `C_{p/}` is a colimit of `p` exactly when it is an initial object of
`C_{p/}` in the sense of the dual of Definition 1.2.12.1. The undercategory is a quasicategory,
so the dual of Corollary 1.2.12.5 applies. -/
theorem isInfinityColimit_iff_isHInitial {K C : SSet.{u}} [C.Quasicategory] (p : K ⟶ C)
    (c : (simplicialUndercategory p) _⦋0⦌) :
    IsInfinityColimit p c ↔ SimplicialMap.IsHInitial c := by
  have := quasicategory_simplicialUndercategory p
  exact (SimplicialMap.isHInitial_iff_isInitial c).symm

/-- **HTT Definition 1.2.13.4, limits.** Let `C` be a quasicategory and `p : K ⟶ C`. A vertex of
the Book overcategory `C_{/p}` is a limit of `p` exactly when it is a final object of `C_{/p}` in
the sense of Definition 1.2.12.1. The overcategory is a quasicategory, so Corollary 1.2.12.5
applies. -/
theorem isInfinityLimit_iff_isHFinal {K C : SSet.{u}} [C.Quasicategory] (p : K ⟶ C)
    (c : (simplicialOvercategory p) _⦋0⦌) :
    IsInfinityLimit p c ↔ SimplicialMap.IsHFinal c := by
  have := quasicategory_simplicialOvercategory p
  exact (SimplicialMap.isHFinal_iff_isFinal c).symm

/-! ### Remark 1.2.13.5 -/

/-- **HTT Remark 1.2.13.5**, colimit diagrams. In a quasicategory, `f : K ⋆ Δ⁰ ⟶ C` is a colimit
diagram exactly when, as a vertex of the undercategory of its restriction to `K`, it is initial
in the sense of the dual of Definition 1.2.12.1. -/
theorem isColimitDiagram_iff_isHInitial {K C : SSet.{u}} [C.Quasicategory]
    (f : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    IsColimitDiagram f ↔ SimplicialMap.IsHInitial
      ((simplicialUndercategoryVertexEquiv (simplicialJoinInl K Δ[0] ≫ f)).symm ⟨f, rfl⟩) :=
  isInfinityColimit_iff_isHInitial _ _

/-- The dual of Remark 1.2.13.5. In a quasicategory, `f : Δ⁰ ⋆ K ⟶ C` is a limit diagram exactly
when, as a vertex of the overcategory of its restriction to `K`, it is final in the sense of
Definition 1.2.12.1. -/
theorem isLimitDiagram_iff_isHFinal {K C : SSet.{u}} [C.Quasicategory]
    (f : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C) :
    IsLimitDiagram f ↔ SimplicialMap.IsHFinal
      ((simplicialOvercategoryVertexEquiv (simplicialJoinInr Δ[0] K ≫ f)).symm ⟨f, rfl⟩) :=
  isInfinityLimit_iff_isHFinal _ _

/-- An object of the homotopy category is initial in the sense of the dual of
Definition 1.2.12.1 if its vertex is H-initial. On `C_{p/}` these objects are the colimits of `p`
in the printed sense. -/
@[expose]
def hInitial (X : SSet.{u}) : ObjectProperty X.HomotopyCategory := fun x ↦
  SimplicialMap.IsHInitial (SSet.HomotopyCategory.objEquiv x)

/-- For a diagram in a quasicategory, the colimits in the printed sense are the Book colimits, as
objects of the homotopy category of `C_{p/}`. -/
theorem hInitial_simplicialUndercategory {K C : SSet.{u}} [C.Quasicategory] (p : K ⟶ C) :
    hInitial (simplicialUndercategory p) = infinityColimits p := by
  funext x
  exact propext (isInfinityColimit_iff_isHInitial p _).symm

/-- For a diagram in a quasicategory, the full subcategory of `C_{p/}` spanned by the colimits in
the printed sense is empty exactly when `p` has no such colimit. -/
theorem fullSubcategory_hInitial_simplicialUndercategory_eq_bot_iff {K C : SSet.{u}}
    [C.Quasicategory] (p : K ⟶ C) :
    fullSubcategory (simplicialUndercategory p) (hInitial _) = ⊥ ↔
      ¬ ∃ c : (simplicialUndercategory p) _⦋0⦌, SimplicialMap.IsHInitial c := by
  rw [hInitial_simplicialUndercategory, fullSubcategory_infinityColimits_eq_bot_iff]
  simp only [isInfinityColimit_iff_isHInitial]

/-- **HTT Remark 1.2.13.5**, uniqueness of colimits in the printed sense. For a diagram `p` in a
quasicategory, the full subcategory of `C_{p/}` spanned by the initial objects in the sense of
the dual of Definition 1.2.12.1 is empty, or it is a Kan complex whose terminal map is a trivial
Kan fibration. -/
theorem fullSubcategory_hInitial_simplicialUndercategory_eq_bot_or_contractibleKan
    {K C : SSet.{u}} [C.Quasicategory] (p : K ⟶ C) :
    fullSubcategory (simplicialUndercategory p) (hInitial _) = ⊥ ∨
      (SSet.KanComplex (fullSubcategory (simplicialUndercategory p) (hInitial _) : SSet.{u}) ∧
        trivialKanFibrations (terminal.from
          (fullSubcategory (simplicialUndercategory p) (hInitial _) : SSet.{u}))) := by
  rw [hInitial_simplicialUndercategory]
  exact fullSubcategory_infinityColimits_eq_bot_or_contractibleKan p

/-- **HTT Remark 1.2.13.5**, uniqueness of colimits in the printed sense, for the HTT §1.2.11
pullback model of the full subcategory. -/
theorem fullSubcategoryPullback_hInitial_simplicialUndercategory_isEmpty_or_contractibleKan
    {K C : SSet.{u}} [C.Quasicategory] (p : K ⟶ C) :
    IsEmpty ((fullSubcategoryPullback (simplicialUndercategory p) (hInitial _)) _⦋0⦌) ∨
      (SSet.KanComplex (fullSubcategoryPullback (simplicialUndercategory p) (hInitial _)) ∧
        trivialKanFibrations (terminal.from
          (fullSubcategoryPullback (simplicialUndercategory p) (hInitial _)))) := by
  rw [hInitial_simplicialUndercategory]
  exact fullSubcategoryPullback_infinityColimits_isEmpty_or_contractibleKan p

/-! ### Remark 1.2.13.7 -/

section FullSubcategoryColimits

variable {K C : SSet.{u}} [C.Quasicategory] (P : ObjectProperty C.HomotopyCategory)
  (p : K ⟶ (fullSubcategory C P : SSet.{u}))

/-- **HTT Remark 1.2.13.7**, second assertion, for colimits in the printed sense. Let `C` be a
quasicategory and `C⁰` a Book full subcategory. A vertex of `C⁰_{p/}` whose image in `C_{p/}` is
initial in the sense of the dual of Definition 1.2.12.1 is initial in `C⁰_{p/}` in that sense. -/
theorem isHInitial_of_fullSubcategory (c : (simplicialUndercategory p) _⦋0⦌)
    (hc : SimplicialMap.IsHInitial
      ((simplicialUndercategoryPostcomp p (fullSubcategory C P).ι).app (op ⦋0⦌) c)) :
    SimplicialMap.IsHInitial c :=
  (isInfinityColimit_of_fullSubcategory P p c
    ((isInfinityColimit_iff_isHInitial _ _).2 hc)).isHInitial

/-- **HTT Remark 1.2.13.7**, second assertion, from a colimit in `C` in the printed sense. If such
a colimit of `p` lies over a vertex of `C⁰`, it is the image of a colimit of `p` in `C⁰` in the
printed sense. -/
theorem exists_isHInitial_of_fullSubcategory
    (c : (simplicialUndercategory (p ≫ (fullSubcategory C P).ι)) _⦋0⦌)
    (hc : SimplicialMap.IsHInitial c)
    (hD : P (SSet.HomotopyCategory.mk
      ((simplicialUndercategoryProjection (p ≫ (fullSubcategory C P).ι)).app (op ⦋0⦌) c))) :
    ∃ c₀ : (simplicialUndercategory p) _⦋0⦌,
      (simplicialUndercategoryPostcomp p (fullSubcategory C P).ι).app (op ⦋0⦌) c₀ = c ∧
        SimplicialMap.IsHInitial c₀ := by
  obtain ⟨c₀, h, hc₀⟩ := exists_isInfinityColimit_of_fullSubcategory P p c
    ((isInfinityColimit_iff_isHInitial _ c).2 hc) hD
  exact ⟨c₀, h, hc₀.isHInitial⟩

end FullSubcategoryColimits

/-! ### Proposition 1.2.13.8 -/

section OvercategoryColimits

variable {K T C : SSet.{u}} [C.Quasicategory] (q : T ⟶ C) (p : K ⟶ simplicialOvercategory q)

/-- **HTT Proposition 1.2.13.8 (1)**, for colimits in the printed sense. Let `C` be a
quasicategory, `q : T ⟶ C`, `p : K ⟶ C_{/q}` and `p₀ : K ⟶ C` the composite. If `p₀` has a
colimit in the printed sense, then so does `p`, and the image of that colimit in `C_{p₀/}` is a
colimit of `p₀` in the printed sense. -/
theorem exists_isHInitial_of_exists_isHInitial_postcomp
    (h : ∃ c₀ : (simplicialUndercategory (p ≫ simplicialOvercategoryProjection q)) _⦋0⦌,
      SimplicialMap.IsHInitial c₀) :
    ∃ c : (simplicialUndercategory p) _⦋0⦌, SimplicialMap.IsHInitial c ∧
      SimplicialMap.IsHInitial
        ((simplicialUndercategoryPostcomp p (simplicialOvercategoryProjection q)).app
          (op ⦋0⦌) c) := by
  have := quasicategory_simplicialOvercategory q
  obtain ⟨c₀, hc₀⟩ := h
  obtain ⟨c, hc, hc'⟩ := exists_isInfinityColimit_of_exists_isInfinityColimit_postcomp q p
    ⟨c₀, (isInfinityColimit_iff_isHInitial _ c₀).2 hc₀⟩
  exact ⟨c, hc.isHInitial, hc'.isHInitial⟩

/-- **HTT Proposition 1.2.13.8 (2)**, for colimits in the printed sense. Let `C` be a
quasicategory and suppose that `p₀` has a colimit in the printed sense. A vertex of
`(C_{/q})_{p/}`, that is, an extension of `p` over `K ⋆ Δ⁰`, is a colimit of `p` in the printed
sense exactly when its image in `C_{p₀/}` is a colimit of `p₀` in that sense. -/
theorem isHInitial_iff_isHInitial_postcomp
    (h : ∃ c₀ : (simplicialUndercategory (p ≫ simplicialOvercategoryProjection q)) _⦋0⦌,
      SimplicialMap.IsHInitial c₀)
    (c : (simplicialUndercategory p) _⦋0⦌) :
    SimplicialMap.IsHInitial c ↔ SimplicialMap.IsHInitial
      ((simplicialUndercategoryPostcomp p (simplicialOvercategoryProjection q)).app
        (op ⦋0⦌) c) := by
  have := quasicategory_simplicialOvercategory q
  obtain ⟨c₀, hc₀⟩ := h
  rw [← isInfinityColimit_iff_isHInitial, ← isInfinityColimit_iff_isHInitial]
  exact isInfinityColimit_iff_isInfinityColimit_postcomp q p
    ⟨c₀, (isInfinityColimit_iff_isHInitial _ c₀).2 hc₀⟩ c

/-- **HTT Proposition 1.2.13.8 (2)**, in the printed extension form, for colimits in the printed
sense. Let `C` be a quasicategory and `f : K ⋆ Δ⁰ ⟶ C_{/q}` an extension of its restriction to
`K`, and suppose that the composite of that restriction with the projection to `C` has a colimit
in the printed sense. Then `f` is a colimit of its restriction in the printed sense exactly when
the composite `K ⋆ Δ⁰ ⟶ C_{/q} ⟶ C` is a colimit of the composite restriction in that sense. -/
theorem isHInitial_iff_isHInitial_comp_projection
    (f : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory q)
    (h : ∃ c₀ : (simplicialUndercategory
        ((simplicialJoinInl K Δ[0] ≫ f) ≫ simplicialOvercategoryProjection q)) _⦋0⦌,
      SimplicialMap.IsHInitial c₀) :
    SimplicialMap.IsHInitial
        ((simplicialUndercategoryVertexEquiv (simplicialJoinInl K Δ[0] ≫ f)).symm ⟨f, rfl⟩) ↔
      SimplicialMap.IsHInitial
        ((simplicialUndercategoryVertexEquiv
          (simplicialJoinInl K Δ[0] ≫ f ≫ simplicialOvercategoryProjection q)).symm
            ⟨f ≫ simplicialOvercategoryProjection q, rfl⟩) := by
  have := quasicategory_simplicialOvercategory q
  obtain ⟨c₀, hc₀⟩ := h
  rw [← isColimitDiagram_iff_isHInitial, ← isColimitDiagram_iff_isHInitial]
  exact isColimitDiagram_iff_isColimitDiagram_comp_projection q f
    ⟨c₀, (isInfinityColimit_iff_isHInitial _ c₀).2 hc₀⟩

end OvercategoryColimits

end HigherToposTheory
