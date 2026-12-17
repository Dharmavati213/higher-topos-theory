module

public import HigherToposTheory.Chapter4.InfinityColimitComparison
public import LeanFormalizations.Quasicategories.RightExactColimits

/-!
# κ-closed ∞-categories and their overcategories

[HTT Definition 5.3.3.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=411),
April 2017 edition, printed p. 393. An ∞-category is `κ`-closed for a
regular cardinal `κ` when every `κ`-small simplicial diagram has a colimit.
A cocone is a vertex of the Book undercategory and corresponds to an actual
extension to the right cone. The comparison with H-initiality recovers the
printed colimit predicate, and the comparison with shared colimit cocones
gives the existence hypothesis used in the right exactness criterion.

The slice statements apply HTT Proposition 1.2.13.8 to each small diagram.
-/

@[expose] public section

open CategoryTheory Opposite
open LeanFormalizations.Quasicategories (simplicialJoin simplicialJoinInl)
open scoped Simplicial

universe u v

namespace HigherToposTheory

/-- A quasicategory is `κ`-closed when `κ` is regular and every diagram
with fewer than `κ` nondegenerate simplices admits a colimit. -/
structure IsKappaClosed (C : SSet.{u}) (κ : Cardinal.{v}) : Prop where
  /-- The ambient simplicial set is a quasicategory. -/
  quasicategory : C.Quasicategory
  /-- The bound on the size of a diagram is regular. -/
  isRegular : κ.IsRegular
  /-- Every small diagram has a colimit cocone. -/
  exists_colimit {K : SSet.{u}} (hK : HasCardinalLT K.N κ) (p : K ⟶ C) :
    ∃ c : (simplicialUndercategory p) _⦋0⦌, IsInfinityColimit p c

/-- The Book predicate agrees with existence of shared colimit cocones in a
quasicategory at a regular cardinal. -/
theorem isKappaClosed_iff_shared (C : SSet.{u}) (κ : Cardinal.{v}) :
    IsKappaClosed C κ ↔ C.Quasicategory ∧ κ.IsRegular ∧
      LeanFormalizations.Quasicategories.HasKappaSmallColimits C κ := by
  constructor
  · intro h
    refine ⟨h.quasicategory, h.isRegular, fun _ hK p ↦ ?_⟩
    obtain ⟨c, hc⟩ := h.exists_colimit hK p
    exact ⟨_, (isInfinityColimit_iff_isColimitCocone p c).1 hc⟩
  · rintro ⟨hC, hκ, h⟩
    refine ⟨hC, hκ, fun {K} hK p ↦ ?_⟩
    obtain ⟨c, hc⟩ := h hK p
    obtain ⟨d, rfl⟩ :=
      (ConcreteCategory.bijective_of_isIso ((simplicialUndercategoryIsoShared p).hom.app
        (op ⦋0⦌))).2 c
    exact ⟨d, (isInfinityColimit_iff_isColimitCocone p d).2 hc⟩

/-- The colimit is an extension along the actual right-cone inclusion. -/
theorem IsKappaClosed.exists_colimitDiagram {C K : SSet.{u}} {κ : Cardinal.{v}}
    (hC : IsKappaClosed C κ) (hK : HasCardinalLT K.N κ) (p : K ⟶ C) :
    ∃ f : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C,
      simplicialJoinInl K Δ[0] ≫ f = p ∧ IsColimitDiagram f := by
  obtain ⟨c, hc⟩ := hC.exists_colimit hK p
  let f := simplicialUndercategoryVertexEquiv p c
  exact ⟨f.val, f.property, (isInfinityColimit_iff_isColimitDiagram p c).1 hc⟩

/-- The printed colimit predicate on a cocone vertex is H-initiality. -/
theorem isKappaClosed_iff_exists_isHInitial (C : SSet.{u}) (κ : Cardinal.{v}) :
    IsKappaClosed C κ ↔ C.Quasicategory ∧ κ.IsRegular ∧
      ∀ ⦃K : SSet.{u}⦄, HasCardinalLT K.N κ → ∀ p : K ⟶ C,
        ∃ c : (simplicialUndercategory p) _⦋0⦌, SimplicialMap.IsHInitial c := by
  constructor
  · intro h
    let := h.quasicategory
    refine ⟨h.quasicategory, h.isRegular, fun _ hK p ↦ ?_⟩
    exact (h.exists_colimit hK p).imp fun c ↦ (isInfinityColimit_iff_isHInitial p c).1
  · rintro ⟨hC, hκ, h⟩
    exact ⟨hC, hκ, fun hK p ↦
      (h hK p).imp fun c ↦ (isInfinityColimit_iff_isHInitial p c).2⟩

/-- An overcategory of a `κ`-closed quasicategory is `κ`-closed. -/
theorem IsKappaClosed.overcategory {C T : SSet.{u}} {κ : Cardinal.{v}}
    (hC : IsKappaClosed C κ) (q : T ⟶ C) : IsKappaClosed (simplicialOvercategory q) κ := by
  let := hC.quasicategory
  refine ⟨quasicategory_simplicialOvercategory q, hC.isRegular, fun {K} hK p ↦ ?_⟩
  obtain ⟨c, hc, _⟩ :=
    exists_isInfinityColimit_of_exists_isInfinityColimit_postcomp q p
      (hC.exists_colimit hK (p ≫ simplicialOvercategoryProjection q))
  exact ⟨c, hc⟩

/-- For a `κ`-small shape, the projection from an overcategory of a
`κ`-closed quasicategory preserves and detects colimit diagrams. -/
theorem IsKappaClosed.isColimitDiagram_iff_comp_projection
    {C T K : SSet.{u}} {κ : Cardinal.{v}} (hC : IsKappaClosed C κ)
    (q : T ⟶ C) (hK : HasCardinalLT K.N κ)
    (f : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory q) :
    IsColimitDiagram f ↔ IsColimitDiagram (f ≫ simplicialOvercategoryProjection q) := by
  let := hC.quasicategory
  exact isColimitDiagram_iff_isColimitDiagram_comp_projection q f
    (hC.exists_colimit hK _)

end HigherToposTheory
