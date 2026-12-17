import HigherToposTheory.Chapter4.InfinityColimitComparison

/-!
Examples for colimits and limits in the printed sense of HTT Definition 1.2.13.4
(`HigherToposTheory.Chapter4.InfinityColimitComparison`). Run with
`lake env lean -DwarningAsError=true Examples/InfinityColimitComparison.lean` after building the
Book.

* **Definition 1.2.13.4.** In a quasicategory the identity cocone of a one-vertex diagram is an
  initial object of the undercategory in the sense of the dual of Definition 1.2.12.1, and the
  identity cone is a final object of the overcategory in the sense of Definition 1.2.12.1.
* **Remark 1.2.13.5.** For that diagram the full subcategory spanned by the colimits in the
  printed sense takes the contractible branch of the dichotomy.
* **Proposition 1.2.13.8.** A one-vertex diagram in an overcategory of a quasicategory has a
  colimit in the printed sense, preserved by the projection. In the extension form of (2), an
  extension `K ⋆ Δ⁰ ⟶ C_{/q}` whose composite to `C` is a colimit in the printed sense is one, the
  composite itself witnessing the hypothesis.

The coproduct in the nerve of `Prop`, with a non-example, is in `Examples/InfinityColimits.lean`.
-/

open CategoryTheory Limits Opposite HigherToposTheory SSet
open LeanFormalizations.Quasicategories (pointUndercategoryIdentity
  isInitial_pointUndercategoryIdentity pointOvercategoryIdentity isFinal_pointOvercategoryIdentity)
open scoped Simplicial

universe u

namespace InfinityColimitComparisonTests

noncomputable section

/-! ### Definition 1.2.13.4 -/

-- The predicate of the dual of Definition 1.2.12.1 on objects of the homotopy category.
example (X : SSet.{u}) (x : X.HomotopyCategory) :
    hInitial X x ↔ SimplicialMap.IsHInitial (HomotopyCategory.objEquiv x) :=
  Iff.rfl

-- The identity cocone of a one-vertex diagram is a colimit in the printed sense.
theorem isHInitial_pointUndercategoryIdentity {C : SSet.{u}} [C.Quasicategory] (x : C _⦋0⦌) :
    SimplicialMap.IsHInitial (X := simplicialUndercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C))
      (pointUndercategoryIdentity x) :=
  (isInfinityColimit_iff_isHInitial _ _).1 (isInitial_pointUndercategoryIdentity x)

-- The identity cone of a one-vertex diagram is a limit in the printed sense. The Book
-- overcategory is identified with the shared simplicial set of cones.
example {C : SSet.{u}} [C.Quasicategory] (y : C _⦋0⦌) :
    SimplicialMap.IsHFinal
      ((simplicialOvercategoryIsoShared (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)).inv.app (op ⦋0⦌)
        (pointOvercategoryIdentity y)) := by
  rw [← isInfinityLimit_iff_isHFinal, isInfinityLimit_iff_isLimitCone]
  change LeanFormalizations.Quasicategories.IsLimitCone _
    (((simplicialOvercategoryIsoShared _).inv ≫ (simplicialOvercategoryIsoShared _).hom).app
      (op ⦋0⦌) (pointOvercategoryIdentity y))
  rw [Iso.inv_hom_id]
  exact isFinal_pointOvercategoryIdentity y

-- Without a quasicategory hypothesis a Book colimit or limit is still one in the printed sense.
example {K C : SSet.{u}} {p : K ⟶ C} {c : (simplicialUndercategory p) _⦋0⦌}
    (hc : IsInfinityColimit p c) : SimplicialMap.IsHInitial c :=
  hc.isHInitial

example {K C : SSet.{u}} {p : K ⟶ C} {c : (simplicialOvercategory p) _⦋0⦌}
    (hc : IsInfinityLimit p c) : SimplicialMap.IsHFinal c :=
  hc.isHFinal

/-! ### Remark 1.2.13.5 -/

example {C : SSet.{u}} [C.Quasicategory] (x : C _⦋0⦌) :
    KanComplex (fullSubcategory (simplicialUndercategory
        (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) (hInitial _) : SSet.{u}) ∧
      trivialKanFibrations (terminal.from (fullSubcategory (simplicialUndercategory
        (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) (hInitial _) : SSet.{u})) := by
  refine Or.resolve_left
    (fullSubcategory_hInitial_simplicialUndercategory_eq_bot_or_contractibleKan _) fun h ↦ ?_
  exact (fullSubcategory_hInitial_simplicialUndercategory_eq_bot_iff _).1 h
    ⟨_, isHInitial_pointUndercategoryIdentity x⟩

example {K C : SSet.{u}} [C.Quasicategory] (f : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    IsColimitDiagram f ↔ SimplicialMap.IsHInitial
      ((simplicialUndercategoryVertexEquiv (simplicialJoinInl K Δ[0] ≫ f)).symm ⟨f, rfl⟩) :=
  isColimitDiagram_iff_isHInitial f

/-! ### Proposition 1.2.13.8 -/

-- A one-vertex diagram in an overcategory of a quasicategory has a colimit in the printed sense,
-- and its image in `C` is a colimit there.
example {T C : SSet.{u}} [C.Quasicategory] (q : T ⟶ C) (v : (simplicialOvercategory q) _⦋0⦌) :
    ∃ c, SimplicialMap.IsHInitial c ∧ SimplicialMap.IsHInitial
      ((simplicialUndercategoryPostcomp (SSet.const v : (Δ[0] : SSet.{u}) ⟶ _)
        (simplicialOvercategoryProjection q)).app (op ⦋0⦌) c) :=
  exists_isHInitial_of_exists_isHInitial_postcomp q _ (by
    rw [SSet.const_comp]
    exact ⟨_, isHInitial_pointUndercategoryIdentity _⟩)

example {T C : SSet.{u}} [C.Quasicategory] (q : T ⟶ C) (v : (simplicialOvercategory q) _⦋0⦌)
    (c : (simplicialUndercategory
      (SSet.const v : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory q)) _⦋0⦌) :
    SimplicialMap.IsHInitial c ↔ SimplicialMap.IsHInitial
      ((simplicialUndercategoryPostcomp _ (simplicialOvercategoryProjection q)).app (op ⦋0⦌) c) :=
  isHInitial_iff_isHInitial_postcomp q _ (by
    rw [SSet.const_comp]
    exact ⟨_, isHInitial_pointUndercategoryIdentity _⟩) c

-- Assertion (2) in the extension form. When the composite `K ⋆ Δ⁰ ⟶ C_{/q} ⟶ C` is a colimit in
-- the printed sense, it is a colimit of the composite restriction, so it discharges the
-- hypothesis, and `f` is a colimit in the printed sense.
example {K T C : SSet.{u}} [C.Quasicategory] (q : T ⟶ C)
    (f : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory q)
    (hf : SimplicialMap.IsHInitial
      ((simplicialUndercategoryVertexEquiv
        (simplicialJoinInl K Δ[0] ≫ f ≫ simplicialOvercategoryProjection q)).symm
          ⟨f ≫ simplicialOvercategoryProjection q, rfl⟩)) :
    SimplicialMap.IsHInitial
      ((simplicialUndercategoryVertexEquiv (simplicialJoinInl K Δ[0] ≫ f)).symm ⟨f, rfl⟩) :=
  (isHInitial_iff_isHInitial_comp_projection q f ⟨_, hf⟩).2 hf

end

end InfinityColimitComparisonTests
