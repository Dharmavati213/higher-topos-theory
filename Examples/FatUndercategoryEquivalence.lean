import HigherToposTheory.Chapter4.FatUndercategoryEquivalence
import HigherToposTheory.Chapter4.InfinityColimitComparison

/-!
Examples for HTT Proposition 4.2.1.5 (hub issue #2025). Run with
`lake env lean -DwarningAsError=true Examples/FatUndercategoryEquivalence.lean` after building the
Book.

* The vertex case. For a vertex `p` of a quasicategory `C`, the Book undercategory `C_{p/}` is
  categorically equivalent, over `C`, to Keima Akasaka's shared simplicial set of arrows with
  source `p`, through the comparison and `fatUndercategoryPointIso`. The shared library proves
  the corresponding statement for its own model of the undercategory of a vertex
  (`categoricalEquivalences_pointUndercategoryToFixedSourceArrows` in
  `LeanFormalizations.Quasicategories`).
* Downstream use: the comparison reflects isomorphisms of vertices in the homotopy category.
* The colimit clause: a colimit of `p` in the printed sense goes to an initial vertex of `C^{p/}`.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (fixedSourceArrows fixedSourceArrowsTarget)
open scoped Simplicial

universe u

namespace FatUndercategoryEquivalenceTests

-- The vertex case: a categorical equivalence over `C` from `C_{p/}` to the shared arrows with
-- source `p`.
example {C : SSet.{u}} [C.Quasicategory] (p : (Δ[0] : SSet.{u}) ⟶ C) :
    ∃ e : simplicialUndercategory p ⟶ fixedSourceArrows (yonedaEquiv p),
      categoricalEquivalences e ∧
        e ≫ fixedSourceArrowsTarget (yonedaEquiv p) = simplicialUndercategoryProjection p :=
  ⟨fatUndercategoryComparison p ≫ (fatUndercategoryPointIso p).hom,
    MorphismProperty.comp_mem _ _ _ (categoricalEquivalences_fatUndercategoryComparison p)
      (MorphismProperty.of_isIso _ _),
    by rw [Category.assoc, fatUndercategoryPointIso_hom_target,
      fatUndercategoryComparison_projection]⟩

-- Two vertices of `C_{p/}` whose images in `C^{p/}` are isomorphic in the homotopy category
-- are already isomorphic there: the comparison is fully faithful on homotopy categories.
example {K C : SSet.{u}} [C.Quasicategory] (p : K ⟶ C) (x y : (simplicialUndercategory p) _⦋0⦌)
    (e : HomotopyCategory.mk ((fatUndercategoryComparison p).app (op ⦋0⦌) x) ≅
      HomotopyCategory.mk ((fatUndercategoryComparison p).app (op ⦋0⦌) y)) :
    Nonempty (HomotopyCategory.mk x ≅ HomotopyCategory.mk y) :=
  have := (isCategoricalEquivalence_fatUndercategoryComparison p).isEquivalence_mapHomotopyCategory
  ⟨(mapHomotopyCategory (fatUndercategoryComparison p)).preimageIso e⟩

-- A colimit of `p` in the Book's strong sense goes to an initial vertex of `C^{p/}`, through
-- the comparison of Definition 1.2.13.4 with the Book's `IsInfinityColimit`.
example {K C : SSet.{u}} [C.Quasicategory] (p : K ⟶ C)
    (c : (simplicialUndercategory p) _⦋0⦌) (hc : IsInfinityColimit p c) :
    SimplicialMap.IsHInitial ((fatUndercategoryComparison p).app (op ⦋0⦌) c) :=
  (isHInitial_fatUndercategoryComparison_iff p c).2 ((isInfinityColimit_iff_isHInitial p c).1 hc)

end FatUndercategoryEquivalenceTests
