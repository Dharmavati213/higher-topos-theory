module

public import HigherToposTheory.Chapter4.CofinalCategoricalEquivalences
public import Mathlib.CategoryTheory.Localization.Predicate
import HigherToposTheory.Chapter4.CoherentNerveUnitEquivalence
import LeanFormalizations.Quasicategories.CategoricalLocalizationHoms

/-!
# Cofinality in the categorical localization

[HTT Corollary 4.1.1.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=245)
(April 2017, p. 227) says that cofinality depends only on the image of a
simplicial map in the localization at categorical equivalences.
-/

public section

open CategoryTheory MorphismProperty SSet

universe u

namespace HigherToposTheory

/-- **HTT Corollary 4.1.1.10.** Maps with equal images in the localization
at categorical equivalences are cofinal under the same conditions. The
localizing class agrees with the printed notion by the comparison with
HTT Definition 1.1.5.14. -/
theorem isCofinal_iff_of_categoricalLocalization_eq {A B : SSet.{u}} {f g : A ⟶ B}
    (h : AreEqualizedByLocalization categoricalEquivalences f g) : IsCofinal f ↔ IsCofinal g := by
  obtain ⟨T, q, hT, hq⟩ := SimplicialMap.exists_isCategoricalEquivalence_quasicategory B
  let : T.Quasicategory := hT
  have hq' : AreEqualizedByLocalization categoricalEquivalences (f ≫ q) (g ≫ q) := by
    change categoricalEquivalences.Q.map (f ≫ q) = categoricalEquivalences.Q.map (g ≫ q)
    simpa only [Functor.map_comp] using congrArg (· ≫ categoricalEquivalences.Q.map q) h
  calc
    IsCofinal f ↔ IsCofinal (f ≫ q) := (isCofinal_comp_iff_of_isCategoricalEquivalence f hq).symm
    _ ↔ IsCofinal (g ≫ q) := isCofinal_iff_of_functionSpaceIsoClass_eq
      ((categoricalLocalization_map_eq_iff categoricalEquivalences.Q (f ≫ q) (g ≫ q)).1 hq')
    _ ↔ IsCofinal g := isCofinal_comp_iff_of_isCategoricalEquivalence g hq

end HigherToposTheory
