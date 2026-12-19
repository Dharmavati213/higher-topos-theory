module

public import HigherToposTheory.Chapter1.DiscreteTopologicalCategory
public import HigherToposTheory.Chapter5.FilteredTopologicalCategories
public import HigherToposTheory.Chapter5.FilteredTopologicalHomotopyCategory
public import HigherToposTheory.Chapter5.ZeroSpherePostcomposition

/-!
# Filteredness for discrete enrichments and homotopy categories

[HTT Remark 5.3.1.2, April 9, 2017, printed p. 382](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=400).
A filtered topological category has a filtered homotopy category. For the
discrete enrichment of an ordinary category, the two notions of filteredness
agree.
-/

public section

universe u v

namespace HigherToposTheory.TopologicalCategory

variable {T : TopologicalCategory.{u, v}}

/-- The postcomposition in the definition of filteredness agrees with the
postcomposition on enriched mapping spaces. -/
theorem postcomposeHomSpace_eq_postcomposeHom {x y z : T} (g : homSpace y z) :
    postcomposeHomSpace x g = postcomposeHom g x := by
  ext f
  rw [postcomposeHomSpace_apply, postcomposeHom_apply]

/-- The homotopy category of a filtered topological category is filtered.
The sphere clause in dimension zero gives the required equalities of components. -/
theorem IsFiltered.isFiltered_homotopyCategory (h : T.IsFiltered) :
    CategoryTheory.IsFiltered (HomotopyCategory T) := by
  refine isFiltered_homotopyCategory_iff.mpr ⟨?_, ?_⟩
  · intro n a
    obtain ⟨z, hz⟩ := h.1 n a
    exact ⟨z, ⟨fun i ↦ (hz i).some⟩⟩
  · intro x y
    apply (zeroSpherePostcomposition_iff x y).mp
    intro f
    obtain ⟨z, g, b, hb⟩ := h.2 x y 0 f
    exact ⟨z, g, b, by simpa only [postcomposeHomSpace_eq_postcomposeHom] using hb⟩

/-- An ordinary category is filtered exactly when its discrete topological
enrichment is filtered. The homotopy category recovers the original category.
For the sphere clause in the enrichment, dimension zero uses ordinary
filteredness and positive dimensions use connectedness of the sphere. -/
theorem isFiltered_discreteTopologicalCategory_iff
    (C : Type v) [CategoryTheory.Category.{u} C] :
    (discreteTopologicalCategory C).IsFiltered ↔ CategoryTheory.IsFiltered C := by
  constructor
  · intro h
    let := h.isFiltered_homotopyCategory
    exact CategoryTheory.IsFiltered.of_equivalence (discreteHomotopyCategoryEquivalence C).symm
  · intro h
    let := h
    have hHo := CategoryTheory.IsFiltered.of_equivalence (discreteHomotopyCategoryEquivalence C)
    obtain ⟨hObj, hMap⟩ := isFiltered_homotopyCategory_iff.mp hHo
    constructor
    · intro n a
      obtain ⟨z, ⟨f⟩⟩ := hObj n a
      exact ⟨z, fun i ↦ ⟨f i⟩⟩
    · intro x y n f
      cases n with
      | zero =>
        obtain ⟨z, g, b, hb⟩ := (zeroSpherePostcomposition_iff x y).mpr (hMap x y) f
        exact ⟨z, g, b, by simpa only [postcomposeHomSpace_eq_postcomposeHom] using hb⟩
      | succ n =>
        obtain ⟨b, hb⟩ := @positiveUnitSphere_postcompose_identityPoint_nullhomotopic
          (discreteTopologicalCategory C) x y (discreteTopology_homSpace C x y) n f
        exact ⟨y, identityPoint y, b,
          by simpa only [postcomposeHomSpace_eq_postcomposeHom] using hb⟩

end HigherToposTheory.TopologicalCategory
