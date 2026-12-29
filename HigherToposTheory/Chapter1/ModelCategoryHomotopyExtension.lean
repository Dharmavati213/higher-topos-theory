module

public import Mathlib.AlgebraicTopology.ModelCategory.FundamentalLemma

/-!
# Strict extensions in model categories

[HTT Proposition A.2.3.1, pp. 812–813](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=830)
asserts that a homotopy class extending a map along a cofibration admits an actual
extension representing that class. We use the right homotopy version of the
source's cylinder argument.
-/

public section

open CategoryTheory HomotopicalAlgebra

namespace HigherToposTheory

/-- HTT Proposition A.2.3.1. A map from a cofibrant object extends strictly along
a cofibration whenever it extends in the localization at weak equivalences,
and the strict extension can represent the prescribed localization morphism. -/
theorem exists_strict_extension_of_localization
    {C : Type*} [Category* C] [ModelCategory C] {H : Type*} [Category* H]
    (L : C ⥤ H) [L.IsLocalization (weakEquivalences C)]
    {A B X : C} [IsCofibrant A] [IsCofibrant B] [IsFibrant X]
    (i : A ⟶ B) [Cofibration i] (f : A ⟶ X) (g : L.obj B ⟶ L.obj X)
    (hg : L.map i ≫ g = L.map f) :
    ∃ g₀ : B ⟶ X, i ≫ g₀ = f ∧ L.map g₀ = g := by
  obtain ⟨g', hg'⟩ := map_surjective_of_isLocalization L B X g
  have h : RightHomotopyRel (i ≫ g') f :=
    (RightHomotopyRel.iff_map_eq L A X).mpr (by simpa only [L.map_comp, hg'] using hg)
  obtain ⟨P, hP, ⟨hA⟩⟩ := h.exists_good_pathObject
  obtain ⟨g₀, H₀, hi⟩ := hA.homotopy_extension i g' rfl
  refine ⟨g₀, ?_, ((RightHomotopyRel.iff_map_eq L B X).mp H₀.rightHomotopyRel).symm.trans hg'⟩
  calc
    i ≫ g₀ = (i ≫ H₀.h) ≫ P.p₁ := by rw [Category.assoc, H₀.h₁]
    _ = f := by rw [hi, hA.h₁]

end HigherToposTheory
