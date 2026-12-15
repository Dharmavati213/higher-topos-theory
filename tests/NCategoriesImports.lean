import HigherToposTheory.Chapter2.NCategories

/-!
Narrow-import witnesses for HTT Definition 2.3.4.1 and Proposition 2.3.4.5.
Run with `lake env lean -DwarningAsError=true tests/NCategoriesImports.lean`
after building the Book.

Condition (1) of the definition uses the homotopy relation of §2.3.3 over the point, and the
unit in Proposition 2.3.4.5 is the unit of Mathlib's nerve adjunction.
-/

open CategoryTheory Limits SSet HigherToposTheory
open scoped Simplicial

universe u

namespace NCategoriesImportTests
noncomputable section

-- Condition (1) at `n = 0`: vertices homotopic relative to `∂Δ⁰ = ∅` are equal.
example {C : SSet.{u}} (h : IsNCategory 0 C) (σ σ' : Δ[0] ⟶ C)
    (hσ : IsHomotopicRelOver (terminal.from C) (boundary 0).ι ((boundary 0).ι ≫ σ)
      (σ ≫ terminal.from C) σ σ') : σ = σ' :=
  h.eq_of_isHomotopicRelOver 0 rfl σ σ' hσ

-- Condition (2): above dimension `n`, simplices are determined by their boundaries.
example {C : SSet.{u}} (h : IsNCategory 1 C) (σ σ' : Δ[2] ⟶ C)
    (hσ : (boundary 2).ι ≫ σ = (boundary 2).ι ≫ σ') : σ = σ' :=
  h.eq_of_boundary_eq 2 (by norm_num) σ σ' hσ

-- Isomorphism invariance.
example {C D : SSet.{u}} (h : IsNCategory 1 C) (e : C ≅ D) : IsNCategory 1 D := h.of_iso e

-- Proposition 2.3.4.5, (3) ⇒ (1).
example {S : SSet.{u}} (h : IsNCategory 1 S) : IsIso (nerveAdjunction.unit.app S) :=
  h.isIso_nerveAdjunction_unit

-- Example 2.3.4.3: `PartOrd` is equivalent to the full subcategory of `0`-categories.
example : (ObjectProperty.lift (IsNCategory.{u} 0) PartOrd.nerveFunctor
    fun P ↦ isNCategory_zero_nerve P).IsEquivalence :=
  isEquivalence_lift_partOrdNerveFunctor

end
end NCategoriesImportTests
