import HigherToposTheory.Chapter2.NCategories

/-!
Examples for HTT §2.3.4, from Definition 2.3.4.1 to Remark 2.3.4.6.
-/

open CategoryTheory Limits SSet HigherToposTheory
open scoped Simplicial

universe u

namespace NCategoriesTests
noncomputable section

/-! ### Definition 2.3.4.1 and Example 2.3.4.2 -/

-- `Δ⁰` and the empty simplicial set are `(−1)`-categories.
example : IsNCategory (-1) (Δ[0] : SSet.{u}) := isNCategory_stdSimplex_zero _
example : IsNCategory (-1) (⊥_ SSet.{u}) := isNCategory_neg_one_iff.2 (Or.inl ⟨initialIsInitial⟩)

-- The `(−2)`-categories are the simplicial sets isomorphic to `Δ⁰`.
example (C : SSet.{u}) : IsNCategory (-2) C ↔ Nonempty (C ≅ Δ[0]) := isNCategory_neg_two_iff

-- A `(−1)`-category has at most one simplex in each dimension.
example {C : SSet.{u}} (h : IsNCategory (-1) C) (m : ℕ) : Subsingleton (C _⦋m⦌) :=
  h.subsingleton_obj le_rfl m

-- The notion is monotone in `n`.
example {C : SSet.{u}} (h : IsNCategory 0 C) : IsNCategory 3 C := h.of_le (by norm_num)

/-! ### Example 2.3.4.3 -/

-- The nerve of a partially ordered set is a `0`-category.
example : IsNCategory 0 (nerve (Fin 3)) := isNCategory_zero_nerve _

-- A `0`-category is isomorphic to the nerve of a partial order: its vertices, ordered by the
-- existence of an edge, by an isomorphism that is the identity on vertices.
example {C : SSet.{u}} (h : IsNCategory 0 C) :
    ∃ (P : Type u) (_ : PartialOrder P), Nonempty (C ≅ nerve P) :=
  h.exists_iso_nerve_partialOrder
example {C : SSet.{u}} (h : IsNCategory 0 C) (x y : C _⦋0⦌) :
    h.vertexPartialOrder.le x y ↔ Nonempty (Edge x y) :=
  h.vertexPartialOrder_le_iff
example {C : SSet.{u}} (h : IsNCategory 0 C) :
    letI := h.vertexPartialOrder
    ∃ e : C ≅ nerve (C _⦋0⦌), ∀ x : C _⦋0⦌, nerveEquiv (e.hom.app _ x) = x :=
  h.exists_iso_nerve_vertexPartialOrder

/-! ### Remark 2.3.4.4 -/

-- In a `1`-category every map `∂Δ³ ⟶ C` extends uniquely to `Δ³`.
example {C : SSet.{u}} (h : IsNCategory 1 C) :
    Function.Bijective (fun σ : Δ[3] ⟶ C ↦ (∂Δ[3] : (Δ[3] : SSet.{u}).Subcomplex).ι ≫ σ) :=
  h.bijective_boundary_ι_comp (by norm_num)

/-! ### Proposition 2.3.4.5 -/

-- The nerve of a category is a `1`-category, and its unit map is an isomorphism.
example (E : Type u) [SmallCategory E] : IsNCategory 1 (nerve E) := isNCategory_one_nerve E
example (E : Type u) [SmallCategory E] : IsIso (nerveAdjunction.unit.app (nerve E)) :=
  (isNCategory_one_nerve E).isIso_nerveAdjunction_unit

-- A simplicial set is a `1`-category exactly when it is isomorphic to a nerve.
example (S : SSet.{u}) :
    IsNCategory 1 S ↔ ∃ (E : Type u) (_ : SmallCategory E), Nonempty (S ≅ nerve E) :=
  (tfae_isIso_nerveAdjunction_unit S).out 3 2

/-! ### Remark 2.3.4.6 -/

-- The nerve of the walking isomorphism is a `1`-category but not a `0`-category.
example : IsNCategory 1 coherentIso.{u} := isNCategory_one_nerve _
example : ¬ IsNCategory 0 coherentIso.{u} := not_isNCategory_zero_coherentIso

-- The codiscrete category on `Bool` has two uniquely isomorphic objects: its nerve is not a
-- `(−1)`-category, yet it passes the shared categorical-equivalence test against `Δ⁰`.
example : ¬ IsNCategory (-1) (nerve (Codiscrete Bool)) :=
  not_isNCategory_neg_one_nerve (x := ⟨true⟩) (y := ⟨false⟩) (by simp)
example : SSet.categoricalEquivalences
    (stdSimplex.isTerminalObj₀.from (nerve (Codiscrete (ULift.{u} Bool)))) :=
  (categoricalEquivalences_nerve_of_unique ⟨ULift.up true⟩).1

end
end NCategoriesTests

namespace NCategoriesImportTests
noncomputable section

-- Example 2.3.4.3: `PartOrd` is equivalent to the full subcategory of `0`-categories.
example : (ObjectProperty.lift (IsNCategory.{u} 0) PartOrd.nerveFunctor
    fun P ↦ isNCategory_zero_nerve P).IsEquivalence :=
  isEquivalence_lift_partOrdNerveFunctor

end
end NCategoriesImportTests
