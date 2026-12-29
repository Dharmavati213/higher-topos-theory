module

import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
import HigherToposTheory.Chapter2.KanTruncationCharacterization
import HigherToposTheory.Chapter2.LowKanTruncation
import HigherToposTheory.Chapter2.MinimalInnerFibrations
import LeanFormalizations.Quasicategories.CylinderMappingComponents
import LeanFormalizations.Quasicategories.Isofibrations

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty Opposite HigherToposTheory SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

private abbrev emptyKan : SSet.{0} :=
  (Functor.const SimplexCategoryᵒᵖ).obj PEmpty

-- An empty Kan complex lies in the (-1)-truncated case.
example : ∃ (D : SSet.{0}) (f : D ⟶ emptyKan),
    IsNCategory (-1) D ∧ SimplicialMap.IsCategoricalEquivalence f :=
  (kan_isHomotopyTruncated_iff_categoricallyEquivalentToNCategory (by decide)).1
    (isHomotopyTruncated_neg_one_iff.2
      (Or.inl (nonempty_isInitial_iff_isEmpty.2 ⟨PEmpty.elim⟩)))

private theorem coherentIso_kan : coherentIso.{0}.KanComplex :=
  (isFibrant_iff _).2 ((SSet.modelCategoryQuillen.fibration_iff _).2
    (antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ coherentIso.rlp_terminal_from))

private theorem coherentIso_contractible : IsHomotopyTruncated (-2) coherentIso.{0} := by
  let : coherentIso.{0}.KanComplex := coherentIso_kan
  apply (kan_isHomotopyTruncated_iff_categoricallyEquivalentToNCategory
    (n := -2) (by decide)).2
  exact ⟨Δ[0], coherentIso.sourceInclusion, isNCategory_stdSimplex_zero (-2),
    .of_categoricalEquivalences _ coherentIso.categoricalEquivalence_sourceInclusion⟩

-- The two endpoints are distinct, and the specified forward edge is a
-- vertex of the strict path complex in that order.
example : coherentIso.x₀.{0} ≠ coherentIso.x₁.{0} ∧
    ∃ a : (cylinderMappingFiber coherentIso.x₀.{0} coherentIso.x₁.{0}) _⦋0⦌,
      cylinderMappingFiberVertexEquiv _ _ a = coherentIso.hom ∧
        IsHomotopyTruncated (-2) (cylinderMappingFiber coherentIso.x₀.{0} coherentIso.x₁.{0}) := by
  let : coherentIso.{0}.KanComplex := coherentIso_kan
  have h₁ : IsHomotopyTruncated (-1) coherentIso.{0} :=
    isHomotopyTruncated_neg_one_iff.2 (Or.inr (isHomotopyTruncated_neg_two_iff.1 coherentIso_contractible))
  let e := cylinderMappingFiberVertexEquiv coherentIso.x₀.{0} coherentIso.x₁.{0}
  exact ⟨coherentIso_x₀_ne_x₁, e.symm coherentIso.hom, e.apply_symm_apply _,
    (kan_isHomotopyTruncated_iff_pathComplexes (n := -1) le_rfl).1 h₁ _ _⟩
