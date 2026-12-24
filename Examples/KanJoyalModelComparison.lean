module

import HigherToposTheory.Chapter1.KanJoyalModelComparison
import HigherToposTheory.Chapter4.SingularGroupoidCompletion
import LeanFormalizations.Quasicategories.CategoricalProducts

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open HomotopicalAlgebra HigherToposTheory SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

/-- Adjoining the walking isomorphism at its source leaves the interval
coordinate unchanged. The same map gives a homotopy equivalence on mapping
spaces into the walking isomorphism, by the Book's groupoid completion result. -/
example :
    let X : SSet.{1} := Δ[1]
    let f := X ◁ coherentIso.sourceInclusion.{1}
    f ≫ fst X coherentIso = fst X Δ[0] ∧
      HasSimplicialHomotopyInverse ((pre f).app coherentIso) := by
  dsimp only
  refine ⟨by simp, ?_⟩
  let f := (Δ[1] : SSet.{1}) ◁ coherentIso.sourceInclusion.{1}
  have hJ : @weakEquivalences SSet.{1} _ joyalModelCategory.categoryWithWeakEquivalences _ _ f := by
    rw [joyalModelCategory_classes.{1}.2.1]
    exact coherentIso.categoricalEquivalence_sourceInclusion.whiskerLeft _
  have hK := joyal_weakEquivalences_le_kanQuillen f hJ
  let : coherentIso.{1}.KanComplex := (SSet.modelCategoryQuillen.fibration_iff _).2
    (fun _ _ j hj ↦ coherentIso.rlp_terminal_from j (SSet.modelCategoryQuillen.J_le_monomorphisms _ hj))
  exact hasSimplicialHomotopyInverse_pre_of_geometricWeakEquivalence hK _
