module

public import HigherToposTheory.Chapter2.ContravariantModelStructure
public import HigherToposTheory.Chapter2.CovariantQuillenBaseChange

import HigherToposTheory.Chapter2.CovariantPerfectness
import Mathlib.AlgebraicTopology.ModelCategory.Transport

/-!
# The contravariant model category

[HTT Remark 2.1.4.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=89)
obtains the contravariant model category by reversing simplices in the
covariant model category. Reversal commutes with changing the base, so slice
postcomposition and its strict pullback right adjoint also form a Quillen
adjunction for the contravariant structures.
-/

public section

open CategoryTheory HomotopicalAlgebra MorphismProperty

universe u

namespace HigherToposTheory

noncomputable section

/-- Reversal of simplices gives an equivalence of the slices over `S` and `Sᵒᵖ`. -/
abbrev overOpEquivalence (S : SSet.{u}) : Over S ≌ Over S.op :=
  Over.postEquiv S SSet.opEquivalence

/-- The printed classes in HTT Remark 2.1.4.12 form a model category on the
slice over any simplicial set. -/
theorem exists_contravariantModelCategory (S : SSet.{u}) :
    ∃ M : ModelCategory (Over S), letI := M
      cofibrations (Over S) = contravariantCofibrations S ∧
      weakEquivalences (Over S) = contravariantHEquivalences S ∧
      fibrations (Over S) = contravariantHFibrations S := by
  obtain ⟨N, _, _, hc, hw, hf, _, _⟩ := exists_covariantModelCategory S.op
  let := N
  let : CategoryWithCofibrations (Over S) := ⟨contravariantCofibrations S⟩
  let : CategoryWithFibrations (Over S) := ⟨contravariantHFibrations S⟩
  let : CategoryWithWeakEquivalences (Over S) := ⟨contravariantHEquivalences S⟩
  let M : ModelCategory (Over S) := ModelCategory.transport (overOpEquivalence S)
    (by
      rw [hc]
      ext X Y f
      exact contravariantCofibrations_iff_op f)
    (by
      rw [hf]
      ext X Y f
      exact contravariantHFibrations_iff f)
    (by
      rw [hw]
      ext X Y f
      exact contravariantHEquivalences_iff f)
  exact ⟨M, rfl, rfl, rfl⟩

variable {S T : SSet.{u}}

/-- Reversing a simplicial set over the base commutes with postcomposition.
The comparison is the identity on the reversed total space. -/
def overOpMapIso (j : S ⟶ T) :
    Over.map j ⋙ overOpFunctor T ≅ overOpFunctor S ⋙ Over.map (SSet.opFunctor.map j) :=
  NatIso.ofComponents (fun A ↦ Over.isoMk (Iso.refl _) (by
    change 𝟙 _ ≫ (SSet.opFunctor.map A.hom ≫ SSet.opFunctor.map j) =
      SSet.opFunctor.map (A.hom ≫ j)
    rw [Category.id_comp, Functor.map_comp])) (fun f ↦ by
      apply Over.OverMorphism.ext
      change SSet.opFunctor.map f.left ≫ 𝟙 _ = 𝟙 _ ≫ SSet.opFunctor.map f.left
      simp)

/-- Slice postcomposition preserves the printed contravariant equivalences for every
map of simplicial sets. -/
theorem contravariantHEquivalences_over_map (j : S ⟶ T) {A B : Over S} (f : A ⟶ B)
    (hf : contravariantHEquivalences S f) : contravariantHEquivalences T ((Over.map j).map f) := by
  have h : covariantHEquivalences T.op
      ((Over.map (SSet.opFunctor.map j)).map ((overOpFunctor S).map f)) :=
    covariantHEquivalences_over_map (SSet.opFunctor.map j) ((overOpFunctor S).map f)
      ((contravariantHEquivalences_iff f).1 hf)
  rw [contravariantHEquivalences_iff, covariantHEquivalences_eq_inverseImage T.op]
  rw [covariantHEquivalences_eq_inverseImage T.op] at h
  exact (MorphismProperty.arrow_mk_iso_iff
    (SSet.categoricalEquivalences.inverseImage (simplicialRelativeLeftConeFunctor T.op))
    (Arrow.isoOfNatIso (overOpMapIso j) (Arrow.mk f))).2 h

/-- The dual of HTT Proposition 2.1.4.10. The strict pullback adjunction is
Quillen for the contravariant model categories. -/
theorem isQuillenAdjunction_contravariantBaseChange (j : S ⟶ T)
    [ModelCategory (Over S)] [ModelCategory (Over T)]
    (hC : cofibrations (Over S) = contravariantCofibrations S)
    (hW : weakEquivalences (Over S) = contravariantHEquivalences S)
    (hC' : cofibrations (Over T) = contravariantCofibrations T)
    (hW' : weakEquivalences (Over T) = contravariantHEquivalences T) :
    IsQuillenAdjunction (Over.mapPullbackAdj j) where
  map_cofibration _ _ f hf := by
    rw [hC, contravariantCofibrations_iff] at hf
    rw [hC', contravariantCofibrations_iff, Over.map_map_left]
    exact hf
  map_trivialCofibration _ _ f hf := by
    rw [trivialCofibrations, hC, hW] at hf
    rw [trivialCofibrations, hC', hW']
    exact ⟨by simpa only [contravariantCofibrations_iff, Over.map_map_left] using hf.1,
      contravariantHEquivalences_over_map j f hf.2⟩

/-- The contravariant model structures realize the postcomposition and strict pullback
Quillen adjunction at any simplicial base map. -/
theorem exists_contravariantQuillenAdjunction (j : S ⟶ T) :
    ∃ (M : ModelCategory (Over S)) (N : ModelCategory (Over T)), letI := M; letI := N
      cofibrations (Over S) = contravariantCofibrations S ∧
      weakEquivalences (Over S) = contravariantHEquivalences S ∧
      fibrations (Over S) = contravariantHFibrations S ∧
      cofibrations (Over T) = contravariantCofibrations T ∧
      weakEquivalences (Over T) = contravariantHEquivalences T ∧
      fibrations (Over T) = contravariantHFibrations T ∧
      IsQuillenAdjunction (Over.mapPullbackAdj j) := by
  obtain ⟨M, hC, hW, hF⟩ := exists_contravariantModelCategory S
  obtain ⟨N, hC', hW', hF'⟩ := exists_contravariantModelCategory T
  let := M
  let := N
  exact ⟨M, N, hC, hW, hF, hC', hW', hF', isQuillenAdjunction_contravariantBaseChange j hC hW hC' hW'⟩

end

end HigherToposTheory
