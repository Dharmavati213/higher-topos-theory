module

import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter4.InitialObjectDuality
import HigherToposTheory.Chapter4.RelativeInitialProductBoundary

open CategoryTheory CartesianMonoidalCategory MonoidalCategory Opposite
open HigherToposTheory
open LeanFormalizations.Quasicategories (boundaryFirstVertex isInitial_iff_boundary)
open scoped Simplicial

namespace RelativeInitialProductBoundaryExamples

noncomputable section

private abbrev Edge := (Δ[1] : SSet.{0})
private abbrev Triangle := (Δ[2] : SSet.{0})

private def base : Edge ⊗ Edge ⟶ Triangle :=
  snd Edge Edge ≫ SSet.stdSimplex.δ (2 : Fin 3)

private def givenBoundary : (productBoundary 1 1 : SSet.{0}) ⟶ Edge ⊗ Triangle :=
  (productBoundary 1 1).ι ≫ CartesianMonoidalCategory.lift (fst Edge Edge) base

private theorem relativeInitialPair (y : Triangle _⦋0⦌) :
    IsRelativeInitialVertex (snd Edge Triangle) (SSet.stdSimplex.obj₀Equiv.symm 0, y) := by
  apply (isRelativeInitialVertex_iff_boundary _ _).2
  intro d b v sq h
  have hfirst : (b ≫ fst Edge Triangle).app (op ⦋0⦌) (boundaryFirstVertex d) =
      SSet.stdSimplex.obj₀Equiv.symm 0 :=
    congrArg Prod.fst h
  have hzero := (SimplicialMap.isHInitial_iff_isInitial _).1
    isHInitial_stdSimplex_zero.{0}
  obtain ⟨a, ha⟩ := (isInitial_iff_boundary.1 hzero) d (b ≫ fst Edge Triangle) hfirst
  refine CommSq.HasLift.mk' ⟨CartesianMonoidalCategory.lift a v, ?_, CartesianMonoidalCategory.lift_snd _ _⟩
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, CartesianMonoidalCategory.lift_fst]
    exact ha
  · rw [Category.assoc, CartesianMonoidalCategory.lift_snd]
    exact sq.w.symm

-- The base is the 0-to-1 edge of Δ² in the second coordinate. The lift
-- preserves the given boundary and the original map to Δ².
example :
    ∃ f : Edge ⊗ Edge ⟶ Edge ⊗ Triangle,
      (productBoundary 1 1).ι ≫ f = givenBoundary ∧ f ≫ snd Edge Triangle = base := by
  let sq : CommSq givenBoundary (productBoundary 1 1).ι (snd Edge Triangle) base :=
    ⟨by rw [givenBoundary, Category.assoc, CartesianMonoidalCategory.lift_snd]⟩
  have hv : (givenBoundary.app (op ⦋0⦌) (productBoundaryFirstVertex 1 0)).1 =
      SSet.stdSimplex.obj₀Equiv.symm 0 := by
    have h := congrArg (fun f : (productBoundary 1 1 : SSet.{0}) ⟶ Edge ↦
      f.app (op ⦋0⦌) (productBoundaryFirstVertex 1 0))
      (show givenBoundary ≫ fst Edge Triangle = (productBoundary 1 1).ι ≫ fst Edge Edge by
        rw [givenBoundary, Category.assoc, CartesianMonoidalCategory.lift_fst])
    exact h.trans (congrArg Prod.fst (productBoundaryFirstVertex_ι 1 0))
  have hinit : IsRelativeInitialVertex (snd Edge Triangle)
      (givenBoundary.app (op ⦋0⦌) (productBoundaryFirstVertex 1 0)) := by
    let z : (Edge _⦋0⦌) × (Triangle _⦋0⦌) :=
      givenBoundary.app (op ⦋0⦌) (productBoundaryFirstVertex 1 0)
    have hz : (SSet.stdSimplex.obj₀Equiv.symm 0, z.2) = z := Prod.ext hv.symm rfl
    exact Eq.mp (congrArg (IsRelativeInitialVertex (snd Edge Triangle)) hz) (relativeInitialPair z.2)
  obtain ⟨lift⟩ := (hasLift_productBoundary_of_isRelativeInitialVertex 1 0 sq hinit).exists_lift
  exact ⟨lift.l, lift.fac_left, lift.fac_right⟩

end

end RelativeInitialProductBoundaryExamples
