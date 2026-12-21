module

import HigherToposTheory.Chapter4.RightMappingComparisonConsequences
import HigherToposTheory.Chapter6.ClassifyingObjects

/-!
# Examples for classifying objects

The one-point ∞-category `Δ[0]` has a subobject classifier in the sense of HTT
Definition 6.1.6.1: its unique object, through the identity arrow. Every simplex set of the
arrow simplicial set of `Δ[0]` has at most one element, so the unique vertex of `O^(mono)` is
strongly final. The identity arrow is a monomorphism because its homotopy class is invertible.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples.ClassifyingObjects

/-- Every simplex of the arrow simplicial set of the point is the same. -/
theorem subsingleton_arrowPoint (k : ℕ) :
    Subsingleton (((ihom (Δ[1] : SSet.{u})).obj Δ[0]) _⦋k⦌) := by
  refine ⟨fun s t ↦ SSet.yonedaEquiv.symm.injective ?_⟩
  apply MonoidalClosed.uncurry_injective
  exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- A vertex of a simplicial set whose simplex sets have at most one element is final. -/
theorem isFinal_of_subsingleton {B : SSet.{u}} (hB : ∀ k : ℕ, Subsingleton (B _⦋k⦌))
    (b : B _⦋0⦌) : LeanFormalizations.Quasicategories.IsFinal B b := by
  intro n f _
  refine ⟨stdSimplex.isTerminalObj₀.from _ ≫ SSet.yonedaEquiv.symm b, ?_⟩
  refine NatTrans.ext (funext fun m ↦ ?_)
  induction m using Opposite.rec with | op m =>
  ext x
  exact (hB m.len).elim _ _

/-- The identity arrow of the point. -/
noncomputable abbrev pointArrow : (Δ[1] : SSet.{u}) ⟶ Δ[0] :=
  stdSimplex.isTerminalObj₀.from _

/-- Every simplex of the point is the same. -/
theorem subsingleton_point (k : ℕ) : Subsingleton ((Δ[0] : SSet.{u}) _⦋k⦌) :=
  ⟨fun _ _ ↦ SSet.yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩

/-- Every edge of the point is a monomorphism: it is the identity, whose class is invertible. -/
theorem isMonomorphism_point {a b : (Δ[0] : SSet.{u}) _⦋0⦌} (e : Edge a b) : IsMonomorphism e := by
  obtain rfl : b = a := (subsingleton_point 0).elim _ _
  obtain rfl : e = Edge.id _ := Edge.ext ((subsingleton_point 1).elim _ _)
  refine IsTruncatedMorphism.mono (by norm_num) ((isTruncatedMorphism_neg_two_iff_isIso _).2 ?_)
  rw [HomotopyCategory.homMk_id]
  infer_instance

theorem pointArrow_mem : pointArrow.{u} ∈ monomorphismArrows (Δ[0] : SSet.{u}) :=
  isMonomorphism_point _

/-- The one-point ∞-category has a subobject classifier, its unique object. -/
example : IsSubobjectClassifier (stdSimplex.obj₀Equiv.{u}.symm 0 : (Δ[0] : SSet.{u}) _⦋0⦌) := by
  refine ⟨pointArrow, (subsingleton_point 0).elim _ _, ?_⟩
  rw [classifiesArrowClass_iff pointArrow_mem]
  apply SimplicialMap.isHFinal_of_isFinal
  apply isFinal_of_subsingleton
  intro k
  exact ⟨fun s t ↦ Subtype.ext (Subtype.ext ((subsingleton_arrowPoint k).elim _ _))⟩

end HigherToposTheory.Examples.ClassifyingObjects
