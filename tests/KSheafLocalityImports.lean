module

import HigherToposTheory.Chapter7.KSheafLocality

/-!
Narrow-import smoke test for `HigherToposTheory.Chapter7.KSheafLocality`
(HTT Definition 7.3.4.1 and Lemma 7.3.4.8).
-/

open CategoryTheory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory HigherToposTheory.KSheafLocality
open scoped Simplicial

noncomputable section

universe u

example (X : Type u) [TopologicalSpace X] : Type u :=
  CompactSubsets X

example {X : Type u} [TopologicalSpace X] : CompactSubsets X :=
  emptyCompact

example {X : Type u} [TopologicalSpace X] (K K' : CompactSubsets X) : CompactSubsets X :=
  unionCompact K K'

example {X : Type u} [TopologicalSpace X] [T2Space X] (K K' : CompactSubsets X) :
    CompactSubsets X :=
  interCompact K K'

example {X : Type u} [TopologicalSpace X] {K K' : Set X} (h : WayBelow K K') : K ⊆ K' :=
  wayBelow_subset h

example {X : Type u} [TopologicalSpace X] (K : CompactSubsets X) : Type u :=
  WayAboveSubposet K

example {X : Type u} [TopologicalSpace X] (K : CompactSubsets X) :
    (nerve (CompactSubsets X)).op _⦋0⦌ :=
  compactVertex K

example {X : Type u} [TopologicalSpace X] [T2Space X] (K K' : CompactSubsets X) :
    (compactSquare K K').app (op ⦋0⦌)
        (SSet.stdSimplex.obj₀Equiv.symm 0, SSet.stdSimplex.obj₀Equiv.symm 0) =
      compactVertex (unionCompact K K') :=
  compactSquare_zero_zero K K'

example {X : Type u} [TopologicalSpace X] [T2Space X] (K K' : CompactSubsets X) :
    (compactSquare K K').app (op ⦋0⦌)
        (SSet.stdSimplex.obj₀Equiv.symm 1, SSet.stdSimplex.obj₀Equiv.symm 0) =
      compactVertex K :=
  compactSquare_one_zero K K'

example {X : Type u} [TopologicalSpace X] [T2Space X] (K K' : CompactSubsets X) :
    (compactSquare K K').app (op ⦋0⦌)
        (SSet.stdSimplex.obj₀Equiv.symm 0, SSet.stdSimplex.obj₀Equiv.symm 1) =
      compactVertex K' :=
  compactSquare_zero_one K K'

example {X : Type u} [TopologicalSpace X] [T2Space X] (K K' : CompactSubsets X) :
    (compactSquare K K').app (op ⦋0⦌)
        (SSet.stdSimplex.obj₀Equiv.symm 1, SSet.stdSimplex.obj₀Equiv.symm 1) =
      compactVertex (interCompact K K') :=
  compactSquare_one_one K K'

example {X : Type u} [TopologicalSpace X] (K : CompactSubsets X) :
    LeanFormalizations.Quasicategories.simplicialJoinInr (nerve (WayAboveSubposet K)).op
        (Δ[0] : SSet.{u}) ≫ wayAboveCocone K =
      SSet.const (compactVertex K) :=
  wayAboveCocone_inr K

example {X : Type u} [TopologicalSpace X] [T2Space X] {C : SSet.{u}}
    (F : (nerve (CompactSubsets X)).op ⟶ C) :
    IsKSheaf F ↔
      IsFinal C (F.app (op ⦋0⦌) (compactVertex emptyCompact)) ∧
        (∀ K K' : CompactSubsets X, IsPullbackSquare (compactSquare K K' ≫ F)) ∧
        (∀ K : CompactSubsets X, IsColimitDiagram (wayAboveCocone K ≫ F)) :=
  isKSheaf_iff F

example (X : Type u) [TopologicalSpace X] [T2Space X] (C : SSet.{u}) :
    ((ihom (nerve (CompactSubsets X)).op).obj C).Subcomplex :=
  kSheaves X C

example (X : Type (u + 1)) [TopologicalSpace X] [T2Space X] :
    ((ihom (nerve (CompactSubsets X)).op).obj spaces.{u}).Subcomplex :=
  kSheavesSpaces X

example {X : Type u} [TopologicalSpace X] (W : Set (Set X)) (K : CompactSubsets X) :
    coveredCompactProperty W (SSet.HomotopyCategory.mk (compactVertex K)) ↔
      ∃ U ∈ W, K.1 ⊆ U :=
  coveredCompactProperty_compactVertex_iff W K

example {X : Type u} [TopologicalSpace X] [T2Space X]
    {C : SSet.{u}} [C.Quasicategory]
    (W : Set (Set X)) (hOpen : ∀ U ∈ W, IsOpen U) (hCover : ⋃₀ W = Set.univ)
    (F : (nerve (CompactSubsets X)).op ⟶ C) (hF : IsKSheaf F) :
    IsPointwiseRightKan (coveredCompactProperty W) F :=
  isPointwiseRightKan_of_isKSheaf W hOpen hCover F hF

example {X : Type u} [TopologicalSpace X] [T2Space X]
    {C : SSet.{u}} [C.Quasicategory]
    (W : Set (Set X)) (hOpen : ∀ U ∈ W, IsOpen U) (hCover : ⋃₀ W = Set.univ)
    (F : (nerve (CompactSubsets X)).op ⟶ C)
    (hEmpty : IsFinal C (F.app (op ⦋0⦌) (compactVertex emptyCompact)))
    (hPB : ∀ K K' : CompactSubsets X, IsPullbackSquare (compactSquare K K' ≫ F)) :
    IsPointwiseRightKan (coveredCompactProperty W) F :=
  isPointwiseRightKan_of_empty_and_pullback W hOpen hCover F hEmpty hPB

end
