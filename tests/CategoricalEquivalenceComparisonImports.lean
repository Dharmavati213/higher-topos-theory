import HigherToposTheory.Chapter2.CategoricalEquivalenceComparison

/-!
Narrow-import API checks for the conditional comparison of the shared
`SSet.categoricalEquivalences` with the categorical equivalences of HTT Definition 1.1.5.14,
and for the trivial-fibration case of step (3) in the proof of HTT Theorem 2.2.5.1. Run with
`lake env lean -DwarningAsError=true tests/CategoricalEquivalenceComparisonImports.lean`
after building the Book.
-/

open CategoryTheory MorphismProperty HigherToposTheory SSet
open LeanFormalizations.Quasicategories.RightMappingComparison
open scoped Simplicial

universe u

namespace CategoricalEquivalenceComparisonImportTests

/-! Unconditional pieces. -/

example {X Y : SSet.{u}} {p : X ⟶ Y} (hp : (monomorphisms SSet.{u}).rlp p) (x y : X _⦋0⦌) :
    (monomorphisms SSet.{u}).rlp (rightMappingSpaceMap p x y) :=
  rlp_monomorphisms_rightMappingSpaceMap hp x y

example {X Y : SSet.{u}} {p : X ⟶ Y} (hp : (monomorphisms SSet.{u}).rlp p) :
    SimplicialMap.IsEssentiallySurjective p :=
  SimplicialMap.isEssentiallySurjective_of_rlp_monomorphisms hp

/-! Trivial fibrations, with the hypothesis of Proposition 2.2.4.1 at both ends. -/

example {X Y : SSet.{u}} {p : X ⟶ Y} (hp : (monomorphisms SSet.{u}).rlp p)
    (hX : ∀ a b : X _⦋0⦌, simplicialGeometricWeakEquivalences (rightMappingComparison a b))
    (hY : ∀ a b : Y _⦋0⦌, simplicialGeometricWeakEquivalences (rightMappingComparison a b)) :
    SimplicialMap.IsFullyFaithful p :=
  SimplicialMap.isFullyFaithful_of_rlp_monomorphisms_of_rightMappingComparison hp hX hY

example {X Y : SSet.{u}} {p : X ⟶ Y} (hp : (monomorphisms SSet.{u}).rlp p)
    (hX : ∀ a b : X _⦋0⦌, simplicialGeometricWeakEquivalences (rightMappingComparison a b))
    (hY : ∀ a b : Y _⦋0⦌, simplicialGeometricWeakEquivalences (rightMappingComparison a b)) :
    SimplicialMap.IsCategoricalEquivalence p :=
  SimplicialMap.isCategoricalEquivalence_of_rlp_monomorphisms_of_rightMappingComparison hp hX hY

/-! The comparison, under Proposition 2.2.4.1 for every quasicategory. -/

example (H : ∀ (S : SSet.{u}) [S.Quasicategory] (a b : S _⦋0⦌),
      simplicialGeometricWeakEquivalences (rightMappingComparison a b))
    {X Y : SSet.{u}} (f : X ⟶ Y) (hf : categoricalEquivalences f) :
    SimplicialMap.IsCategoricalEquivalence f :=
  SimplicialMap.isCategoricalEquivalence_of_categoricalEquivalences H f hf

example (H : ∀ (S : SSet.{u}) [S.Quasicategory] (a b : S _⦋0⦌),
      simplicialGeometricWeakEquivalences (rightMappingComparison a b))
    {X Y : SSet.{u}} {p : X ⟶ Y} (hp : (monomorphisms SSet.{u}).rlp p) :
    SimplicialMap.IsCategoricalEquivalence p :=
  SimplicialMap.isCategoricalEquivalence_of_rlp_monomorphisms H hp

example (H : ∀ (S : SSet.{u}) [S.Quasicategory] (a b : S _⦋0⦌),
      simplicialGeometricWeakEquivalences
        (LeanFormalizations.Quasicategories.Straightening.fiberToStraightening
          coherentRealization coherentRealizationObjectsIso
          (LeanFormalizations.Quasicategories.Straightening.sliceProjection b) a))
    {X Y : SSet.{u}} (f : X ⟶ Y) (hf : categoricalEquivalences f) :
    SimplicialMap.IsCategoricalEquivalence f :=
  SimplicialMap.isCategoricalEquivalence_of_categoricalEquivalences_of_fiberToStraightening H f hf

end CategoricalEquivalenceComparisonImportTests
