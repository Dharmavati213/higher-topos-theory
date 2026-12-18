module

public import HigherToposTheory.Chapter2.RightMappingComparison
public import HigherToposTheory.Chapter2.TruncatedKanComplexes
public import LeanFormalizations.Quasicategories.CylinderMappingFiber
import LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite
import LeanFormalizations.Quasicategories.MappingSpacesKan

/-!
# Truncation of fixed-endpoint path complexes

The Book's right mapping space and the strict fiber of endpoint evaluation
on the internal hom out of the standard edge have the same truncation
degrees. The comparison identifies the path complexes used in the proof
of HTT Corollary 2.3.4.19 (April 2017 edition, printed p. 114).
-/

public section

open CategoryTheory Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- The actual Book right mapping simplicial set maps to the strict cylinder
fiber with the same source and target vertices. -/
noncomputable def rightMappingSpaceToCylinderMappingFiber {X : SSet.{u}} (x y : X _⦋0⦌) :
    rightMappingSpace x y ⟶ LeanFormalizations.Quasicategories.cylinderMappingFiber x y :=
  (rightMappingSpaceIso x y).hom ≫ LeanFormalizations.Quasicategories.rightMappingSpaceToCylinderFiber x y

/-- The comparison with the strict cylinder fiber is a geometric weak equivalence. -/
theorem rightMappingSpaceToCylinderMappingFiber_geometricWeakEquivalence
    {X : SSet.{u}} [X.Quasicategory] (x y : X _⦋0⦌) :
    simplicialGeometricWeakEquivalences (rightMappingSpaceToCylinderMappingFiber x y) := by
  open LeanFormalizations.Quasicategories in
  apply (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
  rw [rightMappingSpaceToCylinderMappingFiber, Functor.map_comp]
  let : (LeanFormalizations.Quasicategories.rightMappingSpace x y).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y
  let : (cylinderMappingFiber x y).KanComplex := cylinderMappingFiber_kanComplex x y
  have : IsIso (toKanHomotopyCategory.map (rightMappingSpaceToCylinderFiber x y)) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
      (hasSimplicialHomotopyInverse_rightMappingSpaceToCylinderFiber x y)
  infer_instance

/-- The Book's right mapping space and the actual path complex with the
same endpoints are truncated in the same degrees. -/
theorem isHomotopyTruncated_rightMappingSpace_iff_cylinderMappingFiber
    {X : SSet.{u}} [X.Quasicategory] (k : ℤ) (x y : X _⦋0⦌) :
    IsHomotopyTruncated k (rightMappingSpace x y) ↔
      IsHomotopyTruncated k (LeanFormalizations.Quasicategories.cylinderMappingFiber x y) :=
  isHomotopyTruncated_iff_of_geometricWeakEquivalence
    (rightMappingSpaceToCylinderMappingFiber_geometricWeakEquivalence x y) k

end HigherToposTheory
