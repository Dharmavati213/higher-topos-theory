module

public import HigherToposTheory.Chapter2.OneSidedFibrationDuality
public import HigherToposTheory.Chapter2.RightMappingComparison
public import LeanFormalizations.Quasicategories.RightMappingSpaceFibrations

/-!
# Fibrations of right mapping spaces

HTT Lemma 2.4.4.1 (April 9, 2017, printed p. 130, PDF p. 148). For an inner
fibration `p : C ⟶ D` of quasicategories and vertices `x y` of `C`, the map
`Hom^R_C(x, y) ⟶ Hom^R_D(p x, p y)` is a Kan fibration. Here
`Hom^R_C(x, y) = {x} ×_C C_{/y}` is the RIGHT mapping space (the fiber of
`C_{/y} ⟶ C` over `x`), as in `rightMappingSpace`, and the map is
postcomposition `rightMappingSpaceMap p x y` in the direction `x ↦ p x`.

Since `D` is a quasicategory and `p` is an inner fibration, `C` is a quasicategory
automatically, so no separate `[C.Quasicategory]` hypothesis is needed. The
Book's strict right mapping spaces are transferred from the shared
construction along `rightMappingSpaceIso`, which is natural in `p`.
-/

public section

open CategoryTheory HomotopicalAlgebra Opposite LeanFormalizations
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory
noncomputable section

variable {C D : SSet.{u}}

/-- The Book and shared right mapping-space maps are isomorphic as arrows. -/
def rightMappingSpaceMapArrowIso (p : C ⟶ D) (x y : C _⦋0⦌) :
    Arrow.mk (rightMappingSpaceMap p x y) ≅
      Arrow.mk (Quasicategories.rightMappingSpaceMap p x y) :=
  Arrow.isoMk (rightMappingSpaceIso x y) (rightMappingSpaceIso _ _)
    (rightMappingSpaceIso_naturality p x y).symm

/-- An inner fibration induces a right fibration on right mapping spaces
(for the Book predicate `IsRightFibration`). -/
theorem isRightFibration_rightMappingSpaceMap (p : C ⟶ D) [SSet.InnerFibration p]
    (x y : C _⦋0⦌) : IsRightFibration (rightMappingSpaceMap p x y) := by
  rw [isRightFibration_iff_rightFibrations]
  exact (MorphismProperty.arrow_mk_iso_iff _ (rightMappingSpaceMapArrowIso p x y)).2
    (Quasicategories.rightFibrations_rightMappingSpaceMap p x y)

/-- HTT Lemma 2.4.4.1: for an inner fibration `p` over a quasicategory, the map of
right mapping spaces `Hom^R_C(x, y) ⟶ Hom^R_D(p x, p y)` is a Kan fibration. -/
theorem fibration_rightMappingSpaceMap [D.Quasicategory] (p : C ⟶ D) [SSet.InnerFibration p]
    (x y : C _⦋0⦌) : Fibration (rightMappingSpaceMap p x y) := by
  have h := Quasicategories.fibration_rightMappingSpaceMap p x y
  rw [fibration_iff] at h ⊢
  exact (MorphismProperty.arrow_mk_iso_iff _ (rightMappingSpaceMapArrowIso p x y)).2 h

end

end HigherToposTheory
