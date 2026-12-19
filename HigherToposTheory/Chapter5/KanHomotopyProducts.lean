module

public import LeanFormalizations.Quasicategories.KanHomotopyCategory
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import LeanFormalizations.InfinityCosmos.SimultaneousPrescribedExtensions
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence

/-!
# Products of Kan complexes in the homotopy category

The homotopy product calculation in
[HTT Proposition 5.3.3.3(1)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=412)
(April 9, 2017, printed pp. 394–395) uses small products of Kan complexes.
The strict product is Kan, and the classes of its actual projections form
a product in the Kan homotopy category. The uniqueness proof assembles
the coordinate homotopies on the same cylinder.
-/

public section

open CategoryTheory Limits
open LeanFormalizations.Quasicategories KanHomotopyCategory

universe u

namespace HigherToposTheory

/-- The strict simplicial product of a small family, viewed as a Kan complex. -/
@[expose]
noncomputable def kanHomotopyProduct {I : Type u} (X : I → KanHomotopyCategory.{u}) :
    KanHomotopyCategory.{u} :=
  ⟨∏ᶜ (fun i ↦ (X i).obj), kanComplex_pi _ (fun i ↦ (X i).isKan)⟩

/-- The classes of the strict simplicial projections exhibit the product in the Kan
homotopy category. The same construction also covers the empty family. -/
noncomputable def isLimit_kanHomotopyProduct {I : Type u} (X : I → KanHomotopyCategory.{u}) :
    IsLimit (Fan.mk (kanHomotopyProduct X)
      (fun i ↦ classOf (X := kanHomotopyProduct X) (Y := X i) (Pi.π (fun j ↦ (X j).obj) i))) := by
  let A : I → SSet.{u} := fun i ↦ (X i).obj
  let representative (s : Fan X) (i : I) : s.pt.obj ⟶ A i :=
    Classical.choose (Quot.mk_surjective (s.proj i))
  have hRepresentative (s : Fan X) (i : I) :
      classOf (X := s.pt) (Y := X i) (representative s i) = s.proj i :=
    Classical.choose_spec (Quot.mk_surjective (s.proj i))
  refine Fan.IsLimit.mk _ (fun s ↦ classOf (Pi.lift (representative s))) ?_ ?_
  · intro s i
    change classOf (X := s.pt) (Y := X i) (Pi.lift (representative s) ≫ Pi.π A i) = s.proj i
    rw [Pi.lift_comp_π]
    exact hRepresentative s i
  · intro s m hm
    obtain ⟨f, rfl⟩ := Quot.mk_surjective m
    have homotopy (i : I) : Nonempty (SSet.Homotopy (f ≫ Pi.π A i) (representative s i)) := by
      apply (classOf_eq_iff_homotopy (X := s.pt) (Y := X i) _ _).1
      exact (hm i).trans (hRepresentative s i).symm
    let H (i : I) := Classical.choice (homotopy i)
    apply (classOf_eq_iff_homotopy (X := s.pt) (Y := kanHomotopyProduct X) _ _).2
    refine ⟨simplicialHomotopyOfCylinder (Pi.lift (fun i ↦ (H i).h)) ?_ ?_⟩
    · apply Pi.hom_ext
      intro i
      change (SSet.ι₀ ≫ Pi.lift (fun j ↦ (H j).h)) ≫ Pi.π A i = f ≫ Pi.π A i
      rw [Category.assoc, Pi.lift_comp_π]
      exact (H i).h₀
    · apply Pi.hom_ext
      intro i
      change (SSet.ι₁ ≫ Pi.lift (fun j ↦ (H j).h)) ≫ Pi.π A i =
        Pi.lift (representative s) ≫ Pi.π A i
      rw [Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π]
      exact (H i).h₁

end HigherToposTheory
