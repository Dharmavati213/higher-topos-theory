module

public import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
public import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory.Chapter4.SectionSpaceGluing
import LeanFormalizations.InfinityCosmos.SimultaneousPrescribedExtensions
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Mapping objects into products of Kan complexes

The actual projections of the strict product of Kan complexes exhibit each
simplicial mapping object into it as a product. The internal hom is a right
adjoint, and its projection maps are the enriched postcomposition maps.
Products of geometric weak equivalences between Kan complexes are again
geometric weak equivalences.

These comparisons give enriched and geometric inputs for the small products
of spaces used in [HTT Proposition 5.3.3.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=412).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed
open LeanFormalizations.Quasicategories

universe u

namespace HigherToposTheory

noncomputable section

namespace KanCat

variable {I : Type u}

/-- The strict simplicial product, regarded as an object of the Book's
simplicial category of Kan complexes. -/
def product (A : I → KanCat.{u}) : KanCat.{u} :=
  ⟨∏ᶜ (fun i ↦ (A i).obj), kanComplex_pi _ fun i ↦ (A i).property⟩

/-- The actual projection of the strict simplicial product. -/
def productProjection (A : I → KanCat.{u}) (i : I) : product A ⟶ A i :=
  ObjectProperty.homMk (Pi.π (fun j ↦ (A j).obj) i)

/-- Mapping into a product of Kan complexes gives the product of the
simplicial mapping objects. -/
def productHomIso (X : KanCat.{u}) (A : I → KanCat.{u}) :
    (X ⟶[SSet.{u}] product A) ≅ ∏ᶜ (fun i ↦ X ⟶[SSet.{u}] A i) := by
  change (ihom X.obj).obj (∏ᶜ fun i ↦ (A i).obj) ≅
    ∏ᶜ (fun i ↦ (ihom X.obj).obj (A i).obj)
  let : PreservesLimits (ihom X.obj) := (ihom.adjunction X.obj).rightAdjoint_preservesLimits
  exact PreservesProduct.iso (ihom X.obj) (fun i ↦ (A i).obj)

/-- The mapping-object comparison projects by actual enriched postcomposition. -/
@[reassoc (attr := simp)]
theorem productHomIso_hom_π (X : KanCat.{u}) (A : I → KanCat.{u}) (i : I) :
    (productHomIso X A).hom ≫ Pi.π (fun j ↦ X ⟶[SSet.{u}] A j) i =
      eHomWhiskerLeft SSet.{u} X (productProjection A i) := by
  change (piComparison (ihom X.obj) (fun j ↦ (A j).obj)) ≫ Pi.π _ i =
    eHomWhiskerLeft SSet.{u} X.obj (Pi.π (fun j ↦ (A j).obj) i)
  rw [piComparison_comp_π]
  rfl

/-- The actual lift into the mapping object of the product has the prescribed
map in each coordinate. -/
@[reassoc]
theorem productHom_lift_projection (X : KanCat.{u}) (A : I → KanCat.{u})
    {Z : SSet.{u}} (f : ∀ i, Z ⟶ (X ⟶[SSet.{u}] A i)) (i : I) :
    (Pi.lift f ≫ (productHomIso X A).inv) ≫
      eHomWhiskerLeft SSet.{u} X (productProjection A i) = f i := by
  rw [← productHomIso_hom_π, Category.assoc, Iso.inv_hom_id_assoc, Pi.lift_comp_π]

end KanCat

/-- Products of geometric weak equivalences between Kan complexes are
geometric weak equivalences on the actual product maps. -/
theorem simplicialGeometricWeakEquivalences_piMap_of_kan {I : Type u} {A B : I → SSet.{u}}
    (hA : ∀ i, (A i).KanComplex) (hB : ∀ i, (B i).KanComplex)
    (f : ∀ i, A i ⟶ B i) (hf : ∀ i, simplicialGeometricWeakEquivalences (f i)) :
    simplicialGeometricWeakEquivalences (Limits.Pi.map f) := by
  apply simplicialGeometricWeakEquivalences_of_homotopyInverse
  apply hasSimplicialHomotopyInverse_piMap
  intro i
  let := hA i
  let := hB i
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan (f i)).1
    ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map (f i)).1 (hf i))

end

end HigherToposTheory
