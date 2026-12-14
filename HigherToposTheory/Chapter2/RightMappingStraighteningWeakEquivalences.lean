module

public import HigherToposTheory.Chapter1.CoherentRealization
public import HigherToposTheory.Chapter1.SimplicialGeometricComponents
public import LeanFormalizations.Quasicategories.StraighteningTriangle
import HigherToposTheory.Chapter1.HomotopyGroupBasepointPaths
import HigherToposTheory.Chapter1.RealizedLiftingTests
import HigherToposTheory.Chapter1.SingularWeakEquivalences
import LeanFormalizations.Quasicategories.CoherentInnerAnodyneHoms
import LeanFormalizations.Quasicategories.StraighteningInnerAnodyne
import LeanFormalizations.Quasicategories.StraighteningPointIso

/-!
# Geometric weak equivalences in the marked straightening triangle

In the proof of [HTT Proposition 2.2.4.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=106)
(April 9, 2017, printed p. 88, PDF p. 106), the identity point of the slice at
`y` induces `g` on the ordered Hom from the image of `x` to the cone apex.
The relative cone map is inner anodyne. Its actual realized Hom map is
ordinary Kan anodyne, including the identifications of the two image marks.
Geometric weak equivalence of `g` and the point-cone isomorphism then give
geometric weak equivalence of the original projection map `f″`.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories RightMappingComparison CoherentWeight Straightening
open scoped Simplicial

universe u v w

namespace HigherToposTheory

attribute [local instance] enrichedFunctorCategory

local notation "R" => coherentRealization
local notation "vtx" => coherentRealizationObjectsIso

variable {S : SSet.{u}} [S.Quasicategory] (x y : S _⦋0⦌)

/-- The original marked map `g` induced by the identity point of `S_{/y}` is a
geometric weak equivalence. -/
theorem simplicialGeometricWeakEquivalences_pointToSliceStraightening :
    simplicialGeometricWeakEquivalences (pointToSliceStraightening R vtx x y) := by
  apply simplicialGeometricWeakEquivalences_of_anodyneExtensions
  unfold pointToSliceStraightening straighteningValueMap realizedHomMap homMap
  exact anodyneExtensions.comp_mem _ _
    (anodyneExtensions_realizedInnerAnodyneHom coherentRealizationStdSimplexIso vtx
      (innerAnodyneExtensions_identityInclusionRelativeRightConeMap y) _ _)
    (anodyneExtensions.of_isIso _)

/-- The original map `f″` induced by the projection of the relative cone is a
geometric weak equivalence. -/
theorem simplicialGeometricWeakEquivalences_fromStraightening :
    simplicialGeometricWeakEquivalences (fromStraightening R vtx x y) := by
  have hDegree (d : ℕ) : PreservesColimit
      (span (simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0]) (pointMap y)) (R ⋙ degree d) := by
    have h : degree.{u} d = degreewiseCategories.{u} ⋙
        (evaluation SimplexCategoryᵒᵖ Cat.{u, u}).obj (op ⦋d⦌) := rfl
    rw [h]
    infer_instance
  let g := pointToSliceStraightening R vtx x y
  let f := fromStraightening R vtx x y
  let h := pointToRealizedHom R vtx x y
  have hTriangle : g ≫ f = h := straighteningTriangle R vtx x y
  let : IsIso h := isIso_pointToRealizedHom R coherentRealizationStdSimplexIso vtx x y hDegree
  have hg : IsWeakHomotopyEquivalence (toTop.map g).hom :=
    simplicialGeometricWeakEquivalences_pointToSliceStraightening x y
  have hComp : IsWeakHomotopyEquivalence ((toTop.map f).hom.comp (toTop.map g).hom) := by
    change IsWeakHomotopyEquivalence ((toTop.map g ≫ toTop.map f).hom)
    rw [← Functor.map_comp, hTriangle]
    exact isWeakHomotopyEquivalence_of_isIso (toTop.map h)
  exact (hg.comp_right_iff _).mp hComp

variable {D : Type v} [Category.{w} D] (L : SSet.{u} ⥤ D)
  [L.IsLocalization simplicialGeometricWeakEquivalences]

/-- Every localization at geometric weak equivalences inverts the original map `g`. -/
theorem isIso_map_pointToSliceStraightening :
    IsIso (L.map (pointToSliceStraightening R vtx x y)) :=
  Localization.inverts L simplicialGeometricWeakEquivalences _
    (simplicialGeometricWeakEquivalences_pointToSliceStraightening x y)

/-- Every localization at geometric weak equivalences inverts the original map `f″`. -/
theorem isIso_map_fromStraightening : IsIso (L.map (fromStraightening R vtx x y)) :=
  Localization.inverts L simplicialGeometricWeakEquivalences _
    (simplicialGeometricWeakEquivalences_fromStraightening x y)

end HigherToposTheory
