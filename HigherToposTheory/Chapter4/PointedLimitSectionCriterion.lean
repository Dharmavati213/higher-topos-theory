module

public import HigherToposTheory.Chapter4.PointedLimitEvaluation
public import HigherToposTheory.Chapter4.LimitSectionCriterion
public import HigherToposTheory.Chapter4.LeftFibrationSectionEquivalences
import HigherToposTheory.Chapter1.SimplicialExponentialHomotopy
import LeanFormalizations.Quasicategories.KanFiberEquivalence
import LeanFormalizations.Quasicategories.PointUndercategoryEquivalence

/-!
# The pointed section criterion for limits of spaces

For a cone of spaces, it suffices to test restriction into the canonical
pointed left fibration. Fibrewise evaluation converts the other
representable tests into internal homs of this single restriction map.
This is the canonical model for HTT Corollary 3.3.3.3.
-/

public section

open CategoryTheory Limits MonoidalClosed MorphismProperty SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- The actual join and fixed-source models of a point undercategory have equivalent section spaces. -/
theorem undercategoryToFixedSource_sectionEquivalence {S : SSet.{u}} [S.Quasicategory]
    {p : (Δ[0] : SSet.{u}) ⟶ S} {a : S _⦋0⦌} (h : p = SSet.const a) :
    RightFibrationSectionEquivalence (Over.homMk (undercategoryToFixedSource h)
      (undercategoryToFixedSource_projection h) :
      Over.mk (simplicialUndercategoryProjection p) ⟶ Over.mk (fixedSourceArrowsTarget a)) := by
  subst p
  let f := undercategoryToFixedSource (rfl : (SSet.const a : Δ[0] ⟶ S) = SSet.const a)
  have hp := (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection
    (SSet.const a : Δ[0] ⟶ S))
  have hq := leftFibrations_fixedSourceArrowsTarget a
  have hf : categoricalEquivalences f := by
    dsimp only [f, undercategoryToFixedSource]
    exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
      (categoricalEquivalences_pointUndercategoryToFixedSourceArrows a)
  apply sectionEquivalence_of_leftFibrationVertexFibres _ hp hq
  intro v
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  exact hasSimplicialHomotopyInverse_pullbackMap_of_leftFibrations hp hq f
    (undercategoryToFixedSource_projection rfl) v hf

/-- Evaluation identifies sections of the fixed-source fibration with sections of the cotensor. -/
theorem fixedSourceCotensorComparison_sectionEquivalence (A : KanCat.{u}) :
    RightFibrationSectionEquivalence (fixedSourceCotensorComparison A) :=
  sectionEquivalence_of_leftFibrationVertexFibres _ (leftFibrations_fixedSourceArrowsTarget _)
    (leftFibrations_cotensor (leftFibrations_fixedSourceArrowsTarget _) _)
    (fixedSourceCotensorComparison_pointwise A)

private theorem cotensor_sectionRestriction_inverse {E S D B : SSet.{u}}
    {p : E ⟶ S} (hp : leftFibrations p) (A : SSet.{u}) (b : B ⟶ S) (i : D ⟶ B)
    (h : HasSimplicialHomotopyInverse (sectionSpaceRestriction i p b)) :
    HasSimplicialHomotopyInverse (sectionSpaceRestriction i (leftFibrationCotensorProjection p A) b) := by
  let : (sectionSpace p b).KanComplex := kanComplex_sectionSpace_left hp b
  let : (sectionSpace p (i ≫ b)).KanComplex := kanComplex_sectionSpace_left hp (i ≫ b)
  let : (sectionSpace (leftFibrationCotensorProjection p A) b).KanComplex :=
    kanComplex_sectionSpace_left (leftFibrations_cotensor hp A) b
  let : (sectionSpace (leftFibrationCotensorProjection p A) (i ≫ b)).KanComplex :=
    kanComplex_sectionSpace_left (leftFibrations_cotensor hp A) (i ≫ b)
  let a := leftFibrationCotensorSectionsIso p b A
  let c := leftFibrationCotensorSectionsIso p (i ≫ b) A
  have hcomm := leftFibrationCotensorSectionsIso_restriction p b A i
  have w : (ihom A).map (sectionSpaceRestriction i p b) ≫ c.inv =
      a.inv ≫ sectionSpaceRestriction i (leftFibrationCotensorProjection p A) b := by
    rw [Iso.comp_inv_eq, Category.assoc]
    change _ = a.inv ≫ _ ≫ (leftFibrationCotensorSectionsIso p (i ≫ b) A).hom
    rw [hcomm, Iso.inv_hom_id_assoc]
  exact hasSimplicialHomotopyInverse_of_iso_square _ _ a.inv c.inv w
    (hasSimplicialHomotopyInverse_ihom_map A h)

private theorem pointedRestriction_implies_representable {D B : SSet.{u + 1}}
    (b : B ⟶ spaces.{u}) (i : D ⟶ B)
    (h : HasSimplicialHomotopyInverse (sectionSpaceRestriction i pointedSpacesProjection b))
    (x : spaces.{u} _⦋0⦌) : HasSimplicialHomotopyInverse
      (sectionSpaceRestriction i (simplicialUndercategoryProjection (SSet.const x : Δ[0] ⟶ spaces)) b) := by
  let X := spaces.vertexEquiv x
  rw [← spaces.ofKan_vertexEquiv x]
  let one := spaces.ofKan onePointSpace.{u}
  have hpoint : (onePointSpaceVertex.{u}) = SSet.const one :=
    (spaces.yonedaEquiv_symm_ofKan onePointSpace).symm
  have hf := (sectionSpaceRestriction_equivalence_iff_of_sectionEquivalence _
      (undercategoryToFixedSource_sectionEquivalence hpoint) b i).1 h
  have hc := cotensor_sectionRestriction_inverse (leftFibrations_fixedSourceArrowsTarget one)
    ((SSet.uliftFunctor.{u + 1, u}).obj X.obj) b i hf
  exact (sectionSpaceRestriction_equivalence_iff_of_sectionEquivalence _
    (undercategoryToFixedSource_sectionEquivalence (a := spaces.ofKan X) rfl) b i).2
    ((sectionSpaceRestriction_equivalence_iff_of_sectionEquivalence _
      (fixedSourceCotensorComparison_sectionEquivalence X) b i).2 hc)

/-- The actual pointed section restriction detects limit cones in the
canonical simplicial nerve of Kan complexes. -/
theorem isLimitDiagram_iff_pointedSectionRestriction {K : SSet.{u + 1}}
    (q : simplicialLeftCone K ⟶ spaces.{u}) :
    IsLimitDiagram q ↔ HasSimplicialHomotopyInverse
      (sectionSpaceRestriction (simplicialLeftConeDiagram.app K) pointedSpacesProjection q) := by
  rw [isLimitDiagram_iff_representableSectionRestriction]
  constructor
  · intro h
    have hp : onePointSpaceVertex.{u} = SSet.const (spaces.ofKan onePointSpace) :=
      (spaces.yonedaEquiv_symm_ofKan onePointSpace).symm
    change HasSimplicialHomotopyInverse (sectionSpaceRestriction _ (simplicialUndercategoryProjection onePointSpaceVertex) q)
    rw [hp]
    exact h (spaces.ofKan onePointSpace)
  · exact fun h ↦ pointedRestriction_implies_representable q _ h

end

end HigherToposTheory
