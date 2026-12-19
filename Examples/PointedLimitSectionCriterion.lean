module

import HigherToposTheory.Chapter4.ClassifiedLeftFibrationLimits
import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter4.CofinalKanComplex
import HigherToposTheory.Chapter4.Idempotents

open CategoryTheory Limits MonoidalCategory MorphismProperty SSet
open CartesianMonoidalCategory (fst)
open HigherToposTheory LeanFormalizations.Quasicategories
open scoped Simplicial

noncomputable section

private abbrev TwoPoints := KanCat.of ((SimplicialObject.const (Type 0)).obj Bool)

private abbrev interval := (Δ[1] : SSet.{1})

private def twoPointCone : simplicialLeftCone interval ⟶ spaces.{0} :=
  SSet.const (spaces.ofKan TwoPoints)

private theorem twoPointCone_isLimit : IsLimitDiagram twoPointCone := by
  apply (isLimitDiagram_iff_isColimitDiagram_opposite twoPointCone).2
  let : spaces.{0}.op.Quasicategory := HigherToposTheory.quasicategory_op
  have hk : HigherToposTheory.IsWeaklyContractible interval.op :=
    (isWeaklyContractible_op_iff interval).2 (isWeaklyContractible_stdSimplex ⦋1⦌)
  have h : oppositeLimitConeDiagram twoPointCone = SSet.const (opObjEquiv.symm (spaces.ofKan TwoPoints)) := by
    rfl
  rw [h]
  exact isColimitDiagram_const_of_isWeaklyContractible hk _

-- Over the interval the constant cone at the discrete two-point space
-- passes the canonical pointed restriction test.
example : HasSimplicialHomotopyInverse
    (sectionSpaceRestriction (simplicialLeftConeDiagram.app interval) pointedSpacesProjection twoPointCone) :=
  (isLimitDiagram_iff_pointedSectionRestriction twoPointCone).1 twoPointCone_isLimit

private abbrev cylinderProjection (E : SSet.{1}) := fst E (SSet.coherentIso.{1})

private theorem cylinderProjection_rlp (E : SSet.{1}) : (monomorphisms SSet.{1}).rlp (cylinderProjection E) := by
  exact (monomorphisms SSet.{1}).rlp.of_isPullback
    (IsPullback.of_isLimit_binaryFan_of_isTerminal
      (CartesianMonoidalCategory.tensorProductIsBinaryProduct E SSet.coherentIso) terminalIsTerminal).flip
    SSet.coherentIso.rlp_terminal_from

private def cylinderFibration {E B : SSet.{1}} (p : E ⟶ B) : E ⊗ SSet.coherentIso ⟶ B :=
  cylinderProjection E ≫ p

private theorem cylinderFibration_left {E B : SSet.{1}} {p : E ⟶ B} (hp : leftFibrations p) :
    leftFibrations (cylinderFibration p) := by
  apply leftFibrations.comp_mem _ _ _ hp
  rintro _ _ _ @⟨n, i, hi⟩
  exact cylinderProjection_rlp E _ (by infer_instance)

private theorem cylinderFibration_classified {E B : SSet.{1}} {p : E ⟶ B} (hp : leftFibrations p) :
    LeftFibrationCovariantZigzag (Over.mk (cylinderFibration p)) (Over.mk p) := by
  let f : Over.mk (cylinderFibration p) ⟶ Over.mk p := Over.homMk (cylinderProjection E) rfl
  exact Relation.EqvGen.rel _ _ ⟨cylinderFibration_left hp, hp, f,
    covariantHEquivalences_of_rlp_monomorphisms f (cylinderProjection_rlp E)⟩

private abbrev canonicalConeFibration := pullback.snd pointedSpacesProjection twoPointCone

-- The supplied classifier has a contractible cylinder factor. The limit
-- criterion uses its actual section restriction.
example : HasSimplicialHomotopyInverse
    (sectionSpaceRestriction (simplicialLeftConeDiagram.app interval)
      (cylinderFibration canonicalConeFibration) (𝟙 _)) := by
  have hp : leftFibrations canonicalConeFibration := leftFibrations.of_isPullback
    (IsPullback.of_hasPullback pointedSpacesProjection twoPointCone) leftFibrations_pointedSpacesProjection
  exact (isLimitDiagram_iff_classifiedSectionRestriction twoPointCone _
    (cylinderFibration_classified hp)).1 twoPointCone_isLimit

private abbrev baseDiagram := simplicialLeftConeDiagram.app interval ≫ twoPointCone
private abbrev canonicalBaseFibration := pullback.snd pointedSpacesProjection baseDiagram

-- The limit space comparison uses sections of the supplied base
-- fibration, with the contractible factor still present.
example : Nonempty (toKanHomotopyCategory.obj (liftedLimitApex twoPointCone) ≅
    toKanHomotopyCategory.obj (sectionSpace (cylinderFibration canonicalBaseFibration) (𝟙 interval))) := by
  have hp : leftFibrations canonicalBaseFibration := leftFibrations.of_isPullback
    (IsPullback.of_hasPullback pointedSpacesProjection baseDiagram) leftFibrations_pointedSpacesProjection
  exact nonempty_limitSpaceIso_sections twoPointCone twoPointCone_isLimit _ (cylinderFibration_classified hp)
