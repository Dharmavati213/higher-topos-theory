module

import HigherToposTheory.Chapter4.NativeLimitSpaceSections
import HigherToposTheory.Chapter3.SmallLeftFibrationClassification
import LeanFormalizations.Quasicategories.HomotopyGroupoidCriterion

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory LeanFormalizations.Quasicategories
open scoped Simplicial

noncomputable section

private abbrev TwoPoints := KanCat.of ((SimplicialObject.const (Type 0)).obj Bool)
private abbrev interval := (Δ[1] : SSet.{0})
private abbrev projection : interval ⨯ TwoPoints.obj ⟶ interval := prod.fst

private theorem projection_left : leftFibrations projection :=
  leftFibrations.of_isPullback (IsPullback.of_hasBinaryProduct' interval TwoPoints.obj).flip
    ((leftFibrations_terminal_iff_kanComplex _).2 TwoPoints.property)

-- The original projection has two sections, the constant true and false families.
private def sectionVertex (b : Bool) : (Δ[0] : SSet.{0}) ⟶ sectionSpace projection (𝟙 interval) :=
  (sectionSpaceHomEquiv projection (𝟙 interval) Δ[0]).symm
    ⟨prod.lift (CartesianMonoidalCategory.fst interval Δ[0]) (SSet.const b), by simp [projection]⟩

example : sectionVertex false ≠ sectionVertex true := by
  intro h
  have h' := congrArg (fun s ↦ (sectionSpaceHomEquiv projection (𝟙 interval) Δ[0] s).val ≫
    (prod.snd : interval ⨯ TwoPoints.obj ⟶ TwoPoints.obj)) h
  have hc : (SSet.const false : interval ⊗ Δ[0] ⟶ TwoPoints.obj) = SSet.const true := by
    simpa [sectionVertex] using h'
  let z : (interval ⊗ (Δ[0] : SSet.{0})) _⦋0⦌ :=
    ⟨stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0⟩
  exact Bool.false_ne_true (congrArg (fun f ↦ f.app _ z) hc)

example :
    ∃ q : simplicialLeftCone ((SSet.uliftFunctor.{1,0}).obj interval) ⟶ spaces.{0},
      simplicialLeftConeDiagram.app _ ≫ q = smallLeftFibrationDiagram projection ∧ IsLimitDiagram q ∧
        Nonempty (limitConeApexKan q ≅ diagramSectionKanObject projection projection_left (𝟙 interval)) :=
  exists_nativeLimitSpaceSectionsIso projection projection_left (smallLeftFibrationDiagram projection)
    (smallLeftFibration_classification projection projection_left)

private abbrev J := (Δ[1] : SSet.{1})
private instance : FunctorToTypes.Small.{0} J := fun d ↦
  Small.mk' (((uliftStdIso.{0,1} ⦋1⦌).app d).symm.toEquiv.trans Equiv.ulift)

private def collapse : TwoPoints ⟶ onePointSpace.{0} :=
  ObjectProperty.homMk (SSet.const PUnit.unit)

private def collapseEdge : Edge (spaces.ofKan TwoPoints) (spaces.ofKan onePointSpace.{0}) :=
  Edge.mk (ordinaryChainSimplex (ComposableArrows.mk₁ collapse))
    (spaces.vertexEquiv.injective (by rfl)) (spaces.vertexEquiv.injective (by rfl))

private abbrev constantDiagram : spaces.{0} ⟶ (ihom J).obj spaces.{0} :=
  curry (CartesianMonoidalCategory.snd J spaces)

private def collapseMap :
    SSet.HomotopyCategory.mk (constantDiagram.app _ (spaces.ofKan TwoPoints)) ⟶
      SSet.HomotopyCategory.mk (constantDiagram.app _ (spaces.ofKan onePointSpace.{0})) :=
  SSet.HomotopyCategory.homMk (collapseEdge.map constantDiagram)

-- Compare the map of native section models with the apex map for the collapse.
example :
    kanHomotopyUniverseLift.{0,1}.map ((nativeSpaceLimitFunctor J).map collapseMap) ≫
        (nativeSpaceLimitFunctorIso J).hom.app _ =
      (nativeSpaceLimitFunctorIso J).hom.app _ ≫ (liftedLimitFunctor J).map collapseMap :=
  (nativeSpaceLimitFunctorIso J).hom.naturality collapseMap
