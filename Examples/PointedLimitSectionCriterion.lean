module

import HigherToposTheory.Chapter4.ClassifiedLeftFibrationLimits
import HigherToposTheory.Chapter4.LimitDiagramNaturality
import HigherToposTheory.Chapter3.CoherentPointedSpacesClassifier
import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter4.CofinalKanComplex
import HigherToposTheory.Chapter4.Idempotents

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open CartesianMonoidalCategory (fst snd whiskerLeft_snd)
open HigherToposTheory LeanFormalizations.Quasicategories KanHomotopyCategory
open scoped Simplicial

noncomputable section

private abbrev TwoPoints := KanCat.of ((SimplicialObject.const (Type 0)).obj Bool)

private abbrev interval := (Δ[1] : SSet.{1})

private def twoPointCone : simplicialLeftCone interval ⟶ spaces.{0} :=
  SSet.const (spaces.ofKan TwoPoints)

private theorem constantIntervalCone_isLimit (x : spaces.{0} _⦋0⦌) :
    IsLimitDiagram (SSet.const x : simplicialLeftCone interval ⟶ spaces.{0}) := by
  apply (isLimitDiagram_iff_isColimitDiagram_opposite _).2
  let : spaces.{0}.op.Quasicategory := HigherToposTheory.quasicategory_op
  have hk : HigherToposTheory.IsWeaklyContractible interval.op :=
    (isWeaklyContractible_op_iff interval).2 (isWeaklyContractible_stdSimplex ⦋1⦌)
  have h : oppositeLimitConeDiagram (SSet.const x : simplicialLeftCone interval ⟶ spaces.{0}) =
      SSet.const (opObjEquiv.symm x) := rfl
  rw [h]
  exact isColimitDiagram_const_of_isWeaklyContractible hk _

private theorem twoPointCone_isLimit : IsLimitDiagram twoPointCone :=
  constantIntervalCone_isLimit (spaces.ofKan TwoPoints)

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

private def twoPointLimit : LimitingConeDiagrams interval := by
  refine ⟨diagramHomotopyObject twoPointCone, ?_⟩
  exact ((functionSpaceVertexEquiv (simplicialLeftCone interval) spaces.{0}).symm_apply_apply twoPointCone).symm ▸
    twoPointCone_isLimit

-- On the actual interval cone the natural comparison evaluates to the
-- original discrete two-point Kan complex, lifted to the nerve universe.
example : ((limitingApexSpaceFunctor interval).obj twoPointLimit).obj =
    (SSet.uliftFunctor.{1, 0}).obj TwoPoints.obj := by
  rw [limitingApexSpaceFunctor_obj]
  change liftedLimitApex ((functionSpaceVertexEquiv (simplicialLeftCone interval) spaces.{0}).symm
    (functionSpaceVertexEquiv (simplicialLeftCone interval) spaces.{0} twoPointCone)) = _
  rw [Equiv.symm_apply_apply, twoPointCone, liftedLimitApex, SSet.comp_const, SSet.yonedaEquiv_const,
    spaces.vertexEquiv_ofKan]

-- The component of diagram restriction is the actual map on sections in
-- this example with a nonterminal apex.
example :
    (diagramSectionRestriction pointedSpacesProjection leftFibrations_pointedSpacesProjection
        (simplicialLeftConeDiagram.app interval)).app (diagramHomotopyObject twoPointCone) ≫
      (diagramSectionRestrictionTargetIso pointedSpacesProjection leftFibrations_pointedSpacesProjection
        (simplicialLeftConeDiagram.app interval) twoPointCone).hom =
    classOf (X := (limitingConeSectionFunctor interval).obj twoPointLimit)
      (Y := diagramSectionKanObject pointedSpacesProjection leftFibrations_pointedSpacesProjection
        (simplicialLeftConeDiagram.app interval ≫ twoPointCone))
      (sectionSpaceRestriction (simplicialLeftConeDiagram.app interval) pointedSpacesProjection twoPointCone) :=
  diagramSectionRestriction_app _ _ _ _

private def constantIntervalLimit (x : spaces.{0} _⦋0⦌) : LimitingConeDiagrams interval := by
  let q : simplicialLeftCone interval ⟶ spaces.{0} := SSet.const x
  refine ⟨diagramHomotopyObject q, ?_⟩
  exact ((functionSpaceVertexEquiv (simplicialLeftCone interval) spaces.{0}).symm_apply_apply q).symm ▸
    constantIntervalCone_isLimit x

private def collapse : TwoPoints ⟶ onePointSpace.{0} := ObjectProperty.homMk (SSet.const PUnit.unit)

private def collapseEdge : Edge (spaces.ofKan TwoPoints) (spaces.ofKan onePointSpace.{0}) :=
  Edge.mk (ordinaryChainSimplex (ComposableArrows.mk₁ collapse))
    (spaces.vertexEquiv.injective (by rfl)) (spaces.vertexEquiv.injective (by rfl))

private abbrev oppositeCollapse : interval.op ⟶ spaces.{0}.op :=
  SSet.opFunctor.map (SSet.yonedaEquiv.symm collapseEdge.edge)

private abbrev markedCollapsePullback : MarkedSSetOver interval.op :=
  (MarkedSSet.sharpOver interval.op).obj
    (Over.mk (pullback.snd (SSet.opFunctor.map pointedSpacesProjection) oppositeCollapse))

-- Marked unstraightening over the reversal of the collapse from two points to one.
example : MarkedSSet.IsCartesianFibrant markedCollapsePullback :=
  coherentPointedMarkedUnstraightening_isCartesianFibrant oppositeCollapse

example (X : MarkedSSetOver interval.op) :
    ((coherentMarkedStraighteningFunctor (coherentOppositeSpacesLabel oppositeCollapse)).obj X ⟶
      MarkedSimplicialPresheafDiagram.sharp.obj
        (coherentRepresentableDiagram coherentOppositeSpacesPoint.{0})) ≃
      (X ⟶ markedCollapsePullback) :=
  coherentPointedMarkedUnstraighteningHomEquiv oppositeCollapse X

private abbrev coneShape := simplicialLeftCone interval
private abbrev constantCones : spaces.{0} ⟶ (ihom coneShape).obj spaces.{0} :=
  curry (snd coneShape spaces)

private theorem constantDiagrams_vertex (B : SSet.{1}) (x : spaces.{0} _⦋0⦌) :
    (curry (snd B spaces.{0})).app (op ⦋0⦌) x = functionSpaceVertexEquiv B spaces.{0} (SSet.const x) := by
  apply SSet.yonedaEquiv.symm.injective
  rw [← yonedaSimplexMap]
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_curry, whiskerLeft_snd, SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  have h := uncurry_functionSpaceDiagramPoint (SSet.const x : B ⟶ spaces.{0}) (Δ[0] : SSet.{1})
  rw [show (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{1}) ⟶ Δ[0]) = 𝟙 _ from
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp, SSet.comp_const] at h
  exact h.symm

private abbrev collapseConeSource := constantIntervalLimit (spaces.ofKan TwoPoints)
private abbrev collapseConeTarget := constantIntervalLimit (spaces.ofKan onePointSpace.{0})

private def collapseConeMap : collapseConeSource ⟶ collapseConeTarget := by
  let e := collapseEdge.map constantCones
  have f := SSet.HomotopyCategory.homMk e
  exact ObjectProperty.homMk
    (eqToHom (congrArg SSet.HomotopyCategory.mk (constantDiagrams_vertex coneShape (spaces.ofKan TwoPoints))).symm ≫ f ≫
      eqToHom (congrArg SSet.HomotopyCategory.mk (constantDiagrams_vertex coneShape (spaces.ofKan onePointSpace.{0}))))

-- Naturality also applies when the apex varies along the collapse from a
-- discrete two-point space to the one-point space.
example : (limitingBaseSectionFunctor interval).map collapseConeMap ≫
    (limitingBaseSectionsSpaceIso interval).hom.app collapseConeTarget =
      (limitingBaseSectionsSpaceIso interval).hom.app collapseConeSource ≫
        (limitingApexSpaceFunctor interval).map collapseConeMap :=
  (limitingBaseSectionsSpaceIso interval).hom.naturality collapseConeMap

private def collapseDiagramHom :
    diagramHomotopyObject (SSet.const (spaces.ofKan TwoPoints) : interval ⟶ spaces.{0}) ⟶
      diagramHomotopyObject (SSet.const (spaces.ofKan onePointSpace) : interval ⟶ spaces.{0}) :=
  eqToHom (congrArg SSet.HomotopyCategory.mk (constantDiagrams_vertex interval (spaces.ofKan TwoPoints))).symm ≫
    SSet.HomotopyCategory.homMk (collapseEdge.map (curry (snd interval spaces))) ≫
      eqToHom (congrArg SSet.HomotopyCategory.mk (constantDiagrams_vertex interval (spaces.ofKan onePointSpace)))

private theorem constantIntervalLimit_base (x : spaces.{0} _⦋0⦌) :
    (limitingConeBaseDiagramFunctor interval).obj (constantIntervalLimit x) =
      diagramHomotopyObject (SSet.const x : interval ⟶ spaces.{0}) := by
  change (SSet.mapHomotopyCategory ((pre (simplicialLeftConeDiagram.app interval)).app spaces)).obj
    (diagramHomotopyObject (SSet.const x : simplicialLeftCone interval ⟶ spaces)) = _
  rw [diagramHomotopyObject_restriction, SSet.comp_const]
  rfl

-- Start with the nonidentity collapse on the base diagrams. The full
-- restriction functor lifts that morphism between the specified limits.
example : ∃ k : collapseConeSource ⟶ collapseConeTarget,
    (limitingConeBaseDiagramFunctor interval).map k =
      eqToHom (constantIntervalLimit_base (spaces.ofKan TwoPoints)) ≫ collapseDiagramHom ≫
        eqToHom (constantIntervalLimit_base (spaces.ofKan onePointSpace)).symm :=
  (limitingConeBaseDiagramFunctor interval).map_surjective _

private instance : FunctorToTypes.Small.{0} interval := fun d ↦
  Small.mk' (((uliftStdIso.{0, 1} ⦋1⦌).app d).symm.toEquiv.trans Equiv.ulift)

-- The descended functor sends this same diagram morphism to the apex
-- map of a lift between the chosen limits.
example :
    ∃ k : chosenLimitingCone (diagramHomotopyObject (SSet.const (spaces.ofKan TwoPoints) : interval ⟶ spaces.{0})) ⟶
        chosenLimitingCone (diagramHomotopyObject (SSet.const (spaces.ofKan onePointSpace) : interval ⟶ spaces.{0})),
      (liftedLimitFunctor interval).map collapseDiagramHom = (limitingApexSpaceFunctor interval).map k := by
  obtain ⟨k, hk⟩ := exists_chosenConeMap collapseDiagramHom
  exact ⟨k, liftedLimitFunctor_map_of_lift collapseDiagramHom k hk⟩

private def boundaryCollapse : (∂Δ[2] : SSet.{1}) ⟶ spaces.{0} :=
  (SSet.boundary 2).ι ≫ SSet.stdSimplex.σ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm collapseEdge.edge

-- The diagram on the boundary of a triangle uses a genuine collapse edge.
-- Its comparison uses that simplicial shape as the original base.
example : coherentPointedLeftUnstraightening boundaryCollapse ≅
    Over.mk (pullback.snd pointedSpacesProjection boundaryCollapse) :=
  coherentPointedLeftUnstraighteningIso boundaryCollapse

example : HasSimplicialHomotopyInverse
    (sectionSpaceRestriction (simplicialLeftConeDiagram.app interval)
      (coherentPointedLeftUnstraightening twoPointCone).hom (𝟙 _)) :=
  (isLimitDiagram_iff_coherentClassifiedSectionRestriction twoPointCone _ (Relation.EqvGen.refl _)).1
    twoPointCone_isLimit
