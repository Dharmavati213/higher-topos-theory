module

public import HigherToposTheory.Chapter4.DiagramSectionTransport
public import HigherToposTheory.Chapter4.ClassifiedLeftFibrationLimits
import HigherToposTheory.Chapter4.SpacesLimitExistence
import LeanFormalizations.Quasicategories.ConeApexLeftAnodyne
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence

/-!
# Natural comparison of limit spaces and sections

For each fixed indexing shape use the full subcategory of the homotopy
category of cone diagrams on the limiting cones. The actual base
restriction and apex evaluation are natural on this category. Both have
invertible components for a limiting cone, identifying the base section
functor with the pointed apex fibre functor and hence with the lifted
apex Kan spaces equipped with their transport maps.
-/

public section

open CategoryTheory Limits MonoidalClosed MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories KanHomotopyCategory
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- The homotopy-category objects represented by limiting cone diagrams in spaces. -/
@[expose]
def limitingConeDiagramProperty (K : SSet.{u + 1}) :
    ObjectProperty (((ihom (simplicialLeftCone K)).obj spaces.{u}).HomotopyCategory) :=
  fun x ↦ IsLimitDiagram ((functionSpaceVertexEquiv _ _).symm (SSet.HomotopyCategory.objEquiv x))

/-- The full subcategory of the homotopy category of cone diagrams on the limiting cones. -/
abbrev LimitingConeDiagrams (K : SSet.{u + 1}) := (limitingConeDiagramProperty K).FullSubcategory

/-- Sections of the pointed projection over the whole cone. -/
abbrev limitingConeSectionFunctor (K : SSet.{u + 1}) : LimitingConeDiagrams K ⥤ KanHomotopyCategory.{u + 1} :=
  (limitingConeDiagramProperty K).ι ⋙ diagramSectionTransport pointedSpacesProjection
    leftFibrations_pointedSpacesProjection (simplicialLeftCone K)

/-- Restrict a limiting cone diagram to its underlying diagram. -/
abbrev limitingConeBaseDiagramFunctor (K : SSet.{u + 1}) :
    LimitingConeDiagrams K ⥤ ((ihom K).obj spaces.{u}).HomotopyCategory :=
  (limitingConeDiagramProperty K).ι ⋙ SSet.mapHomotopyCategory ((pre (simplicialLeftConeDiagram.app K)).app spaces)

/-- Sections of the pointed projection over the base of the cone. -/
abbrev limitingBaseSectionFunctor (K : SSet.{u + 1}) : LimitingConeDiagrams K ⥤ KanHomotopyCategory.{u + 1} :=
  limitingConeBaseDiagramFunctor K ⋙
    diagramSectionTransport pointedSpacesProjection leftFibrations_pointedSpacesProjection K

/-- The strict pointed fibre at the vertex of a limiting cone, with its transport. -/
abbrev limitingApexFibreFunctor (K : SSet.{u + 1}) : LimitingConeDiagrams K ⥤ KanHomotopyCategory.{u + 1} :=
  (limitingConeDiagramProperty K).ι ⋙ SSet.mapHomotopyCategory (diagramEvaluation (simplicialLeftConePoint.app K) spaces) ⋙
    leftFibrationTransportFunctor pointedSpacesProjection leftFibrations_pointedSpacesProjection

private theorem diagramHomotopyObject_inverse {B S : SSet.{u}} (x : ((ihom B).obj S).HomotopyCategory) :
    diagramHomotopyObject ((functionSpaceVertexEquiv B S).symm (SSet.HomotopyCategory.objEquiv x)) = x := by
  exact (congrArg SSet.HomotopyCategory.mk ((functionSpaceVertexEquiv B S).apply_symm_apply _)).trans
    (SSet.HomotopyCategory.objEquiv.symm_apply_apply x)

/-- Restriction from a limiting cone to its base is a natural isomorphism
of transport functors in the Kan homotopy category. -/
def limitingConeBaseRestrictionIso (K : SSet.{u + 1}) :
    limitingConeSectionFunctor K ≅ limitingBaseSectionFunctor K := by
  let t : limitingConeSectionFunctor K ⟶ limitingBaseSectionFunctor K :=
    Functor.whiskerLeft (limitingConeDiagramProperty K).ι
      (diagramSectionRestriction pointedSpacesProjection leftFibrations_pointedSpacesProjection
        (simplicialLeftConeDiagram.app K))
  have ht : IsIso t := (NatTrans.isIso_iff_isIso_app t).2 (fun x ↦ by
    let q := (functionSpaceVertexEquiv _ _).symm (SSet.HomotopyCategory.objEquiv x.obj)
    have hq : IsLimitDiagram q := x.property
    have hv : diagramHomotopyObject q = x.obj := diagramHomotopyObject_inverse x.obj
    let i := simplicialLeftConeDiagram.app K
    let p := pointedSpacesProjection.{u}
    let hp := leftFibrations_pointedSpacesProjection.{u}
    change IsIso ((diagramSectionRestriction p hp i).app x.obj)
    rw [← hv]
    have hc := diagramSectionRestriction_app p hp i q
    have h := (isLimitDiagram_iff_pointedSectionRestriction q).1 hq
    have he : IsIso ((diagramSectionRestriction p hp i).app (diagramHomotopyObject q) ≫
        (diagramSectionRestrictionTargetIso p hp i q).hom) :=
      hc ▸ (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 h
    exact IsIso.of_isIso_comp_right _ (diagramSectionRestrictionTargetIso p hp i q).hom)
  exact asIso t

/-- Evaluation at the apex is a natural isomorphism from cone sections to
strict pointed apex fibres. -/
def limitingConeApexEvaluationIso (K : SSet.{u + 1}) :
    limitingConeSectionFunctor K ≅ limitingApexFibreFunctor K := by
  let t : limitingConeSectionFunctor K ⟶ limitingApexFibreFunctor K :=
    Functor.whiskerLeft (limitingConeDiagramProperty K).ι
      (diagramSectionEvaluation pointedSpacesProjection leftFibrations_pointedSpacesProjection
        (simplicialLeftConePoint.app K))
  have ht : IsIso t := (NatTrans.isIso_iff_isIso_app t).2 (fun x ↦ by
    let q := (functionSpaceVertexEquiv _ _).symm (SSet.HomotopyCategory.objEquiv x.obj)
    have hv : diagramHomotopyObject q = x.obj := diagramHomotopyObject_inverse x.obj
    let a : (Δ[0] : SSet.{u + 1}) ⟶ simplicialLeftCone K := simplicialLeftConePoint.app K
    let p := pointedSpacesProjection.{u}
    let hp := leftFibrations_pointedSpacesProjection.{u}
    change IsIso ((diagramSectionEvaluation p hp a).app x.obj)
    rw [← hv]
    have hc := diagramSectionEvaluation_app p hp a q
    have ha : leftAnodyneExtensions a := leftAnodyneExtensions_simplicialJoinInl_point K
    have h := rlp_monomorphisms_pointSectionEvaluation_of_leftAnodyne p hp q a ha
    have he : IsIso ((diagramSectionEvaluation p hp a).app (diagramHomotopyObject q) ≫
        (diagramSectionEvaluationTargetIso p hp a q).hom) :=
      hc ▸ (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2
        (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ h)
    exact IsIso.of_isIso_comp_right _ (diagramSectionEvaluationTargetIso p hp a q).hom)
  exact asIso t

/-- The natural isomorphism from sections over the base of a limiting cone
to its actual pointed apex fibre. -/
def limitingBaseSectionsApexIso (K : SSet.{u + 1}) :
    limitingBaseSectionFunctor K ≅ limitingApexFibreFunctor K :=
  (limitingConeBaseRestrictionIso K).symm ≪≫ limitingConeApexEvaluationIso K

private abbrev spacesFibreTransport :=
  leftFibrationTransportFunctor pointedSpacesProjection.{u} leftFibrations_pointedSpacesProjection

private def liftedVertexSpace (x : spaces.{u}.HomotopyCategory) : KanHomotopyCategory.{u + 1} := by
  let X := spaces.vertexEquiv (SSet.HomotopyCategory.objEquiv x)
  let : X.obj.KanComplex := X.property
  exact ⟨(SSet.uliftFunctor.{u + 1, u}).obj X.obj, inferInstance⟩

private def spaceFibreIsoLift (x : spaces.{u}.HomotopyCategory) :
    spacesFibreTransport.obj x ≅ liftedVertexSpace x := by
  let y := SSet.HomotopyCategory.objEquiv x
  let Y := spaces.vertexEquiv y
  let v := SSet.yonedaEquiv.symm y
  let p := pointedSpacesProjection.{u}
  have hv : (SSet.const (spaces.ofKan Y) : Δ[0] ⟶ spaces.{u}) = v := by
    rw [spaces.ofKan_vertexEquiv]
    exact (SSet.yonedaEquiv_symm_zero y).symm
  let e : pointedSpaceFiber (spaces.ofKan Y) ≅ pullback p v :=
    pullbackSymmetry _ _ ≪≫ eqToIso (congrArg (fun a : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u} ↦ pullback p a) hv)
  let P : KanHomotopyCategory.{u + 1} := ⟨pointedSpaceFiber (spaces.ofKan Y), pointedSpaceFiber_kan _⟩
  let g : liftedVertexSpace x ⟶ P := classOf (liftedSpaceToPointedFiber Y)
  have : IsIso g :=
    (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 (liftedSpaceToPointedFiber_inverse Y)
  exact (kanClassIso (X := P) (Y := spacesFibreTransport.obj x) e).symm ≪≫ (asIso g).symm

/-- Spaces equipped with pointed fibre transport, with each object
represented by its universe-lifted Kan complex. -/
def liftedSpacesTransport : spaces.{u}.HomotopyCategory ⥤ KanHomotopyCategory.{u + 1} :=
  spacesFibreTransport.copyObj liftedVertexSpace spaceFibreIsoLift

/-- The object of the transport functor is the lifted Kan complex of the given space. -/
theorem liftedSpacesTransport_obj (x : spaces.{u}.HomotopyCategory) :
    ((liftedSpacesTransport.obj x).obj : SSet.{u + 1}) =
      (SSet.uliftFunctor.{u + 1, u}).obj (spaces.vertexEquiv (SSet.HomotopyCategory.objEquiv x)).obj := by
  unfold liftedSpacesTransport Functor.copyObj liftedVertexSpace
  rfl

/-- The lifted spaces at the apex of limiting cones, with maps induced by
transport along the evaluated cone maps. -/
abbrev limitingApexSpaceFunctor (K : SSet.{u + 1}) : LimitingConeDiagrams K ⥤ KanHomotopyCategory.{u + 1} :=
  (limitingConeDiagramProperty K).ι ⋙
    SSet.mapHomotopyCategory (diagramEvaluation (simplicialLeftConePoint.app K) spaces) ⋙ liftedSpacesTransport

/-- At a limiting cone this functor gives the actual lifted space at its vertex. -/
theorem limitingApexSpaceFunctor_obj {K : SSet.{u + 1}} (x : LimitingConeDiagrams K) :
    ((limitingApexSpaceFunctor K).obj x).obj =
      liftedLimitApex ((functionSpaceVertexEquiv _ _).symm (SSet.HomotopyCategory.objEquiv x.obj)) := by
  let q := (functionSpaceVertexEquiv _ _).symm (SSet.HomotopyCategory.objEquiv x.obj)
  have hv : diagramHomotopyObject q = x.obj := diagramHomotopyObject_inverse x.obj
  let a := simplicialLeftConePoint.app K
  change (liftedSpacesTransport.obj ((SSet.mapHomotopyCategory (diagramEvaluation a spaces.{u})).obj x.obj)).obj =
    liftedLimitApex q
  rw [← hv, liftedSpacesTransport_obj]
  have h := congrArg SSet.yonedaEquiv (diagramEvaluation_vertex a q)
  rw [Equiv.apply_symm_apply] at h
  change (SSet.uliftFunctor.{u + 1, u}).obj
    (spaces.vertexEquiv ((diagramEvaluation a spaces.{u}).app _ (functionSpaceVertexEquiv _ _ q))).obj = _
  rw [h]

/-- The limit-space comparison is natural on the homotopy category of
limiting cone diagrams, with the lifted Kan model at each apex. -/
def limitingBaseSectionsSpaceIso (K : SSet.{u + 1}) :
    limitingBaseSectionFunctor K ≅ limitingApexSpaceFunctor K :=
  limitingBaseSectionsApexIso K ≪≫ Functor.isoWhiskerLeft
    ((limitingConeDiagramProperty K).ι ⋙ SSet.mapHomotopyCategory
      (diagramEvaluation (simplicialLeftConePoint.app K) spaces))
    (spacesFibreTransport.isoCopyObj liftedVertexSpace spaceFibreIsoLift)

/-- The apex transport associated to a map of limiting cones depends only
on its underlying map of diagrams in the homotopy category. -/
theorem limitingApexSpaceFunctor_map_eq_of_base_eq {K : SSet.{u + 1}} {x y : LimitingConeDiagrams K}
    {f g : x ⟶ y} (h : (limitingConeBaseDiagramFunctor K).map f = (limitingConeBaseDiagramFunctor K).map g) :
    (limitingApexSpaceFunctor K).map f = (limitingApexSpaceFunctor K).map g := by
  let e := limitingBaseSectionsSpaceIso K
  apply (cancel_epi (e.hom.app x)).1
  rw [← e.hom.naturality f, ← e.hom.naturality g]
  have h' : (limitingBaseSectionFunctor K).map f = (limitingBaseSectionFunctor K).map g :=
    congrArg ((diagramSectionTransport pointedSpacesProjection leftFibrations_pointedSpacesProjection K).map) h
  rw [h']

/-- Every small diagram is the base of a limiting cone, as an actual object
of the homotopy category of diagrams. -/
theorem exists_limitingConeBaseDiagram {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (b : K ⟶ spaces.{u}) :
    ∃ x : LimitingConeDiagrams K, (limitingConeBaseDiagramFunctor K).obj x = diagramHomotopyObject b := by
  obtain ⟨q, h, _, hq⟩ := exists_limitDiagram_spaces b
  have hq' : limitingConeDiagramProperty K (diagramHomotopyObject q) :=
    ((functionSpaceVertexEquiv (simplicialLeftCone K) spaces.{u}).symm_apply_apply q).symm ▸ hq
  refine ⟨⟨diagramHomotopyObject q, hq'⟩, ?_⟩
  change SSet.HomotopyCategory.mk (((pre (simplicialLeftConeDiagram.app K)).app spaces.{u}).app _
    (functionSpaceVertexEquiv _ _ q)) = _
  rw [functionSpaceVertexEquiv_pre, h]
  rfl

end

end HigherToposTheory
