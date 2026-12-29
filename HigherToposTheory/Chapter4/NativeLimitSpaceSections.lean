module

public import HigherToposTheory.Chapter4.LimitDiagramNaturality
import HigherToposTheory.Chapter2.LeftFibrationTransport
import all HigherToposTheory.Chapter4.DiagramSectionTransport
import HigherToposTheory.Chapter4.LeftFibrationSectionEquivalences
import all HigherToposTheory.Chapter4.PointedMappingFiberComparison
import all HigherToposTheory.Chapter4.GeometricUniverseLift
import HigherToposTheory.Chapter4.SpacesLimitExistence
import all LeanFormalizations.Quasicategories.KanReplacement
import LeanFormalizations.Quasicategories.CofinalComposition
import Mathlib.CategoryTheory.Limits.Preserves.Ulift

/-!
# Limits of spaces as sections of the original left fibration

[HTT Corollary 3.3.3.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=234)
(April 2017, printed p. 216). The section space is the strict fiber of
the original exponential projection at the identity diagram.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open KanHomotopyCategory
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

private abbrev liftSSet : SSet.{u} ⥤ SSet.{max u v} := SSet.uliftFunctor.{v,u}

private theorem liftExp_post {B X Y : SSet.{u}} (p : X ⟶ Y) :
    liftSSet.{u,v}.map ((ihom B).map p) ≫ simplicialULiftExpComparison.{u,v} B Y =
      simplicialULiftExpComparison.{u,v} B X ≫ (ihom (liftSSet.obj B)).map (liftSSet.map p) := by
  apply uncurry_injective
  rw [uncurry_map_simplicialULiftExpComparison, uncurry_natural_right,
    simplicialULiftExpComparison, uncurry_curry, Category.assoc, ← Functor.map_comp]
  congr 2

private theorem liftExp_point {B Y : SSet.{u}} (g : B ⟶ Y) :
    liftSSet.{u,v}.map (functionSpaceDiagramPoint g) ≫ simplicialULiftExpComparison.{u,v} B Y =
      (uliftStdIso.{u,v} ⦋0⦌).hom ≫ functionSpaceDiagramPoint (liftSSet.map g) := by
  have uncurryPoint {D T : SSet.{max u v}} (b : D ⟶ T) :
      uncurry (functionSpaceDiagramPoint b) = CartesianMonoidalCategory.fst D (Δ[0]) ≫ b := by
    simpa only [show (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{max u v}) ⟶ Δ[0]) =
      𝟙 _ from stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp]
      using uncurry_functionSpaceDiagramPoint b (Δ[0])
  have h : uncurry (functionSpaceDiagramPoint g) = CartesianMonoidalCategory.fst B (Δ[0]) ≫ g := by
    simpa only [show (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) =
      𝟙 _ from stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp]
      using uncurry_functionSpaceDiagramPoint g (Δ[0])
  apply uncurry_injective
  rw [uncurry_map_simplicialULiftExpComparison, uncurry_natural_left, uncurryPoint, h,
    Functor.map_comp, Functor.Monoidal.μ_fst_assoc, CartesianMonoidalCategory.whiskerLeft_fst_assoc]

private theorem liftSectionPullback {B X Y : SSet.{u}} (p : X ⟶ Y) (g : B ⟶ Y) :
    IsPullback
      (liftSSet.{u,v}.map (pullback.fst ((ihom B).map p) (functionSpaceDiagramPoint g)) ≫
        simplicialULiftExpComparison.{u,v} B X)
      (liftSSet.{u,v}.map (pullback.snd ((ihom B).map p) (functionSpaceDiagramPoint g)) ≫
        (uliftStdIso.{u,v} ⦋0⦌).hom)
      ((ihom (liftSSet.obj B)).map (liftSSet.map p))
      (functionSpaceDiagramPoint (liftSSet.map g)) := by
  have := isIso_simplicialULiftExpComparison.{u,v} B X
  have := isIso_simplicialULiftExpComparison.{u,v} B Y
  let : PreservesLimitsOfSize.{0,0} liftSSet.{u,v} := by
    unfold liftSSet SSet.uliftFunctor
    infer_instance
  exact ((IsPullback.of_hasPullback ((ihom B).map p) (functionSpaceDiagramPoint g)).map liftSSet).of_iso
    (Iso.refl _) (asIso (simplicialULiftExpComparison B X)) (uliftStdIso ⦋0⦌)
    (asIso (simplicialULiftExpComparison B Y)) (by simp) (by simp) (liftExp_post p) (liftExp_point g)

/-- Lifting the actual section space preserves the fiber over the indicated diagram. -/
def uliftClassifiedSectionIso {B X Y : SSet.{u}} (p : X ⟶ Y) (g : B ⟶ Y) :
    (SSet.uliftFunctor.{v,u}).obj (sectionSpace p g) ≅
      sectionSpace (SSet.uliftFunctor.{v,u}.map p) (SSet.uliftFunctor.{v,u}.map g) :=
  (liftSectionPullback.{u,v} p g).isoPullback

/-- The native section comparison commutes with postcomposition by a map
of the original fibrations over the base. -/
theorem uliftClassifiedSectionIso_postcompose {B X X' Y : SSet.{u}}
    (p : X ⟶ Y) (q : X' ⟶ Y) (f : X ⟶ X') (hf : f ≫ q = p) (g : B ⟶ Y) :
    (SSet.uliftFunctor.{v,u}).map (sectionSpacePostcompose p q f hf g) ≫
        (uliftClassifiedSectionIso.{u,v} q g).hom =
      (uliftClassifiedSectionIso.{u,v} p g).hom ≫
        sectionSpacePostcompose (SSet.uliftFunctor.{v,u}.map p) (SSet.uliftFunctor.{v,u}.map q)
          (SSet.uliftFunctor.{v,u}.map f) (by rw [← Functor.map_comp, hf]) (SSet.uliftFunctor.{v,u}.map g) := by
  apply pullback.hom_ext
  · simp only [uliftClassifiedSectionIso, Category.assoc, IsPullback.isoPullback_hom_fst,
      sectionSpacePostcompose, pullback.lift_fst]
    rw [← Functor.map_comp_assoc, pullback.lift_fst, Functor.map_comp, Category.assoc, liftExp_post]
    exact ((liftSectionPullback.{u,v} p g).isoPullback_hom_fst_assoc
      ((ihom (liftSSet.{u,v}.obj B)).map (liftSSet.{u,v}.map f))).symm
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The degreewise universe lift on Kan homotopy classes. -/
def kanHomotopyUniverseLift : KanHomotopyCategory.{u} ⥤ KanHomotopyCategory.{max u v} where
  obj X := ⟨liftSSet.{u,v}.obj X.obj, (kanComplex_ulift_iff _).2 X.isKan⟩
  map := Quot.map (liftSSet.{u,v}.map) (fun f g h ↦ (homotopy_ulift_iff f g).2 h)
  map_id X := congrArg classOf (liftSSet.{u,v}.map_id X.obj)
  map_comp f g := by
    induction f using Quot.inductionOn with
    | _ f =>
      induction g using Quot.inductionOn with
      | _ g => exact congrArg classOf (liftSSet.{u,v}.map_comp f g)

/-- Every class between lifts comes from a unique class of original maps. -/
def kanHomotopyUniverseLiftFullyFaithful : (kanHomotopyUniverseLift.{u,v}).FullyFaithful :=
  by
    letI : (kanHomotopyUniverseLift.{u,v}).Faithful := ⟨by
      intro X Y f g h
      induction f using Quot.inductionOn with
      | _ f =>
        induction g using Quot.inductionOn with
        | _ g =>
          let F := kanHomotopyUniverseLift.{u,v}
          change classOf (X := F.obj X) (Y := F.obj Y) (liftSSet.map f) =
            classOf (X := F.obj X) (Y := F.obj Y) (liftSSet.map g) at h
          exact (classOf_eq_iff_homotopy f g).2
            ((homotopy_ulift_iff f g).1 ((classOf_eq_iff_homotopy _ _).1 h))⟩
    letI : (kanHomotopyUniverseLift.{u,v}).Full := ⟨by
      intro X Y f
      obtain ⟨g, rfl⟩ := Quot.mk_surjective f
      exact ⟨classOf (fullyFaithfulSSetULift.preimage g),
        congrArg classOf (fullyFaithfulSSetULift.map_preimage g)⟩⟩
    exact Functor.FullyFaithful.ofFullyFaithful _

private abbrev ambientLift : KanHomotopyCategory.{u} ⥤ KanHomotopyCategory.{u+1} :=
  kanHomotopyUniverseLift.{u,u+1}

private abbrev liftedShape (K : SSet.{u}) := liftSSet.{u,u+1}.obj K

private theorem leftFibrations_liftClassifiedProjection {K E : SSet.{u}}
    {p : E ⟶ K} (hp : leftFibrations p) : leftFibrations (liftSSet.{u,v}.map p) := by
  apply (leftFibrations_iff_op_rightFibrations _).2
  change rightFibrations (liftSSet.{u,v}.map (SSet.opFunctor.map p))
  exact rightFibrations_ulift ((leftFibrations_iff_op_rightFibrations p).1 hp)

/-- The Kan space at the literal vertex of a cone of spaces. -/
abbrev limitConeApexKan {J : SSet.{u+1}} (q : simplicialLeftCone J ⟶ spaces.{u}) :
    KanHomotopyCategory.{u} :=
  let X := spaces.vertexEquiv (SSet.yonedaEquiv (simplicialLeftConePoint.app J ≫ q))
  ⟨X.obj, X.property⟩

private def liftedOriginalSectionsIso {K E : SSet.{u}} (p : E ⟶ K) (hp : leftFibrations p) :
    ambientLift.obj (diagramSectionKanObject p hp (𝟙 K)) ≅
      diagramSectionKanObject (liftSSet.{u,u+1}.map p) (leftFibrations_liftClassifiedProjection.{u,u+1} hp)
        (𝟙 (liftedShape K)) :=
  kanClassIso (uliftClassifiedSectionIso.{u,u+1} p (𝟙 K) ≪≫
    eqToIso (congrArg (sectionSpace (liftSSet.map p)) (liftSSet.map_id K)))

/-- The comparison for a specified limiting cone, in the working universe of the
original section space and the Kan complex at the apex. -/
theorem nonempty_nativeLimitSpaceSectionsIso {K E : SSet.{u}} (p : E ⟶ K)
    (hp : leftFibrations p) (q : simplicialLeftCone ((SSet.uliftFunctor.{u+1,u}).obj K) ⟶ spaces.{u})
    (hq : IsLimitDiagram q)
    (classified : LeftFibrationCovariantZigzag (Over.mk (SSet.uliftFunctor.{u+1,u}.map p))
      (Over.mk (pullback.snd pointedSpacesProjection (simplicialLeftConeDiagram.app _ ≫ q)))) :
    Nonempty (limitConeApexKan q ≅ diagramSectionKanObject p hp (𝟙 K)) := by
  obtain ⟨e⟩ := nonempty_limitSpaceIso_sections q hq (liftSSet.{u,u+1}.map p) classified
  exact ⟨kanHomotopyUniverseLiftFullyFaithful.{u,u+1}.preimageIso
    (kanClassUnitIso (ambientLift.obj (limitConeApexKan q)) ≪≫ e ≪≫
      (kanClassUnitIso (diagramSectionKanObject (liftSSet.{u,u+1}.map p)
        (leftFibrations_liftClassifiedProjection.{u,u+1} hp) (𝟙 (liftedShape K)))).symm ≪≫
      (liftedOriginalSectionsIso p hp).symm)⟩

/-- HTT Corollary 3.3.3.4 on the original left fibration over an arbitrary
simplicial set in the working universe. -/
theorem exists_nativeLimitSpaceSectionsIso {K E : SSet.{u}} (p : E ⟶ K)
    (hp : leftFibrations p) (b : (SSet.uliftFunctor.{u+1,u}).obj K ⟶ spaces.{u})
    (classified : LeftFibrationCovariantZigzag (Over.mk (SSet.uliftFunctor.{u+1,u}.map p))
      (Over.mk (pullback.snd pointedSpacesProjection b))) :
    ∃ q : simplicialLeftCone ((SSet.uliftFunctor.{u+1,u}).obj K) ⟶ spaces.{u},
      simplicialLeftConeDiagram.app _ ≫ q = b ∧ IsLimitDiagram q ∧
        Nonempty (limitConeApexKan q ≅ diagramSectionKanObject p hp (𝟙 K)) := by
  let : FunctorToTypes.Small.{u} (liftedShape K) := fun d ↦
    Small.mk' (Equiv.ulift : ULift.{u+1} (K.obj d) ≃ K.obj d)
  obtain ⟨q, h, _, hq⟩ := exists_limitDiagram_spaces b
  exact ⟨q, h, hq, nonempty_nativeLimitSpaceSectionsIso p hp q hq (h.symm ▸ classified)⟩

/-- The same comparison for a larger working universe. The classifying
diagram is on the lift of the original shape into the universe of the spaces
classifier, and the section object is the lift of the original section space. -/
theorem exists_nativeLimitSpaceSectionsIso_of_larger_universe {K E : SSet.{u}} (p : E ⟶ K)
    (hp : leftFibrations p)
    (b : (SSet.uliftFunctor.{max u v + 1, max u v}).obj ((SSet.uliftFunctor.{v,u}).obj K) ⟶
      spaces.{max u v})
    (classified : LeftFibrationCovariantZigzag
      (Over.mk ((SSet.uliftFunctor.{max u v + 1,max u v}).map ((SSet.uliftFunctor.{v,u}).map p)))
      (Over.mk (pullback.snd pointedSpacesProjection b))) :
    ∃ q : simplicialLeftCone ((SSet.uliftFunctor.{max u v + 1,max u v}).obj
        ((SSet.uliftFunctor.{v,u}).obj K)) ⟶ spaces.{max u v},
      simplicialLeftConeDiagram.app _ ≫ q = b ∧ IsLimitDiagram q ∧
        Nonempty (limitConeApexKan q ≅
          (kanHomotopyUniverseLift.{u,v}).obj (diagramSectionKanObject p hp (𝟙 K))) := by
  obtain ⟨q, h, hq, ⟨e⟩⟩ := exists_nativeLimitSpaceSectionsIso (liftSSet.{u,v}.map p)
    (leftFibrations_liftClassifiedProjection.{u,v} hp) b classified
  let a := uliftClassifiedSectionIso.{u,v} p (𝟙 K) ≪≫
    eqToIso (congrArg (sectionSpace (liftSSet.{u,v}.map p)) (liftSSet.{u,v}.map_id K))
  exact ⟨q, h, hq, ⟨e ≪≫ kanClassIso a.symm⟩⟩

private def smallPointedSections {J : SSet.{u+1}} [FunctorToTypes.Small.{u} J]
    (x : SpacesDiagramHomotopyCategory J) : KanHomotopyCategory.{u} :=
  let b := (functionSpaceVertexEquiv J spaces.{u}).symm (SSet.HomotopyCategory.objEquiv x)
  ⟨(pointedSectionKan b).obj, (pointedSectionKan b).property⟩

private def smallPointedSectionsLiftIso {J : SSet.{u+1}} [FunctorToTypes.Small.{u} J]
    (x : SpacesDiagramHomotopyCategory J) :
    ambientLift.obj (smallPointedSections x) ≅ (pointedDiagramSectionFunctor J).obj x := by
  let b := (functionSpaceVertexEquiv J spaces.{u}).symm (SSet.HomotopyCategory.objEquiv x)
  have hx : diagramHomotopyObject b = x := by
    change SSet.HomotopyCategory.mk (functionSpaceVertexEquiv J spaces.{u} b) = x
    rw [Equiv.apply_symm_apply]
    exact SSet.HomotopyCategory.objEquiv.symm_apply_apply x
  let A := diagramSectionKanObject pointedSpacesProjection leftFibrations_pointedSpacesProjection b
  have e : (ambientLift.obj (smallPointedSections x)).obj ≅ A.obj := by
    change (SSet.uliftFunctor.{u+1,u}).obj (pointedSectionKan b).obj ≅
      sectionSpace pointedSpacesProjection b
    exact pointedSectionKanIso b
  exact kanClassIso (X := ambientLift.obj (smallPointedSections x)) (Y := A) e ≪≫
    (pointedDiagramSectionFunctor J).mapIso (eqToIso hx)

private def liftedSmallPointedSectionsMap {J : SSet.{u+1}} [FunctorToTypes.Small.{u} J]
    {x y : SpacesDiagramHomotopyCategory J} (f : x ⟶ y) :
    ambientLift.obj (smallPointedSections x) ⟶ ambientLift.obj (smallPointedSections y) :=
  (smallPointedSectionsLiftIso x).hom ≫ (pointedDiagramSectionFunctor J).map f ≫
    (smallPointedSectionsLiftIso y).inv

/-- Limits of diagrams of spaces as small Kan complexes, with maps obtained
by descending transport in the actual pointed section fibration. -/
def nativeSpaceLimitFunctor (J : SSet.{u+1}) [FunctorToTypes.Small.{u} J] :
    SpacesDiagramHomotopyCategory J ⥤ KanHomotopyCategory.{u} where
  obj x := smallPointedSections x
  map f := kanHomotopyUniverseLiftFullyFaithful.{u,u+1}.preimage (liftedSmallPointedSectionsMap f)
  map_id x := by
    apply kanHomotopyUniverseLiftFullyFaithful.{u,u+1}.map_injective
    rw [Functor.FullyFaithful.map_preimage]
    rw [(kanHomotopyUniverseLift.{u,u+1}).map_id (smallPointedSections x)]
    simp [liftedSmallPointedSectionsMap]
  map_comp f g := by
    apply kanHomotopyUniverseLiftFullyFaithful.{u,u+1}.map_injective
    rw [Functor.map_comp, Functor.FullyFaithful.map_preimage, Functor.FullyFaithful.map_preimage,
      Functor.FullyFaithful.map_preimage]
    simp [liftedSmallPointedSectionsMap, Category.assoc]

/-- The native functor, lifted into the universe of the classifier, gives
the limit apex functor, naturally on every map of diagrams. -/
def nativeSpaceLimitFunctorIso (J : SSet.{u+1}) [FunctorToTypes.Small.{u} J] :
    nativeSpaceLimitFunctor J ⋙ kanHomotopyUniverseLift.{u,u+1} ≅ liftedLimitFunctor J :=
  NatIso.ofComponents (fun x ↦ smallPointedSectionsLiftIso x ≪≫ (pointedSectionsLimitIso J).app x)
    (by
      intro x y f
      change kanHomotopyUniverseLift.{u,u+1}.map (kanHomotopyUniverseLiftFullyFaithful.{u,u+1}.preimage
          (liftedSmallPointedSectionsMap f)) ≫ _ = _
      rw [Functor.FullyFaithful.map_preimage]
      let t := (pointedSectionsLimitIso J).hom
      change liftedSmallPointedSectionsMap f ≫ (smallPointedSectionsLiftIso y).hom ≫ t.app y =
        ((smallPointedSectionsLiftIso x).hom ≫ t.app x) ≫ (liftedLimitFunctor J).map f
      simpa only [liftedSmallPointedSectionsMap, Category.assoc, Iso.inv_hom_id_assoc] using
        congrArg ((smallPointedSectionsLiftIso x).hom ≫ ·) (t.naturality f))

local instance (K : SSet.{u}) : FunctorToTypes.Small.{u} ((SSet.uliftFunctor.{u+1,u}).obj K) :=
  fun d ↦ Small.mk' (Equiv.ulift : ULift.{u+1} (K.obj d) ≃ K.obj d)

private theorem nonempty_nativeSpaceLimitFunctorIso_sections {K E : SSet.{u}} (p : E ⟶ K)
    (hp : leftFibrations p) (x : SpacesDiagramHomotopyCategory (liftedShape K))
    (classified : LeftFibrationCovariantZigzag (Over.mk (liftSSet.{u,u+1}.map p))
      (Over.mk (pullback.snd pointedSpacesProjection
        ((functionSpaceVertexEquiv _ _).symm (SSet.HomotopyCategory.objEquiv x))))) :
    Nonempty ((nativeSpaceLimitFunctor (liftedShape K)).obj x ≅
      diagramSectionKanObject p hp (𝟙 K)) := by
  let b := (functionSpaceVertexEquiv _ _).symm (SSet.HomotopyCategory.objEquiv x)
  let P := pointedSpacesProjection.{u}
  have hx : diagramHomotopyObject b = x := by
    change SSet.HomotopyCategory.mk (functionSpaceVertexEquiv _ _ b) = x
    rw [Equiv.apply_symm_apply]
    exact SSet.HomotopyCategory.objEquiv.symm_apply_apply x
  obtain ⟨e⟩ := classified.nonempty_sectionIso (𝟙 (liftedShape K))
  let A := diagramSectionKanObject P leftFibrations_pointedSpacesProjection b
  let B := diagramSectionKanObject (liftSSet.{u,u+1}.map p)
    (leftFibrations_liftClassifiedProjection.{u,u+1} hp) (𝟙 (liftedShape K))
  let c := asIso (sectionSpaceBaseChange P b (𝟙 _) b (Category.id_comp b))
  exact ⟨kanHomotopyUniverseLiftFullyFaithful.{u,u+1}.preimageIso
    (smallPointedSectionsLiftIso x ≪≫ (pointedDiagramSectionFunctor _).mapIso (eqToIso hx.symm) ≪≫
      kanClassUnitIso A ≪≫ toKanHomotopyCategory.mapIso c ≪≫ e.symm ≪≫
      (kanClassUnitIso B).symm ≪≫ (liftedOriginalSectionsIso p hp).symm)⟩

variable {K : SSet.{u}}
  (P : SpacesDiagramHomotopyCategory ((SSet.uliftFunctor.{u+1,u}).obj K) → Over K)
  (hp : ∀ x, leftFibrations (P x).hom)
  (classified : ∀ x, LeftFibrationCovariantZigzag
    (Over.mk ((SSet.uliftFunctor.{u+1,u}).map (P x).hom))
    (Over.mk (pullback.snd pointedSpacesProjection
      ((functionSpaceVertexEquiv _ _).symm (SSet.HomotopyCategory.objEquiv x)))))

/-- Actual sections of a choice of classified fibrations over the original
shape. Diagram maps act by transport through the chosen classifier comparisons. -/
def nativeClassifiedSectionFunctor :
    SpacesDiagramHomotopyCategory ((SSet.uliftFunctor.{u+1,u}).obj K) ⥤ KanHomotopyCategory.{u} :=
  (nativeSpaceLimitFunctor _).copyObj (fun x ↦ diagramSectionKanObject (P x).hom (hp x) (𝟙 K))
    (fun x ↦ Classical.choice (nonempty_nativeSpaceLimitFunctorIso_sections (P x).hom (hp x) x (classified x)))

/-- The limit comparison is natural on the chosen actual section spaces.
Its naturality is for all morphisms in the homotopy category of diagrams. -/
def nativeClassifiedSectionsLimitIso :
    nativeSpaceLimitFunctor ((SSet.uliftFunctor.{u+1,u}).obj K) ≅ nativeClassifiedSectionFunctor P hp classified :=
  (nativeSpaceLimitFunctor _).isoCopyObj (fun x ↦ diagramSectionKanObject (P x).hom (hp x) (𝟙 K))
    (fun x ↦ Classical.choice (nonempty_nativeSpaceLimitFunctorIso_sections (P x).hom (hp x) x (classified x)))

section OriginalMap

variable {E E' : SSet.{u}} {p : E ⟶ K} {p' : E' ⟶ K}

/-- The strict sections of the lifted original projection, over the identity
of the lifted original base. -/
abbrev liftedOriginalSectionKan (p : E ⟶ K) (hp : leftFibrations p) :
    KanHomotopyCategory.{u+1} :=
  diagramSectionKanObject ((SSet.uliftFunctor.{u+1,u}).map p)
    (by
      apply (leftFibrations_iff_op_rightFibrations _).2
      exact rightFibrations_ulift ((leftFibrations_iff_op_rightFibrations p).1 hp)) (𝟙 ((SSet.uliftFunctor.{u+1,u}).obj K))

/-- Postcomposition by the lift of the supplied map over the original base. -/
abbrev liftedOriginalSectionMap (hp : leftFibrations p) (hp' : leftFibrations p')
    (f : E ⟶ E') (hf : f ≫ p' = p) :
    liftedOriginalSectionKan p hp ⟶ liftedOriginalSectionKan p' hp' :=
  classOf (sectionSpacePostcompose ((SSet.uliftFunctor.{u+1,u}).map p) ((SSet.uliftFunctor.{u+1,u}).map p')
    ((SSet.uliftFunctor.{u+1,u}).map f) (by rw [← Functor.map_comp, hf]) (𝟙 ((SSet.uliftFunctor.{u+1,u}).obj K)))

private theorem liftedOriginalSectionsIso_naturality (hp : leftFibrations p)
    (hp' : leftFibrations p') (f : E ⟶ E') (hf : f ≫ p' = p) :
    (kanHomotopyUniverseLift.{u,u+1}).map (classOf (X := diagramSectionKanObject p hp (𝟙 K))
      (Y := diagramSectionKanObject p' hp' (𝟙 K)) (sectionSpacePostcompose p p' f hf (𝟙 K))) ≫
      (liftedOriginalSectionsIso p' hp').hom =
    (liftedOriginalSectionsIso p hp).hom ≫ liftedOriginalSectionMap hp hp' f hf := by
  let L := (SSet.uliftFunctor.{u+1,u})
  have h (g : L.obj K ⟶ L.obj K) (hg : L.map (𝟙 K) = g) :
      L.map (sectionSpacePostcompose p p' f hf (𝟙 K)) ≫
          ((uliftClassifiedSectionIso.{u,u+1} p' (𝟙 K)).hom ≫
            eqToHom (congrArg (sectionSpace (L.map p')) hg)) =
        ((uliftClassifiedSectionIso.{u,u+1} p (𝟙 K)).hom ≫
            eqToHom (congrArg (sectionSpace (L.map p)) hg)) ≫
          sectionSpacePostcompose (L.map p) (L.map p') (L.map f)
            (by rw [← Functor.map_comp, hf]) g := by
    subst g
    simpa only [eqToHom_refl, Category.comp_id] using
      uliftClassifiedSectionIso_postcompose.{u,u+1} p p' f hf (𝟙 K)
  let A := ambientLift.obj (diagramSectionKanObject p hp (𝟙 K))
  let A' := ambientLift.obj (diagramSectionKanObject p' hp' (𝟙 K))
  let B := liftedOriginalSectionKan p hp
  let B' := liftedOriginalSectionKan p' hp'
  change classOf (X := A) (Y := A') (L.map (sectionSpacePostcompose p p' f hf (𝟙 K))) ≫
      classOf (X := A') (Y := B') _ =
    classOf (X := A) (Y := B) _ ≫ classOf (X := B) (Y := B') _
  exact (classOf_comp (X := A) (Y := A') (Z := B') _ _).symm.trans
    ((congrArg (classOf (X := A) (Y := B')) (h _ (L.map_id K))).trans
      (classOf_comp (X := A) (Y := B) (Z := B') _ _))

/-- The supplied classification at the identity section space. The target is
the strict fibre of the pointed exponential at the specified diagram. -/
abbrev ClassifiedSectionComparison (p : E ⟶ K) (hp : leftFibrations p)
    (x : SpacesDiagramHomotopyCategory ((SSet.uliftFunctor.{u+1,u}).obj K)) :=
  liftedOriginalSectionKan p hp ≅ (pointedDiagramSectionFunctor ((SSet.uliftFunctor.{u+1,u}).obj K)).obj x

/-- A specified comparison with the pointed pullback over the same lifted base
gives a comparison with the corresponding strict fibre of the pointed exponential. -/
def classifiedSectionComparisonOfPullback (hp : leftFibrations p)
    (b : (SSet.uliftFunctor.{u+1,u}).obj K ⟶ spaces.{u})
    (e : toKanHomotopyCategory.obj (sectionSpace ((SSet.uliftFunctor.{u+1,u}).map p) (𝟙 ((SSet.uliftFunctor.{u+1,u}).obj K))) ≅
      toKanHomotopyCategory.obj (sectionSpace (pullback.snd pointedSpacesProjection b) (𝟙 ((SSet.uliftFunctor.{u+1,u}).obj K)))) :
    ClassifiedSectionComparison p hp (diagramHomotopyObject b) := by
  let P := pointedSpacesProjection.{u}
  let A := diagramSectionKanObject P leftFibrations_pointedSpacesProjection b
  let c := asIso (sectionSpaceBaseChange P b (𝟙 _) b (Category.id_comp b))
  exact kanClassUnitIso (liftedOriginalSectionKan p hp) ≪≫ e ≪≫
    (toKanHomotopyCategory.mapIso c).symm ≪≫ (kanClassUnitIso A).symm ≪≫
    kanClassIso (Iso.refl A.obj)

/-- A supplied covariant equivalence into the pointed pullback gives the
endpoint comparison by postcomposition with that very map. -/
def classifiedSectionComparisonOfCovariantMap (hp : leftFibrations p)
    (b : (SSet.uliftFunctor.{u+1,u}).obj K ⟶ spaces.{u})
    (c : Over.mk ((SSet.uliftFunctor.{u+1,u}).map p) ⟶ Over.mk (pullback.snd pointedSpacesProjection b))
    (hc : covariantHEquivalences _ c) :
    ClassifiedSectionComparison p hp (diagramHomotopyObject b) := by
  have hq := leftFibrations.of_isPullback (IsPullback.of_hasPullback pointedSpacesProjection b)
    leftFibrations_pointedSpacesProjection
  obtain ⟨h₁, h₂, he⟩ := sectionEquivalence_of_covariantHEquivalences c
    (leftFibrations_liftClassifiedProjection.{u,u+1} hp) hq hc
    (Over.mk (𝟙 ((SSet.uliftFunctor.{u+1,u}).obj K)))
  let m := sectionSpacePostcompose _ _ c.left c.w (𝟙 ((SSet.uliftFunctor.{u+1,u}).obj K))
  have : IsIso (toKanHomotopyCategory.map m) :=
    (@isIso_toKanHomotopyCategory_map_iff_of_kan _ _ h₁ h₂ m).2 he
  exact classifiedSectionComparisonOfPullback hp b (asIso (toKanHomotopyCategory.map m))

/-- The native limit-to-section comparison determined by the specified
endpoint classification. -/
def nativeLimitSectionComparison (hp : leftFibrations p)
    {x : SpacesDiagramHomotopyCategory ((SSet.uliftFunctor.{u+1,u}).obj K)}
    (e : ClassifiedSectionComparison p hp x) :
    (nativeSpaceLimitFunctor ((SSet.uliftFunctor.{u+1,u}).obj K)).obj x ≅ diagramSectionKanObject p hp (𝟙 K) :=
  kanHomotopyUniverseLiftFullyFaithful.{u,u+1}.preimageIso
    (smallPointedSectionsLiftIso x ≪≫ e.symm ≪≫ (liftedOriginalSectionsIso p hp).symm)

/-- Compatibility in the pointed model is the square between the lifted
original over-map and transport along the supplied diagram arrow. -/
abbrev ClassifiedSectionMapCompatible (hp : leftFibrations p) (hp' : leftFibrations p')
    {x y : SpacesDiagramHomotopyCategory ((SSet.uliftFunctor.{u+1,u}).obj K)}
    (e : ClassifiedSectionComparison p hp x) (e' : ClassifiedSectionComparison p' hp' y)
    (f : E ⟶ E') (hf : f ≫ p' = p) (a : x ⟶ y) : Prop :=
  liftedOriginalSectionMap hp hp' f hf ≫ e'.hom =
    e.hom ≫ (pointedDiagramSectionFunctor ((SSet.uliftFunctor.{u+1,u}).obj K)).map a

/-- A lift of a representing diagram edge in the pointed exponential verifies
compatibility. Its endpoint maps represent the supplied source comparison and
the lifted original over-map followed by the supplied target comparison. -/
theorem ClassifiedSectionMapCompatible.of_edgeLift (hp : leftFibrations p) (hp' : leftFibrations p')
    {x y : ((ihom ((SSet.uliftFunctor.{u+1,u}).obj K)).obj spaces.{u}) _⦋0⦌}
    (e : ClassifiedSectionComparison p hp (SSet.HomotopyCategory.mk x))
    (e' : ClassifiedSectionComparison p' hp' (SSet.HomotopyCategory.mk y))
    (f : E ⟶ E') (hf : f ≫ p' = p) (a : Edge x y)
    (s : (liftedOriginalSectionKan p hp).obj ⟶ pullback ((ihom ((SSet.uliftFunctor.{u+1,u}).obj K)).map pointedSpacesProjection.{u}) (yonedaEquiv.symm x))
    (t : (liftedOriginalSectionKan p hp).obj ⟶ pullback ((ihom ((SSet.uliftFunctor.{u+1,u}).obj K)).map pointedSpacesProjection.{u}) (yonedaEquiv.symm y))
    (hs : classOf s = e.hom) (ht : classOf t = liftedOriginalSectionMap hp hp' f hf ≫ e'.hom)
    (H : (liftedOriginalSectionKan p hp).obj ⊗ Δ[1] ⟶ (ihom ((SSet.uliftFunctor.{u+1,u}).obj K)).obj _)
    (hH : H ≫ ((ihom ((SSet.uliftFunctor.{u+1,u}).obj K)).map pointedSpacesProjection.{u}) = CartesianMonoidalCategory.snd _ _ ≫ yonedaEquiv.symm a.edge)
    (h₀ : SSet.ι₀ ≫ H = s ≫ pullback.fst _ _)
    (h₁ : SSet.ι₁ ≫ H = t ≫ pullback.fst _ _) :
    ClassifiedSectionMapCompatible hp hp' e e' f hf (SSet.HomotopyCategory.homMk a) := by
  let q := ((ihom ((SSet.uliftFunctor.{u+1,u}).obj K)).map pointedSpacesProjection.{u})
  let hq : IsLeftFibration q := (isLeftFibration_iff_leftFibrations q).2
    (leftFibrations_ihom_map _ leftFibrations_pointedSpacesProjection)
  obtain ⟨m, hm⟩ := Quot.mk_surjective ((leftFibrationTransport q hq).map (SSet.HomotopyCategory.homMk a))
  have h := (homotopic_comp_transport_iff_exists_family q hq a m hm s t).2
    ⟨H, s, t, hH, h₀.symm, h₁.symm,
      (classOf_eq_iff_homotopy (X := liftedOriginalSectionKan p hp)
        (Y := (leftFibrationTransport q hq).obj (SSet.HomotopyCategory.mk x)) s s).1 rfl,
      (classOf_eq_iff_homotopy (X := liftedOriginalSectionKan p hp)
        (Y := (leftFibrationTransport q hq).obj (SSet.HomotopyCategory.mk y)) t t).1 rfl⟩
  change classOf m = (pointedDiagramSectionFunctor ((SSet.uliftFunctor.{u+1,u}).obj K)).map (SSet.HomotopyCategory.homMk a) at hm
  unfold ClassifiedSectionMapCompatible
  rw [← ht, ← hs, ← hm]
  let S := (leftFibrationTransport q hq).obj (SSet.HomotopyCategory.mk x)
  let T := (leftFibrationTransport q hq).obj (SSet.HomotopyCategory.mk y)
  exact ((classOf_eq_iff_homotopy (X := liftedOriginalSectionKan p hp) (Y := T) _ _).2 h).symm.trans
    (classOf_comp (X := liftedOriginalSectionKan p hp) (Y := S) (Z := T) s m)

/-- HTT Corollary 3.3.3.4 on an original map over the identity of the base.
The arrow on the original sections is actual simplicial postcomposition. -/
theorem nativeLimitSectionComparison_naturality (hp : leftFibrations p) (hp' : leftFibrations p')
    {x y : SpacesDiagramHomotopyCategory ((SSet.uliftFunctor.{u+1,u}).obj K)}
    (e : ClassifiedSectionComparison p hp x) (e' : ClassifiedSectionComparison p' hp' y)
    (f : E ⟶ E') (hf : f ≫ p' = p) (a : x ⟶ y)
    (ha : ClassifiedSectionMapCompatible hp hp' e e' f hf a) :
    (nativeSpaceLimitFunctor ((SSet.uliftFunctor.{u+1,u}).obj K)).map a ≫ (nativeLimitSectionComparison hp' e').hom =
      (nativeLimitSectionComparison hp e).hom ≫ classOf (sectionSpacePostcompose p p' f hf (𝟙 K)) := by
  apply kanHomotopyUniverseLiftFullyFaithful.{u,u+1}.map_injective
  simp only [Functor.map_comp, nativeLimitSectionComparison, Functor.FullyFaithful.preimageIso_hom,
    Functor.FullyFaithful.map_preimage, nativeSpaceLimitFunctor]
  apply (cancel_mono ((liftedOriginalSectionsIso p' hp').hom ≫ e'.hom)).1
  have h := liftedOriginalSectionsIso_naturality hp hp' f hf
  change _ ≫ (liftedOriginalSectionsIso p' hp').hom = _ at h
  simp only [liftedSmallPointedSectionsMap, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← Category.assoc ((kanHomotopyUniverseLift.{u,u+1}).map _) (liftedOriginalSectionsIso p' hp').hom,
    h, Category.assoc, ha, Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc]

/-- Comparison from the lifted original sections to the actual apex of the
chosen limiting cone, through the supplied endpoint classification. -/
def classifiedSectionsChosenLimitIso (hp : leftFibrations p)
    {x : SpacesDiagramHomotopyCategory ((SSet.uliftFunctor.{u+1,u}).obj K)}
    (e : ClassifiedSectionComparison p hp x) :
    (kanHomotopyUniverseLift.{u,u+1}).obj (diagramSectionKanObject p hp (𝟙 K)) ≅
      (limitingApexSpaceFunctor ((SSet.uliftFunctor.{u+1,u}).obj K)).obj (chosenLimitingCone x) :=
  liftedOriginalSectionsIso p hp ≪≫ e ≪≫
    (pointedSectionsLimitIso ((SSet.uliftFunctor.{u+1,u}).obj K)).app x

/-- The lifted square uses the apex map of any supplied lift of the original
diagram arrow between the chosen cones. -/
theorem classifiedSectionsChosenLimitIso_naturality (hp : leftFibrations p) (hp' : leftFibrations p')
    {x y : SpacesDiagramHomotopyCategory ((SSet.uliftFunctor.{u+1,u}).obj K)}
    (e : ClassifiedSectionComparison p hp x) (e' : ClassifiedSectionComparison p' hp' y)
    (f : E ⟶ E') (hf : f ≫ p' = p) (a : x ⟶ y)
    (ha : ClassifiedSectionMapCompatible hp hp' e e' f hf a)
    (k : chosenLimitingCone x ⟶ chosenLimitingCone y)
    (hk : (limitingConeBaseDiagramFunctor ((SSet.uliftFunctor.{u+1,u}).obj K)).map k =
      eqToHom (chosenLimitingCone_base x) ≫ a ≫ eqToHom (chosenLimitingCone_base y).symm) :
    (kanHomotopyUniverseLift.{u,u+1}).map (classOf (X := diagramSectionKanObject p hp (𝟙 K))
      (Y := diagramSectionKanObject p' hp' (𝟙 K)) (sectionSpacePostcompose p p' f hf (𝟙 K))) ≫
        (classifiedSectionsChosenLimitIso hp' e').hom =
      (classifiedSectionsChosenLimitIso hp e).hom ≫ (limitingApexSpaceFunctor ((SSet.uliftFunctor.{u+1,u}).obj K)).map k := by
  let J := (SSet.uliftFunctor.{u+1,u}).obj K
  have h := (pointedSectionsLimitIso J).hom.naturality a
  rw [liftedLimitFunctor_map_of_lift a k hk] at h
  let c := (pointedSectionsLimitIso J).hom
  change _ ≫ (liftedOriginalSectionsIso p' hp').hom ≫ e'.hom ≫ c.app y =
    ((liftedOriginalSectionsIso p hp).hom ≫ e.hom ≫ c.app x) ≫ _
  rw [← Category.assoc, liftedOriginalSectionsIso_naturality, Category.assoc]
  erw [← Category.assoc (liftedOriginalSectionMap hp hp' f hf), ha, Category.assoc, h,
    Category.assoc, Category.assoc]

end OriginalMap

end

end HigherToposTheory
