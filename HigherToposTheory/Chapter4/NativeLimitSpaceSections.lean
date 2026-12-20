module

public import HigherToposTheory.Chapter4.LimitDiagramNaturality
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

end

end HigherToposTheory
