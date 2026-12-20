module

public import HigherToposTheory.Chapter4.LimitConeMorphisms

/-!
# The natural limit-space comparison on small diagrams

Choose a limiting cone over each small diagram. The previously constructed
natural comparison on limiting cones descends to the homotopy category of
the diagrams themselves. The functor takes the lifted apex of the chosen
cone on objects. Every diagram morphism lifts between the chosen cones,
and the image under the descended functor is the apex transport of any
such lift.
-/

public section

open CategoryTheory Limits MonoidalClosed
open LeanFormalizations.Quasicategories

universe u

namespace HigherToposTheory

noncomputable section

variable {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]

/-- The homotopy category of diagrams of spaces indexed by `K`. -/
abbrev SpacesDiagramHomotopyCategory (K : SSet.{u + 1}) := ((ihom K).obj spaces.{u}).HomotopyCategory

/-- The canonical pointed section functor on the homotopy category of diagrams. -/
abbrev pointedDiagramSectionFunctor (K : SSet.{u + 1}) :
    SpacesDiagramHomotopyCategory K ⥤ KanHomotopyCategory.{u + 1} :=
  diagramSectionTransport pointedSpacesProjection leftFibrations_pointedSpacesProjection K

/-- A limiting cone over each small diagram. Its underlying diagram is
identified by `chosenLimitingCone_base`. -/
def chosenLimitingCone (x : SpacesDiagramHomotopyCategory K) : LimitingConeDiagrams K :=
  (exists_limitingConeBaseDiagram ((SSet.functionSpaceVertexEquiv K spaces.{u}).symm
    (SSet.HomotopyCategory.objEquiv x))).choose

/-- The chosen cone extends the original diagram. -/
theorem chosenLimitingCone_base (x : SpacesDiagramHomotopyCategory K) :
    (limitingConeBaseDiagramFunctor K).obj (chosenLimitingCone x) = x := by
  refine (Exists.choose_spec (exists_limitingConeBaseDiagram ((SSet.functionSpaceVertexEquiv K spaces.{u}).symm
    (SSet.HomotopyCategory.objEquiv x)))).trans ?_
  exact (congrArg SSet.HomotopyCategory.mk ((SSet.functionSpaceVertexEquiv K spaces.{u}).apply_symm_apply _)).trans
    (SSet.HomotopyCategory.objEquiv.symm_apply_apply _)

/-- Sections over a diagram identify with the lifted space of its chosen limit. -/
def chosenLimitComparison (x : SpacesDiagramHomotopyCategory K) :
    (pointedDiagramSectionFunctor K).obj x ≅ (limitingApexSpaceFunctor K).obj (chosenLimitingCone x) :=
  (pointedDiagramSectionFunctor K).mapIso (eqToIso (chosenLimitingCone_base x).symm) ≪≫
    (limitingBaseSectionsSpaceIso K).app (chosenLimitingCone x)

/-- The lifted limit spaces form a functor on the homotopy category of
small diagrams of spaces. -/
@[expose] def liftedLimitFunctor (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K] :
    SpacesDiagramHomotopyCategory K ⥤ KanHomotopyCategory.{u + 1} :=
  (pointedDiagramSectionFunctor K).copyObj
    (fun x ↦ (limitingApexSpaceFunctor K).obj (chosenLimitingCone x)) chosenLimitComparison

/-- The value of the limit functor is the lifted apex of the chosen cone. -/
theorem liftedLimitFunctor_obj (x : SpacesDiagramHomotopyCategory K) :
    (liftedLimitFunctor K).obj x = (limitingApexSpaceFunctor K).obj (chosenLimitingCone x) := by
  unfold liftedLimitFunctor
  rfl

/-- The canonical comparison from pointed sections to lifted limit
spaces is natural for all morphisms in the homotopy category of small
diagrams of spaces. -/
def pointedSectionsLimitIso (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K] :
    pointedDiagramSectionFunctor K ≅ liftedLimitFunctor K :=
  (pointedDiagramSectionFunctor K).isoCopyObj
    (fun x ↦ (limitingApexSpaceFunctor K).obj (chosenLimitingCone x)) chosenLimitComparison

/-- On any limiting cone, the descended functor is naturally isomorphic
to evaluation at its actual lifted apex. This comparison does not require
that the cone be the one selected by `chosenLimitingCone`. -/
def liftedLimitFunctorOnConesIso (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K] :
    limitingConeBaseDiagramFunctor K ⋙ liftedLimitFunctor K ≅ limitingApexSpaceFunctor K :=
  Functor.isoWhiskerLeft (limitingConeBaseDiagramFunctor K) (pointedSectionsLimitIso K).symm ≪≫
    limitingBaseSectionsSpaceIso K

/-- Every morphism of diagrams has a lift between the chosen limiting cones. -/
theorem exists_chosenConeMap {x y : SpacesDiagramHomotopyCategory K} (f : x ⟶ y) :
    ∃ k : chosenLimitingCone x ⟶ chosenLimitingCone y,
      (limitingConeBaseDiagramFunctor K).map k =
        eqToHom (chosenLimitingCone_base x) ≫ f ≫ eqToHom (chosenLimitingCone_base y).symm :=
  (limitingConeBaseDiagramFunctor K).map_surjective _

private theorem map_eqToHom' {A B : Type*} [Category A] [Category B] (F : A ⥤ B)
    {x y : A} (h : x = y) : F.map (eqToHom h) = eqToHom (congrArg F.obj h) := by
  subst y
  simp

/-- On a diagram morphism the descended comparison uses the apex map of
any lift to the chosen limiting cones. -/
theorem liftedLimitFunctor_map_of_lift {x y : SpacesDiagramHomotopyCategory K} (f : x ⟶ y)
    (k : chosenLimitingCone x ⟶ chosenLimitingCone y)
    (hk : (limitingConeBaseDiagramFunctor K).map k =
      eqToHom (chosenLimitingCone_base x) ≫ f ≫ eqToHom (chosenLimitingCone_base y).symm) :
    (liftedLimitFunctor K).map f = (limitingApexSpaceFunctor K).map k := by
  let S := pointedDiagramSectionFunctor K
  let A := limitingApexSpaceFunctor K
  let e := limitingBaseSectionsSpaceIso K
  let a := chosenLimitingCone_base x
  let b := chosenLimitingCone_base y
  have h : S.map ((limitingConeBaseDiagramFunctor K).map k) ≫ e.hom.app (chosenLimitingCone y) =
      e.hom.app (chosenLimitingCone x) ≫ A.map k := e.hom.naturality k
  change S.map _ ≫ _ = _ at h
  rw [hk, S.map_comp, S.map_comp] at h
  change (e.inv.app (chosenLimitingCone x) ≫ S.map (eqToHom a)) ≫ S.map f ≫
    S.map (eqToHom b.symm) ≫ e.hom.app (chosenLimitingCone y) = A.map k
  simp only [Category.assoc] at h ⊢
  rw [h, Iso.inv_hom_id_app_assoc]

end

end HigherToposTheory
