module

import all HigherToposTheory.Chapter5.PresentableRepresentability.RepresentabilityAndLimits
import all HigherToposTheory.Chapter5.LocalizationUniversalProperty
import all HigherToposTheory.Chapter5.LocalizationColimits
import all HigherToposTheory.Chapter4.GeometricUniverseLift
import all HigherToposTheory.Chapter5.EnrichedHomotopyAdjunction

open CategoryTheory EnrichedCategory MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory.EquivalenceCylinderBoundaryReduction
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.PresentableRepresentability

noncomputable section

private abbrev V := SSet.uliftFunctor.{u+2,u+1}

theorem preservesSmallLimits_localizationComposite {P C : SSet.{u+1}}
    {L : P ⟶ C} {G : C ⟶ P} (hAdj : IsQuasicategoryLeftAdjoint L G)
    {F : C.op ⟶ spaces.{u}} (hF : PreservesSmallLimits F) :
    PreservesSmallLimits (SSet.opFunctor.map L ≫ F) := by
  intro K _ q hq
  exact (congrArg IsLimitDiagram (Category.assoc q (SSet.opFunctor.map L) F)).mp
    (hF _ (hAdj.op.isLimitDiagram_comp q hq))

private theorem homotopic_of_equivalenceCylinder {A B : SSet.{u}} [B.Quasicategory]
    {f g : A ⟶ B} {H : A ⊗ Δ[1] ⟶ B}
    (h₀ : ι₀ ≫ H = f) (h₁ : ι₁ ≫ H = g) (he : IsEquivalenceCylinder H) :
    AreHomotopic f g := by
  refine (areHomotopic_iff_exists_equivalenceEdge f g).2
    ⟨SSet.yonedaEquiv (curry H), ?_, ?_, he⟩
  · change ((ihom A).obj B).δ 1 (SSet.yonedaEquiv (curry H)) =
      (functorSimplicialSetVertexEquiv A B).symm f
    rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv, ← h₀]
    exact cylinder_endpoint_vertex H 1
  · change ((ihom A).obj B).δ 0 (SSet.yonedaEquiv (curry H)) =
      (functorSimplicialSetVertexEquiv A B).symm g
    rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv, ← h₁]
    exact cylinder_endpoint_vertex H 0

set_option backward.isDefEq.respectTransparency false in
private theorem oppositeLocalizationCounit {P C : SSet.{u}} [P.Quasicategory] [C.Quasicategory]
    {L : P ⟶ C} {G : C ⟶ P} (hAdj : IsQuasicategoryLeftAdjoint L G)
    (hG : SimplicialMap.IsFullyFaithful G) :
    AreHomotopic (SSet.opFunctor.map (G ≫ L)) (𝟙 C.op) := by
  let : C.op.Quasicategory := HigherToposTheory.quasicategory_op
  let : P.op.Quasicategory := HigherToposTheory.quasicategory_op
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hAdj.op
  have hηeq : IsEquivalenceCylinder η.h := by
    apply (isEquivalenceCylinder_iff _).2
    intro x
    have hi : IsIso (SSet.HomotopyCategory.homMk (η.component x)) := by
      apply isIso_of_enrichedEdge
      have h := isIso_enrichedUnit (η.homotopyEnrichedAdjunction hη)
        (isIso_op_enrichedMap hG) (SimplicialMap.homotopyEnrichmentVertex C.op x)
      rw [AdjunctionUnitTransformation.homotopyEnrichedAdjunction_unit,
        enrichedComponent_vertex] at h
      have move {A : Type u} [EnrichedCategory SimplicialGeometricHomotopyCategory A]
          {a b b' : A} (hb : b = b')
          (p : 𝟙_ SimplicialGeometricHomotopyCategory ⟶ (a ⟶[SimplicialGeometricHomotopyCategory] b))
          (h : IsIso (ForgetEnrichment.homOf SimplicialGeometricHomotopyCategory
            (p ≫ eqToHom (congrArg (fun z ↦ a ⟶[SimplicialGeometricHomotopyCategory] z) hb)))) :
          IsIso (ForgetEnrichment.homOf SimplicialGeometricHomotopyCategory p) := by
        subst b'
        simpa using h
      exact move (unitTargetVertex (f := SSet.opFunctor.map G) (g := SSet.opFunctor.map L) x).symm _ h
    have he : (Edge.mk' (cylinderEdge η.h x)).edge = (η.component x).edge := by
      have h := congrArg SSet.yonedaEquiv (η.component_yoneda x)
      simpa only [Edge.mk'_edge, cylinderEdge, Equiv.apply_symm_apply] using h.symm
    exact (isIso_homMk_iff_nonempty_invStruct _).2
      ⟨((isIso_homMk_iff_nonempty_invStruct _).1 hi).some.ofEq he.symm⟩
  rw [Functor.map_comp]
  exact (homotopic_of_equivalenceCylinder η.h₀ η.h₁ hηeq).symm

/-- Restricting the enlarged classifier back along the original right adjoint
recovers the given original functor via the counit of the localization. -/
theorem localization_restrict_representedClassifier {P C : SSet.{u+1}}
    [P.Quasicategory] [C.Quasicategory] {L : P ⟶ C} {G : C ⟶ P}
    (hAdj : IsQuasicategoryLeftAdjoint L G) (hG : SimplicialMap.IsFullyFaithful G)
    (F : C.op ⟶ spaces.{u}) {x : P _⦋0⦌}
    (hx : AreHomotopic (V.map (SSet.opFunctor.map L ≫ F) ≫ spacesValueUniverseLift)
      (printedCovariantYonedaRestriction (SSet.opObjEquiv.symm x : P.op _⦋0⦌))) :
    AreHomotopic (V.map F ≫ spacesValueUniverseLift)
      (V.map (SSet.opFunctor.map G) ≫
        printedCovariantYonedaRestriction (SSet.opObjEquiv.symm x : P.op _⦋0⦌)) := by
  let : C.op.Quasicategory := HigherToposTheory.quasicategory_op
  have hc := oppositeLocalizationCounit hAdj hG
  have hLift : AreHomotopic (V.map (SSet.opFunctor.map (G ≫ L))) (V.map (𝟙 C.op)) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
      (functionSpaceIsoClass_ulift_eq ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hc))
  have hComp := hLift.comp_right (V.map F ≫ spacesValueUniverseLift)
  have hRes := hx.comp_left (V.map (SSet.opFunctor.map G))
  have hId : V.map (𝟙 C.op) ≫ (V.map F ≫ spacesValueUniverseLift) =
      V.map F ≫ spacesValueUniverseLift :=
    (congrArg (fun g ↦ g ≫ (V.map F ≫ spacesValueUniverseLift)) (V.map_id C.op)).trans
      (Category.id_comp _)
  rw [hId] at hComp
  have he : AreHomotopic
      (V.map (SSet.opFunctor.map G) ≫ V.map (SSet.opFunctor.map L ≫ F) ≫ spacesValueUniverseLift)
      (V.map F ≫ spacesValueUniverseLift) := by
    simpa only [Functor.map_comp, Functor.map_id, Category.id_comp, Category.assoc] using hComp
  exact he.symm.trans hRes

end
end HigherToposTheory.PresentableRepresentability
