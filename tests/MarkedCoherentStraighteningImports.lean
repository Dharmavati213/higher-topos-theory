module

public import HigherToposTheory

/-! The marked straightening functor exposes its values, markings, and actions
to modules importing the Book root. -/

open CategoryTheory CategoryTheory.EnrichedCategory CartesianMonoidalCategory HigherToposTheory Opposite SSet
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap vertex)
open scoped Simplicial MonoidalCategory

public section

universe u

noncomputable section

variable {S : SSet.{u}} {B : SmallSimplicialCategory.{u}}
variable (M : MarkedSSet.{u}) (p : M.obj ⟶ S) (φ : coherentRealization.obj S ⟶ B)

example (x : B) :
    (((coherentMarkedStraighteningFunctor φ).obj (MarkedSSetOver.mk M p)).value x).obj =
      ((coherentRelativeConeBase p φ).obj x ⟶[SSet.{u}] coherentRelativeConeApex p φ) :=
  rfl

example (f : (Δ[1] : SSet.{u}) ⟶ M.obj) :
    straighteningEdgeLabel p φ f =
      φ.obj (vertex coherentRealization coherentRealizationObjectsIso
        (p.app (op ⦋0⦌) (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ f)))) :=
  straighteningLabel_eq p φ _

example (x : B) (a : (Δ[1] : SSet.{u}) ⟶
    ((coherentRelativeConeBase p φ).obj x ⟶[SSet.{u}] coherentRelativeConeApex p φ)) :
    a ∈ (((coherentMarkedStraighteningFunctor φ).obj (MarkedSSetOver.mk M p)).value x).marked ↔
      ∃ f : (Δ[1] : SSet.{u}) ⟶ M.obj, f ∈ M.marked ∧
        ∃ g : (Δ[1] : SSet.{u}) ⟶ (x ⟶[SSet.{u}] straighteningEdgeLabel p φ f),
          a = lift g (coherentTriangleHomEdge ≫ homMap (straighteningJoinedSimplex p φ f)
            (straighteningJoinedEdge_obj_source p φ f) (straighteningJoinedEdge_obj_target p φ f)) ≫
              (((coherentMarkedStraighteningFunctor φ).obj (MarkedSSetOver.mk M p)).action
                x (straighteningEdgeLabel p φ f)).hom := by
  change (∃ f : (Δ[1] : SSet.{u}) ⟶ M.obj, f ∈ M.marked ∧
    ∃ g : (Δ[1] : SSet.{u}) ⟶ (x ⟶[SSet.{u}] straighteningEdgeLabel p φ f),
      a = (coherentStraighteningPresheaf p φ).translateSimplex g (straighteningJoinedEdge p φ f)) ↔ _
  refine exists_congr fun f ↦ and_congr Iff.rfl (exists_congr fun g ↦ ?_)
  apply Iff.of_eq
  apply congrArg (a = ·)
  calc
    _ = lift g (straighteningJoinedEdge p φ f) ≫
        (coherentStraighteningPresheaf p φ).action x (straighteningEdgeLabel p φ f) :=
      SimplicialPresheaf.translateSimplex_eq _ g _
    _ = _ := by
      rw [straighteningJoinedEdge_eq, MarkedSimplicialPresheafDiagram.action_hom]
      rfl

example (x y : B) :
    (((coherentMarkedStraighteningFunctor φ).obj (MarkedSSetOver.mk M p)).action x y).hom =
      (coherentStraighteningPresheaf p φ).action x y :=
  MarkedSimplicialPresheafDiagram.action_hom _ _ _

example (T : ∀ x : B, Set ((Δ[1] : SSet.{u}) ⟶ (coherentStraighteningPresheaf p φ).value x))
    (hjoined : ∀ ⦃f : (Δ[1] : SSet.{u}) ⟶ M.obj⦄, f ∈ M.marked →
      straighteningJoinedEdge p φ f ∈ T (straighteningEdgeLabel p φ f))
    (haction : ∀ ⦃x y : B⦄ (g : (Δ[1] : SSet.{u}) ⟶ (x ⟶[SSet.{u}] y))
      ⦃a : (Δ[1] : SSet.{u}) ⟶ (coherentStraighteningPresheaf p φ).value y⦄, a ∈ T y →
        lift g a ≫ (((coherentMarkedStraighteningFunctor φ).obj (MarkedSSetOver.mk M p)).action
          x y).hom ∈ T x) :
    ∀ x, (((coherentMarkedStraighteningFunctor φ).obj (MarkedSSetOver.mk M p)).value x).marked ⊆
      T x := by
  apply straighteningTranslatedEdges_le M p φ T hjoined
  intro x y g a ha
  have h := haction g ha
  rw [MarkedSimplicialPresheafDiagram.action_hom] at h
  exact (congrArg (· ∈ T x) (SimplicialPresheaf.translateSimplex_eq _ g a)).mpr h
