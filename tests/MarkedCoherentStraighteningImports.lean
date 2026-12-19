module

public import HigherToposTheory

/-! The marked straightening functor exposes its values, markings, and actions
to modules importing the Book root. -/

open CategoryTheory CategoryTheory.EnrichedCategory HigherToposTheory SSet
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

example (x : B) (a : (Δ[1] : SSet.{u}) ⟶
    ((coherentRelativeConeBase p φ).obj x ⟶[SSet.{u}] coherentRelativeConeApex p φ)) :
    a ∈ (((coherentMarkedStraighteningFunctor φ).obj (MarkedSSetOver.mk M p)).value x).marked ↔
      ∃ f : (Δ[1] : SSet.{u}) ⟶ M.obj, f ∈ M.marked ∧
        ∃ g : (Δ[1] : SSet.{u}) ⟶ (x ⟶[SSet.{u}] straighteningEdgeLabel p φ f),
          a = (coherentStraighteningPresheaf p φ).translateSimplex g
            (straighteningJoinedEdge p φ f) :=
  Iff.rfl

example (x y : B) :
    (((coherentMarkedStraighteningFunctor φ).obj (MarkedSSetOver.mk M p)).action x y).hom =
      (coherentStraighteningPresheaf p φ).action x y :=
  MarkedSimplicialPresheafDiagram.action_hom _ _ _

example (T : ∀ x : B, Set ((Δ[1] : SSet.{u}) ⟶ (coherentStraighteningPresheaf p φ).value x))
    (hjoined : ∀ ⦃f : (Δ[1] : SSet.{u}) ⟶ M.obj⦄, f ∈ M.marked →
      straighteningJoinedEdge p φ f ∈ T (straighteningEdgeLabel p φ f))
    (haction : ∀ ⦃x y : B⦄ (g : (Δ[1] : SSet.{u}) ⟶ (x ⟶[SSet.{u}] y))
      ⦃a : (Δ[1] : SSet.{u}) ⟶ (coherentStraighteningPresheaf p φ).value y⦄, a ∈ T y →
        (coherentStraighteningPresheaf p φ).translateSimplex g a ∈ T x) :
    ∀ x, (((coherentMarkedStraighteningFunctor φ).obj (MarkedSSetOver.mk M p)).value x).marked ⊆
      T x :=
  straighteningTranslatedEdges_le M p φ T hjoined haction
