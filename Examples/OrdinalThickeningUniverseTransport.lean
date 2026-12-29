import HigherToposTheory.Chapter1.OrdinalThickeningUniverseTransport

/-! The literal lifted enrichment from universe 0 to universe 1 preserves the interior
vertex of the composite of adjacent paths. The comparison also commutes with the first
codegeneracy, which collapses the first two vertices. -/

open CategoryTheory EnrichedCategory HigherToposTheory Opposite SimplicialThickening
open LeanFormalizations.Quasicategories (enrichedFunctorTransport)
open scoped Simplicial

namespace OrdinalThickeningUniverseTransportExamples

private abbrev Low :=
  TransportEnrichment SSet.uliftFunctor.{1, 0} (SimplicialThickening (ULift.{0} (Fin 3)))

private abbrev first : Low := ⟨⟨0⟩⟩
private abbrev middle : Low := ⟨⟨1⟩⟩
private abbrev last : Low := ⟨⟨2⟩⟩

private noncomputable abbrev comparison := uliftOrdinalEnrichedFunctor.{0, 1} 2

private def firstPath : (first ⟶[SSet.{1}] middle) _⦋0⦌ :=
  ⟨ComposableArrows.mk₀ (thickeningEndpointPath (⟨0⟩ : ULift.{0} (Fin 3)) ⟨1⟩ (by decide))⟩

private def secondPath : (middle ⟶[SSet.{1}] last) _⦋0⦌ :=
  ⟨ComposableArrows.mk₀ (thickeningEndpointPath (⟨1⟩ : ULift.{0} (Fin 3)) ⟨2⟩ (by decide))⟩

set_option backward.isDefEq.respectTransparency false in
example :
    (⟨1⟩ : ULift.{1} (Fin 3)) ∈
      (((comparison.map first last).app (op ⦋0⦌)
        ((eComp SSet.{1} first middle last).app (op ⦋0⦌) ⟨firstPath, secondPath⟩)).obj 0).I := by
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (comparison.map_comp first middle last) (op ⦋0⦌)) ⟨firstPath, secondPath⟩
  change (comparison.map first last).app (op ⦋0⦌)
      ((eComp SSet.{1} first middle last).app (op ⦋0⦌) ⟨firstPath, secondPath⟩) = _ at h
  rw [h]
  change (⟨1⟩ : ULift.{1} (Fin 3)) ∈
    (((uliftOrdinalHomIso.{0, 1} 2 0 1).hom.app (op ⦋0⦌) firstPath).obj 0).I ∪
      (((uliftOrdinalHomIso.{0, 1} 2 1 2).hom.app (op ⦋0⦌) secondPath).obj 0).I
  rw [uliftOrdinalHomIso_hom_app_obj_I]
  exact Or.inl ⟨⟨1⟩, (firstPath.down.obj 0).right, rfl⟩

private abbrev collapse := SimplexCategory.σ (0 : Fin 2)

example :
    (enrichedFunctorTransport SSet.uliftFunctor.{1, 0} (functor collapse.toOrderHom.uliftMap)).comp
        SSet.{1} (uliftOrdinalEnrichedFunctor.{0, 1} 1) =
      comparison.comp SSet.{1} (functor collapse.toOrderHom.uliftMap) :=
  uliftOrdinalEnrichedFunctor_naturality collapse

end OrdinalThickeningUniverseTransportExamples
