module

public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter7.StrictSheavesOfSpace
import HigherToposTheory.Chapter5.StrictKanRectification

/-!
# Every diagram of spaces on a poset is strict up to equivalence

Let `B` be a small poset. A diagram `N(Bᵒᵖ) ⟶ spaces` is a homotopy coherent presheaf of spaces on
`B`. We show that it is equivalent, in the infinity-category of diagrams, to the diagram of a
presheaf of Kan complexes `G : Bᵒᵖ ⥤ SSet`, that is, of a strict functor. This is
`exists_strictKanDiagramNerve_areHomotopic` for the category `Bᵒᵖ`, in the indexing by an isomorphic
poset in the next universe which `StrictSheavesOfSpace` uses for sheaves.

* `exists_strictPresheafDiagram_areHomotopic`: every diagram on `Pᵒᵖ` is equivalent to the diagram
  of a presheaf of Kan complexes on `B`, for an order isomorphism `P ≃o B`.
-/

public section

open CategoryTheory Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- **Diagrams of spaces on a small poset are strict up to equivalence.** Let `P` be a poset in the
next universe which is isomorphic to a small poset `B`. Every diagram `N(Pᵒᵖ) ⟶ spaces` is
equivalent, as an object of the infinity-category of such diagrams, to the diagram of a presheaf of
Kan complexes on `B`. -/
theorem exists_strictPresheafDiagram_areHomotopic {P : Type (u + 1)} [PartialOrder P] {B : Type u}
    [PartialOrder B] (φ : P ≃o B) (F : nerve Pᵒᵖ ⟶ spaces.{u}) :
    ∃ (G : Bᵒᵖ ⥤ SSet.{u}) (hG : ∀ V, (G.obj V).KanComplex),
      AreHomotopic F (strictPresheafDiagram φ G hG) := by
  obtain ⟨G, hG, h⟩ := exists_strictKanDiagramNerve_areHomotopic ((nerveOpLiftIso φ).inv ≫ F)
  refine ⟨G, hG, ?_⟩
  have h' := h.comp_left (nerveOpLiftIso φ).hom
  rwa [Iso.hom_inv_id_assoc] at h'

end HigherToposTheory
