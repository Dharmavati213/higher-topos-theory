import HigherToposTheory.Chapter3.MarkedPushoutProducts

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty HigherToposTheory
  HigherToposTheory.MarkedSSet
open scoped Simplicial

universe u

namespace MarkedPushoutProductsImportTests

noncomputable section

-- A monomorphism of simplicial sets with the minimal markings.
example : weakSaturation.{u} flatBoundaryGenerators.{u} (flat.map Λ[3, 0].ι) :=
  weakSaturation_flatBoundaryGenerators_flat_map _

-- (A2): the pushout-product of `(Δ¹)♭ ⟶ (Δ¹)♯` with an inner horn is an isomorphism.
example : (edgeMarkingPushoutObjObj.{u} Λ[3, 1].ι (exists_horn_ι_app_eq 1)).ι = 𝟙 _ :=
  rfl

-- (B1): a prism generator against a boundary inclusion.
example (n m : ℕ) : markedAnodyne.{u}
    (Arrow.mk (markedPrismInclusion (flat.obj Δ[n]) (SSet.boundary n)) □
      Arrow.mk (flat.map (SSet.boundary m).ι)).hom :=
  markedAnodyne_pushoutProduct_markedPrismInclusion_flat_boundary n m

-- (C2), (D2): the pushout-product of `(Δ¹)♭ ⟶ (Δ¹)♯` with itself marks the edges with a
-- degenerate component, and not the diagonal.
example : (edgeMarkingSquarePushoutObjObj.{u}).pt = squareMarked squareSides :=
  rfl

example : squareSides (0, 0) (0, 1) ∧ ¬ squareSides (0, 0) (1, 1) := by
  decide

example : markedAnodyne.{u}
    (Arrow.mk (flatToSharp.app Δ[1]) □ Arrow.mk (flatToSharp.app Δ[1])).hom :=
  markedAnodyne_pushoutProduct_flatToSharp_flatToSharp

end

end MarkedPushoutProductsImportTests
