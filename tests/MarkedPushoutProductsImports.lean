import HigherToposTheory.Chapter3.MarkedInternalHom
import HigherToposTheory.Chapter3.MarkedCofibrationGenerators
import HigherToposTheory.Chapter3.MarkedPushoutProducts

/-!
Import checks for HTT Proposition 3.1.2.3, the Cartesian closed structure of
`Set⁺_Δ` and the generators of its cofibrations.
See `Examples/MarkingSquare.lean` for witnesses.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty HigherToposTheory
  HigherToposTheory.MarkedSSet
open scoped Simplicial

universe u

namespace MarkedPushoutProductsImportTests

noncomputable section

/-! ### The internal hom -/

example (X : MarkedSSet.{u}) : tensorLeft X ⊣ ihom X :=
  ihom.adjunction X

example (X Y : MarkedSSet.{u}) : ((ihom X).obj Y).obj = (ihomSubcomplex X Y : SSet.{u}) :=
  rfl

-- An `n`-simplex of the internal hom is a map `X × (Δⁿ)♭ ⟶ Y`.
example (X Y : MarkedSSet.{u}) (n : ℕ) (x : ((ihom X.obj).obj Y.obj) _⦋n⦌) :
    x ∈ (ihomSubcomplex X Y).obj _ ↔
      IsMarkedTensorHom X (flat.obj Δ[n]) Y (uncurry (SSet.yonedaEquiv.symm x)) :=
  mem_ihomSubcomplex_iff X Y x

example (X Y Z : MarkedSSet.{u}) (φ : X ⊗ Z ⟶ Y) : uncurryHom (curryHom φ) = φ :=
  (ihomEquiv Z).left_inv φ

-- A marked edge is a map out of `(Δ¹)♯`.
example (Z : MarkedSSet.{u}) (e : (Δ[1] : SSet.{u}) ⟶ Z.obj) (he : e ∈ Z.marked) :
    (sharpEdge e he).hom = e :=
  rfl

/-! ### Two-variable weak saturation -/

/-! ### The cofibrations -/

example : List Lean.Name := [``weakSaturation_flatBoundaryGenerators_flat_map]

-- A map that only marks edges.
example (K : SSet.{u}) : weakSaturation.{u} edgeMarkingGenerator.{u} (flatToSharp.app K) :=
  have : IsIso (flatToSharp.app K).hom := inferInstanceAs (IsIso (𝟙 K))
  weakSaturation_edgeMarkingGenerator_of_isIso_hom _

/-! ### Proposition 3.1.2.3 -/

end

end MarkedPushoutProductsImportTests

example : List Lean.Name := [
  ``HigherToposTheory.MarkedSSet.isWeaklySaturated_pushoutProduct_left,
  ``HigherToposTheory.MarkedSSet.isWeaklySaturated_pushoutProduct_right,
  ``HigherToposTheory.MarkedSSet.weakSaturation_cofibrationGenerators,
  ``HigherToposTheory.MarkedSSet.weakSaturation_markedAnodynePrismGenerators,
  ``HigherToposTheory.MarkedSSet.markedAnodyne_pushoutProduct,
  ``HigherToposTheory.MarkedSSet.markedAnodyne_pushoutProduct_flat_boundary,
  ``HigherToposTheory.MarkedSSet.markedAnodyne_pushoutProduct_flatToSharp]
