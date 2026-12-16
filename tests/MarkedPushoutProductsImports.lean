import HigherToposTheory.Chapter3.MarkedInternalHom
import HigherToposTheory.Chapter3.MarkedCofibrationGenerators
import HigherToposTheory.Chapter3.MarkedPushoutProducts

/-!
Narrow-import regressions for HTT Proposition 3.1.2.3, the Cartesian closed structure of
`Set⁺_Δ` and the generators of its cofibrations. Run with
`lake env lean -DwarningAsError=true tests/MarkedPushoutProductsImports.lean` after building the
Book.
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

example (T : MorphismProperty MarkedSSet.{u}) (g : Arrow MarkedSSet.{u}) :
    IsWeaklySaturated.{u} (fun _ _ f ↦ T.llp (Arrow.mk f □ g).hom) :=
  isWeaklySaturated_pushoutProduct_left T g

example (T : MorphismProperty MarkedSSet.{u}) (f : Arrow MarkedSSet.{u}) :
    IsWeaklySaturated.{u} (fun _ _ g ↦ T.llp (f □ Arrow.mk g).hom) :=
  isWeaklySaturated_pushoutProduct_right T f

/-! ### The cofibrations -/

example : weakSaturation.{u} cofibrationGenerators.{u} = cofibrations :=
  weakSaturation_cofibrationGenerators

-- A monomorphism of simplicial sets with the minimal markings.
example : weakSaturation.{u} flatBoundaryGenerators.{u} (flat.map Λ[3, 0].ι) :=
  weakSaturation_flatBoundaryGenerators_flat_map _

-- A map that only marks edges.
example (K : SSet.{u}) : weakSaturation.{u} edgeMarkingGenerator.{u} (flatToSharp.app K) :=
  have : IsIso (flatToSharp.app K).hom := inferInstanceAs (IsIso (𝟙 K))
  weakSaturation_edgeMarkingGenerator_of_isIso_hom _

/-! ### Proposition 3.1.2.3 -/

example : weakSaturation.{u} markedAnodynePrismGenerators.{u} = markedAnodyne :=
  weakSaturation_markedAnodynePrismGenerators

example {A B C D : MarkedSSet.{u}} {f : A ⟶ B} (hf : markedAnodyne f) {g : C ⟶ D}
    (hg : cofibrations g) : markedAnodyne.{u} (Arrow.mk f □ Arrow.mk g).hom :=
  markedAnodyne_pushoutProduct hf hg

-- The cases for the generators of the cofibrations.
example {A B : MarkedSSet.{u}} {f : A ⟶ B} (hf : markedAnodyne f) (m : ℕ) :
    markedAnodyne.{u} (Arrow.mk f □ Arrow.mk (flat.map (SSet.boundary m).ι)).hom :=
  markedAnodyne_pushoutProduct_flat_boundary hf m

example {A B : MarkedSSet.{u}} {f : A ⟶ B} (hf : markedAnodyne f) :
    markedAnodyne.{u} (Arrow.mk f □ Arrow.mk (flatToSharp.app Δ[1])).hom :=
  markedAnodyne_pushoutProduct_flatToSharp hf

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
