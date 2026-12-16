import HigherToposTheory

/-! HTT Proposition 3.1.2.3 through the public import: the pushout-product of a marked anodyne map
with a cofibration is marked anodyne. Run with
`lake env lean -DwarningAsError=true tests/MarkedPushoutProducts.lean` after building the Book.

The witnesses are generators of Definition 3.1.1.1 and of the cofibrations, a last horn
generator (2), which is not among the generators used in the proof, and a map that changes both
the simplices and the marking. -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty HigherToposTheory
  HigherToposTheory.MarkedSSet
open scoped Simplicial

universe u

namespace MarkedPushoutProductsTests

noncomputable section

/-! Cartesian closedness. -/

example : MonoidalClosed MarkedSSet.{u} := inferInstance

-- The internal hom is the explicit construction.
example (X Y : MarkedSSet.{u}) : (ihom X).obj Y = ihomObj X Y :=
  rfl

-- Maps `X × Z ⟶ Y` are maps from `Z` to the internal hom, by transposing the underlying maps of
-- simplicial sets.
example (X Y Z : MarkedSSet.{u}) (φ : X ⊗ Z ⟶ Y) :
    (ihom.adjunction X).homEquiv Z Y φ = ihomEquiv Z φ := by
  rw [ihom_adjunction_homEquiv]
  rfl

example (X Y Z : MarkedSSet.{u}) (φ : X ⊗ Z ⟶ Y) :
    (ihomEquiv Z φ).hom ≫ (ihomSubcomplex X Y).ι = curry (tensorHomUnderlying φ) :=
  curryHom_hom_ι φ

-- An edge of the internal hom is marked when its transpose `X × (Δ¹)♯ ⟶ Y` preserves markings.
example (X Y : MarkedSSet.{u}) (e : (Δ[1] : SSet.{u}) ⟶ (ihomSubcomplex X Y : SSet.{u})) :
    e ∈ ((ihom X).obj Y).marked ↔
      IsMarkedTensorHom X (sharp.obj Δ[1]) Y (uncurry (e ≫ (ihomSubcomplex X Y).ι)) :=
  Iff.rfl

/-! The generators of the cofibrations. -/

example : weakSaturation.{u} cofibrationGenerators.{u} = cofibrations :=
  weakSaturation_cofibrationGenerators

example (n : ℕ) : cofibrationGenerators.{u} (flat.map (SSet.boundary n).ι) :=
  Or.inl ⟨n⟩

example : cofibrationGenerators.{u} (flatToSharp.app Δ[1]) :=
  Or.inr ⟨⟩

-- `(Λ²₁)♭ ⟶ (Δ²)♯` adds a simplex and marks edges.
theorem cofibrations_horn_flat_sharp :
    cofibrations.{u} (flat.map Λ[2, 1].ι ≫ flatToSharp.app Δ[2]) :=
  (cofibrations_iff _).2 (inferInstanceAs (Mono (Λ[2, 1].ι ≫ 𝟙 _)))

example : weakSaturation.{u} cofibrationGenerators.{u}
    (flat.map Λ[2, 1].ι ≫ flatToSharp.app Δ[2]) := by
  rw [weakSaturation_cofibrationGenerators]
  exact cofibrations_horn_flat_sharp

/-! Proposition 3.1.2.3. -/

-- (A1): an inner horn against a boundary inclusion.
example : markedAnodyne.{u}
    (Arrow.mk (flat.map Λ[2, 1].ι) □ Arrow.mk (flat.map (SSet.boundary 3).ι)).hom :=
  markedAnodyne_pushoutProduct (markedAnodyne_flat_map_horn_ι (by decide) (by decide))
    ((cofibrations_iff _).2 (inferInstanceAs (Mono (SSet.boundary 3).ι)))

-- (C2): the composition generator against `(Δ¹)♭ ⟶ (Δ¹)♯`.
example : markedAnodyne.{u}
    (Arrow.mk (markSubcomplexToSharp Λ[2, 1]) □ Arrow.mk (flatToSharp.app Δ[1])).hom :=
  markedAnodyne_pushoutProduct markedAnodyne_markSubcomplexToSharp_horn_two_one
    ((cofibrations_iff _).2 (inferInstanceAs (Mono (𝟙 (Δ[1] : SSet.{u})))))

-- (D2): a Kan generator against `(Δ¹)♭ ⟶ (Δ¹)♯`.
example (K : SSet.{u}) [K.KanComplex] : markedAnodyne.{u}
    (Arrow.mk (flatToSharp.app K) □ Arrow.mk (flatToSharp.app Δ[1])).hom :=
  markedAnodyne_pushoutProduct (markedAnodyne_flatToSharp K)
    ((cofibrations_iff _).2 (inferInstanceAs (Mono (𝟙 (Δ[1] : SSet.{u})))))

-- A last horn generator (2) against a cofibration that adds a simplex and marks edges.
example (n : ℕ) : markedAnodyne.{u}
    (Arrow.mk (lastHornInclusion n) □
      Arrow.mk (flat.map Λ[2, 1].ι ≫ flatToSharp.app Δ[2])).hom :=
  markedAnodyne_pushoutProduct (markedAnodyne_lastHornInclusion n) cofibrations_horn_flat_sharp

-- Any choice of the pushout.
example {A B C D : MarkedSSet.{u}} {f : A ⟶ B} (hf : markedAnodyne f) {g : C ⟶ D}
    (hg : cofibrations g) (sq : (curriedTensor MarkedSSet.{u}).PushoutObjObj f g) :
    markedAnodyne sq.ι :=
  markedAnodyne_pushoutObjObj_ι hf hg sq

-- Products with a marked simplicial set.
example (Z : MarkedSSet.{u}) : markedAnodyne.{u} (flat.map Λ[3, 2].ι ▷ Z) :=
  markedAnodyne_whiskerRight (markedAnodyne_flat_map_horn_ι (by decide) (by decide)) Z

example (Z : MarkedSSet.{u}) : markedAnodyne.{u} (Z ◁ markSubcomplexToSharp Λ[2, 1]) :=
  markedAnodyne_whiskerLeft markedAnodyne_markSubcomplexToSharp_horn_two_one Z

/-! The square of case (B2). -/

-- The pushout-product of `{1}♯ ⟶ (Δ¹)♯` with `(Δ¹)♭ ⟶ (Δ¹)♯` marks the edges `Δ¹ × {i}` and
-- `{1} × Δ¹`, but neither the diagonal nor `{0} × Δ¹`.
example : squareTerminalSides (0, 0) (1, 0) ∧ squareTerminalSides (1, 0) (1, 1) ∧
    ¬ squareTerminalSides (0, 0) (1, 1) ∧ ¬ squareTerminalSides (0, 0) (0, 1) := by
  decide

example : (terminalEndpointSquarePushoutObjObj.{u}).pt = squareMarked squareTerminalSides :=
  rfl

example : markedAnodyne.{u}
    (Arrow.mk terminalEndpointInclusion □ Arrow.mk (flatToSharp.app Δ[1])).hom :=
  markedAnodyne_pushoutProduct_terminalEndpointInclusion_flatToSharp

end

end MarkedPushoutProductsTests
