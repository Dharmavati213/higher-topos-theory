import HigherToposTheory.Chapter3.MarkedPrismGenerators

/-!
Narrow-import regressions for HTT Proposition 3.1.1.5. Run with
`lake env lean -DwarningAsError=true tests/MarkedPrismGeneratorsImports.lean` after building the
Book.
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty SSet HigherToposTheory
  HigherToposTheory.MarkedSSet
open scoped Simplicial

universe u

namespace MarkedPrismGeneratorsImportTests

noncomputable section

/-! ### The classes -/

-- (2′): the prism `((∂Δⁿ)♭ × (Δ¹)♯) ∪ ((Δⁿ)♭ × {1}♯) ⊆ (Δⁿ)♭ × (Δ¹)♯`, with the marking induced
-- from the product.
example (n : ℕ) : markedPrismInclusions.{u} (markedPrismInclusion (flat.obj Δ[n]) (boundary n)) :=
  ⟨n⟩

example (n : ℕ) : (markedPrism (flat.obj Δ[n]) (boundary n)).obj =
    ((boundary n).unionProd terminalEndpoint.{u} : SSet.{u}) :=
  rfl

example (n : ℕ) (e : (Δ[1] : SSet.{u}) ⟶ ((boundary n).unionProd terminalEndpoint.{u} : SSet.{u})) :
    e ∈ (markedPrism (flat.obj Δ[n]) (boundary n)).marked ↔
      e ≫ ((boundary n).unionProd terminalEndpoint).ι ∈ (flat.obj Δ[n] ⊗ sharp.obj Δ[1]).marked :=
  Iff.rfl

-- (2″): the same prism on any simplicial subset `A ⊆ B`.
example {B : SSet.{u}} (A : B.Subcomplex) :
    relativeMarkedPrismInclusions.{u} (markedPrismInclusion (flat.obj B) A) :=
  ⟨(⟨B, A⟩ : Σ B : SSet.{u}, B.Subcomplex)⟩

example : markedPrismInclusions.{u} ≤ relativeMarkedPrismInclusions :=
  markedPrismInclusions_le_relativeMarkedPrismInclusions

-- The prism is the pushout `(A♭ × (Δ¹)♯) ⊔_{A♭ × {1}♯} (B♭ × {1}♯)` in `Set⁺_Δ`, and its inclusion
-- is the pushout-product of `A♭ ⟶ B♭` with `{1}♯ ⟶ (Δ¹)♯`.
example {B : SSet.{u}} (A : B.Subcomplex) :
    IsPushout (flat.map A.ι ▷ sharp.obj (terminalEndpoint : SSet.{u}))
      (flat.obj (A : SSet.{u}) ◁ sharp.map terminalEndpoint.ι) (markedPrismι₁ A)
      (markedPrismι₂ A) :=
  isPushout_markedPrism A

example {B : SSet.{u}} (A : B.Subcomplex) :
    Arrow.mk (markedPrismInclusion (flat.obj B) A) ≅
      Arrow.mk (flat.map A.ι) □ Arrow.mk (sharp.map terminalEndpoint.ι) :=
  markedPrismInclusionIso A

/-! ### The retractions -/

-- The source's retraction `(m, i) ↦ n` if `(m, i) = (n - 1, 1)`, else `m`, in the Book's indexing
-- of `Δⁿ⁺¹`.
example (n : ℕ) : lastHornFold n ((Fin.last n).castSucc, 1) = Fin.last (n + 1) := by
  simp [lastHornFold_apply]

example (n : ℕ) (a : Fin (n + 2)) (h : a ≠ (Fin.last n).castSucc) (i : Fin 2) :
    lastHornFold n (a, i) = a := by
  simp [lastHornFold_apply, h]

-- Each last horn inclusion is a retract of the prism on it.
example (n : ℕ) :
    RetractArrow (lastHornInclusion.{u} n)
      (markedPrismInclusion (stdSimplexFinalEdgeMarked n) Λ[n + 1, Fin.last (n + 1)]) :=
  lastHornPrismRetract n

-- The first last horn `{1} ⊆ (Δ¹)♯` is a retract of a map of type (2″).
example :
    RetractArrow (lastHornInclusion.{u} 0)
      (markedPrismInclusion (flat.obj Δ[0 + 1]) Λ[0 + 1, Fin.last (0 + 1)]) :=
  lastHornInclusionZeroRetract

example : relativeMarkedPrismInclusions.{u}
    (markedPrismInclusion (flat.obj Δ[0 + 1]) Λ[0 + 1, Fin.last (0 + 1)]) :=
  markedPrismInclusion_mem_relativeMarkedPrismInclusions _ _

/-! ### Proposition 3.1.1.5 -/

example : weakSaturation.{u} relativeMarkedPrismInclusions.{u} =
    weakSaturation.{u} markedPrismInclusions.{u} :=
  weakSaturation_relativeMarkedPrismInclusions

example : weakSaturation.{u} lastHornGenerators.{u} ≤
    weakSaturation.{u} markedPrismInclusions.{u} :=
  weakSaturation_lastHornGenerators_le

example : weakSaturation.{u} markedPrismInclusions.{u} ≤
    weakSaturation.{u} (innerHornGenerators ⊔ lastHornGenerators) :=
  weakSaturation_markedPrismInclusions_le_innerAndLastHornSaturation

example : relativeMarkedPrismInclusions.{u} ≤
    weakSaturation.{u} (innerHornGenerators ⊔ lastHornGenerators) :=
  relativeMarkedPrismInclusions_le_innerAndLastHornSaturation

example : relativeMarkedPrismInclusions.{u} ≤ markedAnodyne :=
  relativeMarkedPrismInclusions_le_markedAnodyne

end

end MarkedPrismGeneratorsImportTests

/-! The tests above do not name these declarations directly. Resolving their names
checks that they stay available through this file's imports. -/
example : List Lean.Name := [
  ``HigherToposTheory.MarkedSSet.weakSaturation_relativeMarkedPrismInclusions,
  ``HigherToposTheory.MarkedSSet.weakSaturation_lastHornGenerators_le,
  ``HigherToposTheory.MarkedSSet.weakSaturation_markedPrismInclusions_le_innerAndLastHornSaturation,
  ``HigherToposTheory.MarkedSSet.relativeMarkedPrismInclusions_le_innerAndLastHornSaturation,
  ``HigherToposTheory.MarkedSSet.relativeMarkedPrismInclusions_le_markedAnodyne,
  ``HigherToposTheory.MarkedSSet.lastHornInclusionZeroRetract,
  ``HigherToposTheory.MarkedSSet.lastHornPrismRetract,
  ``HigherToposTheory.MarkedSSet.markedPrismInclusionIso]
