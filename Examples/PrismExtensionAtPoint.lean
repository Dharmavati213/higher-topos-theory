module

import HigherToposTheory.Chapter4.CartesianPrismExtension

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MorphismProperty SSet
  HigherToposTheory HigherToposTheory.MarkedSSet HigherToposTheory.LastHornPrism
open scoped Simplicial

universe u

namespace CartesianPrismExtensionImportTests

noncomputable section

/-! ### The lemma for `A = Δ⁰` -/

/-- With `A = Δ⁰` the hypothesis is a single Cartesian edge `Δ^{n, n+1} × {1}`. -/
theorem exists_lift_point {Y S : SSet.{u}} {q : Y ⟶ S} (hq : IsCartesianFibration q) (n : ℕ)
    (f₀ : (lastHornBoundaryPrism (n + 1) : SSet.{u}) ⟶ Y) (g : Δ[n + 1] ⊗ Δ[1] ⟶ S)
    (w : f₀ ≫ q = (lastHornBoundaryPrism (n + 1)).ι ≫ g)
    (hf₀ : IsCartesianEdge q (lastHornBoundaryPrismEdge n ≫ f₀)) :
    ∃ f : Δ[n + 1] ⊗ Δ[1] ⟶ Y, (lastHornBoundaryPrism (n + 1)).ι ≫ f = f₀ ∧ f ≫ q = g := by
  let B := lastHornBoundaryPrism.{u} (n + 1)
  let t := stdSimplex.isTerminalObj₀.{u}
  obtain ⟨f, h₁, h₂⟩ := exists_lift_lastHornBoundaryPrism (A := Δ[0]) hq n (snd _ _ ≫ f₀)
    (snd _ _ ≫ g) (by rw [Category.assoc, w, whiskerLeft_snd_assoc])
    (fun _ ↦ by rwa [lift_snd_assoc])
  refine ⟨lift (t.from _) (𝟙 _) ≫ f, ?_, ?_⟩
  · have h : B.ι ≫ lift (t.from _) (𝟙 _) = lift (t.from _) (𝟙 _) ≫ (Δ[0] ◁ B.ι) :=
      CartesianMonoidalCategory.hom_ext _ _ (t.hom_ext _ _) (by simp)
    rw [← Category.assoc, h, Category.assoc, h₁, lift_snd_assoc, Category.id_comp]
  · rw [Category.assoc, h₂, lift_snd_assoc, Category.id_comp]

end

end CartesianPrismExtensionImportTests
