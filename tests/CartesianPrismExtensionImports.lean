module

import HigherToposTheory.Chapter4.CartesianPrismExtension

/-!
Narrow-import witnesses for HTT Lemma 4.2.2.3. Run with
`lake env lean -DwarningAsError=true tests/CartesianPrismExtensionImports.lean` after building the
Book.

The module alone supplies the lemma, the marked anodyne inclusion behind it, and the three steps
of the filtration of `B ⊆ Δⁿ⁺¹ × Δ¹`. This file is itself a module, so it sees only what the module
exports.
-/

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

/-! ### The marked anodyne inclusion -/

example (n : ℕ) (A : SSet.{u}) : markedAnodyne.{u}
    (flat.obj A ◁ (lastHornPrismMarked n).comapHom (lastHornBoundaryPrism (n + 1)).ι) :=
  markedAnodyne_whiskerLeft (markedAnodyne_lastHornPrismMarked n) _

/-! ### The steps of the filtration -/

example (m : ℕ) : innerAnodyneExtensions.{u}
    (Subcomplex.homOfLE (lastHornBoundaryPrism_le_innerStage m)) :=
  innerAnodyne_innerStage m

example (m : ℕ) : (innerStage.{u} m).preimage (prismSimplex 0) = Λ[m + 2, Fin.last (m + 2)] := by
  rw [innerStage_eq_collapseHorn, collapseHorn_preimage]

example (n : ℕ) :
    MarkedSSet.finalEdge (n + 1) ≫ prismSimplex.{u} (0 : Fin (n + 2)) = lastHornPrismEdge n :=
  finalEdge_comp_prismSimplex_zero n

example : List Lean.Name := [
  ``HigherToposTheory.exists_lift_lastHornBoundaryPrism,
  ``HigherToposTheory.MarkedSSet.markedAnodyne_lastHornPrismMarked,
  ``HigherToposTheory.MarkedSSet.markedAnodyne_comapHomOfLE,
  ``HigherToposTheory.MarkedSSet.markedAnodyne_collapseHorn_le_top,
  ``HigherToposTheory.LastHornPrism.innerAnodyne_attachStage,
  ``HigherToposTheory.LastHornPrism.attachStage_preimage,
  ``HigherToposTheory.LastHornPrism.innerStage_eq_collapseHorn,
  ``HigherToposTheory.LastHornPrism.collapseHorn_sup_range]

end

end CartesianPrismExtensionImportTests
