module

import HigherToposTheory.Chapter4.FatJoin

/-!
Narrow-import witnesses for HTT Definition 4.2.1.1. Run with
`lake env lean -DwarningAsError=true tests/FatJoinImports.lean` after building the Book.

The module alone supplies the fat join with its three-piece universal property, functoriality,
its vertices and the descent of cylinder homotopies, the comparison with the join and its
naturality, the identification with the shared point fat join, and invariance under categorical
equivalences. This file is itself a module, so it sees
only what the module exports.
-/

open CategoryTheory MonoidalCategory SSet HigherToposTheory
open CartesianMonoidalCategory (fst snd)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace FatJoinImportTests

noncomputable section

example (X Y : SSet.{u}) : fatJoin X Y = fatJoinBifunctor.obj (X, Y) := rfl

example (X Y : SSet.{u}) : SSet.ι₀ ≫ fatJoinCylinder X Y = fst X Y ≫ fatJoinInl X Y :=
  ι₀_fatJoinCylinder X Y

example (X Y : SSet.{u}) : SSet.ι₁ ≫ fatJoinCylinder X Y = snd X Y ≫ fatJoinInr X Y :=
  ι₁_fatJoinCylinder X Y

example {X Y Z : SSet.{u}} {φ ψ : fatJoin X Y ⟶ Z}
    (hl : fatJoinInl X Y ≫ φ = fatJoinInl X Y ≫ ψ)
    (hc : fatJoinCylinder X Y ≫ φ = fatJoinCylinder X Y ≫ ψ)
    (hr : fatJoinInr X Y ≫ φ = fatJoinInr X Y ≫ ψ) : φ = ψ :=
  fatJoin.hom_ext hl hc hr

example {X Y X' Y' X'' Y'' : SSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y') (f' : X' ⟶ X'')
    (g' : Y' ⟶ Y'') :
    fatJoin.map (f ≫ f') (g ≫ g') = fatJoin.map f g ≫ fatJoin.map f' g' :=
  fatJoin.map_comp f g f' g'

example {X Y : SSet.{u}} {n : ℕ} (x : X _⦋n⦌) (y : Y _⦋n⦌) (t : (Δ[1] : SSet.{u}) _⦋n⦌) :
    (fatJoinCylinderComparison X Y).app (Opposite.op ⦋n⦌) ((x, y), t) =
      (LeanFormalizations.Quasicategories.cylinderToJoinBlocks (𝟙 ⦋n⦌) (𝟙 ⦋n⦌) ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (yonedaEquiv.symm x ×ₘ yonedaEquiv.symm y)).app _ (t, yonedaEquiv (𝟙 Δ[n])) :=
  fatJoinCylinderComparison_app x y t

example {X Y : SSet.{u}} {n : ℕ} (x : X _⦋n⦌) (y : Y _⦋n⦌) (t : (Δ[1] : SSet.{u}) _⦋n⦌)
    (i : Fin (n + 1)) (ht : t i = 0) :
    (simplicialJoin X Y).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op
        ((fatJoinCylinderComparison X Y).app (Opposite.op ⦋n⦌) ((x, y), t)) =
      (simplicialJoinInl X Y).app (Opposite.op ⦋0⦌)
        (X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op x) :=
  fatJoinCylinderComparison_vertex_of_eq_zero x y t i ht

example {X Y : SSet.{u}} {n : ℕ} (x : X _⦋n⦌) (y : Y _⦋n⦌) (t : (Δ[1] : SSet.{u}) _⦋n⦌)
    (i : Fin (n + 1)) (ht : t i = 1) :
    (simplicialJoin X Y).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op
        ((fatJoinCylinderComparison X Y).app (Opposite.op ⦋n⦌) ((x, y), t)) =
      (simplicialJoinInr X Y).app (Opposite.op ⦋0⦌)
        (Y.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op y) :=
  fatJoinCylinderComparison_vertex_of_eq_one x y t i ht

example (X Y : SSet.{u}) : fatJoinInl X Y ≫ fatJoinComparison X Y = simplicialJoinInl X Y :=
  fatJoinInl_comparison X Y

example (X Y : SSet.{u}) : fatJoinInr X Y ≫ fatJoinComparison X Y = simplicialJoinInr X Y :=
  fatJoinInr_comparison X Y

example {X Y X' Y' : SSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y') :
    fatJoin.map f g ≫ fatJoinComparison X' Y' =
      fatJoinComparison X Y ≫ simplicialJoinBifunctor.map (f ×ₘ g) :=
  fatJoinComparison_naturality f g

example {X Y Z : SSet.{u}} (x₀ : X _⦋0⦌) (y₀ : Y _⦋0⦌) {φ ψ : fatJoin X Y ⟶ Z}
    (h : fatJoinCylinder X Y ≫ φ = fatJoinCylinder X Y ≫ ψ) : φ = ψ :=
  fatJoin.hom_ext_of_cylinder x₀ y₀ h

-- Every vertex comes from one of the two factors, with no hypothesis on them.
example {X Y : SSet.{u}} (v : (fatJoin X Y) _⦋0⦌) :
    (∃ x, (fatJoinInl X Y).app _ x = v) ∨ ∃ y, (fatJoinInr X Y).app _ y = v :=
  fatJoin.vertex_cases v

example {X Y Z : SSet.{u}} (a : X ⟶ Z) (K : ((X ⊗ Y) ⊗ Δ[1]) ⊗ Δ[1] ⟶ Z) (b : Y ⟶ Z)
    (h₀ : (SSet.ι₀ ▷ Δ[1]) ≫ K = fst _ _ ≫ fst X Y ≫ a)
    (h₁ : (SSet.ι₁ ▷ Δ[1]) ≫ K = fst _ _ ≫ snd X Y ≫ b) :
    (fatJoinCylinder X Y ▷ Δ[1]) ≫ fatJoinDeformation a K b h₀ h₁ = K ∧
      (fatJoinInl X Y ▷ Δ[1]) ≫ fatJoinDeformation a K b h₀ h₁ = fst _ _ ≫ a ∧
      (fatJoinInr X Y ▷ Δ[1]) ≫ fatJoinDeformation a K b h₀ h₁ = fst _ _ ≫ b ∧
      ∀ v, ∃ z, cylinderEdge (fatJoinDeformation a K b h₀ h₁) v = Z.σ 0 z :=
  ⟨fatJoinCylinder_whiskerRight_fatJoinDeformation a K b h₀ h₁,
    fatJoinInl_whiskerRight_fatJoinDeformation a K b h₀ h₁,
    fatJoinInr_whiskerRight_fatJoinDeformation a K b h₀ h₁,
    cylinderEdge_fatJoinDeformation a K b h₀ h₁⟩

example (T : SSet.{u}) : categoricalEquivalences (fatJoinComparison Δ[0] T) :=
  categoricalEquivalences_fatJoinComparison_point T

example (X Y : SSet.{u}) : Mono (fatJoinUpperEnd X Y) := inferInstance

example {X Y X' Y' : SSet.{u}} {f : X ⟶ X'} {g : Y ⟶ Y'} (hf : categoricalEquivalences f)
    (hg : categoricalEquivalences g) : categoricalEquivalences (fatJoin.map f g) :=
  categoricalEquivalences_fatJoin_map hf hg

end

end FatJoinImportTests

/-! Resolve these names explicitly to keep the name checks that `#print axioms` used to
perform. -/
example : List Lean.Name := [
  ``HigherToposTheory.fatJoin.hom_ext,
  ``HigherToposTheory.fatJoin.map_comp,
  ``HigherToposTheory.fatJoin.map_comm,
  ``HigherToposTheory.fatJoinPointIso_naturality,
  ``HigherToposTheory.fatJoinComparison_naturality,
  ``HigherToposTheory.fatJoinCylinderComparison_app,
  ``HigherToposTheory.fatJoinCylinderComparison_vertex_of_eq_zero,
  ``HigherToposTheory.fatJoinCylinderComparison_vertex_of_eq_one,
  ``HigherToposTheory.fatJoinCylinderComparison_comp_projection,
  ``HigherToposTheory.fatJoinPointIso_hom_comp_pointFatJoinComparison,
  ``HigherToposTheory.categoricalEquivalences_fatJoinComparison_point,
  ``HigherToposTheory.categoricalEquivalences_fatJoin_map,
  ``HigherToposTheory.isCategoricalEquivalence_fatJoin_map,
  ``HigherToposTheory.fatJoin.hom_ext_of_cylinder,
  ``HigherToposTheory.fatJoin.vertex_cases,
  ``HigherToposTheory.cylinderEdge_fatJoinDeformation]
