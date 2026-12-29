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

example (X Y : SSet.{u}) : Mono (fatJoinUpperEnd X Y) := inferInstance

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

example : List Lean.Name := [
  ``HigherToposTheory.ι₀_fatJoinCylinder,
  ``HigherToposTheory.ι₁_fatJoinCylinder,
  ``HigherToposTheory.fatJoinInl_comparison,
  ``HigherToposTheory.fatJoinInr_comparison]
