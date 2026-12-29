module

import HigherToposTheory.Chapter2.EquivalenceCylinderBoundaryReduction
import HigherToposTheory.Chapter2.LeftFibrationEquivalences
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# A relative equivalence cylinder with distinct endpoints

The domain is a single endpoint of the standard edge. The input cylinder
runs along the walking isomorphism, and its target comes from an actual
map out of the point. The reduction preserves this entire input cylinder.
-/

open CategoryTheory CartesianMonoidalCategory MonoidalCategory Opposite SSet
open HigherToposTheory HigherToposTheory.EquivalenceCylinderBoundaryReduction
open scoped Simplicial

noncomputable section

local instance : Quasicategory coherentIso.{0} :=
  inferInstanceAs (Quasicategory (nerve WalkingIso))

private abbrev edge : (Δ[1] : SSet.{0}) ⟶ coherentIso :=
  SSet.yonedaEquiv.symm coherentIso.hom.edge

private abbrev inputCylinder : (Δ[0] : SSet.{0}) ⊗ Δ[1] ⟶ coherentIso :=
  snd _ _ ≫ edge

private abbrev p : (Δ[0] : SSet.{0}) ⟶ coherentIso := SSet.const coherentIso.x₁

private abbrev g : (Δ[1] : SSet.{0}) ⟶ coherentIso := SSet.const coherentIso.x₀

private theorem inputCylinder_equivalence : IsEquivalenceCylinder inputCylinder := by
  apply (isEquivalenceCylinder_iff _).2
  intro t
  have ht : cylinderEdge inputCylinder t = coherentIso.hom.edge := by
    simp only [cylinderEdge, lift_snd_assoc, Category.id_comp, edge, Equiv.apply_symm_apply]
  rw [ht]
  exact (isIso_homMk_iff_nonempty_invStruct _).2 ⟨coherentIso.invStructHom.ofEq rfl⟩

private theorem source_eq : ι₀ ≫ inputCylinder = stdSimplex.δ (1 : Fin 2) ≫ g := by
  change lift (𝟙 (Δ[0] : SSet.{0})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
    snd _ _ ≫ edge = stdSimplex.δ (1 : Fin 2) ≫ SSet.const _
  rw [lift_snd_assoc, SSet.const_comp, SSet.comp_const]
  rfl

private theorem target_eq : ι₁ ≫ inputCylinder = p := by
  change lift (𝟙 (Δ[0] : SSet.{0})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫
    snd _ _ ≫ edge = _
  rw [lift_snd_assoc, SSet.const_comp]
  rfl

example (hBoundary : ∀ n, HasEquivalenceCylinderExtension p (boundary.{0} n).ι) :
    ∃ (f : (Δ[1] : SSet.{0}) ⟶ Δ[0]) (H : (Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ coherentIso),
      IsEquivalenceCylinder H ∧ ι₀ ≫ H = g ∧ ι₁ ≫ H = f ≫ p ∧
      stdSimplex.δ (1 : Fin 2) ≫ f = 𝟙 _ ∧
      (stdSimplex.δ (1 : Fin 2) ▷ (Δ[1] : SSet.{0})) ≫ H = inputCylinder ∧
      ι₀ ≫ H ≠ ι₁ ≫ H := by
  obtain ⟨f, H, hH, hs, ht, hf, hi⟩ :=
    hasEquivalenceCylinderExtension_of_boundaries p (stdSimplex.δ (1 : Fin 2)) hBoundary
      (𝟙 _) g inputCylinder inputCylinder_equivalence source_eq (by simpa using target_eq)
  refine ⟨f, H, hH, hs, ht, hf, hi, ?_⟩
  rw [hs, ht, SSet.comp_const]
  intro e
  let v := stdSimplex.obj₀Equiv.{0}.symm (0 : Fin 2)
  have hx : coherentIso.x₀ = coherentIso.x₁ :=
    congrArg (fun z : (Δ[1] : SSet.{0}) ⟶ coherentIso ↦ z.app (op ⦋0⦌) v) e
  exact Bool.false_ne_true
    (congrArg (fun x : coherentIso.{0} _⦋0⦌ ↦ WalkingIso.equivBool (x.obj 0)) hx)
