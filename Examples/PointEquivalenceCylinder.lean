module

import HigherToposTheory.Chapter2.PointEquivalenceCylinder
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences
import LeanFormalizations.Quasicategories.CategoricalEquivalences
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Lifting a point in the essential image but outside the strict image

The source inclusion into the walking isomorphism misses its other vertex.
The dimension-zero extension connects that vertex to the image with a
cylinder having two distinct endpoints.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory
open scoped Simplicial

noncomputable section

local instance : Quasicategory (Δ[0] : SSet.{0}) :=
  (quasicategory_iff_of_isTerminal (𝟙 _) stdSimplex.isTerminalObj₀).2
    ⟨innerFibrations.of_isIso _⟩

local instance : Quasicategory coherentIso.{0} :=
  inferInstanceAs (Quasicategory (nerve WalkingIso))

private abbrev g : (Δ[0] : SSet.{0}) ⟶ coherentIso := SSet.const coherentIso.x₁

private abbrev p : (Δ[0] : SSet.{0}) ⟶ coherentIso := coherentIso.sourceInclusion

private abbrev H₀ : (∂Δ[0] : SSet.{0}) ⊗ Δ[1] ⟶ coherentIso := SSet.const coherentIso.x₁

example :
    ∃ H : (Δ[0] : SSet.{0}) ⊗ Δ[1] ⟶ coherentIso,
      IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv (curry H)))) ∧
      ι₀ ≫ H = g ∧ ι₁ ≫ H = p ∧
      ((boundary 0).ι ▷ Δ[1]) ≫ H = H₀ ∧ ι₀ ≫ H ≠ ι₁ ≫ H := by
  have hp := SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences p
    coherentIso.categoricalEquivalence_sourceInclusion
  let f₀ := stdSimplex.isTerminalObj₀.{0}.from (∂Δ[0] : SSet.{0})
  obtain ⟨f, H, hH, hs, ht, _, hi⟩ := exists_equivalenceCylinder_boundaryZero p hp f₀ g H₀
  have hf : f = 𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [hf, Category.id_comp] at ht
  refine ⟨H, hH, hs, ht, hi, ?_⟩
  rw [hs, ht]
  intro h
  have hc : (SSet.const coherentIso.x₁ : (Δ[0] : SSet.{0}) ⟶ coherentIso) =
      SSet.const coherentIso.x₀ := h.trans coherentIso.sourceInclusion_eq_const
  have hx := congrArg (SSet.yonedaEquiv (n := ⦋0⦌)) hc
  rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at hx
  exact Bool.false_ne_true
    (congrArg (fun x : coherentIso.{0} _⦋0⦌ ↦ WalkingIso.equivBool (x.obj 0)) hx.symm)
