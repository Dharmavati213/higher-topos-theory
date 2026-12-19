module

import HigherToposTheory.Chapter1.CoherentHornFactorization
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

open CategoryTheory EnrichedCategory HigherToposTheory SSet
open scoped Simplicial

namespace CoherentHornFactorizationExamples

noncomputable section

private abbrev face : ⦋2⦌ ⟶ ⦋3⦌ := SimplexCategory.δ (Fin.last 3)

private def inclusion : cosimplicialThickening.{0}.obj ⦋2⦌ ⟶
    cosimplicialThickening.{0}.obj ⦋3⦌ :=
  cosimplicialThickening.map face

private instance : Mono inclusion := by
  have h : inclusion ≫ cosimplicialThickening.map (SimplexCategory.σ (Fin.last 2)) =
      𝟙 _ := by
    have hs : face ≫ SimplexCategory.σ (Fin.last 2) = 𝟙 ⦋2⦌ :=
      SimplexCategory.δ_comp_σ_succ
    rw [inclusion, ← Functor.map_comp, hs]
    exact cosimplicialThickening.map_id _
  exact mono_of_mono_fac h

-- The ordinal coface is a split mono whose image misses the fourth object.
example : ¬ IsIso inclusion := by
  intro h
  have : IsIso inclusion := h
  have onto := surjective_of_epi (simplicialCategoryObjects.map inclusion)
  obtain ⟨x, hx⟩ := onto (SimplicialThickening.mk (ULift.up (Fin.last 3)))
  have hx' := congrArg (fun a : SimplicialThickening (ULift.{0} (Fin 4)) ↦ a.as.down) hx
  change (Fin.last 3).succAbove x.as.down = Fin.last 3 at hx'
  simp at hx'

private abbrev edge (j : Fin 3) : ⦋1⦌ ⟶ ⦋2⦌ := SimplexCategory.δ j

-- Both ambient edges end at vertex 2. Glue them in the ambient simplex.
private def ambientHorn : (Λ[2, 2] : SSet.{0}) ⟶ Δ[3] :=
  horn₂₂.isPushout.desc (stdSimplex.map (edge 1 ≫ face)) (stdSimplex.map (edge 0 ≫ face))
    (by
      change stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ _ =
        stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ _
      rw [← Functor.map_comp, ← Functor.map_comp]
      congr 1)

private def hornMap : coherentRealization.obj (Λ[2, 2] : SSet.{0}) ⟶
    cosimplicialThickening.obj ⦋3⦌ :=
  coherentRealization.map ambientHorn ≫ coherentRealizationStdSimplexIso.hom.app ⦋3⦌

private def cofaceMap (j : Fin 3) : coherentRealization.obj (Δ[1] : SSet.{0}) ⟶
    cosimplicialThickening.obj ⦋2⦌ :=
  coherentRealizationStdSimplexIso.hom.app ⦋1⦌ ≫ cosimplicialThickening.map (edge j)

private theorem ambientHorn_coface (j : Fin 3) (hj : j ≠ 2) :
    horn.ι 2 j hj ≫ ambientHorn = stdSimplex.map (edge j ≫ face) := by
  fin_cases j
  · exact horn₂₂.isPushout.inr_desc ..
  · exact horn₂₂.isPushout.inl_desc ..
  · exact (hj rfl).elim

private theorem cofaceMap_comp (j : Fin 3) (hj : j ≠ 2) :
    cofaceMap j ≫ inclusion = coherentRealization.map (horn.ι 2 j hj) ≫ hornMap := by
  rw [cofaceMap, inclusion, Category.assoc, ← Functor.map_comp, hornMap, ← Category.assoc,
    ← Functor.map_comp, ambientHorn_coface j hj]
  exact (coherentRealizationStdSimplexIso.hom.naturality (edge j ≫ face)).symm

-- The two cofaces are nonconstant and have distinct sources.
example :
    let F := cosimplicialThickening.{0}.map
    let first := SimplicialThickening.mk (ULift.up (0 : Fin 2))
    let last := SimplicialThickening.mk (ULift.up (1 : Fin 2))
    ((F (edge 1 ≫ face)).obj first).as.down = 0 ∧
      ((F (edge 0 ≫ face)).obj first).as.down = 1 ∧
      ((F (edge 1 ≫ face)).obj last).as.down = 2 ∧
      ((F (edge 0 ≫ face)).obj last).as.down = 2 :=
  ⟨rfl, rfl, rfl, rfl⟩

example :
    ∃! l, l ≫ inclusion = hornMap ∧
      coherentRealization.map horn₂₂.ι₀₂ ≫ l = cofaceMap 1 ∧
      coherentRealization.map horn₂₂.ι₁₂ ≫ l = cofaceMap 0 := by
  obtain ⟨l, ⟨hl, hfaces⟩, _⟩ :=
    coherentHorn_factorization 2 inclusion hornMap (fun j _ ↦ cofaceMap j) cofaceMap_comp
  exact ⟨l, ⟨hl, hfaces 1 (by decide), hfaces 0 (by decide)⟩,
    fun l' hl' ↦ (cancel_mono inclusion).1 (hl'.1.trans hl.symm)⟩

end

end CoherentHornFactorizationExamples
