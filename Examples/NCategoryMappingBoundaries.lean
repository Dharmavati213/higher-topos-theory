module

import HigherToposTheory.Chapter2.NCategoryMappingBoundaries
import HigherToposTheory.Chapter2.CartesianFiberSequences
import LeanFormalizations.Quasicategories.RightMappingSpaceStdSimplex

open CategoryTheory SSet HigherToposTheory
open scoped Simplicial

namespace NCategoryMappingBoundariesExamples

private abbrev I := (Δ[1] : SSet.{0})
private abbrev first : I _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
private abbrev last : I _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1

private theorem interval_isNCategory : IsNCategory 0 I :=
  (isNCategory_zero_nerve (ULift.{0} (Fin 2))).of_iso (stdSimplex.isoNerve 1).symm

private noncomputable def forward : (Δ[0] : SSet.{0}) ⟶ rightMappingSpace first last :=
  SSet.const (rightMappingSpaceEdgeVertex (𝟙 I) rfl rfl)

-- The mapping-space vertex corresponds to the full edge of the interval.
-- In degree zero, the empty boundary already determines this vertex.
example : (rightMappingSpaceHomEquiv Δ[0] first last forward).val =
    (simplicialJoinStdIso 0 0).hom ∧
    ∀ v : (Δ[0] : SSet.{0}) ⟶ rightMappingSpace first last, v = forward := by
  constructor
  · simpa only [forward, Category.comp_id] using
      rightMappingSpaceHomEquiv_const_edgeVertex (𝟙 I) (x := first) (y := last) rfl rfl
  · intro v
    exact interval_isNCategory.rightMappingSpace_boundary_injective first last 0
      (by decide : (0 : ℤ) ≤ (0 : ℕ)) boundary.hom_ext₀

-- A boundary formed from the forward edge in degree one has a unique filler
-- with both faces equal to the prescribed mapping-space vertex.
example : ∃! f : (Δ[1] : SSet.{0}) ⟶ rightMappingSpace first last,
    stdSimplex.δ (1 : Fin 2) ≫ f = forward ∧ stdSimplex.δ (0 : Fin 2) ≫ f = forward := by
  let b := (boundary 1).ι ≫ stdSimplex.σ (0 : Fin 1) ≫ forward
  obtain ⟨f, hf⟩ := interval_isNCategory.rightMappingSpace_boundary_surjective first last 1
    (by decide) b
  change (boundary 1).ι ≫ f = b at hf
  have hface (i : Fin 2) : stdSimplex.δ i ≫ f = forward := by
    rw [← boundary.ι_ι_assoc, hf]
    simp [b, ← Category.assoc, boundary.ι_ι,
      stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.δ i ≫ stdSimplex.σ (0 : Fin 1)) (𝟙 Δ[0])]
  refine ⟨f, ⟨hface 1, hface 0⟩, fun g hg ↦ ?_⟩
  apply interval_isNCategory.rightMappingSpace_boundary_injective first last 1 (by decide)
  apply boundary.hom_ext
  intro i
  rw [boundary.ι_ι_assoc, boundary.ι_ι_assoc, hface]
  fin_cases i
  · exact hg.2
  · exact hg.1

-- The direction matters. There is a boundary in degree zero for the reverse pair,
-- but there is no vertex extending it. The interval is still a 0-category.
example : ¬ Function.Surjective (fun f : (Δ[0] : SSet.{0}) ⟶ rightMappingSpace last first ↦
    (boundary 0).ι ≫ f) := by
  intro h
  let b : (∂Δ[0] : SSet.{0}) ⟶ rightMappingSpace last first := by
    rw [boundary_zero]
    exact Subcomplex.isInitialBot.to _
  obtain ⟨f, -⟩ := h b
  have hvertex := yonedaEquiv (f ≫ (rightMappingSpaceIso last first).hom)
  have hle :=
    (LeanFormalizations.Quasicategories.nonempty_rightMappingSpace_stdSimplex_vertices_iff.{0}
      (1 : Fin 2) 0).1 ⟨hvertex⟩
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) hle

-- At n = −1 the empty boundary has an actual extension in degree zero.
example (a b : (Δ[0] : SSet.{0}) _⦋0⦌) (s : (∂Δ[0] : SSet.{0}) ⟶ rightMappingSpace a b) :
    ∃! f : (Δ[0] : SSet.{0}) ⟶ rightMappingSpace a b, (boundary 0).ι ≫ f = s := by
  let hC := isNCategory_stdSimplex_zero.{0} (-1)
  obtain ⟨f, hf⟩ := hC.rightMappingSpace_boundary_surjective a b 0 (by decide) s
  refine ⟨f, hf, fun g hg ↦ ?_⟩
  exact hC.rightMappingSpace_boundary_injective a b 0 (by decide) (hg.trans hf.symm)

end NCategoryMappingBoundariesExamples
