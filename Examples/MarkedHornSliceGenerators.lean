module

import HigherToposTheory.Chapter3.MarkedHornSliceGenerators

open CategoryTheory HigherToposTheory.MarkedSSet SSet
open scoped Simplicial

private abbrev base := (Δ[2] : SSet.{0})
private abbrev innerIndex :=
  MarkedHornSliceGenerator.inner 2 1 (by decide) (by decide) (𝟙 base)
private abbrev lastIndex := MarkedHornSliceGenerator.last 1 (𝟙 base)
private abbrev compositionIndex := MarkedHornSliceGenerator.composition (𝟙 base)

-- The target uses the nonconstant identity on the two-simplex. The source
-- structure map of the inner horn is its actual inclusion into that base.
example : innerIndex.arrow.right.hom.hom = 𝟙 base ∧
    innerIndex.arrow.left.hom.hom = Λ[2, 1].ι := by
  refine ⟨rfl, ?_⟩
  change Λ[2, 1].ι ≫ 𝟙 base = Λ[2, 1].ι
  exact Category.comp_id _

-- Over the same base the last horn carries the marked final edge of the
-- original generator. Its source has a finite underlying simplicial set.
example : lastIndex.arrow.hom.left = lastHornInclusion 1 ∧
    lastIndex.arrow.right.hom.hom = 𝟙 base ∧
    finalEdge 1 ∈ lastIndex.arrow.right.left.marked ∧ lastIndex.arrow.left.left.obj.Finite :=
  ⟨rfl, rfl, Or.inl rfl, lastIndex.finite_domain⟩

-- In the composition case both objects have underlying simplicial set Δ².
-- The arrow changes the marking and is the identity on underlying simplices.
example : compositionIndex.arrow.left.left = markSubcomplex Λ[2, 1] ∧
    compositionIndex.arrow.hom.left.hom = 𝟙 base ∧
    compositionIndex.arrow.right.hom.hom = 𝟙 base ∧
    stdSimplex.δ (0 : Fin 3) ∈ compositionIndex.arrow.left.left.marked ∧
    compositionIndex.arrow.left.left.obj.Finite :=
  ⟨rfl, rfl, rfl, Or.inl ⟨horn.ι 1 0 (by decide), horn.ι_ι 1 0 (by decide)⟩,
    compositionIndex.finite_domain⟩
