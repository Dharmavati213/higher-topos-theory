import HigherToposTheory.Chapter4.SimplexCategoryCardinality

/-! Cardinal bounds for the actual category of simplices of the interval. -/

open CategoryTheory HigherToposTheory SSet
open scoped Simplicial Cardinal

universe u

namespace SimplexCategoryCardinalityExamples

private abbrev Interval := (Δ[1] : SSet.{u})
private abbrev C := CategoryOfSimplices Interval.{u}

private def lastFace :
    (CategoryOfSimplices.mk (stdSimplex.δ (0 : Fin 2)) : C.{u}) ⟶
      CategoryOfSimplices.mk (𝟙 Interval.{u}) :=
  CategoryOfSimplices.homMk (stdSimplex.δ (0 : Fin 2)) (Category.comp_id _)

private theorem lastFace_nondegenerate :
    ComposableArrows.mk₁ lastFace.{u} ∈ (nerve C.{u}).nonDegenerate 1 := by
  change ComposableArrows.mk₁ lastFace.{u} ∉ (nerve C.{u}).degenerate 1
  rw [degenerate_eq_iUnion_range_σ]
  intro h
  obtain ⟨i, s, hs⟩ := Set.mem_iUnion.1 h
  obtain rfl : i = 0 := Fin.eq_zero i
  obtain ⟨x, rfl⟩ := (nerveEquiv (C := C.{u})).symm.surjective s
  rw [nerve.σ_zero_nerveEquiv_symm] at hs
  have hObj : (ComposableArrows.mk₁ lastFace.{u}).obj 0 =
      (ComposableArrows.mk₁ lastFace.{u}).obj 1 := by
    rw [← hs]
    rfl
  exact Nat.zero_ne_one (congrArg CategoryOfSimplices.dim hObj)

-- At ℵ₁ the cardinal universe can be zero independently of the interval.
example : HasCardinalLT C.{u} (ℵ₁ : Cardinal.{0}) ∧
    HasCardinalLT (nerve C.{u}).N (ℵ₁ : Cardinal.{0}) ∧
    ∃ e : (nerve C.{u}).N, e.toS = SSet.S.mk (ComposableArrows.mk₁ lastFace.{u}) := by
  have hκ : (ℵ₀ : Cardinal.{0}) < ℵ₁ := Cardinal.aleph0_lt_aleph_one
  have hK : HasCardinalLT Interval.{u}.N (ℵ₁ : Cardinal.{0}) := hasCardinalLT_of_finite _ _ hκ.le
  exact ⟨CategoryOfSimplices.hasCardinalLT_obj hκ hK,
    CategoryOfSimplices.hasCardinalLT_nerve_nonDegenerate hκ hK,
    SSet.N.mk _ lastFace_nondegenerate, rfl⟩

-- Although the interval has finitely many nondegenerate simplices, its
-- category of simplices has constant simplices in every dimension.
example : HasCardinalLT Interval.{u}.N (ℵ₀ : Cardinal.{0}) ∧
    ¬ HasCardinalLT C.{u} (ℵ₀ : Cardinal.{0}) := by
  refine ⟨(hasCardinalLT_aleph0_iff _).2 inferInstance, ?_⟩
  intro h
  let _ : Finite C.{u} := (hasCardinalLT_aleph0_iff _).1 h
  let atFirstVertex (n : ℕ) : C.{u} :=
    CategoryOfSimplices.mk (n := n) (SSet.const (stdSimplex.obj₀Equiv.symm 0))
  let _ : Finite ℕ := Finite.of_injective atFirstVertex (fun _ _ h ↦
    congrArg CategoryOfSimplices.dim h)
  exact not_finite ℕ

end SimplexCategoryCardinalityExamples
