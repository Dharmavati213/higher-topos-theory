module

import HigherToposTheory.Chapter4.DoldKanMappingFibers

/-! Moving witnesses for the Dold–Kan path objects of Hub #4097.

* The adjacent horn-kernel exchange on the simplicial abelian group of integer vertex tuples sends
  the simplex `(3, 0)`, whose only nonzero face is `d₀`, to `(0, -3)`: neither the zero tuple nor
  the input.
* For the complex `K` with `ℤ` in every degree and zero differentials, a degree-`0` cocycle of the
  path object `Q(K)` has equal endpoints, so the endpoint map on vertices misses `(0, 1)`. The
  Kan fibration `fibration_doldKanMap_pathEndpoints` does not need vertex surjectivity.
* For the same `K`, every `h ∈ K⁻¹ = ℤ` gives a degree-`0` cocycle `(0, 0, h)` of `Q(K)`, so the
  path fiber over the zero vertex has vertex group `ℤ` (a brutal truncation or a terminal fiber
  would not see it).
* For the complex `K'` with `ℤ` in every degree and differential `𝟙 : K'⁻¹ ⟶ K'⁰`, the endpoints
  `0 ≠ 1` are joined by the degree-`0` cocycle `(0, 1, -1)` of `Q(K')`.
-/

open CategoryTheory Limits Opposite HomologicalComplex
open scoped Simplicial

namespace HigherToposTheory.DoldKanMappingFibers.Examples

/-- The simplicial set of integer vertex tuples, `[n] ↦ ℤ^{n+1}`. -/
def TupleSpace : SSet.{0} where
  obj t := Fin (t.unop.len + 1) → ℤ
  map f := ↾fun x j ↦ x (f.unop.toOrderHom j)
  map_id _ := rfl
  map_comp _ _ := rfl

instance (n : SimplexCategoryᵒᵖ) : AddCommGroup (TupleSpace.obj n) :=
  inferInstanceAs (AddCommGroup (Fin (n.unop.len + 1) → ℤ))

theorem tupleSpace_map_add {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n) (a b : TupleSpace.obj m) :
    TupleSpace.map f (a + b) = TupleSpace.map f a + TupleSpace.map f b :=
  rfl

/-- The edge `(3, 0)`: its face `d₀` vanishes and its face `d₁` is `3`. -/
def edge : TupleSpace _⦋1⦌ := fun j ↦ if j = 0 then 3 else 0

theorem edge_mem : edge ∈ hornKernel TupleSpace ((0 : Fin 1).succ) := by
  intro j hj
  fin_cases j
  · funext q; fin_cases q; rfl
  · exact absurd rfl hj

/-- The exchange `z ↦ z - s₀ d₁ z` sends `(3, 0)` to `(0, -3)`. -/
theorem edge_exchange :
    edge - TupleSpace.σ 0 (TupleSpace.δ (0 : Fin 1).succ edge) =
      fun j ↦ if j = 0 then 0 else -3 := by
  funext j; fin_cases j <;> rfl

example : edge - TupleSpace.σ 0 (TupleSpace.δ (0 : Fin 1).succ edge) ∈
    hornKernel TupleSpace ((0 : Fin 1).castSucc) :=
  sub_σ_δ_succ_mem tupleSpace_map_add 0 edge_mem

/-- `ℤ` in every degree with zero differentials. -/
def constZ : CochainComplex AddCommGrpCat.{0} ℤ where
  X _ := AddCommGrpCat.of ℤ
  d _ _ := 0

/-- A degree-`0` cocycle of `Q(constZ)` has equal endpoints. -/
theorem pathComplex_constZ_cocycle_endpoints (v : (pathComplex constZ).X 0)
    (hv : (pathComplex constZ).d 0 1 v = 0) : v.1 = v.2.1 := by
  obtain ⟨x₀, x₁, h⟩ := v
  rw [fiberComplex_d_apply _ _ 0 1 rfl] at hv
  have h₃ : x₀ - x₁ - 0 = 0 := congrArg (fun w ↦ w.2.2) hv
  exact sub_eq_zero.mp ((sub_zero _).symm.trans h₃)

/-- The vertex `(0, 1)` of `K × K` is not an endpoint pair of a degree-`0` cocycle of `Q(constZ)`. -/
theorem not_exists_pathComplex_constZ_cocycle_zero_one :
    ¬ ∃ v : (pathComplex constZ).X 0, (pathComplex constZ).d 0 1 v = 0 ∧
      v.1 = (0 : ℤ) ∧ v.2.1 = (1 : ℤ) := by
  rintro ⟨v, hv, h₀, h₁⟩
  have := pathComplex_constZ_cocycle_endpoints v hv
  rw [h₀, h₁] at this
  exact (show (0 : ℤ) ≠ 1 by norm_num) this

/-- Every `h ∈ ℤ` gives a degree-`0` cocycle `(0, 0, h)` of `Q(constZ)` over the zero vertex. -/
theorem pathComplex_constZ_cocycle_fiber (h : ℤ) :
    (pathComplex constZ).d 0 1 ((0 : ℤ), (0 : ℤ), h) = 0 := by
  rw [fiberComplex_d_apply _ _ 0 1 rfl]
  rfl

/-- `ℤ` in every degree with differential `𝟙 : K⁻¹ ⟶ K⁰` and zero otherwise. -/
def unitStep : CochainComplex AddCommGrpCat.{0} ℤ where
  X _ := AddCommGrpCat.of ℤ
  d i j := if i = -1 ∧ j = 0 then 𝟙 _ else 0
  shape i j hij := by
    simp only [ComplexShape.up_Rel] at hij
    rw [ite_eq_right (by omega)]
  d_comp_d' i j k _ _ := by
    by_cases hj : j = -1 ∧ k = 0
    · rw [ite_eq_right (show ¬ (i = -1 ∧ j = 0) by omega), zero_comp]
    · rw [ite_eq_right hj, comp_zero]

/-- The distinct endpoints `0` and `1` of `unitStep` are joined by the degree-`0` cocycle
`(0, 1, -1)` of `Q(unitStep)`. -/
theorem unitStep_d_zero_one : unitStep.d 0 1 = 0 := by
  change (if (0 : ℤ) = -1 ∧ (1 : ℤ) = 0 then 𝟙 _ else 0) = _
  exact ite_eq_right (by decide)

theorem unitStep_d_neg_one_zero : unitStep.d (0 - 1) (1 - 1) = 𝟙 _ := by
  change (if (0 - 1 : ℤ) = -1 ∧ (1 - 1 : ℤ) = 0 then 𝟙 _ else 0) = _
  exact ite_eq_left (by decide)

theorem pathComplex_unitStep_cocycle :
    (pathComplex unitStep).d 0 1 ((0 : ℤ), (1 : ℤ), (-1 : ℤ)) = 0 := by
  rw [fiberComplex_d_apply _ _ 0 1 rfl]
  simp only [fiberDHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, unitStep_d_zero_one,
    unitStep_d_neg_one_zero]
  rfl

end HigherToposTheory.DoldKanMappingFibers.Examples
