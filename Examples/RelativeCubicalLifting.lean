import HigherToposTheory.Chapter1.HomotopyGroupBasepointPaths
import HigherToposTheory.Chapter1.RelativeCubicalLifting

open scoped Topology unitInterval
open HigherToposTheory

-- The original caller has no chosen basepoint and no fibrancy assumptions.
example {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : C(X, Y)} (hf : IsWeakHomotopyEquivalence f) (n : ℕ)
    (a : C(↥(Cube.boundary (Fin n)), X)) (b : C(Fin n → I, Y))
    (comm : ∀ z : Cube.boundary (Fin n), b z = f (a z)) :
    ∃ c : C(Fin n → I, X), (∀ z : Cube.boundary (Fin n), c z = a z) ∧
      (f.comp c).HomotopicRel b (Cube.boundary (Fin n)) :=
  hf.lift_cube a b comm

-- The constant map I → I misses 1, but is a weak homotopy equivalence.
private theorem collapse : IsWeakHomotopyEquivalence (ContinuousMap.const I (0 : I)) := by
  let h : (ContinuousMap.const I (0 : I)).Homotopy (ContinuousMap.id I) :=
    { toFun := fun p => p.1 * p.2
      continuous_toFun := by
        apply continuous_induced_rng.mpr
        change Continuous (fun p : I × I => (p.1 : ℝ) * (p.2 : ℝ))
        fun_prop
      map_zero_left := fun x => zero_mul x
      map_one_left := fun x => one_mul x }
  exact isWeakHomotopyEquivalence_of_homotopyInverse _ (ContinuousMap.const I (0 : I)) h h

-- The two endpoints of each vertical edge must keep their distinct values.
example :
    ∃ c : C(Fin 2 → I, I), (∀ z : Cube.boundary (Fin 2), c z = z.val 1) ∧
      (∀ s : I, c ![s, 0] ≠ c ![s, 1]) ∧
      ((ContinuousMap.const I (0 : I)).comp c).HomotopicRel
        (ContinuousMap.const _ 0) (Cube.boundary (Fin 2)) := by
  let a : C(↥(Cube.boundary (Fin 2)), I) := ⟨fun z => z.val 1,
    (continuous_apply 1).comp continuous_subtype_val⟩
  obtain ⟨c, hc, H⟩ := collapse.lift_cube a (ContinuousMap.const _ 0) (fun _ => rfl)
  refine ⟨c, hc, fun s => ?_, H⟩
  have h₀ : c ![s, 0] = 0 := hc ⟨_, 1, .inl rfl⟩
  have h₁ : c ![s, 1] = 1 := hc ⟨_, 1, .inr rfl⟩
  rw [h₀, h₁]
  exact zero_ne_one

-- The empty boundary avoids demanding a strict preimage of the point 1.
example : ∃ c : C(Fin 0 → I, I),
    ((ContinuousMap.const I (0 : I)).comp c).HomotopicRel
      (ContinuousMap.const _ 1) (Cube.boundary (Fin 0)) := by
  obtain ⟨c, _, h⟩ := collapse.lift_cube (n := 0) (ContinuousMap.const _ 0)
    (ContinuousMap.const _ 1) (by rintro ⟨_, i, _⟩; exact i.elim0)
  exact ⟨c, h⟩

-- In dimension one the target can leave the image in the interior.
example : ∃ c : C(Fin 1 → I, I), c ![0] = 0 ∧ c ![1] = 1 ∧
    ((ContinuousMap.const I (0 : I)).comp c).HomotopicRel
      (⟨fun z => min (z 0) (σ (z 0)), by fun_prop⟩ : C(Fin 1 → I, I))
      (Cube.boundary (Fin 1)) := by
  let a : C(↥(Cube.boundary (Fin 1)), I) := ⟨fun z => z.val 0,
    (continuous_apply 0).comp continuous_subtype_val⟩
  let b : C(Fin 1 → I, I) := ⟨fun z => min (z 0) (σ (z 0)), by fun_prop⟩
  obtain ⟨c, hc, H⟩ := collapse.lift_cube a b (by
    rintro ⟨z, i, h⟩
    rw [Subsingleton.elim i 0] at h
    change min (z 0) (σ (z 0)) = 0
    rcases h with h | h <;> simp [h])
  exact ⟨c, hc ⟨_, 0, .inl rfl⟩, hc ⟨_, 0, .inr rfl⟩, H⟩
