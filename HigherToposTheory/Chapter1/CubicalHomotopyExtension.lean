module

public import HigherToposTheory.Chapter1.RealizedCubicalGrid
public import HigherToposTheory.Chapter1.RealizedHomotopyExtension

/-!
# Homotopy extension for the real cube

Use the actual image of the realized grid boundary. In particular there is
no extension assumption on the target space or on the initial boundary map.
-/

public section

open scoped Topology unitInterval
open SSet

universe u

namespace HigherToposTheory

open RealizedGrid

variable {n : ℕ} {X : Type u} [TopologicalSpace X]

/-- Extend a motion of the whole boundary, with its given initial extension. -/
theorem cube_boundary_hep (b : C(Fin n → I, X))
    (h : C(I × ↥(Cube.boundary (Fin n)), X))
    (compat : ∀ z : Cube.boundary (Fin n), h (0, z) = b z) :
    ∃ g : C(I × (Fin n → I), X), (∀ z, g (0, z) = b z) ∧
      ∀ (s : I) (z : Cube.boundary (Fin n)), g (s, z.val) = h (s, z) := by
  let e := cubicalHomeomorph.{u} 0 n
  let i := (gridBoundary.{u} 0 n).ι
  let j : C(↑(toTop.obj (gridBoundary.{u} 0 n)), ↥(Cube.boundary (Fin n))) :=
    ⟨fun z => ⟨e (toTop.map i z), by
      change toTop.map i z ∈ e ⁻¹' Cube.boundary (Fin n)
      rw [show e ⁻¹' Cube.boundary (Fin n) = Set.range (toTop.map i) from
        (range_realization_gridBoundary 0 n).symm]
      exact ⟨z, rfl⟩⟩, by fun_prop⟩
  obtain ⟨G, G₀, Gi⟩ := realized_mono_hep i (TopCat.of X) (b.comp e)
    ⟨fun p => h (p.1, j p.2), by fun_prop⟩ (fun z => compat (j z))
  refine ⟨⟨fun p => G (p.1, e.symm p.2), by fun_prop⟩, ?_, ?_⟩
  · intro z
    exact (G₀ (e.symm z)).trans (congrArg b (e.apply_symm_apply z))
  · intro s z
    have hz : e.symm z ∈ Set.range (toTop.map i) := by
      rw [show Set.range (toTop.map i) = e ⁻¹' Cube.boundary (Fin n) from
        range_realization_gridBoundary 0 n, Set.mem_preimage, e.apply_symm_apply]
      exact z.prop
    obtain ⟨w, hw⟩ := hz
    have hj : j w = z := Subtype.ext ((congrArg e hw).trans (e.apply_symm_apply z))
    change G (s, e.symm z) = h (s, z)
    rw [← hw]
    exact (Gi s w).trans (congrArg (fun x => h (s, x)) hj)

end HigherToposTheory
