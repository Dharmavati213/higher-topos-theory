module

public import HigherToposTheory.Chapter1.TopologicalMorphismEquivalences
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Homotopy.Path
import Mathlib.Topology.Piecewise

/-!
# The zero-sphere postcomposition condition

[HTT Remark 5.3.1.3, printed p. 382](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=400)
(April 9, 2017). A map from the Euclidean zero-sphere is freely nullhomotopic
precisely when its two values are joined by a path. Applied to the actual
enriched postcomposition on mapping-space points, this identifies the
dimension-zero instance of clause (2′) in Definition 5.3.1.1.
-/

public section

open scoped unitInterval

universe u v

namespace HigherToposTheory

noncomputable section

/-- The Euclidean zero-sphere with its subspace topology. -/
abbrev ZeroSphere := Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1

/-- The zero-sphere point with coordinate `-1`. -/
def zeroSphereNeg : ZeroSphere :=
  ⟨EuclideanSpace.single 0 (-1), by
    rw [mem_sphere_zero_iff_norm]
    norm_num [EuclideanSpace.single, PiLp.norm_single]⟩

/-- The zero-sphere point with coordinate `1`. -/
def zeroSpherePos : ZeroSphere :=
  ⟨EuclideanSpace.single 0 1, by
    rw [mem_sphere_zero_iff_norm]
    norm_num [EuclideanSpace.single, PiLp.norm_single]⟩

@[simp]
theorem zeroSphereNeg_coord : (zeroSphereNeg : EuclideanSpace ℝ (Fin 1)) 0 = -1 := by
  simp [zeroSphereNeg, EuclideanSpace.single]

@[simp]
theorem zeroSpherePos_coord : (zeroSpherePos : EuclideanSpace ℝ (Fin 1)) 0 = 1 := by
  simp [zeroSpherePos, EuclideanSpace.single]

theorem zeroSphereNeg_ne_pos : zeroSphereNeg ≠ zeroSpherePos := by
  intro h
  have hCoord := congrArg (fun s : ZeroSphere ↦ (s : EuclideanSpace ℝ (Fin 1)) 0) h
  norm_num at hCoord

private theorem zeroSphere_eq_neg_or_pos (s : ZeroSphere) : s = zeroSphereNeg ∨ s = zeroSpherePos := by
  have hNorm : ‖(s : EuclideanSpace ℝ (Fin 1))‖ = 1 := mem_sphere_zero_iff_norm.mp s.property
  have hSq : ((s : EuclideanSpace ℝ (Fin 1)) 0) ^ 2 = (1 : ℝ) ^ 2 := by
    rw [← hNorm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
  have hEq {s t : ZeroSphere}
      (h : (s : EuclideanSpace ℝ (Fin 1)) 0 = (t : EuclideanSpace ℝ (Fin 1)) 0) : s = t :=
    Subtype.ext (PiLp.ext fun i ↦ by rw [show i = 0 from Subsingleton.elim _ _]; exact h)
  obtain hp | hn := sq_eq_sq_iff_eq_or_eq_neg.mp hSq
  · exact Or.inr (hEq (hp.trans zeroSpherePos_coord.symm))
  · exact Or.inl (hEq (hn.trans zeroSphereNeg_coord.symm))

/-- The discrete Boolean space parametrizes the zero-sphere, with `false`
at coordinate `-1` and `true` at coordinate `1`. -/
def zeroSphereHomeomorph : Bool ≃ₜ ZeroSphere := by
  let encode (b : Bool) := if b then zeroSpherePos else zeroSphereNeg
  have h : Function.Bijective encode := by
    refine ⟨?_, ?_⟩
    · intro b c hc
      cases b <;> cases c <;> simp_all [encode, zeroSphereNeg_ne_pos, Ne.symm zeroSphereNeg_ne_pos]
    · intro s
      obtain rfl | rfl := zeroSphere_eq_neg_or_pos s
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
  exact (continuous_of_discreteTopology : Continuous (Equiv.ofBijective encode h)).homeoOfEquivCompactToT2

@[simp]
theorem zeroSphereHomeomorph_false : zeroSphereHomeomorph false = zeroSphereNeg := by rfl

@[simp]
theorem zeroSphereHomeomorph_true : zeroSphereHomeomorph true = zeroSpherePos := by rfl

instance : DiscreteTopology ZeroSphere := zeroSphereHomeomorph.discreteTopology

variable {Y : Type u} [TopologicalSpace Y]

/-- The continuous zero-sphere map with the two given values, in the order
of coordinates `-1` and `1`. -/
def zeroSphereMap (a b : Y) : C(ZeroSphere, Y) :=
  ⟨fun s ↦ if s = zeroSphereNeg then a else b, continuous_of_discreteTopology⟩

@[simp]
theorem zeroSphereMap_neg (a b : Y) : zeroSphereMap a b zeroSphereNeg = a := by
  simp [zeroSphereMap]

@[simp]
theorem zeroSphereMap_pos (a b : Y) : zeroSphereMap a b zeroSpherePos = b := by
  simp [zeroSphereMap, Ne.symm zeroSphereNeg_ne_pos]

/-- A zero-sphere map is freely nullhomotopic exactly when its two values are joined by a path. -/
theorem zeroSphere_nullhomotopic_iff (f : C(ZeroSphere, Y)) :
    f.Nullhomotopic ↔ Joined (f zeroSphereNeg) (f zeroSpherePos) := by
  constructor
  · rintro ⟨_, ⟨H⟩⟩
    exact ⟨(H.evalAt zeroSphereNeg).trans (H.evalAt zeroSpherePos).symm⟩
  · rintro ⟨p⟩
    refine ⟨f zeroSpherePos, ⟨{
      toFun := fun x ↦ if x.2 = zeroSphereNeg then p x.1 else f zeroSpherePos
      continuous_toFun := ?_
      map_zero_left := ?_
      map_one_left := ?_ }⟩⟩
    · have hClopen : IsClopen {x : I × ZeroSphere | x.2 = zeroSphereNeg} :=
        (isClopen_discrete ({zeroSphereNeg} : Set ZeroSphere)).preimage continuous_snd
      exact (p.continuous.comp continuous_fst).if (by simp [hClopen.frontier_eq]) continuous_const
    · intro s
      obtain rfl | rfl := zeroSphere_eq_neg_or_pos s
      · simp
      · simp [Ne.symm zeroSphereNeg_ne_pos]
    · intro s
      split_ifs <;> simp

namespace TopologicalCategory

variable {C : TopologicalCategory.{u, v}}

/-- HTT Remark 5.3.1.3. Every zero-sphere map into the original mapping space
becomes nullhomotopic after enriched postcomposition exactly when every
pair of morphisms becomes joined by a path after such postcomposition. -/
theorem zeroSpherePostcomposition_iff (x y : C) :
    (∀ f : C(ZeroSphere, homSpace x y), ∃ (z : C) (g : homSpace y z),
      ((postcomposeHom g x).comp f).Nullhomotopic) ↔
    (∀ a b : homSpace x y, ∃ (z : C) (g : homSpace y z),
      Joined (composePoints a g) (composePoints b g)) := by
  constructor
  · intro h a b
    obtain ⟨z, g, hg⟩ := h (zeroSphereMap a b)
    exact ⟨z, g, by simpa using (zeroSphere_nullhomotopic_iff _).1 hg⟩
  · intro h f
    obtain ⟨z, g, hg⟩ := h (f zeroSphereNeg) (f zeroSpherePos)
    exact ⟨z, g, (zeroSphere_nullhomotopic_iff _).2 (by simpa using hg)⟩

end TopologicalCategory

end

end HigherToposTheory
