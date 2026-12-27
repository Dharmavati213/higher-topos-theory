module

public import HigherToposTheory.Chapter1.WeakHomotopySphere
import all HigherToposTheory.Chapter1.WeakHomotopySphere

/-!
# Power maps of pointed Euclidean spheres

Concatenate copies of the quotient cube along its first coordinate and descend
the result to the Euclidean sphere. Precomposition with the resulting based
map raises the class of every based sphere map to the specified power.
-/

public section

open scoped Topology Topology.Homotopy unitInterval

namespace HigherToposTheory.SpherePower

noncomputable section

variable {n : ℕ} {X : Type*} [TopologicalSpace X] {x : X}

/-- The cubical homotopy class of a sphere map with specified value at the pole. -/
def classAt (o : EuclideanSphere (n + 1)) (f : C(EuclideanSphere (n + 1), X)) (hf : f o = x) :
    π_ (n + 1) X x :=
  ⟦(⟨f.comp (sphereCube o), fun _ ht ↦ (congrArg f (sphereCube_boundary o ht)).trans hf⟩ :
    GenLoop (Fin (n + 1)) X x)⟧

private def powerLoop (a : GenLoop (Fin (n + 1)) X x) : ℕ → GenLoop (Fin (n + 1)) X x
  | 0 => GenLoop.const
  | k + 1 => GenLoop.transAt 0 a (powerLoop a k)

private def loopClass (a : GenLoop (Fin (n + 1)) X x) : π_ (n + 1) X x := ⟦a⟧

private theorem powerLoop_class (a : GenLoop (Fin (n + 1)) X x) (k : ℕ) :
    loopClass (powerLoop a k) = loopClass a ^ k := by
  induction k with
  | zero => rw [pow_zero]; rfl
  | succ k ih =>
    rw [pow_succ, ← ih]
    exact (HomotopyGroup.mul_spec (i := 0) (p := powerLoop a k) (q := a)).symm

private abbrev identityCube (o : EuclideanSphere (n + 1)) :
    GenLoop (Fin (n + 1)) (EuclideanSphere (n + 1)) o :=
  ⟨sphereCube o, fun _ ht ↦ sphereCube_boundary o ht⟩

/-- The based sphere self-map obtained by concatenating the identity cube `k` times. -/
def powerMap (o : EuclideanSphere (n + 1)) (k : ℕ) :
    C(EuclideanSphere (n + 1), EuclideanSphere (n + 1)) :=
  sphereMapOfGenLoop o (powerLoop (identityCube o) k)

private theorem sphereMapOfGenLoop_pole (o : EuclideanSphere (n + 1))
    (a : GenLoop (Fin (n + 1)) X x) : sphereMapOfGenLoop o a o = x := by
  let t : Fin (n + 1) → I := fun _ ↦ 0
  have ht : t ∈ Cube.boundary (Fin (n + 1)) := ⟨0, Or.inl rfl⟩
  calc
    sphereMapOfGenLoop o a o = sphereMapOfGenLoop o a (sphereCube o t) :=
      congrArg (sphereMapOfGenLoop o a) (sphereCube_boundary o ht).symm
    _ = a t := sphereMapOfGenLoop_apply o a t
    _ = x := a.property t ht

@[simp] theorem powerMap_pole (o : EuclideanSphere (n + 1)) (k : ℕ) : powerMap o k o = o :=
  sphereMapOfGenLoop_pole o _

/-- Every positive homotopy class is represented by a sphere map taking the chosen pole to `x`. -/
theorem exists_classAt (o : EuclideanSphere (n + 1)) (a : π_ (n + 1) X x) :
    ∃ (f : C(EuclideanSphere (n + 1), X)) (hf : f o = x), classAt o f hf = a := by
  obtain ⟨g, rfl⟩ := Quotient.exists_rep a
  refine ⟨sphereMapOfGenLoop o g, sphereMapOfGenLoop_pole o g, ?_⟩
  apply congrArg (Quotient.mk _)
  apply GenLoop.ext
  exact sphereMapOfGenLoop_apply o g

/-- Precomposition with the power map computes the group power on the class of
the given sphere map, at the caller's specified basepoint. -/
theorem classAt_comp_powerMap (o : EuclideanSphere (n + 1)) (k : ℕ)
    (f : C(EuclideanSphere (n + 1), X)) (hf : f o = x) :
    classAt o (f.comp (powerMap o k)) ((congrArg f (powerMap_pole o k)).trans hf) =
      (classAt o f hf) ^ k := by
  subst x
  have h : classAt o (f.comp (powerMap o k)) (congrArg f (powerMap_pole o k)) =
      homotopyGroupMap f o n (loopClass (powerLoop (identityCube o) k)) := by
    apply congrArg (Quotient.mk _)
    apply GenLoop.ext
    intro t
    exact congrArg f (sphereMapOfGenLoop_apply o (powerLoop (identityCube o) k) t)
  rw [h, powerLoop_class, map_pow]
  rfl

end

end HigherToposTheory.SpherePower
