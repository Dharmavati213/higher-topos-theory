module

public import HigherToposTheory.Chapter1.TopologicalHomotopyCategory
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Homotopy.Basic
import all HigherToposTheory.Chapter1.TopologicalCategories
import all HigherToposTheory.Chapter1.CompactlyGeneratedProducts
import all HigherToposTheory.Chapter1.TopologicalHomotopyCategory

/-!
# Filtered topological categories

[HTT Definition 5.3.1.1, April 9, 2017, printed pp. 381–382](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=399)
uses finite families of objects and continuous maps from all spheres into the
enriched mapping spaces. The second condition uses actual enriched
postcomposition and free nullhomotopy.
-/

@[expose] public section

open CategoryTheory
open scoped Topology

universe u v

namespace HigherToposTheory.TopologicalCategory

/-- The sphere `Sⁿ` is the unit sphere in Euclidean `ℝⁿ⁺¹`. -/
abbrev unitSphere (n : ℕ) : Type :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

variable {C : TopologicalCategory.{u, v}}

/-- Postcomposition by a point of an enriched hom space, as a continuous map. -/
noncomputable def postcomposeHomSpace (x : C) {y z : C} (g : homSpace y z) :
    C(homSpace x y, homSpace x z) :=
  let pair := CartesianMonoidalCategory.lift
    (𝟙 (x ⟶[CompactlyGeneratedWeakHausdorff.{u}] y)) (cgHom (ContinuousMap.const _ g))
  ConcreteCategory.hom (pair ≫ eComp CompactlyGeneratedWeakHausdorff.{u} x y z).hom

@[simp]
theorem postcomposeHomSpace_apply {x y z : C} (g : homSpace y z) (f : homSpace x y) :
    postcomposeHomSpace x g f = composePoints f g := by rfl

/-- HTT Definition 5.3.1.1. Finite families have a common target. Every
sphere map into a hom space becomes nullhomotopic after some postcomposition. -/
def IsFiltered (C : TopologicalCategory.{u, v}) : Prop :=
  (∀ (n : ℕ) (objects : Fin n → C), ∃ z : C, ∀ i, Nonempty (homSpace (objects i) z)) ∧
    ∀ (x y : C) (n : ℕ) (a : C(unitSphere n, homSpace x y)),
      ∃ (z : C) (g : homSpace y z) (b : homSpace x z),
        ((postcomposeHomSpace x g).comp a).Homotopic (ContinuousMap.const _ b)

/-- The common target for the empty family is an object of the category. -/
theorem IsFiltered.nonempty (h : C.IsFiltered) : Nonempty C := by
  obtain ⟨z, _⟩ := h.1 0 Fin.elim0
  exact ⟨z⟩

end HigherToposTheory.TopologicalCategory
