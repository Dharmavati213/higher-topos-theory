module

public import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
public import HigherToposTheory.Chapter1.TopologicalHomotopyCategory
public import HigherToposTheory.Chapter1.TopologicalNerve
public import HigherToposTheory.Chapter5.Filtered
import LeanFormalizations.Quasicategories.FilteredVertexCones

/-!
# Common targets from a filtered topological nerve

[HTT Proposition 5.3.1.15, printed p. 384](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=402)
(April 9, 2017), forward implication for clause (1′) of Definition 5.3.1.1.
The discrete family of nerve vertices admits a cone. Each leg gives a point
of an actual compactly generated mapping space by applying its enriched
functor to the endpoint path and evaluating the resulting singular 0-simplex.
-/

public section

open CategoryTheory EnrichedCategory Opposite Convexity
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

variable {C : TopologicalCategory.{u, v}}

private abbrev nerveSimplex {n : ℕ} (s : (topologicalNerve C) _⦋n⦌) :
    EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (n + 1))))
      (ForgetEnrichment SSet.{u} (singularEnrichment C)) := s

private abbrev nerveVertexEquiv (C : TopologicalCategory.{u, v}) :
    (topologicalNerve C) _⦋0⦌ ≃ C :=
  simplicialNerveVertexEquiv (ForgetEnrichment SSet.{u} (singularEnrichment C))

/-- Read the object at the unique ordinal vertex of a topological nerve vertex. -/
def topologicalNerveVertexObject (x : (topologicalNerve C) _⦋0⦌) : C :=
  nerveVertexEquiv C x

private theorem edgeEndpoint (s : (topologicalNerve C) _⦋1⦌) (i : Fin 2) :
    (nerveSimplex s).obj ⟨ULift.up i⟩ =
      topologicalNerveVertexObject
        ((topologicalNerve C).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op s) := rfl

/-- A directed edge of the actual topological nerve gives a point in the
original mapping space between its source and target objects. -/
def topologicalNerveEdgePoint {x y : (topologicalNerve C) _⦋0⦌}
    (e : (topologicalNerve C).Edge x y) :
    TopologicalCategory.homSpace (topologicalNerveVertexObject x) (topologicalNerveVertexObject y) := by
  let i : SimplicialThickening (ULift.{u} (Fin 2)) := ⟨ULift.up 0⟩
  let j : SimplicialThickening (ULift.{u} (Fin 2)) := ⟨ULift.up 1⟩
  let F := nerveSimplex e.edge
  let α := (F.map i j).app (op ⦋0⦌)
    (CategoryTheory.nerveEquiv.symm (thickeningEndpointPath i.as j.as (by decide)))
  let f := (singularEnrichmentHomIso C (F.obj i) (F.obj j)).hom.app (op ⦋0⦌) α
  let point := TopCat.toSSetObjEquiv _ (op ⦋0⦌) f (StdSimplex.single (0 : Fin 1))
  have hSrc : F.obj i = topologicalNerveVertexObject x := by
    rw [edgeEndpoint, ← SimplexCategory.δ_one_eq_const]
    exact congrArg topologicalNerveVertexObject e.src_eq
  have hTgt : F.obj j = topologicalNerveVertexObject y := by
    rw [edgeEndpoint, ← SimplexCategory.δ_zero_eq_const]
    exact congrArg topologicalNerveVertexObject e.tgt_eq
  exact hSrc ▸ hTgt ▸ point

/-- Clause (1′) in the forward implication of HTT Proposition 5.3.1.15.
A finite family of objects has a common target with a point in each of
the actual mapping spaces. Taking `n = 0` gives an object of `C`. -/
theorem exists_topologicalCommonTarget_of_isFiltered (hC : IsFiltered (topologicalNerve C))
    (n : ℕ) (a : Fin n → C) :
    ∃ z : C, Nonempty (∀ i, TopologicalCategory.homSpace (a i) z) := by
  have h := (isKappaFiltered_iff_shared _ _).1 hC
  let vertices (i : ULift.{max u v} (Fin n)) := (nerveVertexEquiv C).symm (a i.down)
  obtain ⟨z, hz⟩ := h.exists_commonTarget ((hasCardinalLT_aleph0_iff _).2 inferInstance) vertices
  refine ⟨topologicalNerveVertexObject z, ⟨fun i ↦ ?_⟩⟩
  simpa only [vertices, topologicalNerveVertexObject, Equiv.apply_symm_apply] using
    topologicalNerveEdgePoint (Classical.choice (hz (ULift.up i)))

end

end HigherToposTheory
