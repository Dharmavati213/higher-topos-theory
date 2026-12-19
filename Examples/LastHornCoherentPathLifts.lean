module

import HigherToposTheory.Chapter5.LastHornCoherentPathLifts
import all HigherToposTheory.Chapter1.CoherentBoundaryPaths

open CategoryTheory EnrichedCategory Opposite SSet
open HigherToposTheory HigherToposTheory.CoherentBoundary
open HigherToposTheory.LastHornCoherentPathLifts
open scoped Simplicial

namespace LastHornCoherentPathLiftsExamples

noncomputable section

private def squareEdge : (simplicialCube.{0} 2) _⦋1⦌ :=
  ComposableArrows.mk₁ (homOfLE (Set.subset_univ {ULift.up (0 : Fin 2)}))

private abbrev Ordinal := cosimplicialThickening.{0}.obj ⦋3⦌
private abbrev first : Ordinal := ⟨⊥⟩
private abbrev last : Ordinal := ⟨⊤⟩

private def chain : (SimplicialThickening.mk (⊥ : ULift.{0} (Fin 4)) ⟶[SSet.{0}]
    SimplicialThickening.mk ⊤) _⦋1⦌ :=
  (endpointCubeIso.{0} 2).inv.app (op ⦋1⦌) squareEdge

private theorem coordinate_iff (i t : Fin 2) :
    ULift.up i ∈ squareEdge.obj t ↔ ULift.up i.succ.castSucc ∈ (chain.obj t).I := by
  let e := endpointCubeIso.{0} 2
  have h : e.hom.app (op ⦋1⦌) chain = squareEdge :=
    congrArg (fun f ↦ f.app (op ⦋1⦌) squareEdge) e.inv_hom_id
  rw [← h]
  exact endpointCubeIso_app_mem _ _ _

private theorem first_coordinate (i : Fin 2) : ULift.up (1 : Fin 4) ∈ (chain.obj i).I := by
  apply (coordinate_iff 0 i).mp
  fin_cases i
  · exact Set.mem_singleton _
  · exact Set.mem_univ _

private theorem lift {x y : Ordinal}
    (s : (SimplicialThickening.mk x.as ⟶[SSet.{0}] SimplicialThickening.mk y.as) _⦋1⦌)
    (hs : ∀ t : Fin 2, ULift.up (1 : Fin 4) ∈ (s.obj t).I) :
    ∃ (a b : coherentRealization.obj (Λ[3, 3] : SSet.{0})),
      (toThickening 1).obj a = x ∧ (toThickening 1).obj b = y ∧
      ∃ t : (a ⟶[SSet.{0}] b) _⦋1⦌,
        HEq (((toThickening 1).map a b).app (op ⦋1⦌) t) s := by
  obtain ⟨a, rfl⟩ := toThickening_obj_surjective 1 x
  obtain ⟨b, rfl⟩ := toThickening_obj_surjective 1 y
  obtain ⟨t, ht⟩ := mem_hom_range_of_fixed (a := a) (b := b) s (by decide) (by decide) hs
  exact ⟨a, b, rfl, rfl, t, heq_of_eq ht⟩

-- The chain {0,1,3} ⊂ {0,1,2,3} has no globally omitted vertex. It lifts
-- to the actual coherent horn hom with both endpoints retained.
example :
    (∀ j : Fin 4, ULift.up j ∈ (chain.obj 1).I) ∧
      ∃ (a b : coherentRealization.obj (Λ[3, 3] : SSet.{0})),
        (toThickening 1).obj a = first ∧ (toThickening 1).obj b = last ∧
        ∃ t : (a ⟶[SSet.{0}] b) _⦋1⦌,
          HEq (((toThickening 1).map a b).app (op ⦋1⦌) t) chain := by
  refine ⟨?_, lift (x := first) (y := last) chain first_coordinate⟩
  intro j
  fin_cases j
  · exact (chain.obj 1).left
  · exact first_coordinate 1
  · exact (coordinate_iff 1 1).mp (Set.mem_univ _)
  · exact (chain.obj 1).right

end

end LastHornCoherentPathLiftsExamples
