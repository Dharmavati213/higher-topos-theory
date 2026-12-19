module

import HigherToposTheory.Chapter5.LastHornPathCategory
import all HigherToposTheory.Chapter1.CoherentBoundaryPaths

open CategoryTheory EnrichedCategory MonoidalCategory Opposite SSet
open HigherToposTheory HigherToposTheory.CoherentBoundary HigherToposTheory.LastHornPathCategory
open scoped Simplicial

namespace LastHornPathCategoryExamples

noncomputable section

private def edgeStart (upper : Bool) : Set (ULift.{0} (Fin 2)) :=
  if upper then {ULift.up 1} else ∅

private def squareEdge (upper : Bool) : (simplicialCube.{0} 2) _⦋1⦌ :=
  ComposableArrows.mk₁ (homOfLE (Set.subset_insert (ULift.up 0) (edgeStart upper)))

private def edgePaths (upper : Bool) : (ambientHom (⊥ : Vertex.{0} 1) ⊤) _⦋1⦌ :=
  (endpointCubeIso.{0} 2).inv.app (op ⦋1⦌) (squareEdge upper)

private theorem coordinate_iff (upper : Bool) (i t : Fin 2) :
    ULift.up i ∈ (squareEdge upper).obj t ↔
      ULift.up i.succ.castSucc ∈ ((edgePaths upper).obj t).I := by
  let e := endpointCubeIso.{0} 2
  have h : e.hom.app (op ⦋1⦌) (edgePaths upper) = squareEdge upper :=
    congrArg (fun f ↦ f.app (op ⦋1⦌) (squareEdge upper)) e.inv_hom_id
  rw [← h]
  exact endpointCubeIso_app_mem _ _ _

-- The two edges both vary the first free coordinate. Only the one
-- omitting the penultimate vertex belongs to the restricted hom.
example : edgePaths false ∈ (pathHom (⊥ : Vertex.{0} 1) ⊤).obj (op ⦋1⦌) ∧
    edgePaths true ∉ (pathHom (⊥ : Vertex.{0} 1) ⊤).obj (op ⦋1⦌) := by
  rw [mem_pathHom_extreme_iff, mem_pathHom_extreme_iff]
  constructor
  · right
    exact (coordinate_iff false 1 1).not.mp (by
      change ULift.up (1 : Fin 2) ∉ insert (ULift.up 0) (edgeStart false)
      simp [edgeStart])
  · rintro (⟨k, hlow, hupp, fixed⟩ | hn)
    · have hk : k = ULift.up (1 : Fin 4) := by
        apply ULift.ext
        apply Fin.ext
        change 0 < k.down.val at hlow
        change k.down.val < 2 at hupp
        change k.down.val = 1
        omega
      subst k
      rcases fixed with hn | hp
      · apply hn
        exact (coordinate_iff true 0 1).mp (by
          change ULift.up (0 : Fin 2) ∈ insert (ULift.up 0) (edgeStart true)
          simp)
      · have h := (coordinate_iff true 0 0).mpr hp
        change ULift.up (0 : Fin 2) ∈ edgeStart true at h
        simp [edgeStart] at h
    · exact hn ((coordinate_iff true 1 1).mp (by
        change ULift.up (1 : Fin 2) ∈ insert (ULift.up 0) (edgeStart true)
        simp [edgeStart]))

private abbrev first : PathModel.{0} 1 := ⟨⊥⟩
private abbrev middle : PathModel.{0} 1 := ⟨ULift.up 1⟩
private abbrev last : PathModel.{0} 1 := ⟨⊤⟩

-- The composite of the chosen legs uses the original union composition
-- in the ambient ordinal thickening.
example :
    eComp SSet.{0} first middle last ≫ (inclusion 1).map first last =
      ((inclusion 1).map first middle ⊗ₘ (inclusion 1).map middle last) ≫
        eComp SSet.{0} ((inclusion 1).obj first) ((inclusion 1).obj middle) ((inclusion 1).obj last) :=
  (inclusion 1).map_comp first middle last

end

end LastHornPathCategoryExamples
