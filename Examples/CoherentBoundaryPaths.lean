module

import HigherToposTheory.Chapter1.CoherentBoundaryPaths
import HigherToposTheory.Chapter1.RealizedBooleanCube
import all HigherToposTheory.Chapter1.CubicalBoundaryLifting

open CategoryTheory Limits Opposite SSet HigherToposTheory
open HigherToposTheory.CoherentBoundary
open scoped Simplicial

namespace CoherentBoundaryPathsExamples

noncomputable section

-- There is no endpoint arrow in the boundary path model of an edge.
example : Nonempty (IsInitial (((⟨⊥⟩ : pathModel.{0} 0) ⟶[SSet.{0}] ⟨⊤⟩))) := by
  have h : IsInitial (simplicialCubeBoundary.{0} 0 : SSet) := by
    rw [show simplicialCubeBoundary.{0} 0 = ⊥ by simp [simplicialCubeBoundary]]
    exact Subcomplex.isInitialBot
  exact ⟨h.ofIso (endpointBoundaryIso 0).symm⟩

private abbrev modelHom := ((⟨⊥⟩ : pathModel.{0} 2) ⟶[SSet.{0}] ⟨⊤⟩)

private abbrev cubeMap : modelHom ⟶ simplicialCube.{0} 2 :=
  (pathInclusion 2).map ⟨⊥⟩ ⟨⊤⟩ ≫ (endpointCubeIso 2).hom

-- Every simplex of any of the square's four faces comes from an endpoint
-- chain in the model, and the original inclusion recovers that simplex.
example (i : Fin 2) (b : Bool) {q : SimplexCategoryᵒᵖ}
    (x : (RealizedBooleanCube.face.{0} i b : SSet).obj q) :
    ∃ a : modelHom.obj q, cubeMap.app q a = x.val := by
  let v : (simplicialCubeBoundary.{0} 2 : SSet).obj q :=
    ⟨x.val, (RealizedBooleanCube.face_le_boundary i b) q x.prop⟩
  let e := endpointBoundaryIso.{0} 2
  have h : e.inv ≫ cubeMap = (simplicialCubeBoundary.{0} 2).ι := by
    exact (congrArg (e.inv ≫ ·) (endpointBoundaryIso_ι 2).symm).trans (e.inv_hom_id_assoc _)
  exact ⟨e.inv.app q v, ConcreteCategory.congr_hom (NatTrans.congr_app h q) v⟩

-- In contrast, the edge joining the empty set to the full set moves
-- both coordinates, so it is absent from the endpoint boundary.
example :
    let diagonal : (simplicialCube.{0} 2) _⦋1⦌ :=
      ComposableArrows.mk₁ (homOfLE (show (∅ : Set (ULift.{0} (Fin 2))) ≤ Set.univ from
        Set.empty_subset _))
    ¬ ∃ a : modelHom _⦋1⦌, cubeMap.app (op ⦋1⦌) a = diagonal := by
  intro diagonal h
  obtain ⟨a, ha⟩ := h
  let v := (endpointBoundaryIso.{0} 2).hom.app (op ⦋1⦌) a
  have eq := ConcreteCategory.congr_hom (NatTrans.congr_app (endpointBoundaryIso_ι.{0} 2) (op ⦋1⦌)) a
  have he : v.val = diagonal := eq.trans ha
  have hv := v.prop
  rw [he] at hv
  simp only [diagonal, simplicialCubeBoundary, Subfunctor.max_obj, Subfunctor.iSup_obj] at hv
  rcases hv with ⟨_, ⟨i, rfl⟩, hi⟩ | ⟨_, ⟨i, rfl⟩, hi⟩
  · exact (Set.notMem_empty (ULift.up.{0} i)) hi
  · exact hi (Set.mem_univ (ULift.up.{0} i))

private def firstVertex : (∂Δ[3] : SSet.{0}) _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm 0, (mem_boundary_iff_notMem_range _).2
    ⟨3, by rintro ⟨j, h⟩; fin_cases j; exact (by decide : (0 : Fin 4) ≠ 3) h⟩⟩

-- The canonical comparison sends the first actual boundary vertex to the
-- minimum of the ordinal path model, with the label preserved literally.
example : (fromCoherentBoundary 2).obj (EndpointChain.unitVertex firstVertex) = ⟨⊥⟩ :=
  fromCoherentBoundary_unitVertex 2 firstVertex

end

end CoherentBoundaryPathsExamples
