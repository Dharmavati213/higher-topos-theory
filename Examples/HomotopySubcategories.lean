module

import HigherToposTheory.Chapter2.HomotopySubcategories

open CategoryTheory HigherToposTheory MorphismProperty Opposite SSet
open scoped Simplicial

namespace HomotopySubcategoriesExamples

private abbrev interval := nerve (Fin 2)

private def endomorphisms : MorphismProperty interval.HomotopyCategory :=
  fun x y _ ↦ x = y

private instance : endomorphisms.IsMultiplicative where
  id_mem _ := rfl
  comp_mem _ _ h k := h.trans k

private abbrev forward := nerve.edgeMk (homOfLE (by decide : (0 : Fin 2) ≤ 1))

-- Keeping only endomorphisms keeps both vertices of the interval and
-- omits the edge from the first vertex to the second.
example :
    (∀ x : interval _⦋0⦌, x ∈ (wideHomotopySubcategory interval endomorphisms).obj (op ⦋0⦌)) ∧
      forward.edge ∉ (wideHomotopySubcategory interval endomorphisms).obj (op ⦋1⦌) := by
  refine ⟨mem_wideHomotopySubcategory_vertex interval endomorphisms, ?_⟩
  intro he
  have h := (mem_wideHomotopySubcategory_iff_edges interval endomorphisms forward.edge).mp he
    (𝟙 ⦋1⦌)
  have he' : interval.map (𝟙 ⦋1⦌).op forward.edge = forward.edge := by
    rw [op_id]
    exact ConcreteCategory.congr_hom (interval.map_id (op ⦋1⦌)) forward.edge
  have hClass : endomorphisms (SSet.HomotopyCategory.homMk (Edge.mk' forward.edge)) := he' ▸ h
  have hEnds : interval.δ 1 forward.edge = interval.δ 0 forward.edge :=
    congrArg SSet.HomotopyCategory.objEquiv hClass
  have hVertices : nerveEquiv.symm (0 : Fin 2) = nerveEquiv.symm 1 :=
    forward.src_eq.symm.trans (hEnds.trans forward.tgt_eq)
  exact (by decide : (0 : Fin 2) ≠ 1) (nerveEquiv.symm.injective hVertices)

end HomotopySubcategoriesExamples
