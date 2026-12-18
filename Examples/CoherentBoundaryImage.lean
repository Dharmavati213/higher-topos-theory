module

import HigherToposTheory.Chapter1.CoherentBoundaryImage

open CategoryTheory EnrichedCategory HigherToposTheory Opposite SSet
open scoped Simplicial

namespace CoherentBoundaryImageExamples

noncomputable section

private def endVertex (i : Fin 3) (hi : i ≠ 1) :
    coherentRealization.obj (∂Δ[2] : SSet.{0}) :=
  coherentRealizationObjectsIso.inv.app _ ⟨stdSimplex.obj₀Equiv.symm i,
    (mem_boundary_iff_notMem_range _).2 ⟨1, by
      rintro ⟨j, h⟩
      rw [Fin.eq_zero j] at h
      exact hi h⟩⟩

private theorem endVertex_label (i : Fin 3) (hi : i ≠ 1) :
    (coherentBoundaryToThickening 1).obj (endVertex i hi) =
      SimplicialThickening.mk (ULift.up i) := by
  have h := coherentBoundaryToThickening_obj_label 1 (endVertex i hi)
  rw [endVertex, Iso.inv_hom_id_app_apply] at h
  exact congrArg (fun j : Fin 3 ↦ SimplicialThickening.mk (ULift.up j)) h

private def fullPath : SimplicialThickening.Path (⊥ : ULift.{0} (Fin 3)) ⊤ where
  I := Set.univ
  left := Set.mem_univ _
  right := Set.mem_univ _
  left_le _ _ := bot_le
  le_right _ _ := le_top

private theorem lift_fullPath {K : SSet.{0}} {x y : SimplicialThickening (ULift.{0} (Fin 3))}
    (hx : x = ⟨⊥⟩) (hy : y = ⟨⊤⟩)
    (f : K ⟶ (x ⟶[SSet.{0}] y))
    (hf : TauCeti.hornHom ⊥ x.as y.as ≤ Subcomplex.range f) :
    ∃ s : K _⦋1⦌, ∀ t,
      (((f.app (op ⦋1⦌) s : ComposableArrows (SimplicialThickening.Path x.as y.as) 1).obj t).I) =
        Set.univ := by
  subst x y
  let p : (nerve (SimplicialThickening.Path (⊥ : ULift.{0} (Fin 3)) ⊤)) _⦋1⦌ :=
    SimplicialThickening.chainMk (fun _ ↦ fullPath) monotone_const
  have h : p ∈ (TauCeti.hornHom (⊥ : ULift.{0} (Fin 3)) ⊥ ⊤).obj (op ⦋1⦌) := by
    rw [TauCeti.hornHom_bot_top, TauCeti.mem_hornPaths_iff]
    refine Or.inr ⟨ULift.up 1, by decide, by decide, ?_⟩
    rw [show p.obj 0 = fullPath from SimplicialThickening.chainMk_obj ..]
    exact Set.mem_univ _
  obtain ⟨s, hs⟩ := hf _ h
  refine ⟨s, fun t ↦ ?_⟩
  rw [hs]
  exact congrArg SimplicialThickening.Path.I (SimplicialThickening.chainMk_obj ..)

-- The repeated full path visits all three vertices, so it cannot come from any
-- single face. It lifts to the coherent boundary by composition at vertex 1.
example :
    let a := endVertex 0 (by decide)
    let b := endVertex 2 (by decide)
    let F := coherentBoundaryToThickening.{0} 1
    let f : (a ⟶[SSet.{0}] b) ⟶
      nerve (SimplicialThickening.Path (F.obj a).as (F.obj b).as) := F.map a b
    ∃ s : (a ⟶[SSet.{0}] b) _⦋1⦌,
      ∀ t, ((f.app (op ⦋1⦌) s).obj t).I = Set.univ := by
  intro a b F f
  exact lift_fullPath (endVertex_label 0 _) (endVertex_label 2 _) f
    (coherentBoundaryToThickening_hornHom_le_range 1 a b)

end

end CoherentBoundaryImageExamples
