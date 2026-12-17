module

public import HigherToposTheory.Chapter2.Bifibrations
public import HigherToposTheory.Chapter3.MarkedPrisms
public import LeanFormalizations.Quasicategories.CovariantMappingSimplexMarking

import LeanFormalizations.Quasicategories.CovariantMappingSimplexInitialCylinder

/-!
# Gluing marked covariant mapping simplices

The marking on the shared covariant mapping simplex tests degeneracy in the
fiber at the first vertex of a base edge. This is the covariant form of
[HTT Notation 3.2.2.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=197).
The first-coface pushout lifts to marked simplicial sets and supplies the
amalgamation step in the covariant form of
[HTT Proposition 3.2.2.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=203).
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSSet

/-- The actual shared covariant mapping simplex with its fiber-coordinate marking. -/
@[expose, simps]
def markedCovariantMappingSimplex {n : ℕ} (A : Fin (n + 1) ⥤ SSet.{u}) : MarkedSSet.{u} where
  obj := covariantMappingSimplex A
  marked := covariantMappingSimplexMarkedEdges A
  const_mem x := covariantMappingSimplexMarkedEdges_of_degenerate A
    ((isDegenerateEdge_iff_mem_degenerate _).1 ⟨x, rfl⟩)

/-- The map on marked mapping simplices induced by restricting along a simplex operator. -/
@[expose, simps]
def markedCovariantMappingSimplexMap {m n : ℕ} (A : Fin (n + 1) ⥤ SSet.{u})
    (g : ⦋m⦌ ⟶ ⦋n⦌) :
    markedCovariantMappingSimplex (g.toOrderHom.toFunctor ⋙ A) ⟶ markedCovariantMappingSimplex A where
  hom := covariantMappingSimplexMap A g
  map_mem {e} he := (covariantMappingSimplexMap_mem_markedEdges_iff A g e).2 he

private theorem yonedaEquiv_fst {X Y : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X ⊗ Y) :
    SSet.yonedaEquiv (e ≫ fst X Y) = (SSet.yonedaEquiv e).1 := by
  rw [yonedaEquiv_comp]
  rfl

/-- The product with the initial fiber maps into the mapping simplex with
minimal marking on the fiber and maximal marking on the base. -/
@[expose, simps]
def markedCovariantMappingSimplexInitialProductMap {n : ℕ}
    (A : Fin (n + 1) ⥤ SSet.{u}) :
    flat.obj (A.obj 0) ⊗ sharp.obj Δ[n] ⟶ markedCovariantMappingSimplex A where
  hom := covariantMappingSimplexInitialProductMap A
  map_mem {e} he := by
    obtain ⟨v, hv⟩ := he.1
    let edge : (Δ[1] : SSet.{u}) ⟶ A.obj 0 ⊗ Δ[n] := e
    change SSet.const v = edge ≫ fst (A.obj 0) Δ[n] at hv
    let w : (A.obj 0) _⦋1⦌ × (Δ[n] : SSet.{u}) _⦋1⦌ := SSet.yonedaEquiv edge
    let f := stdSimplex.objEquiv w.2
    have hdeg : w.1 ∈ (A.obj 0).degenerate 1 := by
      change (SSet.yonedaEquiv edge).1 ∈ (A.obj 0).degenerate 1
      rw [← yonedaEquiv_fst edge]
      exact (isDegenerateEdge_iff_mem_degenerate _).1 ⟨v, hv.symm⟩
    have hEdge : edge ≫ covariantMappingSimplexInitialProductMap A =
        SSet.yonedaEquiv.symm (⟨f, (A.map (homOfLE (Fin.zero_le (f.toOrderHom 0)))).app (op ⦋1⦌) w.1⟩ :
          (covariantMappingSimplex A) _⦋1⦌) := by
      apply SSet.yonedaEquiv.injective
      have hApp : (covariantMappingSimplexInitialProductMap A).app (op ⦋1⦌) w =
          ⟨f, (A.map (homOfLE (Fin.zero_le (f.toOrderHom 0)))).app (op ⦋1⦌) w.1⟩ :=
        covariantMappingSimplexInitialProductMap_app A _ w.1 w.2
      exact (SSet.yonedaEquiv_comp edge _).trans (hApp.trans (Equiv.apply_symm_apply _ _).symm)
    change edge ≫ covariantMappingSimplexInitialProductMap A ∈ covariantMappingSimplexMarkedEdges A
    rw [hEdge]
    exact (covariantMappingSimplexMarkedEdges_yonedaEquiv_symm A f _).2
      (SSet.degenerate_app_apply hdeg (A.map (homOfLE (Fin.zero_le _))))

private theorem exists_initialProductCoordinate {n : ℕ} (A : Fin (n + 1) ⥤ SSet.{u})
    {i : Fin (n + 1)} (hi : i = 0) (x : (A.obj i) _⦋1⦌) (hx : x ∈ (A.obj i).degenerate 1) :
    ∃ y : (A.obj 0) _⦋1⦌, y ∈ (A.obj 0).degenerate 1 ∧
      (A.map (homOfLE (Fin.zero_le i))).app (op ⦋1⦌) y = x := by
  subst i
  refine ⟨x, hx, ?_⟩
  rw [show homOfLE (Fin.zero_le (0 : Fin (n + 1))) = 𝟙 _ from Subsingleton.elim _ _, A.map_id]
  rfl

private theorem markedEdge_mem_firstCoface_or_initialProduct {n : ℕ}
    (A : Fin (n + 2) ⥤ SSet.{u}) (e : (Δ[1] : SSet.{u}) ⟶ covariantMappingSimplex A)
    (he : e ∈ (markedCovariantMappingSimplex A).marked) :
    let δ := SimplexCategory.δ (0 : Fin (n + 2))
    let T := markedCovariantMappingSimplex (δ.toOrderHom.toFunctor ⋙ A)
    let P := flat.obj (A.obj 0) ⊗ sharp.obj Δ[n + 1]
    (∃ e' : (Δ[1] : SSet.{u}) ⟶ T.obj, e' ∈ T.marked ∧
      e' ≫ (markedCovariantMappingSimplexMap A δ).hom = e) ∨
    (∃ e' : (Δ[1] : SSet.{u}) ⟶ P.obj, e' ∈ P.marked ∧
      e' ≫ (markedCovariantMappingSimplexInitialProductMap A).hom = e) := by
  let δ := SimplexCategory.δ (0 : Fin (n + 2))
  obtain ⟨f, x, hr⟩ : ∃ (f : ⦋1⦌ ⟶ ⦋n + 1⦌) (x : (A.obj (f.toOrderHom 0)) _⦋1⦌),
      SSet.yonedaEquiv e = ⟨f, x⟩ := by
    obtain ⟨f, x⟩ := SSet.yonedaEquiv e
    exact ⟨f, x, rfl⟩
  by_cases h : f.toOrderHom 0 = 0
  · right
    have hx : x ∈ (A.obj (f.toOrderHom 0)).degenerate 1 := by
      apply (covariantMappingSimplexMarkedEdges_yonedaEquiv_symm A f x).1
      rwa [← hr, Equiv.symm_apply_apply]
    obtain ⟨y, hy, hxy⟩ := exists_initialProductCoordinate A h x hx
    let ed : (Δ[1] : SSet.{u}) ⟶ A.obj 0 ⊗ Δ[n + 1] :=
      SSet.yonedaEquiv.symm (y, stdSimplex.objEquiv.symm f)
    refine ⟨ed, ?_, ?_⟩
    · apply (mem_tensorObj_marked_iff _ _ _).2
      refine ⟨?_, trivial⟩
      have hdeg : IsDegenerateEdge (ed ≫ fst (A.obj 0) Δ[n + 1]) := by
        apply (isDegenerateEdge_iff_mem_degenerate _).2
        have hEd : SSet.yonedaEquiv ed = (y, stdSimplex.objEquiv.symm f) :=
          Equiv.apply_symm_apply _ _
        rw [yonedaEquiv_fst, hEd]
        exact hy
      obtain ⟨z, hz⟩ := hdeg
      exact ⟨z, hz.symm⟩
    · change ed ≫ covariantMappingSimplexInitialProductMap A = e
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, hr]
      change (covariantMappingSimplexInitialProductMap A).app _ (SSet.yonedaEquiv ed) = ⟨f, x⟩
      rw [show SSet.yonedaEquiv ed = (y, stdSimplex.objEquiv.symm f) from Equiv.apply_symm_apply _ _,
        covariantMappingSimplexInitialProductMap_app, Equiv.apply_symm_apply]
      exact congrArg (Sigma.mk f) hxy
  · left
    have hFace : stdSimplex.objEquiv.symm f ∈ (Subcomplex.range (stdSimplex.δ
        (0 : Fin (n + 2)))).obj (op ⦋1⦌) := by
      rw [stdSimplex.range_δ, stdSimplex.mem_face_iff]
      intro k
      apply Finset.mem_compl.2 (Finset.notMem_singleton.2 (fun hk ↦ h ?_))
      rw [stdSimplex.objEquiv_symm_apply] at hk
      exact le_antisymm (hk ▸ f.toOrderHom.monotone (Fin.zero_le k)) (Fin.zero_le _)
    obtain ⟨y, hy⟩ := hFace
    let b : (Δ[1] : SSet.{u}) ⟶ Δ[n] := SSet.yonedaEquiv.symm y
    have comm : e ≫ covariantMappingSimplexProjection A = b ≫ stdSimplex.map δ := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, hr]
      change stdSimplex.objEquiv.symm f = (stdSimplex.map δ).app _ (SSet.yonedaEquiv b)
      rw [show SSet.yonedaEquiv b = y from Equiv.apply_symm_apply _ _]
      exact hy.symm
    let pb := isPullback_covariantMappingSimplexMap A δ
    let ed := pb.lift e b comm
    have hed : ed ≫ covariantMappingSimplexMap A δ = e := pb.lift_fst e b comm
    refine ⟨ed, (covariantMappingSimplexMap_mem_markedEdges_iff A δ ed).1 ?_, hed⟩
    rwa [hed]

/-- The marked mapping simplex is the pushout of its marked tail and the
sharp simplex times the flat initial fiber. The overlap maps to the tail
via the first transition of the diagram. -/
theorem isPushout_markedCovariantMappingSimplex_firstCoface {n : ℕ}
    (A : Fin (n + 2) ⥤ SSet.{u}) :
    let δ := SimplexCategory.δ (0 : Fin (n + 2))
    let T := δ.toOrderHom.toFunctor ⋙ A
    let i := A.map (homOfLE (Fin.zero_le (δ.toOrderHom 0)))
    IsPushout ((flat.map i ▷ sharp.obj Δ[n]) ≫ markedCovariantMappingSimplexInitialProductMap T)
      (flat.obj (A.obj 0) ◁ sharp.map (stdSimplex.map δ))
      (markedCovariantMappingSimplexMap A δ) (markedCovariantMappingSimplexInitialProductMap A) := by
  apply isPushout_of_isPushout_hom
  · let δ := SimplexCategory.δ (0 : Fin (n + 2))
    let T := δ.toOrderHom.toFunctor ⋙ A
    simp only [comp_hom, whiskerRight_hom, whiskerLeft_hom, markedCovariantMappingSimplexMap_hom,
      markedCovariantMappingSimplexInitialProductMap_hom]
    change IsPushout ((A.map (homOfLE (Fin.zero_le (δ.toOrderHom 0))) ▷ (Δ[n] : SSet.{u})) ≫
      covariantMappingSimplexInitialProductMap T) (A.obj 0 ◁ stdSimplex.map δ)
      (covariantMappingSimplexMap A δ) (covariantMappingSimplexInitialProductMap A)
    rw [← covariantMappingSimplexTailAttachment_eq_initialTransition A]
    exact isPushout_covariantMappingSimplex_firstCoface A
  · intro e he
    exact (markedEdge_mem_firstCoface_or_initialProduct A e he).imp id Or.inl

end HigherToposTheory.MarkedSSet
