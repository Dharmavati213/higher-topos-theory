module

public import HigherToposTheory.Chapter3.MarkedMappingSpaces

import HigherToposTheory.Chapter2.LocallyCartesianFibrations

/-!
# Cartesian interval cylinders as marked mapping-space edges

In the proof of HTT Proposition 3.1.3.5, the vertical edges of the
constructed cylinder are Cartesian. Together with preservation of
Cartesian edges by its endpoints, this controls the marking on the
product with the sharply marked interval.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift lift_fst lift_snd)
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSSet

private theorem isCartesianEdge_mixed_interval {X Y S : SSet.{u}} {q : Y ⟶ S}
    (hq : IsCartesianFibration q) (H : X ⊗ Δ[1] ⟶ Y) (e : (Δ[1] : SSet.{u}) ⟶ X)
    (hFirst : IsCartesianEdge q
      (lift e (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ H))
    (hLast : ∀ x : X _⦋0⦌, IsCartesianEdge q (lift (SSet.const x) (𝟙 _) ≫ H)) :
    IsCartesianEdge q (lift e (𝟙 _) ≫ H) := by
  let τ : (Δ[2] : SSet.{u}) ⟶ X ⊗ Δ[1] :=
    lift (stdSimplex.σ (1 : Fin 2) ≫ e) (stdSimplex.σ (0 : Fin 2))
  let x : X _⦋0⦌ := SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ e)
  have targetVertex : (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ e =
      SSet.const x := by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  have firstTime : (stdSimplex.δ (2 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫
      stdSimplex.σ (0 : Fin 2) = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
    have h : (stdSimplex.δ (2 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫
        stdSimplex.σ (0 : Fin 2) =
        stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2) := by
      exact stdSimplex.δ_comp_σ_of_gt (n := 0) (i := 1) (j := 0) (by decide)
    rw [h, stdSimplex.δ_one_eq_const, SSet.comp_const]
  have lastX : (stdSimplex.δ (0 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫
      stdSimplex.σ (1 : Fin 2) = stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (0 : Fin 2) := by
    exact stdSimplex.δ_comp_σ_of_le (n := 0) (i := 0) (j := 0) (by decide)
  have first : stdSimplex.δ (2 : Fin 3) ≫ τ =
      lift e (SSet.const (stdSimplex.obj₀Equiv.symm 0)) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, ← Category.assoc, lift_fst]
      exact (congrArg (· ≫ e) (stdSimplex.δ_comp_σ_succ (i := (1 : Fin 2)))).trans
        (Category.id_comp _)
    · rw [Category.assoc, lift_snd, lift_snd, firstTime]
  have last : stdSimplex.δ (0 : Fin 3) ≫ τ = lift (SSet.const x) (𝟙 _) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, ← Category.assoc, lift_fst, lastX, Category.assoc,
        targetVertex, SSet.comp_const]
    · rw [Category.assoc, lift_snd, lift_snd]
      exact stdSimplex.δ_comp_σ_self (i := (0 : Fin 2))
  have long : stdSimplex.δ (1 : Fin 3) ≫ τ = lift e (𝟙 _) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, ← Category.assoc, lift_fst]
      exact (congrArg (· ≫ e) (stdSimplex.δ_comp_σ_self (i := (1 : Fin 2)))).trans
        (Category.id_comp _)
    · rw [Category.assoc, lift_snd, lift_snd]
      exact stdSimplex.δ_comp_σ_succ (i := (0 : Fin 2))
  have hLast' : IsCartesianEdge q (stdSimplex.δ (0 : Fin 3) ≫ τ ≫ H) := by
    rw [← Category.assoc, last]
    exact hLast x
  have hFirst' : IsCartesianEdge q (stdSimplex.δ (2 : Fin 3) ≫ τ ≫ H) := by
    rwa [← Category.assoc, first]
  have h := (hq.isCartesianEdge_first_iff_long (τ ≫ H) hLast').1 hFirst'
  rwa [← Category.assoc, long] at h

/-- A cylinder from a naturally marked Cartesian fibration into another one
preserves the marks of the sharp interval product exactly when its endpoint
maps preserve Cartesian edges and its vertical edges are Cartesian. -/
theorem isMarkedTensorHom_natural_sharpInterval_iff {X Y S : SSet.{u}}
    {p : X ⟶ S} {q : Y ⟶ S} (hp : IsCartesianFibration p) (hq : IsCartesianFibration q)
    (H : X ⊗ Δ[1] ⟶ Y) :
    IsMarkedTensorHom (natural p hp) (sharp.obj Δ[1]) (natural q hq) H ↔
      (∀ (t : (Δ[1] : SSet.{u}) _⦋0⦌) (e : (Δ[1] : SSet.{u}) ⟶ X),
        IsCartesianEdge p e → IsCartesianEdge q (lift e (SSet.const t) ≫ H)) ∧
      (∀ x : X _⦋0⦌, IsCartesianEdge q (lift (SSet.const x) (𝟙 _) ≫ H)) := by
  constructor
  · intro h
    refine ⟨fun t e he ↦ h ?_ trivial, fun x ↦ h ?_ trivial⟩
    · change IsCartesianEdge p (lift e (SSet.const t) ≫ fst X (Δ[1] : SSet.{u}))
      rw [lift_fst]
      exact he
    · change IsCartesianEdge p (lift (SSet.const x) (𝟙 _) ≫ fst X (Δ[1] : SSet.{u}))
      rw [lift_fst]
      exact hp.isCartesianEdge_const x
  · rintro ⟨hEnds, hVertical⟩ c he -
    let e := c ≫ fst X (Δ[1] : SSet.{u})
    let t := c ≫ snd X (Δ[1] : SSet.{u})
    have he' : IsCartesianEdge p e := he
    have hc : c = lift e t := by
      apply CartesianMonoidalCategory.hom_ext
      · exact (lift_fst _ _).symm
      · exact (lift_snd _ _).symm
    rcases stdSimplex_one_edge_cases t with hSame | hId
    · let v := SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ t)
      have hv : t = SSet.const v := by
        rw [stdSimplex_edge_eq_of_apply_eq t hSame]
        have hVertex : stdSimplex.δ (0 : Fin 2) ≫ t = SSet.const v := by
          rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
        rw [hVertex, SSet.comp_const]
      change IsCartesianEdge q (c ≫ H)
      rw [hc, hv]
      exact hEnds v e he'
    · change IsCartesianEdge q (c ≫ H)
      rw [hc, hId]
      exact isCartesianEdge_mixed_interval hq H e (hEnds _ e he') hVertical

/-- A marked interval cylinder over the base determines the actual edge of the
sharp slice mapping object whose transpose is that cylinder with the factors
exchanged. -/
theorem exists_sharpMapOverEdge_of_markedInterval {X Y S : SSet.{u}}
    {p : X ⟶ S} {q : Y ⟶ S} (hp : IsCartesianFibration p) (hq : IsCartesianFibration q)
    (H : X ⊗ Δ[1] ⟶ Y) (hBase : H ≫ q = fst _ _ ≫ p)
    (hMarked : IsMarkedTensorHom (natural p hp) (sharp.obj Δ[1]) (natural q hq) H) :
    ∃ e : (Δ[1] : SSet.{u}) ⟶
      (sharpMapOver (Over.mk (naturalHom p hp)) (Over.mk (naturalHom q hq)) : SSet.{u}),
      (sharpMapOverEquiv Δ[1] (Over.mk (naturalHom p hp)) (Over.mk (naturalHom q hq)) e).1.hom =
        (β_ X (Δ[1] : SSet.{u})).inv ≫ H := by
  let A : MarkedSSetOver S := Over.mk (naturalHom p hp)
  let B : MarkedSSetOver S := Over.mk (naturalHom q hq)
  let marked : A.left ⊗ sharp.obj Δ[1] ⟶ B.left := tensorHomOfIsMarked H hMarked
  have base : marked ≫ B.hom = fst _ _ ≫ A.hom := by
    apply hom_ext
    exact hBase
  let transposed := overBraidingEquiv A B (sharp.obj Δ[1]) ⟨marked, base⟩
  refine ⟨(sharpMapOverEquiv Δ[1] A B).symm transposed, ?_⟩
  change (sharpMapOverEquiv Δ[1] A B ((sharpMapOverEquiv Δ[1] A B).symm transposed)).1.hom =
    (β_ X (Δ[1] : SSet.{u})).inv ≫ H
  rw [Equiv.apply_symm_apply]
  change ((β_ A.left (sharp.obj Δ[1])).inv ≫ marked ≫ 𝟙 B.left).hom =
    (β_ X (Δ[1] : SSet.{u})).inv ≫ H
  rw [Category.comp_id]
  rfl

end HigherToposTheory.MarkedSSet
