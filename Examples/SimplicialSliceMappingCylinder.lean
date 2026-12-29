module

import HigherToposTheory.Chapter2.SimplicialSliceMappingCylinder
import HigherToposTheory.Chapter2.LocallyCartesianFibrations

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet
open scoped Simplicial

namespace HigherToposTheory.SimplicialSliceMappingCylinder

open SimplicialSliceBaseChange (pullbackTensorIso)

private abbrev interval := (Δ[1] : SSet.{0})
private abbrev vertex₀ : (Δ[0] : SSet.{0}) ⟶ interval := stdSimplex.δ (1 : Fin 2)
private abbrev X : Over interval := Over.mk (stdSimplex.σ (0 : Fin 2))
private abbrev Y : Over interval := Over.mk (𝟙 interval)
private def collapse : X ⟶ Y := Over.homMk (stdSimplex.σ (0 : Fin 2)) (Category.comp_id _)

-- Two different sections of the triangle projection induce the same map
-- after applying collapse.
example : ¬ Mono collapse.left := by
  intro h
  have hδ : (stdSimplex.δ (0 : Fin 3) : interval ⟶ Δ[2]) ≫ collapse.left =
      stdSimplex.δ (1 : Fin 3) ≫ collapse.left :=
    stdSimplex_δ_zero_comp_σ_zero.trans stdSimplex_δ_one_comp_σ_zero.symm
  have he := (cancel_mono collapse.left).1 hδ
  have hv := congrArg (fun a : interval ⟶ (Δ[2] : SSet.{0}) ↦
    (SSet.yonedaEquiv a : (Δ[2] : SSet.{0}) _⦋1⦌) 0) he
  exact absurd hv (by decide)

private noncomputable abbrev fiberMap := (Over.pullback vertex₀).map collapse

-- This test reads the cylinder coordinate from the actual glued object.
private noncomputable def clock {S : SSet.{0}} {A B : Over S} (f : A ⟶ B) :
    carrier f ⟶ interval :=
  (isPushout_obj f).desc (snd A.left interval) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (by
    exact SSet.ι₀_snd A.left |>.trans (SSet.comp_const _ _).symm)

private theorem timeOne_clock {S : SSet.{0}} {A B : Over S} (f : A ⟶ B) :
    (timeOne f).left ≫ clock f = SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
  have h : (prismIn f).left ≫ clock f = snd A.left interval :=
    (isPushout_obj f).inl_desc _ _ _
  rw [Over.comp_left, Category.assoc, h]
  exact SSet.ι₁_snd _

-- At vertex zero the comparison respects each pushout leg, and the
-- time-one endpoint still has cylinder coordinate one.
example :
    (prismIn fiberMap).left ≫ (baseChangeIso vertex₀ collapse).hom =
      (pullbackTensorIso vertex₀ X.hom interval).hom ≫
        ((Over.pullback vertex₀).map (prismIn collapse)).left ∧
    (targetIn fiberMap).left ≫ (baseChangeIso vertex₀ collapse).hom =
      ((Over.pullback vertex₀).map (targetIn collapse)).left ∧
    (timeOne fiberMap).left ≫ (baseChangeIso vertex₀ collapse).hom ≫
      pullback.fst (obj collapse).hom vertex₀ ≫ clock collapse =
        SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
  refine ⟨baseChangeIso_prismIn vertex₀ collapse, baseChangeIso_targetIn vertex₀ collapse, ?_⟩
  have h : ((Over.pullback vertex₀).map (timeOne collapse)).left ≫
      pullback.fst (obj collapse).hom vertex₀ =
        pullback.fst X.hom vertex₀ ≫ (timeOne collapse).left := pullback.lift_fst _ _ _
  rw [baseChangeIso_timeOne_assoc, ← Category.assoc, h,
    Category.assoc, timeOne_clock, SSet.comp_const]

end HigherToposTheory.SimplicialSliceMappingCylinder
