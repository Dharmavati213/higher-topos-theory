import HigherToposTheory.Chapter2.CartesianFiberSequences
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter4.CovariantOvercategoryBaseChange
import HigherToposTheory.Chapter4.PointedMappingFibration

open CategoryTheory HigherToposTheory Limits SSet
open scoped Simplicial

namespace CovariantOvercategoryBaseChangeExamples

noncomputable section

universe u

private abbrev interval : SSet.{u} := Δ[1]

private abbrev initialVertex : (Δ[0] : SSet.{u}) ⟶ interval := stdSimplex.δ 1

private abbrev terminalVertex : interval.{u} _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1

private def projection :=
  simplicialOvercategoryProjection (SSet.const terminalVertex.{u} : Δ[0] ⟶ interval)

private def inclusion : Over.mk initialVertex.{u} ⟶ Over.mk (𝟙 interval.{u}) :=
  Over.homMk initialVertex (Category.comp_id _)

private def pullbackInclusion := (Over.pullback projection.{u}).map inclusion

private def identityVertex : (Δ[0] : SSet.{u}) ⟶ pullback (𝟙 interval.{u}) projection :=
  pullback.lift (SSet.const terminalVertex) (actualPointOvercategoryIdentity terminalVertex)
    (by simp only [Category.comp_id, projection, actualPointOvercategoryIdentity_projection])

-- Pullback of the initial-vertex inclusion to the overcategory of the terminal
-- vertex is a covariant equivalence. The identity of the terminal vertex in
-- the target has no preimage.
example :
    covariantHEquivalences _ pullbackInclusion.{u} ∧
      ¬ ∃ x : (Δ[0] : SSet.{u}) ⟶ pullback initialVertex projection,
        x ≫ pullbackInclusion.left = identityVertex := by
  refine ⟨covariantHEquivalences_pullback_overcategoryProjection terminalVertex inclusion
    (covariantHEquivalences_of_isLeftAnodyne inclusion isLeftAnodyne_stdSimplex_δ_one), ?_⟩
  rintro ⟨x, hx⟩
  have h := congrArg (· ≫ pullback.fst (𝟙 interval.{u}) projection) hx
  have hfirst : pullbackInclusion.left ≫ pullback.fst (𝟙 interval.{u}) projection =
      pullback.fst initialVertex.{u} projection ≫ initialVertex := pullback.lift_fst _ _ _
  have hpoint : x ≫ pullback.fst initialVertex.{u} projection = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [Category.assoc, hfirst, ← Category.assoc, hpoint, Category.id_comp] at h
  have hlast : identityVertex ≫ pullback.fst (𝟙 interval.{u}) projection =
      SSet.const terminalVertex := pullback.lift_fst _ _ _
  rw [hlast] at h
  change stdSimplex.δ (1 : Fin 2) = SSet.const (stdSimplex.obj₀Equiv.{u}.symm 1) at h
  rw [stdSimplex.δ_one_eq_const] at h
  have hv := congrArg (stdSimplex.obj₀Equiv.{u} ∘ SSet.yonedaEquiv) h
  simp only [Function.comp_apply, SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at hv
  exact Fin.zero_ne_one hv

example :
    pullbackInclusion.{u}.left ≫ pullback.snd (𝟙 interval.{u}) projection =
      pullback.snd initialVertex.{u} projection :=
  pullback.lift_snd _ _ _

end

end CovariantOvercategoryBaseChangeExamples
