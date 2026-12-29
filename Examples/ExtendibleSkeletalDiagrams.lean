module

import HigherToposTheory.Chapter2.ExtendibleSkeletalDiagrams
import HigherToposTheory.Chapter2.MinimalModels
import LeanFormalizations.Quasicategories.HomotopyPullbackConservativity

open CategoryTheory HigherToposTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory.EquivalenceCylinderBoundaryReduction
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace ExtendibleSkeletalDiagramsExamples

-- Start with a constant extension at one vertex and change the prescribed
-- boundary map to the other vertex along the walking isomorphism.
example : ∃ f : (Δ[1] : SSet.{0}) ⟶ coherentIso.{0},
    stdSimplex.δ (1 : Fin 2) ≫ f = SSet.const coherentIso.x₁ ∧
      f ≠ SSet.const coherentIso.x₀ := by
  let i := SSet.stdSimplex.{0}.δ (1 : Fin 2)
  let E := SSet.yonedaEquiv.symm coherentIso.hom.edge
  let H : (Δ[0] ⊗ Δ[1] : SSet.{0}) ⟶ coherentIso.{0} := snd _ _ ≫ E
  have h₀ : ι₀ ≫ H = SSet.const coherentIso.x₀ := by
    change ι₀ ≫ snd _ _ ≫ E = _
    rw [ι₀_snd_assoc, ← stdSimplex.δ_one_eq_const, Edge.δ_one_yonedaEquiv_symm, yonedaEquiv_symm_zero]
  have h₁ : ι₁ ≫ H = SSet.const coherentIso.x₁ := by
    change ι₁ ≫ snd _ _ ≫ E = _
    rw [ι₁_snd_assoc, ← stdSimplex.δ_zero_eq_const, Edge.δ_zero_yonedaEquiv_symm, yonedaEquiv_symm_zero]
  have hH : IsEquivalenceCylinder H := by
    apply (isEquivalenceCylinder_iff H).2
    intro t
    have ht : cylinderEdge H t = coherentIso.hom.edge := by
      rw [cylinderEdge]
      change SSet.yonedaEquiv (lift (SSet.const t) (𝟙 _) ≫ snd _ _ ≫ E) = _
      rw [CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp]
      exact Equiv.apply_symm_apply _ _
    rw [ht]
    apply (edge_mem_equivalenceCore_iff_isIso_homMk _).1
    exact edge_mem_equivalenceCore_iff.2 ⟨coherentIso.invStructHom.ofEq rfl⟩
  obtain ⟨f, hf⟩ := (exists_extension_iff_of_equivalenceCylinder i H hH).1
    ⟨SSet.const coherentIso.x₀, by rw [SSet.comp_const, h₀]⟩
  refine ⟨f, hf.trans h₁, fun eq ↦ coherentIso_x₀_ne_x₁ ?_⟩
  rw [eq, SSet.comp_const, h₁] at hf
  exact congrArg SSet.yonedaEquiv hf

private def constantDiagram (v : coherentIso.{0} _⦋0⦌) :
    ExtendibleSkeletalDiagram 1 (Δ[1] : SSet.{0}) coherentIso.{0} :=
  ⟨SSet.const v, ⟨SSet.const v, SSet.comp_const _ _⟩⟩

-- Absolute equivalence of the two walking-isomorphism vertices cannot
-- identify their constant diagrams relative to the whole vertex skeleton.
example : (constantDiagram coherentIso.x₀).classOf ≠ (constantDiagram coherentIso.x₁).classOf := by
  intro e
  have h := (ExtendibleSkeletalDiagram.classOf_eq_iff _ _).1 e
  unfold ExtendibleSkeletalDiagram.Rel at h
  let x : (Δ[1] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let v : ((Δ[1] : SSet.{0}).skeleton 1 : SSet.{0}) _⦋0⦌ :=
    ⟨x, (Δ[1] : SSet.{0}).mem_skeleton x (by decide)⟩
  have he := congrArg (fun g : ((Δ[1] : SSet.{0}).skeleton 1 : SSet.{0}) ⟶ coherentIso.{0} ↦
    g.app (op ⦋0⦌) v) (IsHomotopicRelOver.restrict_tgt h)
  exact coherentIso_x₀_ne_x₁ he.symm

end ExtendibleSkeletalDiagramsExamples
