module

import HigherToposTheory.Chapter4.LeftKanFactorizationCocartesian
import HigherToposTheory.Chapter2.CocartesianEdges
import LeanFormalizations.Quasicategories.CoherentCylinder

/-!
The cylinder of the identity on the walking arrow maps to a quasicategory over
the interval by inserting an endpoint of the coherent isomorphism. The comparison
is a categorical equivalence that misses vertices. The given projection still
admits a coCartesian lift from a missing vertex over the nondegenerate base edge.
-/

open CategoryTheory CartesianMonoidalCategory HigherToposTheory Limits MonoidalCategory Opposite SSet
open scoped Simplicial

namespace LeftKanFactorizationCocartesianExamples

noncomputable section

universe u

private abbrev I := (Δ[1] : SSet.{u})
private abbrev W := I.{u} ⊗ I.{u}
private abbrev Q := W.{u} ⊗ coherentIso.{u}
private abbrev δ : I.{u} ⟶ I.{u} := 𝟙 _

private instance : IsIso (LeftExtensionCylinder.prismIn δ.{u}) :=
  (LeftExtensionCylinder.isPushout δ).isIso_inl_of_isIso

private def comparison : LeftExtensionCylinder δ.{u} ⟶ Q.{u} :=
  inv (LeftExtensionCylinder.prismIn δ) ≫ lift (𝟙 W.{u}) (SSet.const coherentIso.x₀)

private def projection : Q.{u} ⟶ I.{u} := fst W coherentIso ≫ snd I I

private theorem comparison_over : comparison.{u} ≫ projection = LeftExtensionCylinder.projection δ := by
  apply (cancel_epi (LeftExtensionCylinder.prismIn δ)).1
  simp [comparison, projection, ← Category.assoc]

private theorem comparison_categoricalEquivalence : categoricalEquivalences comparison.{u} :=
  categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
    (coherentIso.categoricalEquivalence_cylinder_endpoint _ _)

private def omittedVertex : (Δ[0] : SSet.{u}) ⟶ Q.{u} :=
  lift (lift (stdSimplex.δ (0 : Fin 2)) (stdSimplex.δ (1 : Fin 2))) (SSet.const coherentIso.x₁)

private theorem comparison_misses_vertex :
    ¬ ∃ x : (Δ[0] : SSet.{u}) ⟶ LeftExtensionCylinder δ.{u}, x ≫ comparison = omittedVertex := by
  rintro ⟨x, hx⟩
  have h := congrArg (· ≫ snd W.{u} coherentIso.{u}) hx
  have he : (SSet.const coherentIso.x₀ : (Δ[0] : SSet.{u}) ⟶ coherentIso) = SSet.const coherentIso.x₁ := by
    simpa [comparison, omittedVertex, Category.assoc, SSet.comp_const] using h
  apply (by decide : WalkingIso.zero.{u} ≠ WalkingIso.one)
  have h' := congrArg (fun f ↦ nerveEquiv (SSet.yonedaEquiv f)) he
  simp only [SSet.yonedaEquiv_const] at h'
  exact h'

example : (¬ ∃ x : (Δ[0] : SSet.{u}) ⟶ LeftExtensionCylinder δ.{u}, x ≫ comparison = omittedVertex) ∧
    ∃ e : I.{u} ⟶ Q.{u}, stdSimplex.δ (1 : Fin 2) ≫ e = omittedVertex ∧
      e ≫ projection = 𝟙 _ ∧ HigherToposTheory.IsCocartesianEdge projection e := by
  let : I.{u}.Quasicategory := by infer_instance
  let : W.{u}.Quasicategory := quasicategory_of_innerFibration (snd I I)
  let : Q.{u}.Quasicategory := quasicategory_of_innerFibration (snd W coherentIso)
  have hp := LeftExtensionCylinder.isCocartesianFibration_of_factorization δ projection comparison
    comparison_categoricalEquivalence comparison_over
  have ho := (isCocartesianFibration_iff_shared _).1 hp
  obtain ⟨e, he, hbase, hcart⟩ := ho.2 omittedVertex (𝟙 _) (by simp [omittedVertex, projection])
  exact ⟨comparison_misses_vertex, e, he, hbase, (isCocartesianEdge_iff_shared _ _).2 hcart⟩

end

end LeftKanFactorizationCocartesianExamples
