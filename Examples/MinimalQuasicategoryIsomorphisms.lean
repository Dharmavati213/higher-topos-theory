module

import HigherToposTheory.Chapter2.MinimalQuasicategoryIsomorphisms

/-!
Relabeling the two-point order gives a categorical equivalence of minimal
quasicategories. Its simplicial inverse recovers the actual nonidentity edge.
The source inclusion into the walking isomorphism shows why minimality matters.
-/

open CategoryTheory HigherToposTheory Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.Examples.MinimalQuasicategoryIsomorphisms

noncomputable section

private def labels : Fin 2 ≃o ULift.{0} (Fin 2) where
  toFun := ULift.up
  invFun := ULift.down
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private def relabel : Fin 2 ⥤ ULift.{0} (Fin 2) := labels.monotone.functor

private def relabelIso : Cat.of (Fin 2) ≅ Cat.of (ULift.{0} (Fin 2)) :=
  Cat.isoOfEquiv labels.equivalence labels.left_inv labels.right_inv
    (fun _ ↦ (Preorder.subsingleton_hom (α := Fin 2) _ _).elim _ _)
    (fun _ ↦ (Preorder.subsingleton_hom (α := ULift.{0} (Fin 2)) _ _).elim _ _)

private theorem relabelIso_hom : relabelIso.hom = relabel.toCatHom := rfl

private def sourceEdge : (nerve (Fin 2)) _⦋1⦌ :=
  ComposableArrows.mk₁ (homOfLE (by decide : (0 : Fin 2) ≤ 1))

private def targetEdge : (nerve (ULift.{0} (Fin 2))) _⦋1⦌ :=
  ComposableArrows.mk₁ (homOfLE (by decide :
    (ULift.up (0 : Fin 2) : ULift.{0} (Fin 2)) ≤ ULift.up 1))

private theorem relabel_edge : (nerveMap relabel).app (op ⦋1⦌) sourceEdge = targetEdge := by
  ext j
  fin_cases j <;> rfl

example : ∃ i : nerve (Fin 2) ≅ nerve (ULift.{0} (Fin 2)),
    i.hom = nerveMap relabel ∧ i.inv.app (op ⦋1⦌) targetEdge = sourceEdge := by
  have hf : SSet.categoricalEquivalences (nerveMap relabel) := by
    have hIso : IsIso (nerveMap relabel) := by
      change IsIso (nerveFunctor.map relabel.toCatHom)
      rw [← relabelIso_hom]
      infer_instance
    exact MorphismProperty.of_isIso _ _
  let := (isMinimalQuasicategory_nerve (Fin 2)).isIso_of_isCategoricalEquivalence
    (isMinimalQuasicategory_nerve (ULift.{0} (Fin 2)))
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hf)
  refine ⟨asIso (nerveMap relabel), rfl, ?_⟩
  rw [← relabel_edge]
  exact congrArg (fun f ↦ f.app (op ⦋1⦌) sourceEdge) (IsIso.hom_inv_id (nerveMap relabel))

example : SimplicialMap.IsCategoricalEquivalence coherentIso.sourceInclusion.{0} ∧
    ¬ IsMinimalQuasicategory coherentIso.{0} ∧ ¬ IsIso coherentIso.sourceInclusion.{0} := by
  refine ⟨SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
    coherentIso.categoricalEquivalence_sourceInclusion, not_isMinimalQuasicategory_coherentIso, ?_⟩
  intro h
  let := h
  have hs : Function.Surjective (coherentIso.sourceInclusion.{0}.app (op ⦋0⦌)) :=
    (epi_iff_surjective _).mp inferInstance
  obtain ⟨x, hx⟩ := hs coherentIso.x₁
  rw [coherentIso.sourceInclusion_eq_const] at hx
  exact coherentIso_x₀_ne_x₁ hx

end

end HigherToposTheory.Examples.MinimalQuasicategoryIsomorphisms
