module

import HigherToposTheory.Chapter5.CofinalLinearOrderGluing

/-!
# The cofinal gluing in the three-element chain

For the cofinal suborder consisting of the middle vertex, the two original
pieces supply the adjacent edges. Their pushout omits the edge from the first
vertex to the greatest one. The one-element order also exercises the empty
cofinal suborder case.
-/

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.CofinalLinearOrderGluing
open scoped Simplicial

namespace HigherToposTheoryExamples.CofinalLinearOrderGluing

noncomputable section

private abbrev B : Set (Fin 3) := {1}

private theorem hB : B ⊆ belowTop (Fin 3) := by
  intro b hb
  have e : b = 1 := hb
  subst b
  decide

private theorem cofinalB : ∀ a : belowTop (Fin 3), ∃ b : B, a.val ≤ b.val := by
  intro a
  refine ⟨⟨1, rfl⟩, ?_⟩
  have ha := a.property
  change a.val ≠ (2 : Fin 3) at ha
  change a.val ≤ 1
  omega

private def edge {x y : Fin 3} (h : x ≤ y) : (nerve (Fin 3)) _⦋1⦌ :=
  ComposableArrows.mk₁ (homOfLE h)

private def baseEdge : (nerve (belowTop (Fin 3))) _⦋1⦌ :=
  ComposableArrows.mk₁ (homOfLE (show (0 : Fin 3) ≤ 1 by decide) :
    (⟨0, by decide⟩ : belowTop (Fin 3)) ⟶ ⟨1, by decide⟩)

private def topEdge : (nerve (withTopVertices B)) _⦋1⦌ :=
  ComposableArrows.mk₁ (homOfLE (show (1 : Fin 3) ≤ 2 by decide) :
    (⟨1, Set.mem_insert_of_mem _ rfl⟩ : withTopVertices B) ⟶ ⟨2, Set.mem_insert _ _⟩)

/-- The left pushout leg carries the actual edge from zero to one. -/
theorem leftEdge_image :
    (comparison hB).app (op ⦋1⦌) ((pushout.inl (intoBase hB) intoTop).app (op ⦋1⦌) baseEdge) =
      edge (x := 0) (y := 1) (by decide) := by
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, inl_comparison]
  refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
  rw [LeanFormalizations.Quasicategories.nerveSubsetInclusion_app_obj]
  fin_cases i <;> rfl

/-- The right pushout leg carries the actual edge from one to two. -/
theorem rightEdge_image :
    (comparison hB).app (op ⦋1⦌) ((pushout.inr (intoBase hB) intoTop).app (op ⦋1⦌) topEdge) =
      edge (x := 1) (y := 2) (by decide) := by
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, inr_comparison]
  refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
  rw [LeanFormalizations.Quasicategories.nerveSubsetInclusion_app_obj]
  fin_cases i <;> rfl

/-- The composite edge is absent from the image of the actual pushout, even though
the comparison is a categorical equivalence. -/
theorem properGluing :
    HigherToposTheory.SimplicialMap.IsCategoricalEquivalence (comparison hB) ∧
      ¬ ∃ x : (glued hB) _⦋1⦌,
        (comparison hB).app (op ⦋1⦌) x = edge (x := 0) (y := 2) (by decide) := by
  refine ⟨isCategoricalEquivalence_comparison hB cofinalB, ?_⟩
  intro h
  rcases (mem_range_comparison_iff hB _).mp h with hb | ht
  · exact hb 1 rfl
  · have h₀ : (0 : Fin 3) ∈ withTopVertices B := ht 0
    rcases Set.mem_insert_iff.mp h₀ with e | e <;> contradiction

private theorem emptyBelow : (∅ : Set (Fin 1)) ⊆ belowTop (Fin 1) := Set.empty_subset _

/-- For the empty cofinal suborder of the one-element order, the comparison
is an isomorphism as well as a categorical equivalence. -/
theorem emptyGluing :
    IsIso (comparison emptyBelow) ∧
      HigherToposTheory.SimplicialMap.IsCategoricalEquivalence (comparison emptyBelow) := by
  have hc (a : belowTop (Fin 1)) : ∃ b : (∅ : Set (Fin 1)), a.val ≤ b.val :=
    (a.property (Subsingleton.elim _ _)).elim
  have : Epi (comparison emptyBelow) := (Subcomplex.range_eq_top_iff _).mp (by
    apply top_unique
    intro d x _
    exact (mem_range_comparison_iff emptyBelow x).2
      (Or.inr (fun i ↦ Set.mem_insert_iff.mpr (Or.inl (Subsingleton.elim _ _)))))
  exact ⟨isIso_of_mono_of_epi _, isCategoricalEquivalence_comparison emptyBelow hc⟩

end

end HigherToposTheoryExamples.CofinalLinearOrderGluing
