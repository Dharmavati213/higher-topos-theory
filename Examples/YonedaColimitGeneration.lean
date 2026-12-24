module

import HigherToposTheory.Chapter4.OrdinaryNerveCocones
import HigherToposTheory.Chapter5.YonedaColimitGeneration

/-!
The two incomparable vertices of the Boolean square have an actual binary
coproduct cone with a third vertex as its apex. A colimit-stable full
subcategory containing the two vertices must also contain that apex.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open scoped Simplicial

namespace YonedaColimitGenerationExamples

noncomputable section

private abbrev Square := Set Bool

private def corners : Discrete Bool ⥤ Square :=
  Discrete.functor fun b ↦ {b}

private def cornerCone : Cocone corners where
  pt := Set.univ
  ι :=
    { app := fun b ↦ homOfLE (Set.subset_univ ({b.as} : Square))
      naturality := by intros; apply Subsingleton.elim }

private def cornerConeIsColimit : IsColimit cornerCone where
  desc s := homOfLE fun b _ ↦ leOfHom (s.ι.app ⟨b⟩) (by simp [corners])
  fac _ _ := Subsingleton.elim _ _
  uniq _ _ _ := Subsingleton.elim _ _

private abbrev K := nerve (Discrete Bool)
private abbrev C := nerve Square
private abbrev c : simplicialRightCone K ⟶ C := nerveCoconeDiagram cornerCone
private abbrev corner (x : Square) : C _⦋0⦌ := nerveEquiv.symm x
private abbrev source (b : Bool) : K _⦋0⦌ := nerveEquiv.symm (⟨b⟩ : Discrete Bool)

private theorem atCorner (b : Bool) :
    (nerveMap corners).app (op ⦋0⦌) (source b) = corner {b} :=
  nerveMap_app_mk₀ corners ⟨b⟩

private theorem apex :
    c.app (op ⦋0⦌) (simplicialRightConeVertex K) = corner Set.univ :=
  (SSet.yonedaEquiv_comp (simplicialRightConePoint.app K) c).symm.trans
    ((congrArg SSet.yonedaEquiv (nerveCoconeDiagram_inr cornerCone)).trans
      (Equiv.apply_symm_apply _ _))

/-- The specified cone has distinct base vertices, and its apex is different
from both. Closure applied to the original diagram forces apex membership. -/
example (P : ObjectProperty C.HomotopyCategory) (hP : IsStableUnderSmallColimits.{0} P)
    (h0 : P (SSet.HomotopyCategory.mk (corner {false})))
    (h1 : P (SSet.HomotopyCategory.mk (corner {true}))) :
    (nerveMap corners).app (op ⦋0⦌) (source false) ≠
      (nerveMap corners).app (op ⦋0⦌) (source true) ∧
    (∀ b : Bool, (nerveMap corners).app (op ⦋0⦌) (source b) ≠
      c.app (op ⦋0⦌) (simplicialRightConeVertex K)) ∧
    P (SSet.HomotopyCategory.mk (corner Set.univ)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [atCorner, atCorner]
    intro h
    have he := nerveEquiv.symm.injective h
    have hm : false ∈ ({true} : Square) := he ▸ Set.mem_singleton false
    simp at hm
  · intro b
    rw [apex, atCorner]
    intro h
    have he := nerveEquiv.symm.injective h
    have hm : (!b) ∈ ({b} : Square) := he.symm ▸ Set.mem_univ (!b)
    cases b <;> simp at hm
  · have hr := range_le_fullSubcategory_of_vertices P (nerveMap corners) (by
      intro z
      obtain ⟨⟨b⟩, rfl⟩ := nerveEquiv.symm.surjective z
      rw [atCorner]
      cases b
      · exact h0
      · exact h1)
    let p := Subcomplex.lift (nerveMap corners) hr
    have hp : simplicialRightConeDiagram.app K ≫ c = p ≫ (fullSubcategory C P).ι :=
      (nerveCoconeDiagram_inl cornerCone).trans (Subcomplex.lift_ι _ _).symm
    have hc := (isColimitDiagram_nerveCoconeDiagram_iff cornerCone).2 ⟨cornerConeIsColimit⟩
    exact congrArg SSet.HomotopyCategory.mk apex ▸ hP.mem_apex p c hp hc

end

end YonedaColimitGenerationExamples
