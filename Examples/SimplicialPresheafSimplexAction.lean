import HigherToposTheory.Chapter3.SimplicialPresheafSimplexAction
import HigherToposTheory.Chapter2.CoherentStraighteningAdjunction

/-! A Hom presheaf on the thickened triangle acts by inserting the middle vertex
when the presheaf value at that vertex is restricted along the first arrow. -/

open CategoryTheory EnrichedCategory MonoidalCategory CartesianMonoidalCategory HigherToposTheory
open scoped Simplicial

universe u

namespace SimplicialPresheafSimplexActionExamples

noncomputable section

private abbrev B : SmallSimplicialCategory.{u} := cosimplicialThickening.obj ⦋2⦌

private abbrev first : SimplicialThickening (ULift.{u} (Fin 3)) := ⟨⟨0⟩⟩
private abbrev middle : SimplicialThickening (ULift.{u} (Fin 3)) := ⟨⟨1⟩⟩
private abbrev last : SimplicialThickening (ULift.{u} (Fin 3)) := ⟨⟨2⟩⟩

private abbrev F : SimplicialPresheaf B.{u} := enrichedHomPresheaf (𝟙 B) last

private def firstArrow : (Δ[0] : SSet.{u}) ⟶ (first ⟶[SSet.{u}] middle) :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₀
    (thickeningEndpointPath (⟨0⟩ : ULift.{u} (Fin 3)) ⟨1⟩ (by decide)))

private def secondArrow : (Δ[0] : SSet.{u}) ⟶ F.value middle := by
  change (Δ[0] : SSet.{u}) ⟶ nerve (middle ⟶ last)
  exact SSet.yonedaEquiv.symm (ComposableArrows.mk₀
      (thickeningEndpointPath (⟨1⟩ : ULift.{u} (Fin 3)) ⟨2⟩ (by decide)))

private def directArrow : (Δ[0] : SSet.{u}) ⟶ F.value first := by
  change (Δ[0] : SSet.{u}) ⟶ nerve (first ⟶ last)
  exact SSet.yonedaEquiv.symm (ComposableArrows.mk₀
      (thickeningEndpointPath (⟨0⟩ : ULift.{u} (Fin 3)) ⟨2⟩ (by decide)))

-- Restriction of the second arrow along the first is the actual composite in the
-- long Hom. It contains the intermediate vertex, which the direct arrow omits.
set_option backward.isDefEq.respectTransparency false in
example : F.actionOnFamilies firstArrow.{u} secondArrow ≠ directArrow := by
  intro h
  have hcomp :
      F.actionOnFamilies firstArrow.{u} secondArrow =
        lift firstArrow secondArrow ≫ eComp SSet.{u} first middle last := by
    change lift firstArrow secondArrow ≫ (enrichedHomPresheaf (𝟙 B) last).action first middle = _
    rw [enrichedHomPresheaf_action]
    exact congrArg (lift firstArrow secondArrow ≫ ·)
      (Category.id_comp (eComp SSet.{u} first middle last))
  rw [hcomp] at h
  have hvertex := congrArg (fun f : (Δ[0] : SSet.{u}) ⟶ nerve (first ⟶ last) ↦
    (SSet.yonedaEquiv f).obj 0) h
  have hpath := Iff.of_eq (congrArg
    (fun p : SimplicialThickening.Path (⟨0⟩ : ULift.{u} (Fin 3)) ⟨2⟩ ↦
      (⟨1⟩ : ULift.{u} (Fin 3)) ∈ p.I) hvertex)
  change (⟨1⟩ : ULift.{u} (Fin 3)) ∈ ({⟨0⟩, ⟨1⟩} : Set (ULift.{u} (Fin 3))) ∪ {⟨1⟩, ⟨2⟩} ↔
    (⟨1⟩ : ULift.{u} (Fin 3)) ∈ ({⟨0⟩, ⟨2⟩} : Set (ULift.{u} (Fin 3))) at hpath
  exact (by simp : (⟨1⟩ : ULift.{u} (Fin 3)) ∉ ({⟨0⟩, ⟨2⟩} : Set (ULift.{u} (Fin 3))))
    (hpath.mp (Or.inl (by simp)))

end

end SimplicialPresheafSimplexActionExamples
