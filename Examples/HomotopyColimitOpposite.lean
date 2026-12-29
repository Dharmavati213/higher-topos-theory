module

import HigherToposTheory.Chapter1.HomotopyColimitOpposite
import HigherToposTheory.Chapter1.TrivialModelStructure
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Cospan

/-!
# Opposite comparison for a moving span

A chosen projective replacement of a span flips its middle Boolean
value. Its two originally supplied maps to the endpoints are constant.
The cocone comparison respects the replacement and the original legs.
-/

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra Opposite
open HigherToposTheory

namespace HomotopyColimitOppositeExamples

noncomputable section

local instance : ModelCategory (Type) := trivialModelStructure (Type)

local instance : HasLimitsOfShape WalkingSpanᵒᵖ (Type)ᵒᵖ :=
  ⟨fun K ↦ hasLimit_of_hasColimit_unop K⟩

private abbrev collapse : Bool ⟶ Unit := ↾fun _ ↦ ()
private abbrev F : WalkingSpan ⥤ Type := span collapse collapse

private def flip : Bool ≅ Bool :=
  Equiv.toIso ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩

private def shift : F ≅ F :=
  spanIsoMk flip (Iso.refl _) (Iso.refl _) (by ext; rfl) (by ext; rfl)

private def replacement : ProjectiveCofibrantReplacement F where
  diagram := F
  hom := shift.hom
  weakEquivalence := (diagramWeakEquivalences_iff _).2 (fun j ↦
    (trivialModelStructure_weakEquivalence_iff _ _).2 inferInstance)
  cofibrant := by
    apply (projectiveCofibrations_iff _).2
    intro X Y p _ hw
    let (j : WalkingSpan) : IsIso (p.app j) :=
      (trivialModelStructure_weakEquivalence_iff _ _).1 ((diagramWeakEquivalences_iff p).1 hw j)
    let : IsIso p := NatIso.isIso_of_isIso_app p
    infer_instance

private abbrev c : Cocone F := colimit.cocone F

example :
    IsHomotopyColimit c ∧ IsHomotopyLimit c.op ∧
    replacement.hom.app WalkingSpan.zero false = true ∧
    replacement.op.unopProjective = replacement ∧
    colimit.ι replacement.diagram WalkingSpan.zero ≫ replacement.comparison c =
      replacement.hom.app WalkingSpan.zero ≫ c.ι.app WalkingSpan.zero := by
  have hw : WeakEquivalence (replacement.comparison c) := by
    apply (trivialModelStructure_weakEquivalence_iff _ _).2
    rw [replacement.comparison_eq_colimMap_desc]
    have h : colimit.desc F c = 𝟙 _ := by
      apply colimit.hom_ext
      intro j
      rw [colimit.ι_desc, Category.comp_id]
      rfl
    rw [h, Category.comp_id]
    exact (colim (J := WalkingSpan) (C := Type)).map_isIso shift.hom
  have hc : IsHomotopyColimit c := ⟨replacement, hw⟩
  exact ⟨hc, (isHomotopyColimit_iff_isHomotopyLimit_op c).1 hc, rfl,
    (projectiveCofibrantReplacementEquivOpposite F).symm_apply_apply replacement,
    replacement.ι_comparison c WalkingSpan.zero⟩

end

end HomotopyColimitOppositeExamples
