import HigherToposTheory.Chapter4.GeneralLeftKanExtension
import HigherToposTheory.Chapter4.RelativeColimits

/-! The constant terminal diagram on the cylinder of the identity of a point admits
an interval factorization in which the interval map is the identity. The original
source maps into its zero fiber and the target maps to the other endpoint. -/

open CategoryTheory CartesianMonoidalCategory HigherToposTheory Limits MonoidalCategory Opposite SSet
open scoped Simplicial

namespace GeneralLeftKanExtensionExample

noncomputable section

universe u

private abbrev pointId : (Δ[0] : SSet.{u}) ⟶ Δ[0] := 𝟙 _

private def cylinderProjectionIso : LeftExtensionCylinder (pointId.{u}) ≅ (Δ[1] : SSet.{u}) where
  hom := LeftExtensionCylinder.projection pointId
  inv := lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ LeftExtensionCylinder.prismIn pointId
  hom_inv_id := by
    let : IsIso (LeftExtensionCylinder.prismIn (pointId.{u})) := by
      change IsIso (pushout.inl (SSet.ι₁ : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1]) (𝟙 _))
      infer_instance
    apply (cancel_epi (LeftExtensionCylinder.prismIn pointId)).1
    rw [LeftExtensionCylinder.prismIn_projection_assoc, Category.comp_id, ← Category.assoc]
    conv_rhs => rw [← Category.id_comp (LeftExtensionCylinder.prismIn pointId)]
    apply congrArg (· ≫ LeftExtensionCylinder.prismIn pointId)
    apply CartesianMonoidalCategory.hom_ext
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp
  inv_hom_id := by simp

private def pointUndercategoryIsTerminal {X : SSet.{u}} (a : X ⟶ Δ[0]) :
    IsTerminal (simplicialUndercategory a) :=
  IsTerminal.ofUniqueHom
    (fun T ↦ (simplicialUndercategoryHomEquiv a T).symm
      ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩)
    (fun T t ↦ by
      apply (simplicialUndercategoryHomEquiv a T).injective
      apply Subtype.ext
      exact stdSimplex.isTerminalObj₀.hom_ext _ _)

private theorem pointConeColimit {X : SSet.{u}} (c : simplicialJoin X Δ[0] ⟶ Δ[0]) :
    IsColimitDiagram c := by
  rw [isColimitDiagram_iff_trivialKanFibrations_restrict]
  have := isIso_of_isTerminal (pointUndercategoryIsTerminal c)
    (pointUndercategoryIsTerminal (simplicialJoinInl X Δ[0] ≫ c))
    (simplicialUndercategoryChange (r := simplicialJoinInl X Δ[0] ≫ c) c
      (simplicialJoinInl X Δ[0]) (𝟙 _) (by simp))
  exact trivialKanFibrations.of_isIso _

private def factorization :
    LeftKanExtension.Factorization (stdSimplex.isTerminalObj₀.from (LeftExtensionCylinder pointId.{u})) where
  shape := Δ[1]
  quasicategory := inferInstance
  projection := 𝟙 _
  fromCylinder := cylinderProjectionIso.hom
  categoricalEquivalence := categoricalEquivalences.of_isIso _
  overInterval := Category.comp_id _
  diagram := stdSimplex.isTerminalObj₀.from _
  fac := stdSimplex.isTerminalObj₀.hom_ext _ _
  isLeftKan := fun _ ↦ pointConeColimit _

example : IsLeftKanExtensionAlong
    (stdSimplex.isTerminalObj₀.from (LeftExtensionCylinder pointId.{u})) :=
  ⟨factorization⟩

example : LeftExtensionCylinder.targetIn pointId.{u} ≫ factorization.fromCylinder ≫
    factorization.projection ≠ LeftKanExtension.zeroEndpoint := by
  rw [factorization.overInterval, LeftExtensionCylinder.targetIn_projection]
  intro h
  have hv := congrArg (fun f : (Δ[0] : SSet.{u}) ⟶ Δ[1] ↦ stdSimplex.obj₀Equiv
    (SSet.yonedaEquiv f)) h
  apply (by decide : (1 : Fin 2) ≠ 0)
  simpa only [LeftKanExtension.zeroEndpoint, SSet.yonedaEquiv_const, Equiv.apply_symm_apply] using hv

end

end GeneralLeftKanExtensionExample
