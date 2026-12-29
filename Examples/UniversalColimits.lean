module

import HigherToposTheory.Chapter6.UniversalColimits
import HigherToposTheory.Chapter2.InitialFinalObjects

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint)
open scoped Simplicial

namespace HigherToposTheory.Examples

noncomputable section

/-! ### Positive witness: universal colimits and Lemma 6.1.3.3 / 6.1.3.6 in `Δ[0]` -/

private def isTerminal_ihom_point : IsTerminal ((ihom (Δ[1] : SSet.{0})).obj Δ[0]) := by
  refine IsTerminal.ofUniqueHom
    (fun Y ↦ curry (stdSimplex.isTerminalObj₀.from _))
    fun Y f ↦ ?_
  apply uncurry_injective
  exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem isCartesianFibration_arrowEndpoint_point :
    IsCartesianFibration (arrowEndpoint (Δ[0] : SSet.{0}) 1) := by
  let : IsIso (arrowEndpoint (Δ[0] : SSet.{0}) 1) :=
    isIso_of_isTerminal isTerminal_ihom_point stdSimplex.isTerminalObj₀ _
  exact isCartesianFibration_of_isIso (arrowEndpoint (Δ[0] : SSet.{0}) 1)

private theorem isColimitDiagram_of_isTerminal {K T : SSet.{0}} (hT : IsTerminal T)
    (q : simplicialJoin K (Δ[0] : SSet.{0}) ⟶ T) : IsColimitDiagram q := by
  have hUnder : IsTerminal (simplicialUndercategory (simplicialJoinInl K Δ[0] ≫ q)) := by
    refine IsTerminal.ofUniqueHom
      (fun Y ↦ (simplicialUndercategoryHomEquiv _ Y).symm ⟨hT.from _, hT.hom_ext _ _⟩)
      fun Y z ↦ ?_
    apply (simplicialUndercategoryHomEquiv _ Y).injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    exact hT.hom_ext _ _
  dsimp only [IsColimitDiagram, IsInfinityColimit]
  rw [isInitial_iff_trivialKanFibrations_simplicialUndercategoryProjection]
  have hUnder2 : IsTerminal
      (simplicialUndercategory
        (SSet.const ((simplicialUndercategoryVertexEquiv (simplicialJoinInl K Δ[0] ≫ q)).symm
          ⟨q, rfl⟩) : (Δ[0] : SSet.{0}) ⟶ _)) := by
    refine IsTerminal.ofUniqueHom
      (fun Y ↦ (simplicialUndercategoryHomEquiv _ Y).symm ⟨hUnder.from _, hUnder.hom_ext _ _⟩)
      fun Y z ↦ ?_
    apply (simplicialUndercategoryHomEquiv _ Y).injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    exact hUnder.hom_ext _ _
  let : IsIso (simplicialUndercategoryProjection
      (SSet.const ((simplicialUndercategoryVertexEquiv (simplicialJoinInl K Δ[0] ≫ q)).symm
        ⟨q, rfl⟩) : (Δ[0] : SSet.{0}) ⟶ _)) :=
    isIso_of_isTerminal hUnder2 hUnder _
  exact trivialKanFibrations.of_isIso _

/-- Positive witness: `Δ[0]` has universal colimits (HTT 6.1.1.2) and satisfies the Cartesian
transformation criterion (HTT 6.1.3.3 `(5)`) and strictness of initial objects (HTT 6.1.3.6). -/
example :
    HasUniversalColimits (Δ[0] : SSet.{0}) ∧
      (∀ (K : SSet.{0}) (α : simplicialRightCone K ⟶ (ihom Δ[1]).obj Δ[0]),
        IsCartesianTransformation α →
        IsColimitDiagram (α ≫ arrowEndpoint Δ[0] 1) →
        IsColimitDiagram (α ≫ arrowEndpoint Δ[0] 0)) ∧
      (∀ f : (Δ[1] : SSet.{0}) ⟶ Δ[0],
        LeanFormalizations.Quasicategories.IsInitial (Δ[0] : SSet.{0})
          (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) := by
  have hp := isCartesianFibration_arrowEndpoint_point
  have hUniv : HasUniversalColimits (Δ[0] : SSet.{0}) := by
    intro K
    refine ⟨hp, fun f g _ q _ ↦ ?_⟩
    have hFib : IsTerminal (fixedTargetArrowFiber (edgeEndpointPoint f 0)) := by
      refine IsTerminal.ofUniqueHom
        (fun Y ↦ pullback.lift (isTerminal_ihom_point.from Y) (stdSimplex.isTerminalObj₀.from Y)
          (stdSimplex.isTerminalObj₀.hom_ext _ _))
        fun Y z ↦ pullback.hom_ext (isTerminal_ihom_point.hom_ext _ _)
          (stdSimplex.isTerminalObj₀.hom_ext _ _)
    exact isColimitDiagram_of_isTerminal hFib (q ≫ g)
  have hColim : ∀ (K : SSet.{0}) (d : K ⟶ (Δ[0] : SSet.{0})), ∃ c, IsInfinityColimit d c := by
    intro K d
    let q : simplicialRightCone K ⟶ (Δ[0] : SSet.{0}) := stdSimplex.isTerminalObj₀.from _
    have hq : simplicialJoinInl K (Δ[0] : SSet.{0}) ≫ q = d :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    refine ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨q, hq⟩, ?_⟩
    rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
    exact isColimitDiagram_of_isTerminal stdSimplex.isTerminalObj₀ q
  have hCrit5 := (hasUniversalColimits_iff_cartesianTransformation hp hColim).1 hUniv
  have hInit (f : (Δ[1] : SSet.{0}) ⟶ (Δ[0] : SSet.{0})) :
      LeanFormalizations.Quasicategories.IsInitial (Δ[0] : SSet.{0})
        (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) := by
    apply hUniv.isInitial_of_edge_to_isInitial f
    exact (isInitial_iff_isColimitDiagram_empty _).2
      (isColimitDiagram_of_isTerminal stdSimplex.isTerminalObj₀ _)
  exact ⟨hUniv, hCrit5, hInit⟩

/-! ### Negative control: non-strict initial object refutes universal colimits via HTT 6.1.3.6 -/

/-- A two-object category with a zero object `zero` and a second object `one` whose endomorphism
monoid is `(Bool, &&)`, where `false` is the composite `one → zero → one` and `true = id_one`.
Here `zero` is initial, `one` is not initial, and there is a morphism `one ⟶ zero`. -/
private inductive BadInitObj : Type where
  | zero
  | one

private def BadInitHom (x y : BadInitObj) : Type :=
  match x, y with
  | .zero, _ => PUnit
  | .one, .zero => PUnit
  | .one, .one => Bool

private instance : SmallCategory BadInitObj where
  Hom := BadInitHom
  id
    | .zero => PUnit.unit
    | .one => true
  comp {X Y Z} f g :=
    match X, Y, Z, f, g with
    | .zero, _, _, _, _ => PUnit.unit
    | .one, .zero, .zero, _, _ => PUnit.unit
    | .one, .zero, .one, _, _ => false
    | .one, .one, .zero, _, _ => PUnit.unit
    | .one, .one, .one, a, b => a && b
  id_comp {X Y} f :=
    match X, Y, f with
    | .zero, _, _ => rfl
    | .one, .zero, _ => rfl
    | .one, .one, true => rfl
    | .one, .one, false => rfl
  comp_id {X Y} f :=
    match X, Y, f with
    | .zero, _, _ => rfl
    | .one, .zero, _ => rfl
    | .one, .one, true => rfl
    | .one, .one, false => rfl
  assoc {W X Y Z} f g h :=
    match W, X, Y, Z, f, g, h with
    | .zero, _, _, _, _, _, _ => rfl
    | .one, .zero, .zero, .zero, _, _, _ => rfl
    | .one, .zero, .zero, .one, _, _, _ => rfl
    | .one, .zero, .one, .zero, _, _, _ => rfl
    | .one, .zero, .one, .one, _, _, _ => rfl
    | .one, .one, .zero, .zero, _, _, _ => rfl
    | .one, .one, .zero, .one, a, _, _ => by cases a <;> rfl
    | .one, .one, .one, .zero, _, _, _ => rfl
    | .one, .one, .one, .one, a, b, c => by
        change ((a && b) && c) = (a && (b && c))
        exact Bool.and_assoc a b c

/-- Negative control: `nerve BadInitObj` has a morphism `one ⟶ zero` into its initial object
`zero` from the non-initial object `one`, so HTT Lemma 6.1.3.6 immediately refutes
`HasUniversalColimitsOfShape (⊥_ SSet.{0}) (nerve BadInitObj)` and hence
`HasUniversalColimits (nerve BadInitObj)`. -/
example :
    ¬ HasUniversalColimitsOfShape (⊥_ SSet.{0}) (nerve BadInitObj) ∧
      ¬ HasUniversalColimits (nerve BadInitObj) := by
  let arr : BadInitObj.one ⟶ BadInitObj.zero := PUnit.unit
  let f : (Δ[1] : SSet.{0}) ⟶ nerve BadInitObj :=
    SSet.yonedaEquiv.symm (ComposableArrows.mk₁ arr)
  have hZeroInit : LeanFormalizations.Quasicategories.IsInitial (nerve BadInitObj)
      (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) := by
    have hTarget : f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
        nerveEquiv.symm BadInitObj.zero := by
      rfl
    rw [hTarget, isInitial_nerve_iff_nonempty_isInitial]
    exact ⟨Limits.IsInitial.ofUniqueHom (fun _ ↦ PUnit.unit) (fun _ _ ↦ rfl)⟩
  have hOneNotInit : ¬ LeanFormalizations.Quasicategories.IsInitial (nerve BadInitObj)
      (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) := by
    have hSource : f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
        nerveEquiv.symm BadInitObj.one := by
      rfl
    rw [hSource, isInitial_nerve_iff_nonempty_isInitial]
    rintro ⟨hI⟩
    let t1 : BadInitObj.one ⟶ BadInitObj.one := true
    let t2 : BadInitObj.one ⟶ BadInitObj.one := false
    have hEq : t1 = t2 := hI.hom_ext t1 t2
    exact Bool.noConfusion hEq
  have hNotEmpty : ¬ HasUniversalColimitsOfShape (⊥_ SSet.{0}) (nerve BadInitObj) :=
    fun hUniv ↦ hOneNotInit (isInitial_of_edge_to_isInitial hUniv f hZeroInit)
  exact ⟨hNotEmpty, fun hUniv ↦ hNotEmpty (hUniv (⊥_ SSet.{0}))⟩

end

end HigherToposTheory.Examples
