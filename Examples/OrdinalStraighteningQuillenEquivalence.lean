module

import HigherToposTheory.Chapter2.OrdinalStraighteningQuillenEquivalence
import HigherToposTheory.Chapter2.RightMappingGeometricCounit
import LeanFormalizations.CompleteSegalSpaces.DiscreteFibrations

/-!
The printed walking-edge diagram includes a point as the false label of a
discrete two-point space. At original simplex vertex zero, the literal
ordinal counit hits each of the two labels on an explicitly constructed
vertex in the realized strict fiber.
-/

open CategoryTheory HomotopicalAlgebra Limits Opposite SSet
open HigherToposTheory.OrdinalStraighteningQuillen
open LeanFormalizations.Quasicategories (subdivisionCollapseQuotientMap rightMappingRealizationStdSimplexIso)
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.Examples.OrdinalStraighteningQuillen

noncomputable section

private abbrev point : SSet.{0} := (SimplicialObject.const (Type 0)).obj PUnit
private abbrev labels : SSet.{0} := (SimplicialObject.const (Type 0)).obj Bool
private abbrev includeFalse : point ⟶ labels := SSet.const false

private def toFin : Ordinal.{0} 1 ⥤ Fin 2 where
  obj := ULift.down
  map {x y} f := homOfLE (show x.down ≤ y.down from (leOfHom f : x ≤ y))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private def walkingDiagram : Ordinal.{0} 1 ⥤ SSet.{0} :=
  toFin ⋙ ComposableArrows.mk₁ includeFalse

private abbrev moving : Diagram.{0} 1 := (ordinalDiagramEquivalence 1).inverse.obj walkingDiagram

private theorem discreteKan (T : Type) : SSet.KanComplex ((SimplicialObject.const (Type 0)).obj T) := by
  let hT : IsTerminal point := Functor.isTerminalConst _ Types.isTerminalPUnit
  exact (isFibrant_iff_of_isTerminal (hT.from _) hT).2 (SSet.fibration_of_const _)

private theorem walkingDiagram_kan (i : Ordinal.{0} 1) : (walkingDiagram.obj i).KanComplex := by
  rcases i with ⟨i⟩
  fin_cases i
  · exact discreteKan PUnit
  · exact discreteKan Bool

private theorem moving_kan (b : Base.{0} 1) : (moving.presheaf.value b).KanComplex := by
  let r : Fin 2 := (show Ordinal.{0} 1 from b).down
  change (moving.presheaf.value (ULift.up r)).KanComplex
  rw [ordinalDiagramEquivalence_inverse_value]
  exact walkingDiagram_kan _

private theorem includesOnlyFalse :
    ¬ Function.Surjective ((walkingDiagram.map
      (homOfLE (by decide : (ULift.up (0 : Fin 2) : Ordinal.{0} 1) ≤ ULift.up 1))).app (op ⦋0⦌)) := by
  intro h
  obtain ⟨v, hv⟩ := h true
  exact Bool.false_ne_true hv

private abbrev R := rightMappingRealization.{0}

private def generator : (Δ[0] : SSet.{0}) ⟶ R.obj Δ[0] :=
  let chain : PartialOrder.NonemptyFiniteChains (ULift.{0} (Fin 1)) :=
    { finset := {ULift.up 0}
      comparable := fun a b ↦ le_total a.val b.val }
  SSet.const (ComposableArrows.mk₀ chain) ≫ subdivisionCollapseQuotientMap.app ⦋0⦌ ≫
    coherentRightMappingWeightIso.inv.app ⦋0⦌ ≫
    (rightMappingRealizationStdSimplexIso coherentRealization coherentRealizationObjectsIso).inv.app ⦋0⦌

set_option backward.isDefEq.respectTransparency false in
private theorem counitHitsVertex (r : Fin 2)
    (v : (moving.presheaf.value (coherentUnstraighteningLabel
      (coherentRealizationOrdinalAugmentation 1) (stdSimplex.obj₀Equiv.symm r))) _⦋0⦌) :
    ∃ z, (SimplicialPresheafDiagram.component ((adjunction 1).counit.app moving)
      (coherentUnstraighteningLabel (coherentRealizationOrdinalAugmentation 1)
        (stdSimplex.obj₀Equiv.symm r))).app (op ⦋0⦌) z = v := by
  let φ := coherentRealizationOrdinalAugmentation.{0} 1
  let s := stdSimplex.obj₀Equiv.symm r
  let U := (coherentUnstraighteningFunctor φ).obj moving
  let K := moving.presheaf.value (coherentUnstraighteningLabel φ s)
  let j := coherentUnstraighteningFunctorFiberIso φ moving s
  let t : R.obj (Δ[0] : SSet.{0}) ⟶ K := SSet.const v
  let a := (coherentRightMappingAdjunction.homEquiv (Δ[0] : SSet.{0}) K) t
  let f := generator ≫ R.map (a ≫ j.inv) ≫ coherentFirstFiberComparison U.hom φ s
  let e := SimplicialPresheafDiagram.component ((adjunction 1).counit.app moving)
    (coherentUnstraighteningLabel φ s)
  have h : f ≫ e = SSet.const v := by
    dsimp only [f, e]
    rw [Category.assoc, Category.assoc, counit_component_firstFiber moving r,
      ← Category.assoc (R.map (a ≫ j.inv)), ← Functor.map_comp,
      Category.assoc, j.inv_hom_id, Category.comp_id]
    have ha : R.map a ≫ coherentRightMappingAdjunction.counit.app K = t := by
      exact (Adjunction.homEquiv_counit coherentRightMappingAdjunction (Δ[0] : SSet.{0}) K a).symm.trans
        ((coherentRightMappingAdjunction.homEquiv (Δ[0] : SSet.{0}) K).symm_apply_apply t)
    rw [ha, SSet.comp_const]
  exact ⟨SSet.yonedaEquiv f, by rw [← SSet.yonedaEquiv_comp, h, SSet.yonedaEquiv_const]⟩

private def labelAtZero (v : Bool) : (moving.presheaf.value (ULift.up (0 : Fin 2))) _⦋0⦌ :=
  let h : moving.presheaf.value (ULift.up (0 : Fin 2)) = labels := ordinalDiagramEquivalence_inverse_value _ _
  (eqToHom h.symm).app (op ⦋0⦌) v

private theorem twoLabels :
    labelAtZero false ≠ labelAtZero true := by
  let h : moving.presheaf.value (ULift.up (0 : Fin 2)) = labels := ordinalDiagramEquivalence_inverse_value _ _
  have hmono : Mono ((eqToHom h.symm).app (op ⦋0⦌)) :=
    (NatTrans.mono_iff_mono_app _).1 inferInstance _
  exact fun h' ↦ Bool.false_ne_true (((mono_iff_injective _).1 hmono) h')

/-- The moving diagram is projectively fibrant. Its counit at geometric
vertex zero is a weak equivalence and takes two distinct values. -/
example :
    letI := projectiveOrdinalModelCategory.{0} 1
    let e := SimplicialPresheafDiagram.component ((adjunction 1).counit.app moving)
      (ULift.up (0 : Fin 2))
    IsFibrant moving ∧ simplicialGeometricWeakEquivalences e ∧
      labelAtZero false ≠ labelAtZero true ∧
      (∃ v, e.app (op ⦋0⦌) v = labelAtZero false) ∧
      (∃ v, e.app (op ⦋0⦌) v = labelAtZero true) := by
  let : ∀ b, (moving.presheaf.value b).KanComplex := moving_kan
  have h : ∀ v, ∃ z, (SimplicialPresheafDiagram.component ((adjunction 1).counit.app moving)
      (coherentUnstraighteningLabel (coherentRealizationOrdinalAugmentation 1)
        (stdSimplex.obj₀Equiv.symm 0))).app (op ⦋0⦌) z = v := counitHitsVertex 0
  rw [label_eq] at h
  exact ⟨(projectiveFibrant_iff moving).2 moving_kan, counit_component_weakEquivalence moving _, twoLabels,
    h (labelAtZero false), h (labelAtZero true)⟩

example : ¬ Function.Surjective ((walkingDiagram.map
    (homOfLE (by decide : (ULift.up (0 : Fin 2) : Ordinal.{0} 1) ≤ ULift.up 1))).app (op ⦋0⦌)) :=
  includesOnlyFalse

end
end HigherToposTheory.Examples.OrdinalStraighteningQuillen
