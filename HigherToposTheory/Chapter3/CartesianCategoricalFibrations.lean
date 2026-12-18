/-
The pullback lifting argument adapts `leftAnodyneExtensions_of_anodyneExtensions_of_kanComplex`
from LeanFormalizations/Quasicategories/CoherentSourceLeftAnodyne.lean at a12f0e9.
Copyright (c) 2026 The lean-formalizations contributors.
Used under Apache-2.0, see LICENSES/lean-formalizations-Apache-2.0.txt.
-/
module

public import HigherToposTheory.Chapter2.LocallyCartesianFibrations
public import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration

import HigherToposTheory.Chapter2.UndercategoryFibers
import LeanFormalizations.Quasicategories.CoherentSourceLeftAnodyne
import LeanFormalizations.Quasicategories.EquivalenceCoreUniversalProperty
import LeanFormalizations.Quasicategories.HomotopyGroupoidCriterion

/-!
# Cartesian and categorical fibrations over quasicategories

A Cartesian fibration lifts coherent isomorphisms through its Cartesian-edge right
subfibration. Over a quasicategory this gives a categorical fibration. The converse over
a Kan base gives the equivalence of clauses (1) and (3) in HTT Proposition 3.3.1.8
(April 9, 2017 edition, printed p. 210,
[PDF p. 228](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=228)).
-/

@[expose] public section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

variable {X S : SSet.{u}} {p : X ⟶ S}

/-- The source of a coherent isomorphism lifts through the Cartesian-edge right subfibration. -/
theorem IsCartesianFibration.hasLiftingProperty_coherentSource_cartesianEdgeSubcomplex
    (hp : IsCartesianFibration p) :
    HasLiftingProperty coherentIso.sourceInclusion.{u} ((cartesianEdgeSubcomplex p).ι ≫ p) := by
  let q := (cartesianEdgeSubcomplex p).ι ≫ p
  have hq := (isRightFibration_iff_rightFibrations q).1 hp.isRightFibration_cartesianEdgeSubcomplex
  let : coherentIso.{u}.KanComplex := (SSet.modelCategoryQuillen.fibration_iff _).2
    (fun _ _ i hi ↦ coherentIso.rlp_terminal_from i (SSet.modelCategoryQuillen.J_le_monomorphisms _ hi))
  have hi := leftAnodyneExtensions_le_anodyneExtensions _ leftAnodyneExtensions_coherentSource.{u}
  refine ⟨fun {a b} sq ↦ ?_⟩
  let r := pullback.snd q b
  have hr : rightFibrations r := rightFibrations.pullback_snd q b hq
  have hFib := fibration_of_rightFibrations_of_kanComplex r hr
  let sq' : CommSq (pullback.lift a coherentIso.sourceInclusion sq.w) coherentIso.sourceInclusion
      r (𝟙 coherentIso.{u}) := ⟨by
    change pullback.lift a coherentIso.sourceInclusion sq.w ≫ pullback.snd q b =
      coherentIso.sourceInclusion ≫ 𝟙 coherentIso.{u}
    rw [pullback.lift_snd, Category.comp_id]⟩
  obtain ⟨l⟩ := ((hi r ((SSet.modelCategoryQuillen.fibration_iff _).1 hFib)).sq_hasLift sq').exists_lift
  refine CommSq.HasLift.mk' ⟨l.l ≫ pullback.fst q b, ?_, ?_⟩
  · rw [← Category.assoc, l.fac_left, pullback.lift_fst]
  · rw [Category.assoc, pullback.condition, ← Category.assoc]
    change (l.l ≫ r) ≫ b = b
    rw [l.fac_right, Category.id_comp]

/-- A Cartesian fibration satisfies the coherent-isomorphism lifting criterion over any base. -/
theorem IsCartesianFibration.quasicategoryIsofibrations (hp : IsCartesianFibration p) :
    quasicategoryIsofibrations p := by
  refine (quasicategoryIsofibrations_iff p).2 ⟨hp.innerFibration, ⟨fun {a b} sq ↦ ?_⟩⟩
  have ha : Subcomplex.range a ≤ cartesianEdgeSubcomplex p := by
    apply range_le_cartesianEdgeSubcomplex
    intro e
    apply hp.isCartesianEdge_comp_of_apply_eq e
    exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
  let x := Subcomplex.lift a ha
  let sq' : CommSq x coherentIso.sourceInclusion ((cartesianEdgeSubcomplex p).ι ≫ p) b := ⟨by
    rw [← Category.assoc, Subcomplex.lift_ι]
    exact sq.w⟩
  obtain ⟨l⟩ := (hp.hasLiftingProperty_coherentSource_cartesianEdgeSubcomplex.sq_hasLift sq').exists_lift
  exact CommSq.HasLift.mk' ⟨l.l ≫ (cartesianEdgeSubcomplex p).ι,
    by rw [← Category.assoc, l.fac_left, Subcomplex.lift_ι], by rw [Category.assoc, l.fac_right]⟩

/-- HTT Proposition 3.3.1.7 for quasicategory bases. -/
theorem IsCartesianFibration.categoricalFibrations [S.Quasicategory] (hp : IsCartesianFibration p) :
    categoricalFibrations p :=
  categoricalFibrations_of_quasicategoryIsofibrations hp.quasicategoryIsofibrations

/-- An isofibration over a Kan complex has Cartesian lifts of all base edges. -/
theorem isCartesianFibration_of_quasicategoryIsofibrations_of_kanComplex [S.KanComplex]
    (hp : quasicategoryIsofibrations p) : IsCartesianFibration p := by
  let : InnerFibration p := ((quasicategoryIsofibrations_iff p).1 hp).1
  let : X.Quasicategory := quasicategory_of_innerFibration p
  let coreX := equivalenceCore X
  let coreS := equivalenceCore S
  let s : S ⟶ coreS := (equivalenceCoreLiftEquiv S S).symm (𝟙 S)
  have hs : s ≫ coreS.ι = 𝟙 S := (equivalenceCoreLiftEquiv S S).apply_symm_apply _
  let : Fibration (equivalenceCoreMap p) := fibration_equivalenceCoreMap_of_quasicategoryIsofibrations p hp
  have hEnd : rightAnodyneExtensions (stdSimplex.δ.{u} (0 : Fin 2)) := by
    rw [stdSimplex.δ_zero_eq_const]
    exact (isRightAnodyne_iff_rightAnodyneExtensions _).1 (isRightAnodyne_const_stdSimplex_last 1)
  have hLift := rightAnodyneExtensions_le_anodyneExtensions _ hEnd _
    ((SSet.modelCategoryQuillen.fibration_iff (equivalenceCoreMap p)).1 inferInstance)
  refine ⟨inferInstance, fun f y hy ↦ ?_⟩
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  let a : (Δ[0] : SSet.{u}) ⟶ coreX := (equivalenceCoreLiftEquiv Δ[0] X).symm y
  have ha : a ≫ coreX.ι = y := (equivalenceCoreLiftEquiv Δ[0] X).apply_symm_apply _
  let sq : CommSq a (stdSimplex.δ (0 : Fin 2)) (equivalenceCoreMap p) (f ≫ s) := ⟨by
    apply (cancel_mono coreS.ι).1
    rw [Category.assoc, equivalenceCoreMap_ι, ← Category.assoc, ha,
      Category.assoc (stdSimplex.δ (0 : Fin 2)), Category.assoc f, hs, Category.comp_id, hy]⟩
  obtain ⟨l⟩ := (hLift.sq_hasLift sq).exists_lift
  let g := l.l ≫ coreX.ι
  refine ⟨g, by rw [← Category.assoc, l.fac_left, ha], ?_, ?_⟩
  · rw [Category.assoc, ← equivalenceCoreMap_ι, ← Category.assoc, l.fac_right,
      Category.assoc, hs, Category.comp_id]
  · let e := Edge.mk' (yonedaEquiv g)
    have hEdge : IsIso (HomotopyCategory.homMk e) := by
      apply (isIso_homMk_iff_nonempty_invStruct e).2
      apply edge_mem_equivalenceCore_iff.1
      rw [yonedaEquiv_comp]
      exact (yonedaEquiv l.l).2
    have he : yonedaEquiv.symm e.edge = g := Equiv.symm_apply_apply _ _
    rw [← he]
    exact ((isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map p e).1 hEdge).1

/-- HTT Proposition 3.3.1.8 (1) and (3). -/
theorem isCartesianFibration_iff_categoricalFibrations_of_kanComplex [S.KanComplex] :
    IsCartesianFibration p ↔ categoricalFibrations p :=
  ⟨IsCartesianFibration.categoricalFibrations, fun h ↦
    isCartesianFibration_of_quasicategoryIsofibrations_of_kanComplex
      (categoricalFibrations_le_quasicategoryIsofibrations p h)⟩

end HigherToposTheory
