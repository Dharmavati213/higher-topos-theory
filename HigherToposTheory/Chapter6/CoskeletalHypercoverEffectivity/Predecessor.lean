module

public import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.Hypercover
public import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.NestedAdjunction
public import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.UnitNormalization
import all HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.Induction
import all HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.Hypercover
import all HigherToposTheory.Chapter6.SimplicialCoskeleton
import all HigherToposTheory.Chapter5.LocalizationUniversalProperty
import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.FiniteMatchingComparison.LowerDegree

/-!
# The predecessor coskeleton is a hypercover

For an original hypercover `U`, the coskeleton `cosk_n U` is again a hypercover for the
same chosen matching adjunctions (HTT 6.5.3.9: `V• = cosk_{n-1} U•` is a hypercovering).
-/

public section

open CategoryTheory MonoidalClosed Opposite SSet LeanFormalizations.Quasicategories
open HigherToposTheory HigherToposTheory.SimplicialCoskeleton
open HigherToposTheory.PointwiseKanExtension
open scoped Simplicial

universe u

namespace HigherToposTheory.CoskeletalHypercoverEffectivity

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem effectiveEpimorphism_of_edge_eq {X : SSet.{u}} [X.Quasicategory]
    {a b a' b' : X _⦋0⦌} (f : X.Edge a b) (g : X.Edge a' b') (h : f.edge = g.edge)
    (hEffective : IsEffectiveEpimorphism f) : IsEffectiveEpimorphism g := by
  have ha : a = a' := by rw [← f.src_eq, ← g.src_eq, h]
  have hb : b = b' := by rw [← f.tgt_eq, ← g.tgt_eq, h]
  subst a' b'
  have he : f = g := by cases f; cases g; cases h; rfl
  exact he ▸ hEffective

private theorem effectiveEpimorphism_of_equivalence_square {X : SSet.{u}} [X.Quasicategory]
    {a b a' b' : X _⦋0⦌} {f : X.Edge a b} {g : X.Edge a' b'}
    (u : X.Edge a a') (v : X.Edge b b')
    (h : HomotopyCategory.homMk f ≫ HomotopyCategory.homMk v =
      HomotopyCategory.homMk u ≫ HomotopyCategory.homMk g)
    (hu : IsIso (HomotopyCategory.homMk u)) (hv : IsIso (HomotopyCategory.homMk v))
    (hf : IsEffectiveEpimorphism f) : IsEffectiveEpimorphism g := by
  obtain ⟨c, hc⟩ := exists_edge_of_homotopyCategory_hom
    (HomotopyCategory.homMk u ≫ HomotopyCategory.homMk g)
  exact (effectiveEpimorphism_iff_of_precomp_equivalence u hc.symm hu).1
    ((effectiveEpimorphism_iff_of_unitNormalization v (h.trans hc.symm) hv).1 hf)

private theorem matchingCutoff_le_of_le {m n : ℕ} (h : m ≤ n) :
    matchingCutoff m ≤ (n : WithBot ℕ) := by
  cases m with
  | zero => exact bot_le
  | succ k =>
    change (k : WithBot ℕ) ≤ (n : WithBot ℕ)
    exact WithBot.coe_le_coe.mpr (Nat.le_of_succ_le h)

private theorem degreeAtMost_mono {k l : WithBot ℕ} (h : k ≤ l) :
    diagramDegreeAtMost.{u} k ≤ diagramDegreeAtMost l :=
  fun _ q ↦ q.trans h

set_option maxHeartbeats 600000 in
/-- The predecessor coskeleton of the original hypercover is again an
original hypercover with the same chosen adjunctions. -/
theorem predecessor_isHypercover {X : SSet.{u}} [X.Quasicategory] (hX : AdmitsCountableLimits X)
    (R : ∀ k, MatchingAdjunction k X) (n : ℕ) (U : SimplicialObjectIn X)
    (hCover : IsHypercover R U) : IsHypercover R ((R (n : ℕ)).cosk U) := by
  intro m
  by_cases hm : m ≤ n
  · let N := R (n : ℕ)
    let C := R (matchingCutoff m)
    let V := N.cosk U
    let J := (simplexCategoryNerve.{u}).op
    let H := (ihom J).obj X
    let ux := functionSpaceVertexEquiv J X U
    let vx := functionSpaceVertexEquiv J X V
    let f := N.unitAt U
    let x := simplexDegreeVertex.{u} m
    let E := evalAtVertex x X
    let p := restriction (matchingCutoff m) X
    let g := C.right.extension
    let : H.Quasicategory := functorSimplicialSet_quasicategory J X
    let : ((ihom (truncatedIndex (matchingCutoff m))).obj X).Quasicategory :=
      functorSimplicialSet_quasicategory _ _
    let j := inclusion (n : ℕ)
    let y : (truncatedIndex (n : ℕ)) _⦋0⦌ := ⟨x, (mem_fullSubcategory_obj_zero _ _).2 (by
      rw [diagramDegreeAtMost, oppositeObjectProperty_mk]
      change (↑m : WithBot ℕ) ≤ (n : ℕ)
      exact WithBot.coe_le_coe.mpr hm)⟩
    let : IsIso (HomotopyCategory.homMk (f.map E)) := by
      have hz := FiniteMatchingComparison.isIso_unitComponent_at_retainedDegree j
        N.right.restriction_eq N.unit N.isUnit ux y
      exact isIso_homMk_of_edge_eq
        ((N.unit.component ux).map (evalAtVertex (j.app (op ⦋0⦌) y) X)) (f.map E) rfl hz
    let : IsIso (HomotopyCategory.homMk (f.map (restriction (n : ℕ) X))) := by
      have hz := FiniteMatchingComparison.isIso_restrictionUnitComponent N.right.restriction_eq N.unit N.isUnit ux
      exact isIso_homMk_of_edge_eq
        ((N.unit.component ux).map (restriction (n : ℕ) X)) (f.map (restriction (n : ℕ) X)) rfl hz
    let k := Subcomplex.homOfLE (show fullSubcategory J (diagramDegreeAtMost (matchingCutoff m)) ≤
        fullSubcategory J (diagramDegreeAtMost (n : ℕ)) from fun d s hs v ↦
      degreeAtMost_mono (matchingCutoff_le_of_le hm) _ (hs v))
    have hp : p = restriction (n : ℕ) X ≫ (pre k).app X := by
      rw [← NatTrans.comp_app, ← pre_map, Subcomplex.homOfLE_ι]
    let : IsIso (HomotopyCategory.homMk (f.map p)) := by
      rw [hp]
      change IsIso ((mapHomotopyCategory ((pre k).app X)).map
        (HomotopyCategory.homMk (f.map (restriction (n : ℕ) X))))
      infer_instance
    let f₀ := (C.unit.component ux).map E
    let f₁ := (C.unit.component vx).map E
    let u := f.map E
    let v := ((f.map p).map g).map E
    let : IsIso (HomotopyCategory.homMk v) := by
      change IsIso ((mapHomotopyCategory E).map ((mapHomotopyCategory g).map
        (HomotopyCategory.homMk (f.map p))))
      infer_instance
    let adj := ordinaryAdjunction C.unit C.isUnit
    have h := adj.unit.naturality (HomotopyCategory.homMk f)
    change HomotopyCategory.homMk f ≫ adj.unit.app (HomotopyCategory.mk vx) =
      adj.unit.app (HomotopyCategory.mk ux) ≫
        HomotopyCategory.homMk ((f.map p).map g) at h
    dsimp only [adj] at h
    rw [ordinaryAdjunction_unit_app, ordinaryAdjunction_unit_app] at h
    have hSquare : HomotopyCategory.homMk f₀ ≫ HomotopyCategory.homMk v =
        HomotopyCategory.homMk u ≫ HomotopyCategory.homMk f₁ := by
      change (mapHomotopyCategory E).map (HomotopyCategory.homMk (C.unit.component ux)) ≫
        (mapHomotopyCategory E).map (HomotopyCategory.homMk ((f.map p).map g)) =
        (mapHomotopyCategory E).map (HomotopyCategory.homMk f) ≫
          (mapHomotopyCategory E).map (HomotopyCategory.homMk (C.unit.component vx))
      rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, h]
    have hEdge (D : SimplicialObjectIn X) :
        ((C.unit.component (functionSpaceVertexEquiv J X D)).map E).edge =
          (matchingMap R D m).edge := by
      change E.app (op ⦋1⦌) (C.unitAt D).edge =
        (diagramEvaluation (SSet.const x) X).app (op ⦋1⦌) (C.unitAt D).edge
      rw [diagramEvaluation_const_eq_evalAtVertex]
    have h₀ := effectiveEpimorphism_of_edge_eq _ f₀ (hEdge U).symm (hCover m)
    have h₁ := effectiveEpimorphism_of_equivalence_square u v hSquare inferInstance inferInstance h₀
    exact effectiveEpimorphism_of_edge_eq f₁ _ (hEdge V) h₁
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    exact isEffectiveEpimorphism_matchingMap_cosk_high hX R U (by omega)

end

end HigherToposTheory.CoskeletalHypercoverEffectivity
