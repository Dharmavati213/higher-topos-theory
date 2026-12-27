module

import HigherToposTheory.Chapter2.CartesianMorphisms
import HigherToposTheory.Chapter6.ClassifyingObjects
import HigherToposTheory.Chapter6.SlicePullbackSquares
import HigherToposTheory.Chapter7.GerbeCohomologyClassification
import HigherToposTheory.Chapter7.RelativeBandFunctor.Descent
import HigherToposTheory.Chapter7.InfinityToposPoints
import all Examples.ConnectiveMorphisms
import all Examples.SpacesEffectiveEpimorphisms
import all HigherToposTheory.Chapter7.GerbeCohomologyClassification
import all Examples.EilenbergMacLaneObjects
import all HigherToposTheory.Chapter7.RelativeBandFunctor.CotensorCoherence
import all HigherToposTheory.Chapter7.RelativeBandFunctor.GerbeSquareLift

/-!
# Descended bands over a moving base

The example pulls the trivial 2-gerbe over a point back to the classifying space of the
two-element group. It also lifts the resulting slice isomorphism to a coherent edge
with the same base edge and slice factor.
-/

open CategoryTheory Opposite SSet
open HigherToposTheory HigherToposTheory.GerbeCohomologyClassification HigherToposTheory.RelativeBandFunctor
open HigherToposTheory.Examples.ConnectiveMorphisms
open HigherToposTheory.Examples.SpacesEffectiveEpimorphisms
open HigherToposTheory.Examples.EilenbergMacLaneObjects
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.Examples.RelativeBandDescent

noncomputable section

private abbrev pointVertex : spaces.{0} _⦋0⦌ :=
  spaces.ofKan (KanCat.of SpacesEffectiveEpimorphisms.pt)

private theorem pointGerbe_mem :
    SSet.yonedaEquiv.symm (Edge.id pointVertex).edge ∈ relativeNGerbeArrows spaces.{0} 2 := by
  let i := Edge.id pointVertex
  let j := Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm i.edge))
  have hEdge : j.edge = i.edge := by simp [j]
  have hi : IsIso (homMk i) := by
    rw [show i = Edge.id pointVertex from rfl, HomotopyCategory.homMk_id]
    infer_instance
  have hTr : IsTruncatedMorphism (2 : ℤ) i :=
    ((isTruncatedMorphism_neg_two_iff_isIso i).2 hi).mono (by decide)
  exact ⟨(isNConnective_iff_of_edge_eq hEdge _).2 (isNConnective_of_isIso i hi _),
    (isTruncatedMorphism_iff_of_edge_eq hEdge).2 hTr⟩

private def pointGerbe :
    (arrowClassPullbackSubcategory (relativeNGerbeArrows spaces.{0} 2) : SSet.{1}) _⦋0⦌ :=
  arrowClassPullbackVertex pointGerbe_mem

private theorem pointGerbe_base :
    (unbandedGerbesTarget spaces.{0} 2).app (op ⦋0⦌) pointGerbe = pointVertex := by
  change (arrowClassPullbackTarget (relativeNGerbeArrows spaces.{0} 2)).app (op ⦋0⦌)
    (pointGerbe :
      (arrowClassPullbackSubcategory (relativeNGerbeArrows spaces.{0} 2) : SSet.{1}) _⦋0⦌) = _
  rw [arrowClassPullbackTarget_app_zero, pointGerbe, arrowVertexEquiv_arrowClassPullbackVertex,
    stdSimplex.δ_comp_yonedaEquiv_symm, (Edge.id _).tgt_eq, Equiv.apply_symm_apply]

private theorem exists_movingSquare :
    let p := unbandedGerbesTarget spaces.{0} 2
    ∃ (f : (unbandedGerbes spaces.{0} 2 : SSet.{1}) _⦋0⦌) (s : Edge f pointGerbe),
      p.app (op ⦋0⦌) f = xB2 ∧ (s.map p).edge = (spacesEdge (toPt B2)).edge := by
  intro p
  have hp := isRightFibration_unbandedGerbesTarget isInfinityTopos_spaces.{0} 2
  have hCart : IsCartesianFibration p :=
    ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge p).1 hp).1
  obtain ⟨f, s, hf, hs, -⟩ := hCart.exists_cartesian_edge
    ((spacesEdge (toPt B2)).ofEq rfl pointGerbe_base.symm)
  exact ⟨f, s, hf, hs⟩

/-- The source of the pulled-back gerbe has a descended band over `B(ℤ/2)`, and the target
has a descended band over the point. -/
theorem exists_descendedBands_over_B2_to_point :
    let p := unbandedGerbesTarget spaces.{0} 2
    let hX := isInfinityTopos_spaces.{0}
    ∃ (f g : (unbandedGerbes spaces.{0} 2 : SSet.{1}) _⦋0⦌) (s : Edge f g),
      (s.map p).edge = (spacesEdge (toPt B2)).edge ∧
      ¬ IsFinal spaces.{0} (relativeBandOfGerbe hX 0 f).base ∧
      IsFinal spaces.{0} (relativeBandOfGerbe hX 0 g).base := by
  intro p hX
  obtain ⟨f, s, hf, hs⟩ := exists_movingSquare
  refine ⟨f, pointGerbe, s, hs, ?_, ?_⟩
  · rw [relativeBandOfGerbe_base, hf]
    exact not_isFinal_xB2
  · have hbase := (relativeBandOfGerbe_base hX 0 pointGerbe).trans pointGerbe_base
    exact hbase.symm ▸ isFinal_pt

set_option maxHeartbeats 800000 in
example :
    let p := unbandedGerbesTarget spaces.{0} 2
    ∃ (f : (unbandedGerbes spaces.{0} 2 : SSet.{1}) _⦋0⦌) (s : Edge f pointGerbe)
      (P : SlicePullback (SSet.const (p.app (op ⦋0⦌) f))
        (SSet.const (p.app (op ⦋0⦌) pointGerbe)) (SSet.yonedaEquiv.symm (s.map p).edge)),
      ¬ IsFinal spaces.{0} (p.app (op ⦋0⦌) f) ∧
      IsFinal spaces.{0} (p.app (op ⦋0⦌) pointGerbe) ∧
      (s.map p).edge = (spacesEdge (toPt B2)).edge ∧
      ∃ (t : Edge f pointGerbe) (ht : t.map p = s.map p),
        HEq (gerbeEdgeSliceMap t (ht.symm ▸ P)) (gerbeEdgeSliceMap s P) := by
  intro p
  obtain ⟨f, s, hf, hs⟩ := exists_movingSquare
  let hX := isInfinityTopos_spaces.{0}
  obtain ⟨P⟩ := nonempty_slicePullback hX.connectivityAmbient.isCartesianFibration (s.map p)
  refine ⟨f, s, P, hf.symm ▸ not_isFinal_xB2, pointGerbe_base.symm ▸ isFinal_pt, hs, ?_⟩
  exact exists_gerbeEdge_of_sliceIso hX (s.map p) P (gerbeEdgeSliceMap s P)
    (isIso_gerbeEdgeSliceMap hX s P)

end

end HigherToposTheory.Examples.RelativeBandDescent
