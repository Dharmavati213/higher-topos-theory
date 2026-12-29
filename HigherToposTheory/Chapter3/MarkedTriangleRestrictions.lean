module

public import HigherToposTheory.Chapter3.MarkedMappingSpaces

import HigherToposTheory.Chapter3.MarkedPushoutProducts
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# Marked triangle restrictions for sections over an edge

The proof of HTT Lemma 5.4.7.15 uses the restrictions from a triangle with marked
initial edge to its inner horn and to its long edge. In the opposite
presentation the last edge is marked, so the restrictions follow from the
Cartesian marked-anodyne generators of Definition 3.1.1.1.
[HTT, April 9, 2017, printed pp. 453–454](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=471).
-/

public section

open CategoryTheory Limits MorphismProperty SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSSet

/-- The inclusion of the inner horn with its inherited final-edge marking. -/
abbrev markedTriangleInnerHornInclusion :
    (stdSimplexFinalEdgeMarked.{u} 1).comap Λ[2, 1].ι ⟶ stdSimplexFinalEdgeMarked 1 :=
  comapHom _ _

/-- The long edge of a final-edge-marked triangle, with minimal marking on the edge. -/
def markedTriangleLongEdgeInclusion :
    flat.obj (Δ[1] : SSet.{u}) ⟶ stdSimplexFinalEdgeMarked 1 :=
  (flatHomEquiv _ _).symm (stdSimplex.δ 1)

private theorem finalEdge_one_eq :
    finalEdge.{u} 1 = stdSimplex.δ (0 : Fin 3) := by
  change stdSimplex.map _ = stdSimplex.map _
  congr 1
  decide

/-- The marked inner-horn inclusion is the pushout of the flat inner horn
inclusion along the map adding the mark on its final edge. -/
theorem markedAnodyne_markedTriangleInnerHornInclusion :
    markedAnodyne markedTriangleInnerHornInclusion.{u} := by
  let addHornMark : flat.obj (Λ[2, 1] : SSet.{u}) ⟶
      (stdSimplexFinalEdgeMarked 1).comap Λ[2, 1].ι :=
    (flatHomEquiv _ _).symm (𝟙 _)
  let addTriangleMark : flat.obj (Δ[2] : SSet.{u}) ⟶ stdSimplexFinalEdgeMarked 1 :=
    (flatHomEquiv _ _).symm (𝟙 _)
  have sq : IsPushout (flat.map Λ[2, 1].ι) addHornMark
      addTriangleMark markedTriangleInnerHornInclusion := by
    refine isPushout_of_isPushout_hom IsPushout.of_id_snd ?_
    rintro e (he | ⟨x, rfl⟩)
    · have he' : horn₂₁.ι₁₂.{u} ≫ Λ[2, 1].ι = e :=
        (horn.ι_ι _ _ _).trans (finalEdge_one_eq.symm.trans he.symm)
      refine Or.inr (Or.inl ⟨horn₂₁.ι₁₂, ?_, he'⟩)
      change horn₂₁.ι₁₂ ≫ Λ[2, 1].ι ∈ (stdSimplexFinalEdgeMarked 1).marked
      exact Or.inl (he'.trans he)
    · exact Or.inr (Or.inr ⟨x, rfl⟩)
  exact markedAnodyne.of_isPushout sq.flip
    (markedAnodyne_flat_map_horn_ι (i := (1 : Fin 3)) (by decide) (by decide))

/-- The terminal vertex inclusion into the fully marked edge is marked anodyne. -/
theorem markedAnodyne_terminalVertexToSharpEdge :
    markedAnodyne ((flatHomEquiv (Δ[0] : SSet.{u}) (sharp.obj Δ[1])).symm (stdSimplex.δ 0)) := by
  apply (markedAnodyne_iff_llp_rlp _).2
  intro X Y p hp
  have lifts := (hasLiftingProperty_lastHornInclusion_zero_iff p).1
    (hp _ (markedAnodyne_lastHornInclusion 0))
  refine ⟨fun {a b} sq ↦ ?_⟩
  obtain ⟨edge, hEdge, hEnd, hBase⟩ := lifts a.hom b.hom
    (by simpa only [Category.id_comp] using b.map_mem (e := 𝟙 _) (by trivial))
    (congrArg Hom.hom sq.w.symm)
  let lift : sharp.obj (Δ[1] : SSet.{u}) ⟶ X :=
    ⟨edge, fun {e} _ ↦ by
      rcases stdSimplex_one_edge_cases e with h | rfl
      · rw [stdSimplex_edge_eq_of_apply_eq e h, Category.assoc, Category.assoc]
        exact X.comp_vertex_mem _ _
      · simpa only [Category.id_comp] using hEdge⟩
  exact ⟨⟨lift, hom_ext hEnd, hom_ext hBase⟩⟩

/-- The long edge inclusion first attaches the marked final edge at vertex 2,
and then fills the resulting marked last horn. -/
theorem markedAnodyne_markedTriangleLongEdgeInclusion :
    markedAnodyne markedTriangleLongEdgeInclusion.{u} := by
  let H := (stdSimplexFinalEdgeMarked.{u} 1).comap Λ[2, 2].ι
  let toLong : flat.obj (Δ[0] : SSet.{u}) ⟶ flat.obj Δ[1] := flat.map (stdSimplex.δ 0)
  let toFinal : flat.obj (Δ[0] : SSet.{u}) ⟶ sharp.obj Δ[1] :=
    (flatHomEquiv _ _).symm (stdSimplex.δ 0)
  let longToHorn : flat.obj (Δ[1] : SSet.{u}) ⟶ H :=
    (flatHomEquiv _ _).symm horn₂₂.ι₀₂
  let finalToHorn : sharp.obj (Δ[1] : SSet.{u}) ⟶ H :=
    ⟨horn₂₂.ι₁₂, fun {e} _ ↦ by
      change (e ≫ horn₂₂.ι₁₂) ≫ Λ[2, 2].ι ∈ (stdSimplexFinalEdgeMarked 1).marked
      rw [Category.assoc, horn.ι_ι]
      rcases stdSimplex_one_edge_cases e with h | rfl
      · rw [stdSimplex_edge_eq_of_apply_eq e h, Category.assoc, Category.assoc]
        exact (stdSimplexFinalEdgeMarked 1).comp_vertex_mem _ _
      · exact Or.inl (by rw [Category.id_comp, Set.mem_singleton_iff, finalEdge_one_eq])⟩
  have sq : IsPushout toLong toFinal longToHorn finalToHorn := by
    refine isPushout_of_isPushout_hom horn₂₂.isPushout ?_
    intro e he
    change e ≫ Λ[2, 2].ι ∈ (stdSimplexFinalEdgeMarked 1).marked at he
    rcases he with he | ⟨x, hx⟩
    · refine Or.inr (Or.inl ⟨𝟙 _, trivial, ?_⟩)
      apply (cancel_mono Λ[2, 2].ι).1
      simpa only [finalToHorn, Category.id_comp, horn.ι_ι, finalEdge_one_eq] using he.symm
    · exact Or.inr (Or.inr ⟨_, (eq_const_of_comp_eq_const Λ[2, 2].ι hx.symm).symm⟩)
  have hLong : markedAnodyne longToHorn :=
    markedAnodyne.of_isPushout sq markedAnodyne_terminalVertexToSharpEdge
  have hComp : longToHorn ≫ lastHornInclusion 1 = markedTriangleLongEdgeInclusion :=
    hom_ext (horn.ι_ι _ _ _)
  rw [← hComp]
  exact markedAnodyne.comp_mem _ _ hLong (markedAnodyne_lastHornInclusion 1)

/-- The actual inner-horn inclusion over a specified base triangle. -/
def markedTriangleInnerHornOver {S : SSet.{u}} (g : Δ[2] ⟶ S) :
    MarkedSSetOver.mk ((stdSimplexFinalEdgeMarked 1).comap Λ[2, 1].ι) (Λ[2, 1].ι ≫ g) ⟶
      MarkedSSetOver.mk (stdSimplexFinalEdgeMarked 1) g :=
  Over.homMk markedTriangleInnerHornInclusion rfl

/-- The actual long-edge inclusion over a specified base triangle. -/
def markedTriangleLongEdgeOver {S : SSet.{u}} (g : Δ[2] ⟶ S) :
    MarkedSSetOver.mk (flat.obj Δ[1]) (stdSimplex.δ 1 ≫ g) ⟶
      MarkedSSetOver.mk (stdSimplexFinalEdgeMarked 1) g :=
  Over.homMk markedTriangleLongEdgeInclusion rfl

/-- Restriction to the marked inner horn gives a trivial fibration of section spaces. -/
theorem trivialKanFibrations_markedTriangleInnerHornRestriction {S Z : SSet.{u}}
    {p : Z ⟶ S} (hp : IsCartesianFibration p) (g : Δ[2] ⟶ S) :
    trivialKanFibrations
      (flatMapOverPrecomp (markedTriangleInnerHornOver g) (MarkedSSetOver.mk (natural p hp) p)) :=
  trivialKanFibrations_flatMapOverPrecomp_natural _
    markedAnodyne_markedTriangleInnerHornInclusion hp

/-- Restriction to the long edge gives a trivial fibration of section spaces. -/
theorem trivialKanFibrations_markedTriangleLongEdgeRestriction {S Z : SSet.{u}}
    {p : Z ⟶ S} (hp : IsCartesianFibration p) (g : Δ[2] ⟶ S) :
    trivialKanFibrations
      (flatMapOverPrecomp (markedTriangleLongEdgeOver g) (MarkedSSetOver.mk (natural p hp) p)) :=
  trivialKanFibrations_flatMapOverPrecomp_natural _
    markedAnodyne_markedTriangleLongEdgeInclusion hp

end HigherToposTheory.MarkedSSet
