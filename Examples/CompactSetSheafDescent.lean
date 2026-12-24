module

import all HigherToposTheory.Chapter7.CompactSetSheafDescent
import all HigherToposTheory.Chapter6.ZeroTopoiLocales
import all HigherToposTheory.Chapter2.RightFibrationEquivalences
import Mathlib.Topology.Order

/-! A cover of the discrete two-point space by its two proper singleton opens. -/

open CategoryTheory Limits Opposite SSet TopologicalSpace
open LeanFormalizations.Quasicategories
open HigherToposTheory.PointwiseKanExtension
open scoped Simplicial

namespace HigherToposTheory.CompactSetSheafDescent

noncomputable section

private abbrev K := CompactIndex.{0,0} Bool
private abbrev N := nerve K
private abbrev F : N.op ⟶ N.op := 𝟙 _
private instance : N.op.Quasicategory := HigherToposTheory.quasicategory_op

private def singletonOpen (i : Bool) : Opens Bool := ⟨{i}, isOpen_discrete _⟩
private def singletonCompact (i : Bool) : K := ⟨⟨{i}, isCompact_singleton⟩⟩
private def twoPoints : K := ⟨⟨Set.univ, isCompact_univ⟩⟩

private theorem singletonCover : (⋃ i, (singletonOpen i : Set Bool)) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro i
  exact Set.mem_iUnion.2 ⟨i, Set.mem_singleton i⟩

private theorem twoPoints_not_subordinate : ¬ Subordinate Bool singletonOpen twoPoints := by
  rintro ⟨i, hi⟩
  cases i
  · exact Bool.noConfusion (hi (Set.mem_univ true))
  · exact Bool.noConfusion (hi (Set.mem_univ false))

private def unionCocone (a b : K) : Cocone (spanValue_monotone a b).functor where
  pt := a ⊔ b
  ι :=
    { app := fun j ↦ homOfLE (spanValue_le_sup a b j)
      naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }

private theorem unionCocone_isColimit (a b : K) : Nonempty (IsColimit (unionCocone a b)) := by
  refine ⟨{ desc := fun s ↦ homOfLE (sup_le ?_ ?_)
            fac := fun _ _ ↦ Subsingleton.elim _ _
            uniq := fun _ _ _ ↦ Subsingleton.elim _ _ }⟩
  · exact leOfHom (s.ι.app span10)
  · exact leOfHom (s.ι.app span01)

private theorem unionSpanColimit (a b : K) :
    IsColimitDiagram (unionSpanCone Bool a b) := by
  have he : unionSpanCone Bool a b = nerveCoconeDiagram (unionCocone a b) := by
    apply nerve_poset_join_hom_ext
    · rw [unionSpanCone, orderCone_inl, nerveCoconeDiagram_inl]
    · rw [unionSpanCone, orderCone_inr, nerveCoconeDiagram_inr]
      exact (SSet.yonedaEquiv_symm_zero (nerveVertex (a ⊔ b))).symm
  rw [he]
  exact (isColimitDiagram_nerveCoconeDiagram_iff _).2 (unionCocone_isColimit a b)

private theorem discreteCompactSetSheaf : IsCompactSetSheaf Bool F := by
  constructor
  · change IsFinal N.op (SSet.opObjEquiv.symm (nerveVertex (⊥ : K)))
    exact (isInitial_iff_isFinal_op _).1 ((isInitial_nerve_iff_nonempty_isInitial _).2
      ⟨Limits.IsInitial.ofUniqueHom (fun _ ↦ homOfLE bot_le)
        (fun _ _ ↦ Subsingleton.elim _ _)⟩)
  · intro a b
    apply (isLimitDiagram_unionCospanCone_iff Bool F a b).2
    have he : oppositeValues Bool F = (opFunctorCompOpFunctorIso.app N).inv := by
      rw [oppositeValues, CategoryTheory.Functor.map_id]
      exact Category.comp_id _
    rw [he]
    exact (isColimitDiagram_postcomp_iso_iff (opFunctorCompOpFunctorIso.app N).symm _).2
      (unionSpanColimit a b)
  · intro a
    let p : CompactNeighborhoods Bool a := ⟨a, ⟨⟨a.down, isOpen_discrete _⟩, le_rfl, le_rfl⟩⟩
    have hc : Nonempty (IsColimit (neighborhoodCocone Bool a)) :=
      ⟨{ desc := fun s ↦ s.ι.app (op p)
         fac := fun _ _ ↦ Subsingleton.elim _ _
         uniq := fun _ _ _ ↦ Subsingleton.elim _ _ }⟩
    rw [Category.comp_id, neighborhoodCone]
    exact (isColimitDiagram_postcomp_iso_iff (nerveOpIso K) _).2
      ((isColimitDiagram_nerveCoconeDiagram_iff _).2 hc)

private def restrictionEdge : N.op.Edge
    (SSet.opObjEquiv.symm (nerveVertex twoPoints))
    (SSet.opObjEquiv.symm (nerveVertex (singletonCompact true))) :=
  reverseEdge (nerve.edgeMk
    (homOfLE (show singletonCompact true ≤ twoPoints from Set.subset_univ _)))

example :
    IsRelativeLimitDiagram (terminal.from N.op)
      (inducedRightCommaCone (coverObjects Bool singletonOpen) F
        (SSet.opObjEquiv.symm (nerveVertex twoPoints))) ∧
    ¬ Subordinate Bool singletonOpen twoPoints ∧
    Subordinate Bool singletonOpen (singletonCompact true) ∧
    F.app (op ⦋0⦌) (SSet.opObjEquiv.symm (nerveVertex twoPoints)) ≠
      F.app (op ⦋0⦌) (SSet.opObjEquiv.symm (nerveVertex (singletonCompact true))) := by
  have hk := isPointwiseRightKanExtension_of_openCover Bool singletonOpen singletonCover F
    discreteCompactSetSheaf
  refine ⟨hk.pointwise _, twoPoints_not_subordinate, ⟨true, le_rfl⟩, ?_⟩
  intro he
  have hh : twoPoints = singletonCompact true :=
    nerveEquiv.symm.injective (SSet.opObjEquiv.symm.injective he)
  have h := congrArg (fun k : K ↦ (k.down : Set Bool)) hh
  have hm : false ∈ (twoPoints.down : Set Bool) := Set.mem_univ false
  rw [h] at hm
  exact Bool.noConfusion (show false = true from hm)

example :
    ∃ e : N.op.Edge (SSet.opObjEquiv.symm (nerveVertex twoPoints))
        (SSet.opObjEquiv.symm (nerveVertex (singletonCompact true))),
      e.edge = F.app (op ⦋1⦌) restrictionEdge.edge :=
  ⟨restrictionEdge, rfl⟩

end

end HigherToposTheory.CompactSetSheafDescent
