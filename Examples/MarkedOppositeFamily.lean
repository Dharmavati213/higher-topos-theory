import HigherToposTheory.Chapter3.MarkedOppositeFamily
import HigherToposTheory.Chapter2.Bifibrations

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open HigherToposTheory HigherToposTheory.MarkedSSet
open scoped Simplicial

namespace HigherToposTheory.Tests.MarkedOppositeFamily

noncomputable section

private abbrev I := (Δ[1] : SSet.{0})
private abbrev startVertex := SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)
private abbrev endVertex := SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)
private abbrev p : (Δ[0] : SSet.{0}) ⟶ I := stdSimplex.map startVertex
private abbrev reversedP := SSet.opFunctor.map p ≫ (stdSimplex.opIso ⦋1⦌).hom

private def originalVertex : (Δ[0] : SSet.{0}) ⟶ pullback p p :=
  pullback.lift (𝟙 _) (𝟙 _) rfl

private def reversedVertex : (Δ[0] : SSet.{0}) ⟶ pullback reversedP (stdSimplex.map endVertex) :=
  (stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map originalVertex ≫
    (oppositeSimplexPullbackIso p startVertex).hom

-- The original pullback is nonempty. It remains nonempty over the reversed
-- vertex, and both projections remember the original vertex and parameter.
private theorem reversedVertex_projections :
    reversedVertex ≫ pullback.fst reversedP (stdSimplex.map endVertex) = (stdSimplex.opIso ⦋0⦌).inv ∧
      reversedVertex ≫ pullback.snd reversedP (stdSimplex.map endVertex) = 𝟙 _ := by
  constructor
  · change (stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map originalVertex ≫
      (oppositeSimplexPullbackIso p startVertex).hom ≫ pullback.fst _ _ = _
    rw [oppositeSimplexPullbackIso_hom_fst, ← SSet.opFunctor.map_comp, originalVertex,
      pullback.lift_fst, SSet.opFunctor.map_id, Category.comp_id]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem pullbackVertexBase {X : SSet.{0}} (r : X ⟶ I) (g : (Δ[0] : SSet.{0}) ⟶ I)
    (v : (Δ[0] : SSet.{0}) ⟶ pullback r g) :
    (v ≫ pullback.fst r g) ≫ r = (v ≫ pullback.snd r g) ≫ g := by
  simpa only [← Category.assoc] using congrArg (v ≫ ·) (pullback.condition (f := r) (g := g))

-- Keeping the original vertex after reversing only the total projection gives
-- an empty pullback on vertices, unlike the pullback over the reversed vertex.
example : IsEmpty ((pullback reversedP p) _⦋0⦌) := by
  refine ⟨fun x ↦ ?_⟩
  let v := SSet.yonedaEquiv.symm x
  have hfst : v ≫ pullback.fst reversedP p = (stdSimplex.opIso ⦋0⦌).inv := by
    apply (cancel_mono (stdSimplex.opIso ⦋0⦌).hom).1
    exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hsnd : v ≫ pullback.snd reversedP p = 𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
  have hWrong : (stdSimplex.opIso ⦋0⦌).inv ≫ reversedP = p := by
    simpa only [hfst, hsnd, Category.id_comp] using pullbackVertexBase reversedP p v
  have hActual : (stdSimplex.opIso ⦋0⦌).inv ≫ reversedP = stdSimplex.map endVertex := by
    simpa only [reversedVertex_projections.1, reversedVertex_projections.2, Category.id_comp] using
      pullbackVertexBase reversedP (stdSimplex.map endVertex) reversedVertex
  have hVertices := congrArg (fun (f : (Δ[0] : SSet.{0}) ⟶ I) ↦ SSet.yonedaEquiv f 0)
    (hActual.symm.trans hWrong)
  exact (by decide : (1 : Fin 2) ≠ 0) hVertices

private def markedAxis : (Δ[1] : SSet.{0}) ⟶ I.op ⊗ I :=
  lift (SSet.const (opObjEquiv.symm (stdSimplex.obj₀Equiv.symm 0))) (𝟙 _)

private def unmarkedAxis : (Δ[1] : SSet.{0}) ⟶ (flat.obj I.op ⊗ sharp.obj I).obj :=
  lift (stdSimplex.opIso ⦋1⦌).inv (SSet.const (stdSimplex.obj₀Equiv.symm 0))

-- A nondegenerate base edge is marked when its parameter is constant.
example : markedAxis ≫ (oppositeMarkedFamilyIso I 1).inv.hom ∈
    (flat.obj I ⊗ sharp.obj I).op.marked := by
  apply (oppositeMarkedFamilyIso I 1).inv.map_mem
  apply (mem_tensorObj_marked_iff _ _ _).2
  exact ⟨⟨_, (lift_fst _ _).symm⟩, trivial⟩

-- A nondegenerate parameter edge stays unmarked even over a constant base edge.
example : unmarkedAxis ≫ (oppositeMarkedFamilyIso I 1).inv.hom ∉
    (flat.obj I ⊗ sharp.obj I).op.marked := by
  intro h
  let e := oppositeMarkedFamilyIso I 1
  have he := e.hom.map_mem h
  have cancel : (unmarkedAxis ≫ e.inv.hom) ≫ e.hom.hom = unmarkedAxis := by
    rw [Category.assoc, ← comp_hom, e.inv_hom_id, id_hom, Category.comp_id]
  change (unmarkedAxis ≫ e.inv.hom) ≫ e.hom.hom ∈
    (flat.obj I.op ⊗ sharp.obj I).marked at he
  rw [cancel] at he
  obtain ⟨x, hx⟩ := ((mem_tensorObj_marked_iff _ _ _).1 he).1
  have hEdge : (stdSimplex.opIso ⦋1⦌).inv = SSet.const x := (lift_fst _ _).symm.trans hx.symm
  have hId : 𝟙 I = SSet.const ((stdSimplex.opIso ⦋1⦌).hom.app (op ⦋0⦌) x) := by
    rw [← (stdSimplex.opIso ⦋1⦌).inv_hom_id, hEdge, SSet.const_comp]
  exact stdSimplex.objEquiv_symm_id_mem_nonDegenerate 1
    ((isDegenerateEdge_iff_mem_degenerate _).1 ⟨_, hId⟩)

-- The coface with image {0,1} becomes the coface with image {1,2}.
example : oppositeFunctor.map (flat.map p ⊗ₘ sharp.map (stdSimplex.map (SimplexCategory.δ (2 : Fin 3)))) ≫
    (oppositeMarkedFamilyIso I 2).hom = (oppositeMarkedFamilyIso (Δ[0] : SSet.{0}) 1).hom ≫
      (flat.map (SSet.opFunctor.map p) ⊗ₘ sharp.map (stdSimplex.map (SimplexCategory.δ (0 : Fin 3)))) := by
  have hRev : (2 : Fin 3).rev = 0 := by decide
  simpa only [SimplexCategory.rev_map_δ, hRev] using
    oppositeMarkedFamilyIso_naturality p (SimplexCategory.δ (2 : Fin 3))

end

end HigherToposTheory.Tests.MarkedOppositeFamily
