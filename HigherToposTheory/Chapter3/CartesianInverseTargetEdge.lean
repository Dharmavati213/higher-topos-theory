module

public import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat
public import HigherToposTheory.Chapter2.LocallyCartesianConsequences
import LeanFormalizations.Quasicategories.CartesianInverseEdges
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-!
# A Cartesian target edge for a prescribed inverse

For the inverse-preservation step of HTT Proposition 3.1.3.5, essential surjectivity on the
strict vertex fiber supplies an actual vertical Cartesian edge to the chosen target.
-/

@[expose] public section

open CategoryTheory Limits SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- In the actual strict fiber over `s`, choose a representative of the isomorphism from
essential surjectivity. Its projection is a Cartesian edge from the image of a vertex over
`s` to the specified vertex `y`, with the degenerate edge at `s` as its base map. -/
theorem IsCartesianFibration.exists_vertical_cartesian_edge_of_fiber_essSurj
    {X Y S : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S} (hq : IsCartesianFibration q)
    {f : X ⟶ Y} (hf : f ≫ q = p) {s : (Δ[0] : SSet.{u}) ⟶ S}
    {y : (Δ[0] : SSet.{u}) ⟶ Y} (hy : y ≫ q = s)
    (hEss : (mapHomotopyCategory (baseChangeMap hf s)).EssSurj) :
    ∃ (x : (Δ[0] : SSet.{u}) ⟶ X) (ε : (Δ[1] : SSet.{u}) ⟶ Y),
      x ≫ p = s ∧ IsCartesianEdge q ε ∧
      stdSimplex.δ (1 : Fin 2) ≫ ε = x ≫ f ∧ stdSimplex.δ (0 : Fin 2) ≫ ε = y ∧
      ε ≫ q = stdSimplex.σ (0 : Fin 1) ≫ s := by
  have : InnerFibration q := hq.innerFibration
  have : (pullback q s).Quasicategory := quasicategory_of_innerFibration (pullback.snd q s)
  let yFiber : (Δ[0] : SSet.{u}) ⟶ pullback q s :=
    pullback.lift y (𝟙 _) (hy.trans (Category.id_comp s).symm)
  obtain ⟨a, ⟨i⟩⟩ := hEss.mem_essImage (HomotopyCategory.mk (yonedaEquiv yFiber))
  obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom i.hom
  let xFiber : (Δ[0] : SSet.{u}) ⟶ pullback p s := SSet.const (HomotopyCategory.objEquiv a)
  let eFiber : (Δ[1] : SSet.{u}) ⟶ pullback q s := yonedaEquiv.symm e.edge
  have hIso : IsIso (HomotopyCategory.homMk e) := by
    rw [he]
    exact i.isIso_hom
  have hCart : IsCartesianEdge (pullback.snd q s) eFiber :=
    (isCartesianEdge_iff_shared _ _).2
      ((LeanFormalizations.Quasicategories.isCartesianEdge_iff_invStruct_of_isTerminal
        (pullback.snd q s) stdSimplex.isTerminalObj₀ e).2
        ((isIso_homMk_iff_nonempty_invStruct e).1 hIso))
  have hSource : stdSimplex.δ (1 : Fin 2) ≫ eFiber = xFiber ≫ baseChangeMap hf s := by
    apply SSet.yonedaEquiv.injective
    dsimp only [eFiber, xFiber]
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, e.src_eq,
      yonedaEquiv_comp, yonedaEquiv_const]
    rfl
  have hTarget : stdSimplex.δ (0 : Fin 2) ≫ eFiber = yFiber := by
    apply SSet.yonedaEquiv.injective
    dsimp only [eFiber]
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, e.tgt_eq]
    rfl
  have hxBase : xFiber ≫ pullback.snd p s = 𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
  have heBase : eFiber ≫ pullback.snd q s = stdSimplex.σ (0 : Fin 1) :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  refine ⟨xFiber ≫ pullback.fst p s, eFiber ≫ pullback.fst q s, ?_,
    hq.isCartesianEdge_of_isLocallyCartesianEdge
      ((isLocallyCartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback q s) eFiber).1
        hCart.isLocallyCartesianEdge), ?_, ?_, ?_⟩
  · rw [Category.assoc, pullback.condition, ← Category.assoc, hxBase, Category.id_comp]
  · rw [← Category.assoc, hSource, Category.assoc, baseChangeMap_fst, ← Category.assoc]
  · rw [← Category.assoc, hTarget]
    exact pullback.lift_fst _ _ _
  · rw [Category.assoc, pullback.condition, ← Category.assoc, heBase]

end HigherToposTheory
