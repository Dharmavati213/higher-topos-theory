module

import HigherToposTheory.Chapter3.MarkedCartesianFibrations
import HigherToposTheory.Chapter4.CofinalKanComplex
import HigherToposTheory.Chapter4.FiberwiseColimitExtensions
import HigherToposTheory.Chapter4.Idempotents

/-!
# A nonconstant family of point diagrams

The diagonal section of the product of two walking arrows picks a different
point in the strict fiber at each end of the base edge. Its relative fat-join
extensions exist over the same base and form a contractible Kan complex.
-/

open CategoryTheory HigherToposTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift snd tensorProductIsBinaryProduct)
open HigherToposTheory.ParametrizedFatUndercategory
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse)
open scoped Simplicial

namespace FiberwiseColimitExtensionsExamples

noncomputable section

private abbrev S : SSet.{0} := Δ[1]
private abbrev q : S ⊗ S ⟶ S := snd _ _
private abbrev K := Over.mk (𝟙 S)
private abbrev Y := Over.mk q

private def diagram : K ⟶ Y := Over.homMk (lift (𝟙 S) (𝟙 S))
  (CartesianMonoidalCategory.lift_snd _ _)

private theorem cartesian_target : IsCartesianFibration q :=
  isCartesianFibration_of_isPullback
    (IsPullback.of_is_product' (tensorProductIsBinaryProduct _ _) stdSimplex.isTerminalObj₀)
    (MarkedSSet.isCartesianFibration_toPoint S)

private theorem fiberColimits (s : S _⦋0⦌) :
    ∃ c : (simplicialUndercategory (vertexDiagram diagram s)) _⦋0⦌,
      IsInfinityColimit (vertexDiagram diagram s) c := by
  let v : (Δ[0] : SSet.{0}) ⟶ S := SSet.const s
  let d := vertexDiagram diagram s
  let e := asIso (pullback.snd (𝟙 S) v)
  let x := SSet.yonedaEquiv (e.inv ≫ d)
  have hd : d = SSet.const x := by
    apply (cancel_epi e.inv).1
    rw [SSet.comp_const]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
  let : InnerFibration q := cartesian_target.innerFibration
  let : (((Over.pullback (SSet.const s : (Δ[0] : SSet.{0}) ⟶ S)).obj Y).left).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd q v)
  have hK : IsWeaklyContractible (pullback (𝟙 S) v) :=
    (isWeaklyContractible_iff_of_iso e).2 (isWeaklyContractible_stdSimplex ⦋0⦌)
  let c := (simplicialUndercategoryVertexEquiv d).symm
    ⟨SSet.const x, (SSet.comp_const _ _).trans hd.symm⟩
  refine ⟨c, (isInfinityColimit_iff_isColimitDiagram d c).2 ?_⟩
  change IsColimitDiagram
    (simplicialUndercategoryVertexEquiv d ((simplicialUndercategoryVertexEquiv d).symm _)).val
  rw [Equiv.apply_symm_apply]
  exact isColimitDiagram_const_of_isWeaklyContractible hK x

example :
    ∃ d : {d : RelativeFatJoin.obj K K ⟶ Y // RelativeFatJoin.inlOver K K ≫ d = diagram},
      d.val.left ≫ q = (RelativeFatJoin.obj K K).hom ∧
      IsFiberwiseColimitExtension diagram d ∧
      (fiberwiseColimitExtensionSpace diagram).KanComplex ∧
      HasSimplicialHomotopyInverse (terminal.from (fiberwiseColimitExtensionSpace diagram)) := by
  have hK : IsCocartesianFibration (𝟙 S) := by
    change IsCartesianFibration (SSet.opFunctor.map (𝟙 S))
    rw [SSet.opFunctor.map_id]
    exact isCartesianFibration_of_isIso _
  obtain ⟨⟨d⟩, hKan, hContract⟩ := exists_fiberwiseColimitExtension hK cartesian_target fiberColimits
  exact ⟨d.val, Over.w d.val.val, d.property, hKan, hContract⟩

end

end FiberwiseColimitExtensionsExamples
