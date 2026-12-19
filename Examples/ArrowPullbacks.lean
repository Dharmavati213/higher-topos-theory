import HigherToposTheory.Chapter6.ArrowPullbacks
import LeanFormalizations.Quasicategories.CartesianInverseEdges

/-! A pullback square with a nonidentity target edge in the nerve of the walking isomorphism. -/

open CategoryTheory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples

noncomputable section

private abbrev walk := coherentIso.{0}

private def identityArrows : walk ⟶ (ihom (Δ[1] : SSet.{0})).obj walk :=
  curry (snd Δ[1] walk)

private def walkEdge : (Δ[1] : SSet.{0}) ⟶ walk := yonedaEquiv.symm coherentIso.hom.edge

private def identityArrowSquare : (Δ[1] : SSet.{0}) ⟶ (ihom Δ[1]).obj walk :=
  walkEdge ≫ identityArrows

private theorem identityArrowSquare_target :
    identityArrowSquare ≫ arrowEndpoint walk 1 = walkEdge := by
  rw [identityArrowSquare, Category.assoc, identityArrows, curry_arrowEndpoint,
    leftCylinderEndpoint, lift_snd, Category.comp_id]

private theorem identityArrowSquare_limit : IsLimitDiagram (arrowCoherentSquare identityArrowSquare) := by
  let : walk.Quasicategory := by change (nerve WalkingIso).Quasicategory; infer_instance
  let : InnerFibration (arrowEndpoint walk 1) := arrowTarget_innerFibration
  apply (isCartesianEdge_arrowTarget_iff_isLimitDiagram identityArrowSquare).1
  apply (isCartesianEdge_iff_shared _ _).2
  apply isCartesianEdge_of_invStruct
  refine ⟨(coherentIso.invStructHom.map identityArrows).ofEq ?_⟩
  rw [identityArrowSquare, SSet.yonedaEquiv_comp, walkEdge, Equiv.apply_symm_apply]
  rfl

example : IsLimitDiagram (arrowCoherentSquare identityArrowSquare) ∧
    (stdSimplex.δ (1 : Fin 2) ≫ identityArrowSquare) ≫ arrowEndpoint walk 1 ≠
      (stdSimplex.δ (0 : Fin 2) ≫ identityArrowSquare) ≫ arrowEndpoint walk 1 := by
  refine ⟨identityArrowSquare_limit, fun h ↦ ?_⟩
  rw [Category.assoc, Category.assoc, identityArrowSquare_target] at h
  have h₀ := congrArg yonedaEquiv h
  rw [walkEdge, stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm,
    coherentIso.hom.src_eq, coherentIso.hom.tgt_eq] at h₀
  exact Bool.noConfusion (congrArg (fun x : ComposableArrows WalkingIso 0 ↦
    WalkingIso.equivBool (x.obj 0)) h₀)

end

end HigherToposTheory.Examples
