import HigherToposTheory.Chapter3.CartesianExponentials
import HigherToposTheory.Chapter3.SharpMappingCoherentExtensions

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed SSet
open HigherToposTheory HigherToposTheory.MarkedSSet
open scoped Simplicial

namespace SharpMappingCoherentExtensionsExamples

noncomputable section

private abbrev Point : SSet.{0} := Δ[0]
private abbrev I : SSet.{0} := Δ[1]
private abbrev J : SSet.{0} := coherentIso
private abbrev projection : J ⟶ Point := stdSimplex.isTerminalObj₀.from _

private theorem cartesian : IsCartesianFibration projection :=
  isCartesianFibration_toPoint J

private abbrev A : MarkedSSetOver Point := MarkedSSetOver.mk (flat.obj Point) (𝟙 Point)
private abbrev B : MarkedSSetOver Point := Over.mk (naturalHom projection cartesian)
private abbrev forward : I ⟶ J := SSet.yonedaEquiv.symm coherentIso.hom.edge

private theorem forward_marked : forward ∈ B.left.marked := by
  change IsCartesianEdge projection forward
  exact (isCartesianEdge_iff_isIso_homMk_of_isTerminal _ stdSimplex.isTerminalObj₀ _).2
    ((isIso_homMk_iff_nonempty_invStruct _).2 ⟨coherentIso.invStructHom⟩)

private def family : {φ : A.left ⊗ sharp.obj I ⟶ B.left //
    φ ≫ B.hom = fst _ _ ≫ A.hom} :=
  ⟨snd _ _ ≫ sharpEdge forward forward_marked, hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩

private def markedEdge : sharp.obj I ⟶ markedMapOver A B :=
  (markedMapOverEquiv A B _).symm family

private def edge : I ⟶ (sharpMapOver A B : SSet.{0}) :=
  sharpHomEquivMarkedCore I (markedMapOver A B) markedEdge

private def evaluate : (flatMapOver A B : SSet.{0}) ⟶ J :=
  (flatMapOver A B).ι ≫ (ihomSubcomplex A.left B.left).ι ≫
    evalAtVertex (stdSimplex.obj₀Equiv.symm 0) J

private theorem edge_evaluate : edge ≫ (sharpMapOver A B).ι ≫ evaluate = forward := by
  have h := congrArg (fun k ↦ tensorHomUnderlying k.1)
    ((markedMapOverEquiv A B _).apply_symm_apply family)
  change tensorHomUnderlying (markedMapOverEquiv A B _ markedEdge).1 = _ at h
  rw [markedMapOverEquiv_apply_coe, tensorHomUnderlying_uncurryHom] at h
  change uncurry ((markedEdge.hom ≫ (flatMapOver A B).ι) ≫ (ihomSubcomplex A.left B.left).ι) =
    snd Point I ≫ forward at h
  have hEdge : edge ≫ (sharpMapOver A B).ι = markedEdge.hom := rfl
  let t : I ⟶ (CategoryTheory.ihom Point).obj J :=
    (markedEdge.hom ≫ (flatMapOver A B).ι) ≫ (ihomSubcomplex A.left B.left).ι
  rw [← Category.assoc, hEdge]
  calc
    markedEdge.hom ≫ evaluate = t ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) J := by
      let f := markedEdge.hom
      let g := (flatMapOver A B).ι
      let k := (ihomSubcomplex A.left B.left).ι
      let v := evalAtVertex (K := Point) (stdSimplex.obj₀Equiv.symm 0) J
      exact ((Category.assoc f g (k ≫ v)).symm).trans (Category.assoc (f ≫ g) k v).symm
    _ = forward := by
      rw [comp_evalAtVertex, show uncurry t = snd Point I ≫ forward from h,
        lift_snd_assoc, Category.id_comp]

-- The coherent extension fixes the original edge. Evaluating the two endpoint
-- maps on the source point recovers the two distinct vertices of the walking isomorphism.
example :
    ∃ H : J ⟶ (flatMapOver A B : SSet.{0}),
      forward ≫ H = edge ≫ (sharpMapOver A B).ι ∧
      (SSet.const coherentIso.x₀ : Point ⟶ J) ≫ H ≫ evaluate = SSet.const coherentIso.x₀ ∧
      (SSet.const coherentIso.x₁ : Point ⟶ J) ≫ H ≫ evaluate = SSet.const coherentIso.x₁ ∧
      (SSet.const coherentIso.x₀ : Point ⟶ J) ≫ H ≠ SSet.const coherentIso.x₁ ≫ H := by
  obtain ⟨H, hH, h₀, h₁⟩ := exists_coherentExtension_of_sharpMapOverEdge A cartesian edge
  have source : (SSet.const coherentIso.x₀ : Point ⟶ J) ≫ H ≫ evaluate =
      SSet.const coherentIso.x₀ := by
    rw [← Category.assoc, h₀, Category.assoc, Category.assoc, edge_evaluate,
      stdSimplex.δ_comp_yonedaEquiv_symm, coherentIso.hom.src_eq, SSet.yonedaEquiv_symm_zero]
  have target : (SSet.const coherentIso.x₁ : Point ⟶ J) ≫ H ≫ evaluate =
      SSet.const coherentIso.x₁ := by
    rw [← Category.assoc, h₁, Category.assoc, Category.assoc, edge_evaluate,
      stdSimplex.δ_comp_yonedaEquiv_symm, coherentIso.hom.tgt_eq, SSet.yonedaEquiv_symm_zero]
  refine ⟨H, hH, source, target, fun eq ↦ ?_⟩
  have h := congrArg (· ≫ evaluate) eq
  rw [Category.assoc, Category.assoc, source, target] at h
  have endpoints := congrArg (fun f : Point ⟶ J ↦
    WalkingIso.equivBool ((SSet.yonedaEquiv f).obj 0)) h
  simp only [SSet.yonedaEquiv_const] at endpoints
  exact Bool.false_ne_true endpoints

end

end SharpMappingCoherentExtensionsExamples
