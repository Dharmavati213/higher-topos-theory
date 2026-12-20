module

import HigherToposTheory

/-! The walking arrow gives a genuinely varying parameter in the product correspondence. -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open HigherToposTheory HigherToposTheory.CocartesianParametrizedOvercategories SSet
open scoped Simplicial

noncomputable section

namespace HigherToposTheoryTests.CocartesianParametrizedOvercategories

private abbrev I : SSet.{0} := Δ[1]
private abbrev P : SSet.{0} := Δ[0]

private abbrev walking : P ⊗ I ⟶ I := snd P I

private theorem endpoint_maps_differ : face P 0 ≫ walking ≠ face P 1 ≫ walking := by
  simp only [face, lift_snd]
  intro h
  have h' := congrArg (fun f : P ⟶ I ↦ stdSimplex.obj₀Equiv (SSet.yonedaEquiv f)) h
  simp only [SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at h'
  exact (by decide : (0 : Fin 2) ≠ 1) h'

private def sourceCone : P ⟶ fatOvercategory (face P 0 ≫ walking) :=
  (fatOvercategoryHomEquiv _ P).symm ⟨SSet.const (stdSimplex.obj₀Equiv.symm 0), by
    rw [SSet.comp_const, face, lift_snd]⟩

-- Use both literal restrictions and the diagonal cylinder on the walking arrow.
example :
    ∃ (s : fatOvercategory (face P 0 ≫ walking) ⟶ fatOvercategory walking)
      (r : AssociatedTransport (productDiagram walking) (lift_snd _ _)),
      let x := SSet.yonedaEquiv
        (sourceCone ≫ (productEndpointSliceIso walking 0).inv)
      IsCocartesianEdge
        (AssociatedRelativeOvercategory.projection (snd I I) (productDiagram walking))
        (lift (SSet.const x) (𝟙 I) ≫ r.cylinder) ∧
      (intervalCorrespondence (productDiagram walking) (lift_snd _ _)).IsAssociatedLeft r.functor ∧
      (face P 0 ≫ walking ≠ face P 1 ≫ walking) ∧
      s ≫ productRestriction walking 0 = 𝟙 _ ∧
      r.functor = (productEndpointSliceIso walking 0).hom ≫ s ≫ productRestriction walking 1 ≫
        (productEndpointSliceIso walking 1).inv ∧
      r.cylinder = ((productEndpointSliceIso walking 0).hom ≫ s) ▷ I ≫
        independentConeMap walking ≫ diagonalRestriction walking := by
  obtain ⟨s, r, hs, hr, hc⟩ := exists_productTransport walking (isCocartesianFibration_productProjection I I)
  exact ⟨s, r, r.cocartesian _, r.isAssociatedLeft, endpoint_maps_differ, hs, hr, hc⟩

example : List Lean.Name := [
  ``isCocartesianFibration_projection, ``exists_associatedTransport, ``exists_associatedSliceFunctor,
  ``productCylinder_endpoint, ``exists_productTransport]

end HigherToposTheoryTests.CocartesianParametrizedOvercategories
