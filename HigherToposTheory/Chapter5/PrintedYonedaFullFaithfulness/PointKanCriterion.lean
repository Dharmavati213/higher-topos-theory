module

import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.ConstantPointCone
import all HigherToposTheory.Chapter4.GeneralLeftKanExtension

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

open PointwiseKanExtension LeftKanExtension

variable {Q : SSet.{u+1}} (p : Q ⟶ Δ[1]) (e : (Δ[0] : SSet.{u+1}) ≅ zeroFiber p)

private abbrev sourcePoint := yonedaEquiv (e.hom ≫ zeroFiberInclusion p)

set_option backward.isDefEq.respectTransparency false in
private theorem sourcePoint_eq :
    (SSet.const (sourcePoint p e) : (Δ[0] : SSet.{u+1}) ⟶ Q) =
      e.hom ≫ zeroFiberInclusion p := by
  rw [← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]

set_option backward.isDefEq.respectTransparency false in
/-- The comma shape for a strict point fiber is the actual right mapping space
from that point. Its first projection is the original map into the slice. -/
def zeroFiberConeRightMappingIso (z : Q _⦋0⦌)
    (b : (Δ[0] : SSet.{u+1}) ⟶ Q) (hb : b = SSet.const z) :
    relativeLink (zeroFiberInclusion p) b ≅ rightMappingSpace (sourcePoint p e) z := by
  subst b
  let j := zeroFiberInclusion p
  let a : (Δ[0] : SSet.{u+1}) ⟶ Q := SSet.const (sourcePoint p e)
  let b : (Δ[0] : SSet.{u+1}) ⟶ Q := SSet.const z
  let r := simplicialOvercategoryProjection b
  change pullback r j ≅ pullback r a
  have ha : a = e.hom ≫ j := sourcePoint_eq p e
  refine ⟨pullback.lift (pullback.fst r j) (pullback.snd r j ≫ e.inv) ?_,
    pullback.lift (pullback.fst r a) (pullback.snd r a ≫ e.hom) ?_, ?_, ?_⟩
  · rw [Category.assoc, ha, Iso.inv_hom_id_assoc, pullback.condition]
  · rw [Category.assoc, ← ha, pullback.condition]
  · apply pullback.hom_ext <;> simp
  · apply pullback.hom_ext <;> simp

set_option backward.isDefEq.respectTransparency false in
private theorem zeroFiberConeRightMappingIso_eval (z : Q _⦋0⦌)
    (b : (Δ[0] : SSet.{u+1}) ⟶ Q) (hb : b = SSet.const z) :
    (rightMappingSpaceHomEquiv _ (sourcePoint p e) z (zeroFiberConeRightMappingIso p e z b hb).hom).val =
      linkEvaluation (zeroFiberInclusion p) b := by
  subst b
  rw [rightMappingSpaceHomEquiv_val, simplicialOvercategoryFiberHomEquiv]
  let z' : (Δ[0] : SSet.{u+1}) ⟶ Q := SSet.const z
  have h := linkEvaluation_on_probe (zeroFiberInclusion p) z'
    (𝟙 (relativeLink (zeroFiberInclusion p) z'))
  rw [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp] at h
  rw [h]
  change (simplicialOvercategoryHomEquiv _ _
      ((zeroFiberConeRightMappingIso p e z z' rfl).hom ≫ pullback.fst _ _)).val = _
  exact congrArg (fun f ↦ (simplicialOvercategoryHomEquiv _ _ f).val) (pullback.lift_fst _ _ _)

set_option backward.isDefEq.respectTransparency false in
/-- The actual point-fiber comma cone is a colimit when the original diagram
induces a weak equivalence on right mapping spaces from that point. -/
theorem isColimit_zeroFiberCone_of_geometric_rightMappingSpaceMap
    (G : Q ⟶ spaces.{u}) (hG : G.app (op ⦋0⦌) (sourcePoint p e) = spaces.ofKan onePointSpace.{u})
    (z : Q _⦋0⦌) (hz : simplicialGeometricWeakEquivalences (rightMappingSpaceMap G (sourcePoint p e) z)) :
    IsColimitDiagram (zeroFiberCone p G z) := by
  let a := sourcePoint p e
  let b := G.app (op ⦋0⦌) z
  let Y := spaces.vertexEquiv b
  have hy : spaces.ofKan Y = b := spaces.vertexEquiv.symm_apply_apply _
  let A := relativeLink (zeroFiberInclusion p) (yonedaEquiv.symm z)
  let E := zeroFiberConeRightMappingIso p e z (yonedaEquiv.symm z) (yonedaEquiv_symm_zero z)
  let g := E.hom ≫ rightMappingSpaceMap G a z
  have hg : simplicialGeometricWeakEquivalences g :=
    simplicialGeometricWeakEquivalences.comp_mem _ _ (MorphismProperty.of_isIso _ _) hz
  have heq := rightMappingSpaceMap_homEquiv G a z E.hom
  change _ = _ at heq
  dsimp only [E] at heq
  rw [zeroFiberConeRightMappingIso_eval] at heq
  let g' : A ⟶ rightMappingSpace (spaces.ofKan onePointSpace.{u}) (spaces.ofKan Y) :=
    g ≫ eqToHom (by rw [hG, hy])
  have hg' : simplicialGeometricWeakEquivalences g' :=
    simplicialGeometricWeakEquivalences.comp_mem _ _ hg (MorphismProperty.of_isIso _ _)
  have h' := isColimitDiagram_constantPoint_of_rightMappingFamily Y g' hg'
  have hgval : (rightMappingSpaceHomEquiv _ (spaces.ofKan onePointSpace.{u})
      (spaces.ofKan Y) g').val = zeroFiberCone p G z := by
    have transport (v w : spaces.{u} _⦋0⦌)
        (h₁ : G.app (op ⦋0⦌) a = v) (h₂ : w = b) :
        (rightMappingSpaceHomEquiv A v w (g ≫ eqToHom (by rw [h₁, h₂]))).val =
          zeroFiberCone p G z := by
      subst v
      subst w
      simp only [eqToHom_refl, Category.comp_id]
      exact heq
    exact transport _ _ hG hy
  exact hgval ▸ h'

end
end HigherToposTheory
