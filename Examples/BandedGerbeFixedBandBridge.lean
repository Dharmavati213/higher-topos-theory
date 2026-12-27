module

import HigherToposTheory.Chapter7.BandedGerbeFixedBandBridge
import HigherToposTheory.Chapter7.InfinityToposPoints
import all Examples.ConnectiveMorphisms
import all Examples.SpacesEffectiveEpimorphisms
import all Examples.BandedGerbeIdentityEquivalence
import all Examples.EilenbergMacLaneObjects

/-!
# Coefficient transport on moving gerbes

A constant self-map of the degree-one gerbe `B(ℤ/2)` exercises the full
coefficient transport formula.
-/

open CategoryTheory HigherToposTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory.BandedGerbeCompatibility
open HigherToposTheory.BandedGerbeFixedBandBridge
open HigherToposTheory.BandedGerbeLemma
open HigherToposTheory.BandedGerbeMappingSpaces
open HigherToposTheory.Examples.BandedGerbeIdentityEquivalence
open HigherToposTheory.Examples.ConnectiveMorphisms
open HigherToposTheory.Examples.EilenbergMacLaneObjects
open HigherToposTheory.Examples.SpacesEffectiveEpimorphisms
open HigherToposTheory.LowDegreeNonabelianCohomologyDim
open HigherToposTheory.ToposCohomologyGroups
open HigherToposTheory.UndercategoryMappingFiber
open HigherToposTheoryExamples.GeometricMorphismHomotopyDimension (spacesTopos)
open LeanFormalizations.Quasicategories
  (IsFinal arrowEndpoint exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.Examples.BandedGerbeFixedBandBridge

/-- Pull the arrow `B(ℤ/2) ⟶ 1` back to the slice over the non-final
space `B(ℤ/2)` and exhibit geometric pullback data there. -/
theorem witness_geometricPullback_B2 :
    let e := spacesEdge (toPt B2)
    ¬ IsFinal spaces.{0} xB2 ∧ ¬ IsTruncatedObject 0 xB2 ∧
      Nonempty (SliceBandPullbackData (overcategoryVertex e)
        (overcategoryVertex (Edge.id xB2)) e) := by
  exact ⟨not_isFinal_xB2, not_isTruncatedObject_zero_xB2,
    ⟨sliceBandPullbackData isInfinityTopos_spaces
      (overcategoryVertex (spacesEdge (toPt B2))) (overcategoryVertex (Edge.id xB2))
      (spacesEdge (toPt B2))⟩⟩

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- On the non-final degree-one gerbe `B(ℤ/2)`, the constant self-map has
nonidentity coefficient transport, computed by the sphere-cotensor map of an
edge representing that self-map. -/
theorem witness_B_Z2_nonidentity_coefficient_transport :
    letI : HasFiniteProducts spaces.{0}.HomotopyCategory :=
      hasFiniteProducts_homotopyCategory spacesTopos
    letI : CartesianMonoidalCategory spaces.{0}.HomotopyCategory :=
      CartesianMonoidalCategory.ofHasFiniteProducts
    ∃ (K : spaces.{0} _⦋0⦌) (A : (truncatedObjects 0 spaces.{0} : SSet.{1}) _⦋0⦌)
      (_ : GrpObj (HomotopyCategory.mk A.val))
      (q : simplicialJoin (Δ[0] : SSet.{1}) twoPoints ⟶ spaces.{0})
      (hq : simplicialJoinInr _ _ ≫ q = coprod.desc (SSet.const K) (SSet.const A.val))
      (hl : IsLimitDiagram q)
      (p₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q)) K)
      (p₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q)) A.val)
      (hp₁ : SSet.yonedaEquiv.symm p₁.edge = (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{1}) ×ₘ coprod.inl) ≫ q)
      (hp₂ : SSet.yonedaEquiv.symm p₂.edge = (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{1}) ×ₘ coprod.inr) ≫ q)
      (band : GerbeBanding spacesTopos 0 K A hq hl hp₁ hp₂)
      (e : Edge K K)
      (Q : simplicialJoin (Δ[0] : SSet.{1}) (∂Δ[2] : SSet.{1}) ⟶
        (ihom (Δ[1] : SSet.{1})).obj spaces.{0})
      (hQ : simplicialJoinInr _ _ ≫ Q = SSet.const (LeanFormalizations.Quasicategories.arrowVertexOfEdge e))
      (hl₀ : IsLimitDiagram (Q ≫ arrowEndpoint spaces.{0} 0))
      (hl₁ : IsLimitDiagram (Q ≫ arrowEndpoint spaces.{0} 1))
      (hK : IsGerbe 1 K),
      let J := SSet.mapHomotopyCategory (simplicialOvercategoryProjection
        (SSet.const K : (Δ[0] : SSet.{1}) ⟶ spaces.{0}))
      let β := J.map band.iso.hom ≫ eqToHom (congrArg HomotopyCategory.mk
        (simplicialOvercategoryProjection_overcategoryVertex p₁)) ≫ homMk p₂
      let a := constantSliceHomEquiv spacesTopos (isNConnectiveObject_one_of_isGerbe_succ hK)
        (isTruncatedObject_zero_val A) hq hl hp₁ hp₂ hq hl hp₁ hp₂
        (inducedSliceEndOfBanding spacesTopos A hq hl hp₁ hp₂ hq hl hp₁ hp₂ band band (homMk e))
      ¬ IsFinal spaces.{0} K ∧ ¬ IsIso (homMk e) ∧ a ≠ 𝟙 _ ∧ β ≫ a =
        canonicalSphereHomotopyGroupTotalMap spacesTopos band.piData band.piData hQ hl₀ hl₁ ≫ β := by
  let : HasFiniteProducts spaces.{0}.HomotopyCategory :=
    hasFiniteProducts_homotopyCategory spacesTopos
  let : CartesianMonoidalCategory spaces.{0}.HomotopyCategory :=
    CartesianMonoidalCategory.ofHasFiniteProducts
  let := CohomologyProductFunctoriality.discCartesianMonoidal
  let := CohomologyProductFunctoriality.discBraided
  let A_comm := CohomologyProductFunctoriality.discCommGrp (Multiplicative (ZMod 2))
  let A : (truncatedObjects 0 spaces.{0} : SSet.{1}) _⦋0⦌ :=
    HomotopyCategory.objEquiv A_comm.X
  let U_A_iso : A_comm.X ≅ HomotopyCategory.mk A :=
    eqToIso (HomotopyCategory.objEquiv.symm_apply_apply A_comm.X).symm
  let := grpObjOfDiscreteIso spacesTopos A A_comm.toGrp U_A_iso
  obtain ⟨u, ht, hu, q, hq, hl, p₁, p₂, hp₁, hp₂, piK, P_u, iso_u, hiso_u, hNotFinal,
    _, _, c, hc, hNotId, _⟩ := witness_spaces_B_Z2_degreeOne
  let K := SSet.yonedaEquiv (targetPoint ≫ u)
  let band := canonicalGerbeBandingOfPointIso spacesTopos 0 ht hu A A_comm U_A_iso
    hq hl hp₁ hp₂ (edgeOfArrowShape u) piK P_u iso_u hiso_u
  obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom c
  obtain ⟨P⟩ := nonempty_slicePullback spacesTopos.connectivityAmbient.isCartesianFibration e
  obtain ⟨Q, hQ, hlQ, hl₀, hl₁⟩ := exists_sphereCotensorArrowCone spacesTopos 1 e
  have hConn := isNConnectiveObject_one_of_isGerbe_succ hu
  refine ⟨K, A, inferInstance, q, hq, hl, p₁, p₂, hp₁, hp₂, band, e, Q, hQ, hl₀, hl₁,
    hu, hNotFinal, hc, fun h ↦ hNotId ((constantSliceEnd_eq_id_iff spacesTopos hConn
      (isTruncatedObject_zero_val A) hq hl hp₁ hp₂ _).2 h), ?_⟩
  dsimp only
  rw [Category.assoc]
  exact inducedSliceEndOfBanding_coefficient_formula spacesTopos hConn A hq hl hp₁ hp₂
    hq hl hp₁ hp₂ band band (homMk e) rfl P hQ hlQ hl₀ hl₁

end HigherToposTheory.Examples.BandedGerbeFixedBandBridge
