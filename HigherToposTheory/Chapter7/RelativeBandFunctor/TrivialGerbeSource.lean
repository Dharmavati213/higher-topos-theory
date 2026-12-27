module

public import HigherToposTheory.Chapter7.RelativeBandFunctor
public import HigherToposTheory.Chapter7.RelativeBandFunctor.Descent
public import HigherToposTheory.Chapter7.BandedGerbeBaseChange
public import HigherToposTheory.Chapter7.BandedGerbeMappingEquivalence
import HigherToposTheory.Chapter6.InfinityConnectiveFiniteLimits

/-! # The product source of the higher-degree fixed-band gerbe comparison -/

public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.BandedGerbeBaseChange HigherToposTheory.BandedGerbeMappingEquivalence
open HigherToposTheory.GerbeCohomologyClassification HigherToposTheory.LowDegreeNonabelianCohomologyDim
open HigherToposTheory.UndercategoryMappingFiber LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.RelativeBandFunctor

private theorem overcategoryVertex_eq_of_edge_eq
    {X : SSet.{u + 1}} {a b a' b' : X _⦋0⦌}
    (e : Edge a b) (e' : Edge a' b') (h : e.edge = e'.edge) (hb : b = b') :
    (hb ▸ overcategoryVertex e :
      (simplicialOvercategory (SSet.const b' : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌) =
      overcategoryVertex e' := by
  have ha := e.src_eq.symm.trans ((congrArg _ h).trans e'.src_eq)
  subst a'
  subst b'
  exact congrArg overcategoryVertex (SSet.Edge.ext h)

set_option backward.isDefEq.respectTransparency false in
/-- A gerbe in the slice gives a vertex of `Gerb_n(X)` represented by its actual structure
arrow. The slice vertex is recovered after identifying the base. -/
theorem exists_unbandedGerbeOfSlice
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    {n : ℕ} {S : X _⦋0⦌} {K : (sliceAt X S) _⦋0⦌} (hK : IsGerbe n K) :
    ∃ (f : (unbandedGerbes X n : SSet.{u + 1}) _⦋0⦌)
      (hS : (unbandedGerbesTarget X n).app (op ⦋0⦌) f = S),
      (hS ▸ unbandedGerbeSliceVertex f : (sliceAt X S) _⦋0⦌) = K ∧
      (unbandedGerbesIncl X n).app (op ⦋0⦌) f =
        (overcategoryArrow (SSet.const S)).app (op ⦋0⦌) K := by
  let e := overVertexEdgeStruct S K
  let a := (overcategoryArrow (SSet.const S)).app (op ⦋0⦌) K
  have ha : (arrowVertexEdge a).edge = e.edge := arrowVertexEdge_overcategoryArrow K
  have hrel : SSet.yonedaEquiv.symm e.edge ∈ relativeNGerbeArrows X n := by
    change IsRelativeNGerbe n (SSet.yonedaEquiv.symm e.edge)
    let e' := Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm e.edge))
    have he : e'.edge = e.edge := by simp [e']
    obtain ⟨htr, hconn⟩ := (isGerbe_overcategoryVertex_iff hX e n).1
      ((overcategoryVertex_overVertexEdgeStruct S K).symm ▸ hK)
    exact ⟨(isNConnective_iff_of_edge_eq he _).2 hconn,
      (isTruncatedMorphism_iff_of_edge_eq he).2 htr⟩
  let f := arrowClassPullbackVertex hrel
  have hf : (unbandedGerbesIncl X n).app (op ⦋0⦌) f = a := by
    apply (arrowVertexEquiv X).injective
    change arrowVertexEquiv X f.val.val = arrowVertexEquiv X a
    rw [arrowVertexEquiv_arrowClassPullbackVertex]
    exact SSet.yonedaEquiv.injective (by rw [Equiv.apply_symm_apply, ← arrowVertexEdge_edge_eq, ha])
  have hS : (unbandedGerbesTarget X n).app (op ⦋0⦌) f = S := by
    change (arrowEndpoint X 1).app (op ⦋0⦌) ((unbandedGerbesIncl X n).app (op ⦋0⦌) f) = S
    rw [hf]
    exact overcategoryArrow_app_arrowEndpoint_one S K
  refine ⟨f, hS, ?_, hf⟩
  unfold unbandedGerbeSliceVertex
  rw [← overcategoryVertex_overVertexEdgeStruct S K]
  apply overcategoryVertex_eq_of_edge_eq
  exact (congrArg (fun v ↦ (arrowVertexEdge v).edge) hf).trans ha

set_option backward.isDefEq.respectTransparency false in
/-- The pointed inverse image of a gerbe gives a section of the specified product projection
over `S`. Its class is the inverse image of the original point, transported by the final-object
and product isomorphisms. The output vertex of `Gerb_n(X)` represents this literal projection. -/
theorem exists_trivialGerbeProductSource
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    {n : ℕ} {t K S : X _⦋0⦌} (p : Edge t K) (ht : IsFinal X t) (hK : IsGerbe n K)
    (πS : GeometricMorphism.{u, u + 1} (sliceAt X S) X)
    (adjS : IsQuasicategoryLeftAdjoint
      (simplicialOvercategoryProjection (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))
      πS.inverseImage)
    {q : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hq : simplicialJoinInr _ _ ≫ q = coprod.desc (SSet.const S) (SSet.const K))
    (hlim : IsLimitDiagram q)
    {p₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ q)) S}
    {p₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ q)) K}
    (h₁ : SSet.yonedaEquiv.symm p₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ q)
    (h₂ : SSet.yonedaEquiv.symm p₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ q) :
    letI : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
    ∃ (s : Edge (overcategoryVertex (Edge.id S)) (overcategoryVertex p₁))
      (i : HomotopyCategory.mk (overcategoryVertex (Edge.id S)) ≅
        HomotopyCategory.mk (πS.inverseImage.app (op ⦋0⦌) t))
      (f : (unbandedGerbes X n : SSet.{u + 1}) _⦋0⦌)
      (hS : (unbandedGerbesTarget X n).app (op ⦋0⦌) f = S),
      homMk s = i.hom ≫ homMk (p.map πS.inverseImage) ≫
        (eqToIso (SSet.mapHomotopyCategory_obj_mk πS.inverseImage K)).inv ≫
        (sliceInverseImageConstantIso πS adjS hq hlim h₁ h₂).hom ∧
      (hS ▸ unbandedGerbeSliceVertex f : (sliceAt X S) _⦋0⦌) = overcategoryVertex p₁ ∧
      (unbandedGerbesIncl X n).app (op ⦋0⦌) f =
        (overcategoryArrow (SSet.const S)).app (op ⦋0⦌) (overcategoryVertex p₁) := by
  let : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
  let e := (eqToIso (SSet.mapHomotopyCategory_obj_mk πS.inverseImage K)).symm ≪≫
    sliceInverseImageConstantIso πS adjS hq hlim h₁ h₂
  let i := (((SimplicialMap.isHFinal_iff_isFinal _).2
    (isFinal_overcategoryVertex_id S)).isTerminal_homotopyCategory.some).uniqueUpToIso
    (((SimplicialMap.isHFinal_iff_isFinal _).2
      (isFinal_inverseImage πS ht)).isTerminal_homotopyCategory.some)
  obtain ⟨s, hs⟩ := exists_edge_of_homotopyCategory_hom (i.hom ≫ homMk (p.map πS.inverseImage) ≫ e.hom)
  obtain ⟨hn, hc⟩ := isGerbe_inverseImage πS hK
  have hprod : IsGerbe n (overcategoryVertex p₁) :=
    ⟨(isTruncatedObject_iff_of_iso e _).1 hn,
      πS.sourceTopos.connectivityAmbient.isNConnectiveObject_of_iso e hc⟩
  obtain ⟨f, hS, hslice, hf⟩ := exists_unbandedGerbeOfSlice hX hprod
  exact ⟨s, i, f, hS, hs, hslice, hf⟩

end HigherToposTheory.RelativeBandFunctor
