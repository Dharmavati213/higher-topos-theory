module

public import HigherToposTheory.Chapter7.RelativeBandFunctor
import HigherToposTheory.Chapter6.ConstantConeShapes
import HigherToposTheory.Chapter6.ProductDiagramLegs
import HigherToposTheory.Chapter6.SphereHomotopyGroupsTruncation
import HigherToposTheory.Chapter7.ToposCohomologyGroups

/-!
# Marked-vertex agreement for HTT Lemma 7.2.2.25

The fixed-band mapping comparison uses the Cartesian components of the ambient
arrow mapping space.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open HigherToposTheory.GerbeCohomologyClassification
open HigherToposTheory.RelativeBandFunctor
open LeanFormalizations.Quasicategories (leftMappingSpace leftMappingSpaceMap)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.BandedGerbeFixedBandBridge

/-- Forgetting a band marking sends a fixed-band component to a pullback-square
component in the arrow category. -/
theorem isPullbackSquareComponent_of_isBandedPullbackSquareComponent
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X) (n : ℕ)
    {B B_A : Type (u + 1)} [Category.{u + 1} B] [Category.{u + 1} B_A]
    (χ : (unbandedGerbes X n : SSet.{u + 1}) ⟶ nerve B) (F : B_A ⥤ B)
    (f_A g_A : (bandedGerbesPullback n χ F) _⦋0⦌)
    {c : π₀ (leftMappingSpace ((bandedGerbesIncl n χ F).app (op ⦋0⦌) f_A)
      ((bandedGerbesIncl n χ F).app (op ⦋0⦌) g_A))}
    (hc : isBandedPullbackSquareComponent n χ F f_A g_A c) :
    isPullbackSquareComponent ((bandedGerbesIncl n χ F).app (op ⦋0⦌) f_A)
      ((bandedGerbesIncl n χ F).app (op ⦋0⦌) g_A) c := by
  let f_u := (pullback.fst χ (nerveMap F)).app (op ⦋0⦌) f_A
  let g_u := (pullback.fst χ (nerveMap F)).app (op ⦋0⦌) g_A
  obtain ⟨c_u, hc_u, _⟩ := hc
  rw [← hc_u]
  obtain ⟨v, rfl⟩ := π₀.mk_surjective c_u
  let e := leftMappingSpaceUnbandedGerbesIso hX n f_u g_u
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (leftMappingSpaceUnbandedGerbesIso_hom_ι hX n f_u g_u) (op ⦋0⦌)) v
  change (e.hom.app (op ⦋0⦌) v).val =
    (leftMappingSpaceMap (unbandedGerbesIncl X n) f_u g_u).app (op ⦋0⦌) v at h
  rw [mapπ₀_mk, ← h]
  exact (LeanFormalizations.Quasicategories.mem_componentSubcomplex_obj_zero
    (isPullbackSquareComponent ((unbandedGerbesIncl X n).app (op ⦋0⦌) f_u)
      ((unbandedGerbesIncl X n).app (op ⦋0⦌) g_u)) _).1
    (e.hom.app (op ⦋0⦌) v).property

section

variable {X : SSet.{u + 1}} [X.Quasicategory]

private theorem exists_productCone {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (x y : X _⦋0⦌) :
    ∃ (q : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X)
      (_ : simplicialJoinInr _ _ ≫ q = coprod.desc (SSet.const x) (SSet.const y))
      (_ : IsLimitDiagram q)
      (π₁ : Edge (limitConeApex q) x) (π₂ : Edge (limitConeApex q) y),
      SSet.yonedaEquiv.symm π₁.edge = (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ q ∧
      SSet.yonedaEquiv.symm π₂.edge = (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ q := by
  have : (twoPoints : SSet.{u + 1}).Finite := SSet.finite_of_iso twoPointsBoundaryIso.symm
  obtain ⟨q, hq, hlim⟩ := hX.connectivityAmbient.exists_isLimitDiagram twoPoints
    (coprod.desc (SSet.const x) (SSet.const y))
  have leg (j : (Δ[0] : SSet.{u + 1}) ⟶ twoPoints) (z : X _⦋0⦌)
      (hj : j ≫ coprod.desc (SSet.const x) (SSet.const y) = SSet.const z) :
      ∃ p : Edge (limitConeApex q) z,
        SSet.yonedaEquiv.symm p.edge = (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ j) ≫ q := by
    have hconst : SSet.const (SSet.yonedaEquiv j) = j :=
      (SSet.yonedaEquiv_symm_zero _).symm.trans (Equiv.symm_apply_apply _ _)
    have hz : (simplicialJoinInr _ _ ≫ q).app (op ⦋0⦌) (SSet.yonedaEquiv j) = z := by
      rw [← SSet.yonedaEquiv_comp, hq, hj, SSet.yonedaEquiv_const]
    refine ⟨(limitConeLeg q (SSet.yonedaEquiv j)).ofEq rfl hz, ?_⟩
    change SSet.yonedaEquiv.symm (limitConeLeg q (SSet.yonedaEquiv j)).edge = _
    rw [limitConeLeg_edge, Equiv.symm_apply_apply, hconst]
  obtain ⟨p₁, hp₁⟩ := leg coprod.inl x (coprod.inl_desc _ _)
  obtain ⟨p₂, hp₂⟩ := leg coprod.inr y (coprod.inr_desc _ _)
  exact ⟨q, hq, hlim, p₁, p₂, hp₁, hp₂⟩

/-- Choices for pulling the target gerbe and its band back to the source slice. -/
structure SliceBandPullbackData {S Y : X _⦋0⦌} (g_slice : (sliceAt X Y) _⦋0⦌)
    (a : (sliceAt X S) _⦋0⦌) (e : Edge S Y) where
  pullback : SlicePullback (SSet.const S) (SSet.const Y)
    (SSet.yonedaEquiv.symm e.edge)
  geometricMorphism : GeometricMorphism.{u, u + 1} (sliceAt X S) (sliceAt X Y)
  inverseImage_eq : geometricMorphism.inverseImage = pullback.functor
  cone : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ sliceAt X S
  cone_base : simplicialJoinInr _ _ ≫ cone =
    coprod.desc (SSet.const (pullback.functor.app (op ⦋0⦌) g_slice)) (SSet.const a)
  cone_limit : IsLimitDiagram cone
  firstLeg : Edge (limitConeApex cone) (pullback.functor.app (op ⦋0⦌) g_slice)
  secondLeg : Edge (limitConeApex cone) a
  firstLeg_eq : SSet.yonedaEquiv.symm firstLeg.edge = (simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ cone
  secondLeg_eq : SSet.yonedaEquiv.symm secondLeg.edge = (simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ cone

/-- Choose a geometric slice pullback and the product cone used to express the pulled-back band. -/
noncomputable def sliceBandPullbackData (hX : IsInfinityTopos.{u, u + 1} X) {S Y : X _⦋0⦌}
    (g_slice : (sliceAt X Y) _⦋0⦌) (a : (sliceAt X S) _⦋0⦌)
    (e : Edge S Y) :
    SliceBandPullbackData g_slice a e := by
  apply Classical.choice
  obtain ⟨P, f, hf⟩ := hX.exists_slicePullback_geometricMorphism e
  let : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
  obtain ⟨q, hq, hlim, p₁, p₂, hp₁, hp₂⟩ :=
    exists_productCone f.sourceTopos (P.functor.app (op ⦋0⦌) g_slice) a
  exact ⟨⟨P, f, hf, q, hq, hlim, p₁, p₂, hp₁, hp₂⟩⟩

/-- The homotopy category in which the pulled-back band is compared. -/
@[instance_reducible]
noncomputable def SliceBandPullbackData.cartesianMonoidal {S Y : X _⦋0⦌}
    {g_slice : (sliceAt X Y) _⦋0⦌} {a : (sliceAt X S) _⦋0⦌}
    {e : Edge S Y}
    (d : SliceBandPullbackData g_slice a e) :
    CartesianMonoidalCategory
      (sliceAt (sliceAt X S) (d.pullback.functor.app (op ⦋0⦌) g_slice)).HomotopyCategory := by
  let : HasFiniteProducts
      (sliceAt (sliceAt X S) (d.pullback.functor.app (op ⦋0⦌) g_slice)).HomotopyCategory :=
    ToposCohomologyGroups.hasFiniteProducts_homotopyCategory
      (isInfinityTopos_simplicialOvercategory d.geometricMorphism.sourceTopos _)
  exact CartesianMonoidalCategory.ofHasFiniteProducts

end


end HigherToposTheory.BandedGerbeFixedBandBridge
