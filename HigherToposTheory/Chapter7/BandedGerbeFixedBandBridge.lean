module

public import HigherToposTheory.Chapter7.RelativeBandFunctor

/-!
# Marked-vertex agreement for HTT Lemma 7.2.2.25

The fixed-band mapping comparison uses the Cartesian components of the ambient
arrow mapping space.
-/

public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.GerbeCohomologyClassification
open HigherToposTheory.RelativeBandFunctor
open LeanFormalizations.Quasicategories (leftMappingSpace leftMappingSpaceMap)
open scoped Simplicial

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

end HigherToposTheory.BandedGerbeFixedBandBridge
