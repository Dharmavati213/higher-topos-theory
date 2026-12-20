module

import LeanFormalizations.Quasicategories.FilteredUniverse
import LeanFormalizations.Quasicategories.CocartesianFibrations
import LeanFormalizations.Quasicategories.CartesianEdgeAmbientChange

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

private abbrev L := SSet.uliftFunctor.{v,u}

set_option backward.isDefEq.respectTransparency false in
private theorem uliftFirstOuterHornInitialEdge (n : ℕ) :
    (uliftStdIso.{u,v} ⦋1⦌).hom ≫ firstOuterHornInitialEdge.{max u v} n =
      L.map (firstOuterHornInitialEdge.{u} n) ≫ (uliftHornIso.{u,v} (0 + n + 2) 0).hom := by
  apply (cancel_mono (horn (0 + n + 2) 0).ι).1
  rw [Category.assoc, Category.assoc, uliftHornIso_ι,
    ← Functor.map_comp_assoc, firstOuterHornInitialEdge_ι, firstOuterHornInitialEdge_ι]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The literal lift of a cocartesian edge is cocartesian, using
fully faithful transport of the prescribed outer horn and its marked edge. -/
theorem isCocartesianEdge_ulift {X Y : SSet.{u}} (p : X ⟶ Y) (e : (Δ[1] : SSet.{u}) ⟶ X)
    (he : IsCocartesianEdge p e) :
    IsCocartesianEdge (L.{u,v}.map p) ((uliftStdIso.{u,v} ⦋1⦌).inv ≫ L.map e) := by
  apply (isCocartesianEdge_iff_hasLift_firstOuterHorn _ _).2
  intro n d c sq hed
  let m := 0 + n + 2
  let A := uliftHornIso.{u,v} m 0
  let B := uliftStdIso.{u,v} ⦋m⦌
  let C := uliftStdIso.{u,v} ⦋1⦌
  let ff := fullyFaithfulSSetULift.{u,v}
  let d₀ := ff.preimage (A.hom ≫ d)
  let c₀ := ff.preimage (B.hom ≫ c)
  have hs : d₀ ≫ p = (horn m 0).ι ≫ c₀ := by
    apply ff.map_injective
    rw [Functor.map_comp, Functor.map_comp, ff.map_preimage, ff.map_preimage,
      Category.assoc, sq.w, ← Category.assoc, uliftHornIso_ι, Category.assoc]
  have hd : firstOuterHornInitialEdge n ≫ d₀ = e := by
    apply ff.map_injective
    rw [Functor.map_comp, ff.map_preimage, ← Category.assoc, ← uliftFirstOuterHornInitialEdge,
      Category.assoc, hed]
    exact C.hom_inv_id_assoc _
  obtain ⟨k⟩ := ((isCocartesianEdge_iff_hasLift_firstOuterHorn p e).1 he n ⟨hs⟩ hd).exists_lift
  refine CommSq.HasLift.mk' ⟨B.inv ≫ L.map k.l, ?_, ?_⟩
  · apply (cancel_epi A.hom).1
    rw [← Category.assoc, uliftHornIso_ι, Category.assoc, B.hom_inv_id_assoc,
      ← Functor.map_comp, k.fac_left, ff.map_preimage]
  · rw [Category.assoc, ← Functor.map_comp, k.fac_right, ff.map_preimage, B.inv_hom_id_assoc]

end
end HigherToposTheory
