module

public import HigherToposTheory.Chapter6.GrothendieckTopologies
public import HigherToposTheory.Chapter6.UniversalColimits
public import LeanFormalizations.Quasicategories.IteratedOvercategory

import all HigherToposTheory.Chapter6.SpacesDescent.OriginalEdgeRestrictions
import all HigherToposTheory.Chapter6.SpacesDescent.StrictTriangleSourceRestriction

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

set_option quotPrecheck false
set_option hygiene false
set_option backward.isDefEq.respectTransparency false

theorem targetPoint_eq_of_overEdgeVertex {X : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X)
    (p : (Δ[0] : SSet.{u}) ⟶ X) (c : (leftJoinExtensions p) _⦋0⦌)
    (hc : overcategoryConeDiagram p c = (simplicialJoinStdIso 0 0).hom ≫ e) :
    p = edgeEndpointPoint e 1 := by
  have hδ : stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) =
      stdSimplex.δ (0 : Fin 2) := by
    congr 1
    ext i
    fin_cases i
    rfl
  rw [← simplicialJoinInr_overcategoryConeDiagram p c, hc, ← Category.assoc, edgeEndpointPoint_one]
  exact congrArg (· ≫ e)
    ((LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr.{u} 0 0).trans hδ)

private theorem exists_overEdge_lift_fromPoint {T X : SSet.{u}}
    (e : (Δ[1] : SSet.{u}) ⟶ X) (p : (Δ[0] : SSet.{u}) ⟶ X)
    (h₁ : p = edgeEndpointPoint e 1)
    (q : (Δ[0] : SSet.{u}) ⟶ leftJoinExtensions p)
    (hq : overcategoryConeDiagram p (SSet.yonedaEquiv q) = (simplicialJoinStdIso 0 0).hom ≫ e)
    (d : T ⟶ leftJoinExtensions q) :
    ∃ k : T ⟶ simplicialOvercategory e,
      k ≫ overEdgeToTarget e ≫ (simplicialOvercategoryIsoShared (edgeEndpointPoint e 1)).hom =
        d ≫ leftJoinExtensionsProjection q ≫ eqToHom (congrArg leftJoinExtensions h₁) ∧
      ∃ h₀ : q ≫ leftJoinExtensionsProjection p = edgeEndpointPoint e 0,
        k ≫ overEdgeToSource e ≫ (simplicialOvercategoryIsoShared (edgeEndpointPoint e 0)).hom =
          d ≫ leftJoinExtensionsPostcomp q (leftJoinExtensionsProjection p) ≫
            eqToHom (congrArg leftJoinExtensions h₀) := by
  subst p
  obtain ⟨k, ht, h₀, hs⟩ := exists_overEdge_lift_both_restrictions e q hq d
  refine ⟨k, ?_, h₀, ?_⟩
  · simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id, eqToHom_refl] using
      congrArg (· ≫ (simplicialOvercategoryIsoShared (edgeEndpointPoint e 1)).hom) ht
  · simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using
      congrArg (· ≫ (simplicialOvercategoryIsoShared (edgeEndpointPoint e 0)).hom) hs

/-- The same strict triangle gives a coherent diagram over the given edge
with the actual two comparisons as restrictions. -/
theorem strictTriangle_overEdge {D : Type u} [Category.{u} D] [SimplicialCategory D] {x y : D}
    (F : EnrichedOver.Fibers SSet.{u} x) (G : EnrichedOver.Fibers SSet.{u} y) (f : x ⟶ y)
    (e : (Δ[1] : SSet.{u}) ⟶ SimplicialNerve D)
    (h₁ : EnrichedOver.nervePoint.{u,u} y = edgeEndpointPoint e 1) :
    letI := F.enrichment
    letI := G.enrichment
    let p := EnrichedOver.nervePoint.{u,u} y
    let q := EnrichedOver.nervePoint.{u,u} (Over.mk f) ≫ G.nerveComparison
    (overcategoryConeDiagram p (SSet.yonedaEquiv q) = (simplicialJoinStdIso 0 0).hom ≫ e) →
    ∃ k : SimplicialNerve (Over x) ⟶ simplicialOvercategory e,
      k ≫ overEdgeToTarget e ≫ (simplicialOvercategoryIsoShared (edgeEndpointPoint e 1)).hom =
        SimplicialNerve.map (strictPostcompose F G f) ≫ G.nerveComparison ≫
          eqToHom (congrArg leftJoinExtensions h₁) ∧
      ∃ h₀ : EnrichedOver.nervePoint.{u,u} x = edgeEndpointPoint e 0,
        k ≫ overEdgeToSource e ≫ (simplicialOvercategoryIsoShared (edgeEndpointPoint e 0)).hom =
          F.nerveComparison ≫ eqToHom (congrArg leftJoinExtensions h₀) := by
  let := F.enrichment
  let := G.enrichment
  let q := EnrichedOver.nervePoint.{u,u} (Over.mk f) ≫ G.nerveComparison
  let d := strictIteratedNerveComparison F G f
  let h := G.nerveComparison_point_projection (Over.mk f)
  dsimp only
  intro hq
  obtain ⟨k, ht, hx, hs⟩ := exists_overEdge_lift_fromPoint e (EnrichedOver.nervePoint y) h₁ q hq d
  refine ⟨k, ht.trans ?_, h.symm.trans hx, hs.trans ?_⟩
  · rw [← Category.assoc d, strictIteratedNerveComparison_projection, Category.assoc]
  · have hs' := congrArg (· ≫ eqToHom (congrArg leftJoinExtensions (h.symm.trans hx)))
      (strictIteratedNerveComparison_source F G f)
    simp only [Category.assoc, eqToHom_trans] at hs'
    exact hs'

local notation "P" => (Δ[0] : SSet.{u})

private theorem leftJoinExtensions_cast_projection {T D : SSet.{u}} {p q : T ⟶ D} (h : p = q) :
    eqToHom (congrArg leftJoinExtensions h) ≫ leftJoinExtensionsProjection q =
      leftJoinExtensionsProjection p := by
  subst q
  simp

private theorem leftJoinExtensions_postcomp_transport {T C D E : SSet.{u}}
    (v : T ⟶ C) (f : C ⟶ D) (g : D ⟶ E) {w : T ⟶ D} {r : T ⟶ E}
    (hw : v ≫ f = w) (hr : w ≫ g = r) :
    leftJoinExtensionsPostcomp v f ≫ eqToHom (congrArg leftJoinExtensions hw) ≫
      leftJoinExtensionsPostcomp w g ≫ eqToHom (congrArg leftJoinExtensions hr) =
    leftJoinExtensionsPostcomp v (f ≫ g) ≫ eqToHom (congrArg leftJoinExtensions
      ((Category.assoc v f g).symm.trans ((congrArg (· ≫ g) hw).trans hr))) := by
  subst w
  subst r
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  let H := leftJoinExtensionsArrow T ⋙ Arrow.leftFunc
  let m : Under.mk v ⟶ Under.mk (v ≫ f) := Under.homMk f rfl
  let n : Under.mk (v ≫ f) ⟶ Under.mk ((v ≫ f) ≫ g) := Under.homMk g rfl
  let k : Under.mk v ⟶ Under.mk ((v ≫ f) ≫ g) := Under.homMk (f ≫ g) rfl
  change H.map m ≫ H.map n = H.map k
  rw [← H.map_comp]
  apply congrArg H.map
  apply Under.UnderMorphism.ext
  rfl

/-- A vertex of the thin right comma determines a chart over its actual edge.
Both endpoint restrictions are induced by the given projections. -/
public theorem exists_coneMap_of_thinCommaVertex {C D : SSet.{u}} (F : C ⟶ D) (p : P ⟶ D)
    (z : (pullback (leftJoinExtensionsProjection p) F) _⦋0⦌) :
    let X := pullback (leftJoinExtensionsProjection p) F
    let r := pullback.fst (leftJoinExtensionsProjection p) F
    let s := pullback.snd (leftJoinExtensionsProjection p) F
    let v : P ⟶ X := SSet.const z
    let e := (simplicialJoinStdIso 0 0).inv ≫ overcategoryConeDiagram p (r.app (op ⦋0⦌) z)
    ∃ (k : leftJoinExtensions v ⟶ simplicialOvercategory e) (h₁ : p = edgeEndpointPoint e 1)
        (h₀ : v ≫ s ≫ F = edgeEndpointPoint e 0),
      k ≫ overEdgeToTarget e ≫ (simplicialOvercategoryIsoShared (edgeEndpointPoint e 1)).hom =
        leftJoinExtensionsProjection v ≫ r ≫ eqToHom (congrArg leftJoinExtensions h₁) ∧
      k ≫ overEdgeToSource e ≫ (simplicialOvercategoryIsoShared (edgeEndpointPoint e 0)).hom =
        leftJoinExtensionsPostcomp v (s ≫ F) ≫ eqToHom (congrArg leftJoinExtensions h₀) := by
  intro X r s v e
  let w : P ⟶ leftJoinExtensions p := SSet.const (r.app (op ⦋0⦌) z)
  have hw : v ≫ r = w := SSet.const_comp z r
  let d := leftJoinExtensionsPostcomp v r ≫ eqToHom (congrArg leftJoinExtensions hw)
  have he : overcategoryConeDiagram p (SSet.yonedaEquiv w) = (simplicialJoinStdIso 0 0).hom ≫ e := by
    rw [SSet.yonedaEquiv_const]
    exact (Iso.hom_inv_id_assoc _ _).symm
  let h₁ := targetPoint_eq_of_overEdgeVertex e p _ he
  obtain ⟨k, ht, h₀, hs⟩ := exists_overEdge_lift_fromPoint e p h₁ w he d
  have hF : r ≫ leftJoinExtensionsProjection p = s ≫ F := pullback.condition
  have h₀' : v ≫ s ≫ F = edgeEndpointPoint e 0 := by
    rw [← hF, ← Category.assoc, hw]
    exact h₀
  refine ⟨k, h₁, h₀', ht.trans ?_, hs.trans ?_⟩
  · have hd : d ≫ leftJoinExtensionsProjection w = leftJoinExtensionsProjection v ≫ r := by
      dsimp only [d]
      rw [Category.assoc, leftJoinExtensions_cast_projection hw, leftJoinExtensionsPostcomp_projection]
    rw [← Category.assoc, hd, Category.assoc]
  · dsimp only [d]
    rw [Category.assoc, leftJoinExtensions_postcomp_transport v r _ hw h₀]
    have hc {f g : X ⟶ D} (h : f = g)
        (hf : v ≫ f = edgeEndpointPoint e 0) (hg : v ≫ g = edgeEndpointPoint e 0) :
        leftJoinExtensionsPostcomp v f ≫ eqToHom (congrArg leftJoinExtensions hf) =
          leftJoinExtensionsPostcomp v g ≫ eqToHom (congrArg leftJoinExtensions hg) := by
      subst g
      rfl
    exact hc hF ((Category.assoc v r (leftJoinExtensionsProjection p)).symm.trans
      ((congrArg (· ≫ leftJoinExtensionsProjection p) hw).trans h₀)) h₀'

end
end HigherToposTheory
