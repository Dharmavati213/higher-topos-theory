module

public import HigherToposTheory.Chapter3.MarkedCoherentStraightening
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
import all HigherToposTheory.Chapter3.MarkedCoherentStraightening
import HigherToposTheory.Chapter2.CoherentStraighteningSourceChange
import HigherToposTheory.Chapter3.MarkedLimits
import Mathlib.CategoryTheory.Comma.Over.Pullback
import Mathlib.CategoryTheory.Limits.Over

/-!
# Formal properties of marked straightening

HTT Proposition 3.2.1.4 (April 9, 2017, printed p. 171,
[PDF p. 189](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=189)).
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap homMap_comp vertex vertex_map)
open scoped Simplicial CategoryTheory.Prod

universe u w v

namespace HigherToposTheory

noncomputable section

variable {S : SSet.{u}} {B : SmallSimplicialCategory.{u}}

set_option backward.isDefEq.respectTransparency false in
private def markedStraighteningLift (φ : coherentRealization.obj S ⟶ B)
    (P : MarkedSSetOver S) (G : MarkedSimplicialPresheafDiagram B)
    (a : ((coherentMarkedStraighteningFunctor φ).obj P).diagram ⟶ G.diagram)
    (h : ∀ ⦃f : (Δ[1] : SSet.{u}) ⟶ P.left.obj⦄, f ∈ P.left.marked →
      straighteningJoinedEdge P.hom.hom φ f ≫
        SimplicialPresheafDiagram.component a (straighteningEdgeLabel P.hom.hom φ f) ∈
      G.marked (straighteningEdgeLabel P.hom.hom φ f)) :
    (coherentMarkedStraighteningFunctor φ).obj P ⟶ G :=
  ⟨a, fun x _ he ↦ straighteningTranslatedEdges_le _ _ _
    (fun x ↦ {e | e ≫ SimplicialPresheafDiagram.component a x ∈ G.marked x}) (fun _ hf ↦ h hf)
    (fun {x y} g {e} ha ↦ by
      change (coherentStraighteningPresheaf P.hom.hom φ).translateSimplex g e ≫
        a.mapValue x ∈ G.marked x
      rw [SimplicialPresheaf.translateSimplex_mapValue]
      exact G.action_mem g ha) x he⟩

private theorem degenerateJoinedEdge_map_mem (φ : coherentRealization.obj S ⟶ B)
    (P : MarkedSSetOver S) (G : MarkedSimplicialPresheafDiagram B)
    (a : ((coherentMarkedStraighteningFunctor φ).obj P).diagram ⟶ G.diagram)
    (v : P.left.obj _⦋0⦌) :
    straighteningJoinedEdge P.hom.hom φ (SSet.const v) ≫
      SimplicialPresheafDiagram.component a (straighteningEdgeLabel P.hom.hom φ (SSet.const v)) ∈
      G.marked (straighteningEdgeLabel P.hom.hom φ (SSet.const v)) := by
  let s : (Δ[0] : SSet.{u}) ⟶ P.left.obj := SSet.yonedaEquiv.symm v
  have hs : SSet.const v = stdSimplex.σ (0 : Fin 1) ≫ s := by
    rw [show s = SSet.const v from SSet.yonedaEquiv_symm_zero v, SSet.comp_const]
  rw [hs, straighteningJoinedEdge_degenerate]
  let x := straighteningEdgeLabel P.hom.hom φ (stdSimplex.σ 0 ≫ s)
  let z : (Δ[0] : SSet.{u}) ⟶ G.diagram.presheaf.value x :=
    straighteningJoinedVertex P.hom.hom φ s ≫
      eqToHom (congrArg (coherentStraighteningPresheaf P.hom.hom φ).value
        (straighteningEdgeLabel_degenerate P.hom.hom φ s).symm) ≫
      SimplicialPresheafDiagram.component a x
  change ((stdSimplex.σ (0 : Fin 1) ≫ straighteningJoinedVertex P.hom.hom φ s ≫
    eqToHom (congrArg (coherentStraighteningPresheaf P.hom.hom φ).value
      (straighteningEdgeLabel_degenerate P.hom.hom φ s).symm)) ≫
    SimplicialPresheafDiagram.component a x) ∈ G.marked x
  have hdeg : stdSimplex.σ (0 : Fin 1) ≫ z ∈ G.marked x := by
    have hz : z = SSet.const (SSet.yonedaEquiv z) :=
      (SSet.yonedaEquiv.symm_apply_apply z).symm.trans (SSet.yonedaEquiv_symm_zero _)
    rw [hz, SSet.comp_const]
    exact G.const_mem _ _
  refine (congrArg (· ∈ G.marked x) ((Category.assoc (stdSimplex.σ (0 : Fin 1)) _ _).trans
    (congrArg (stdSimplex.σ (0 : Fin 1) ≫ ·)
      (Category.assoc (straighteningJoinedVertex P.hom.hom φ s) _ _)))).mpr hdeg

private theorem marked_transport {F : SimplicialPresheafDiagram B} {G : MarkedSimplicialPresheafDiagram B}
    (a : F ⟶ G.diagram) {x y : B} (h : y = x) {e : (Δ[1] : SSet.{u}) ⟶ F.presheaf.value y}
    (he : (e ≫ eqToHom (congrArg F.presheaf.value h)) ≫ SimplicialPresheafDiagram.component a x ∈
      G.marked x) : e ≫ SimplicialPresheafDiagram.component a y ∈ G.marked y := by
  subst x
  simpa only [eqToHom_refl, Category.comp_id] using he

set_option backward.isDefEq.respectTransparency false in
/-- HTT Proposition 3.2.1.4(1). Marked straightening preserves colimits. -/
instance coherentMarkedStraightening_preservesColimitsOfSize (φ : coherentRealization.obj S ⟶ B) :
    PreservesColimitsOfSize.{v, w} (coherentMarkedStraighteningFunctor φ) where
  preservesColimitsOfShape {J} _ :=
    { preservesColimit := fun {F} ↦
        { preserves := fun {c} hc ↦ ⟨by
            let M := coherentMarkedStraighteningFunctor φ
            let U := MarkedSimplicialPresheafDiagram.forget (B := B)
            let V := Over.post (X := MarkedSSet.sharp.obj S) MarkedSSet.forget
            letI : PreservesColimitsOfSize.{v, w} V :=
              (Over.postAdjunctionLeft (X := MarkedSSet.sharp.obj S)
                MarkedSSet.sharpAdjunction).leftAdjoint_preservesColimits
            letI : PreservesColimitsOfSize.{v, w} (coherentStraighteningFunctor φ) :=
              (coherentStraighteningAdjunction φ).leftAdjoint_preservesColimits
            have hU : IsColimit (U.mapCocone (M.mapCocone c)) := by
              change IsColimit ((M ⋙ U).mapCocone c)
              rw [coherentMarkedStraighteningFunctor_forget]
              exact isColimitOfPreserves _ hc
            let desc (d : Cocone (F ⋙ M)) : (M.mapCocone c).pt ⟶ d.pt := by
              let a := hU.desc (U.mapCocone d)
              refine markedStraighteningLift φ c.pt d.pt a ?_
              intro f hf
              obtain (⟨j, e, he, rfl⟩ | ⟨v, rfl⟩) :=
                (MarkedSSet.mem_marked_iff_of_isColimit _
                  (isColimitOfPreserves (Over.forget _) hc) f).mp hf
              · let m : Over.mk (F.obj j).hom.hom ⟶ Over.mk c.pt.hom.hom :=
                  Over.homMk (c.ι.app j).left.hom (congrArg MarkedSSet.Hom.hom (Over.w (c.ι.app j)))
                let x := straighteningEdgeLabel (F.obj j).hom.hom φ e
                have he' := (d.ι.app j).map_mem x (straighteningJoinedEdge_mem _ _ _ he)
                have hfac := congrArg (fun k ↦ SimplicialPresheafDiagram.component k x)
                  (hU.fac (U.mapCocone d) j)
                change SimplicialPresheafDiagram.component (((coherentStraighteningFunctor φ).map m) ≫ a) x =
                  SimplicialPresheafDiagram.component (d.ι.app j).hom x at hfac
                rw [SimplicialPresheafDiagram.component_comp] at hfac
                rw [← hfac, ← Category.assoc, straighteningJoinedEdge_naturality φ m e] at he'
                exact marked_transport a (straighteningEdgeLabel_map φ m e) he'
              · exact degenerateJoinedEdge_map_mem φ c.pt d.pt a v
            refine {
              desc := desc
              fac := fun d j ↦ MarkedSimplicialPresheafDiagram.Hom.ext (hU.fac (U.mapCocone d) j)
              uniq := fun d m hm ↦ MarkedSimplicialPresheafDiagram.Hom.ext
                (hU.uniq (U.mapCocone d) (U.map m) fun j ↦ congrArg (U.map ·) (hm j)) }⟩ } }

section SourceChange

variable {T X : SSet.{u}} (p : T ⟶ S) (φ : coherentRealization.obj S ⟶ B) (r : X ⟶ T)

set_option backward.isDefEq.respectTransparency false in
private theorem sourceChangeLabel (f : (Δ[1] : SSet.{u}) ⟶ X) :
    straighteningEdgeLabel r (coherentRealization.map p ≫ φ) f =
      straighteningEdgeLabel (r ≫ p) φ f := by
  let z := SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ f)
  change straighteningLabel r (coherentRealization.map p ≫ φ) z = straighteningLabel (r ≫ p) φ z
  rw [straighteningLabel_eq, straighteningLabel_eq]
  exact congrArg φ.obj (vertex_map coherentRealization coherentRealizationObjectsIso p
    (r.app (op ⦋0⦌) z))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
private theorem sourceChangeJoinedEdge (f : (Δ[1] : SSet.{u}) ⟶ X) :
    straighteningJoinedEdge (r ≫ p) φ f ≫ SimplicialPresheafDiagram.component
      ((coherentStraighteningSourceChange p φ).hom.app (Over.mk r))
      (straighteningEdgeLabel (r ≫ p) φ f) =
    straighteningJoinedEdge r (coherentRealization.map p ≫ φ) f ≫ eqToHom (congrArg
      (coherentStraighteningPresheaf r (coherentRealization.map p ≫ φ)).value
        (sourceChangeLabel p φ r f)) := by
  let e := coherentRelativeConeSourceChange p φ r
  let d := straighteningEdgeLabel (r ≫ p) φ f
  let d' := straighteningEdgeLabel r (coherentRealization.map p ≫ φ) f
  let i := coherentRelativeConeBase r (coherentRealization.map p ≫ φ)
  have hcomp : straighteningJoinedSimplex (r ≫ p) φ f ≫ e.hom =
      straighteningJoinedSimplex r (coherentRealization.map p ≫ φ) f := by
    unfold straighteningJoinedSimplex
    rw [Category.assoc, coherentRelativeConeSourceChange_inl]
  have hbase : e.hom.obj ((coherentRelativeConeBase (r ≫ p) φ).obj d) = i.obj d :=
    congrArg (fun k ↦ k.obj d) (coherentRelativeConeSourceChange_base p φ r)
  have htarget := coherentRelativeConeSourceChange_apex p φ r
  have hsource' : (straighteningJoinedSimplex r (coherentRealization.map p ≫ φ) f).obj
      (coherentTriangleVertex 0) = i.obj d' := straighteningJoinedEdge_obj_source _ _ _
  have hsource := hsource'.trans (congrArg i.obj (sourceChangeLabel p φ r f))
  have htarget' := straighteningJoinedEdge_obj_target r (coherentRealization.map p ≫ φ) f
  rw [straighteningJoinedEdge_eq, coherentStraighteningSourceChange_hom_component, Category.assoc]
  change coherentTriangleHomEdge ≫ (_ ≫ homMap e.hom hbase htarget) = _
  rw [homMap_comp hcomp (straighteningJoinedEdge_obj_source _ _ _) (straighteningJoinedEdge_obj_target _ _ _)
    hbase htarget hsource htarget', straighteningJoinedEdge_eq]
  simp only [homMap, Category.assoc, eqToHom_trans]

private theorem inverseComponent_of_image {F G : SimplicialPresheafDiagram B} (i : F ≅ G)
    {x y : B} (h : y = x) {a : (Δ[1] : SSet.{u}) ⟶ F.presheaf.value x}
    {b : (Δ[1] : SSet.{u}) ⟶ G.presheaf.value y}
    (hb : a ≫ SimplicialPresheafDiagram.component i.hom x =
      b ≫ eqToHom (congrArg G.presheaf.value h)) :
    b ≫ SimplicialPresheafDiagram.component i.inv y = a ≫ eqToHom (congrArg F.presheaf.value h.symm) := by
  subst y
  simp only [eqToHom_refl, Category.comp_id] at hb ⊢
  rw [← hb, Category.assoc, ← SimplicialPresheafDiagram.component_comp, Iso.hom_inv_id,
    SimplicialPresheafDiagram.component_id, Category.comp_id]

private theorem marked_cast {G : MarkedSimplicialPresheafDiagram B} {x y : B} (h : x = y)
    {e : (Δ[1] : SSet.{u}) ⟶ G.diagram.presheaf.value x} (he : e ∈ G.marked x) :
    e ≫ eqToHom (congrArg G.diagram.presheaf.value h) ∈ G.marked y := by
  subst y
  simpa only [eqToHom_refl, Category.comp_id] using he

set_option backward.isDefEq.respectTransparency false in
private def markedSourceChangeApp (P : MarkedSSetOver T) :
    (coherentMarkedStraighteningFunctor φ).obj ((Over.map (MarkedSSet.sharp.map p)).obj P) ≅
    (coherentMarkedStraighteningFunctor (coherentRealization.map p ≫ φ)).obj P := by
  let F := (coherentMarkedStraighteningFunctor φ).obj ((Over.map (MarkedSSet.sharp.map p)).obj P)
  let G := (coherentMarkedStraighteningFunctor (coherentRealization.map p ≫ φ)).obj P
  let Q : Over T := Over.mk P.hom.hom
  let i : F.diagram ≅ G.diagram := (coherentStraighteningSourceChange p φ).app Q
  let a : F ⟶ G := markedStraighteningLift φ ((Over.map (MarkedSSet.sharp.map p)).obj P) G i.hom (by
    intro f hf
    change straighteningJoinedEdge (P.hom.hom ≫ p) φ f ≫ SimplicialPresheafDiagram.component
      ((coherentStraighteningSourceChange p φ).hom.app Q) _ ∈ G.marked (straighteningEdgeLabel (P.hom.hom ≫ p) φ f)
    rw [sourceChangeJoinedEdge p φ P.hom.hom f]
    apply marked_cast (sourceChangeLabel p φ P.hom.hom f)
    exact straighteningJoinedEdge_mem _ _ _ hf)
  let b : G ⟶ F := markedStraighteningLift (coherentRealization.map p ≫ φ) P F i.inv (by
    intro f hf
    change straighteningJoinedEdge P.hom.hom (coherentRealization.map p ≫ φ) f ≫
      SimplicialPresheafDiagram.component i.inv _ ∈
      F.marked (straighteningEdgeLabel P.hom.hom (coherentRealization.map p ≫ φ) f)
    rw [inverseComponent_of_image i (sourceChangeLabel p φ P.hom.hom f)
      (sourceChangeJoinedEdge p φ P.hom.hom f)]
    apply marked_cast (sourceChangeLabel p φ P.hom.hom f).symm
    exact straighteningJoinedEdge_mem _ _ _ hf)
  exact ⟨a, b, MarkedSimplicialPresheafDiagram.Hom.ext i.hom_inv_id,
    MarkedSimplicialPresheafDiagram.Hom.ext i.inv_hom_id⟩

set_option backward.isDefEq.respectTransparency false in
/-- HTT Proposition 3.2.1.4(2). Marked straightening after postcomposition in the
marked slice is naturally isomorphic to straightening along the realized composite. -/
def coherentMarkedStraighteningSourceChange :
    Over.map (MarkedSSet.sharp.map p) ⋙ coherentMarkedStraighteningFunctor φ ≅
      coherentMarkedStraighteningFunctor (coherentRealization.map p ≫ φ) :=
  NatIso.ofComponents (markedSourceChangeApp p φ) (fun {P Q} f ↦ by
    apply MarkedSimplicialPresheafDiagram.Hom.ext
    exact (coherentStraighteningSourceChange p φ).hom.naturality
      ((Over.post (X := MarkedSSet.sharp.obj T) MarkedSSet.forget).map f))

end SourceChange

end

end HigherToposTheory
