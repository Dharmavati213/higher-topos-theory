module

public import HigherToposTheory.Chapter3.MarkedCoherentStraightening
public import HigherToposTheory.Chapter3.MarkedSliceAdjunctions
import all HigherToposTheory.Chapter3.MarkedCoherentStraightening

/-!
# Marked coherent unstraightening

[HTT Corollary 3.2.1.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=190)
asserts that marked straightening has a right adjoint. We give it the same
underlying simplicial set over the base as ordinary coherent unstraightening.
An edge is marked when the ordinary counit takes its joined edge to a marked
edge. The enriched action preserves marks, so the counit then preserves all
their translates, which are exactly the markings in marked straightening.
-/

open CategoryTheory SSet
open scoped Simplicial

public section

universe u

noncomputable section

namespace HigherToposTheory

variable {S : SSet.{u}} {B : SmallSimplicialCategory.{u}}
  (φ : coherentRealization.obj S ⟶ B)

/-- Evaluate the joined edge of an unstraightened edge by the ordinary counit. -/
@[expose] def coherentUnstraighteningJoinedEdge (F : SimplicialPresheafDiagram B)
    (e : (Δ[1] : SSet.{u}) ⟶ ((coherentUnstraighteningFunctor φ).obj F).left) :
    (Δ[1] : SSet.{u}) ⟶ F.presheaf.value
      (straighteningEdgeLabel ((coherentUnstraighteningFunctor φ).obj F).hom φ e) :=
  straighteningJoinedEdge _ φ e ≫
    SimplicialPresheafDiagram.component ((coherentStraighteningAdjunction φ).counit.app F) _

private theorem degenerate_unstraighteningJoinedEdge_mem
    (F : MarkedSimplicialPresheafDiagram B)
    (v : (Δ[0] : SSet.{u}) ⟶ ((coherentUnstraighteningFunctor φ).obj F.diagram).left) :
    let p := ((coherentUnstraighteningFunctor φ).obj F.diagram).hom
    let e := stdSimplex.σ (0 : Fin 1) ≫ v
    coherentUnstraighteningJoinedEdge φ F.diagram e ∈ F.marked (straighteningEdgeLabel p φ e) := by
  intro p e
  let label := straighteningEdgeLabel p φ e
  let c : (coherentStraighteningPresheaf p φ).value label ⟶ F.diagram.presheaf.value label :=
    SimplicialPresheafDiagram.component ((coherentStraighteningAdjunction φ).counit.app F.diagram) label
  let j := straighteningJoinedVertex p φ v ≫ eqToHom
    (congrArg (coherentStraighteningPresheaf p φ).value (straighteningEdgeLabel_degenerate p φ v).symm)
  have h := congrArg (· ≫ c) (straighteningJoinedEdge_degenerate p φ v)
  let g : (Δ[0] : SSet.{u}) ⟶ F.diagram.presheaf.value label := j ≫ c
  have h' : coherentUnstraighteningJoinedEdge φ F.diagram e = stdSimplex.σ 0 ≫ g :=
    h.trans ((congrArg (· ≫ c) (Category.assoc (stdSimplex.σ 0) _ _).symm).trans
      (Category.assoc (stdSimplex.σ 0) j c))
  have hm : stdSimplex.σ 0 ≫ g ∈ F.marked label := (F.value label).comp_vertex_mem _ _
  exact (congrArg (· ∈ F.marked label) h').mpr hm

set_option backward.isDefEq.respectTransparency false in
/-- Give ordinary coherent unstraightening the marking determined by the joined edges
under its ordinary counit. -/
@[expose] def coherentMarkedUnstraightening (F : MarkedSimplicialPresheafDiagram B) : MarkedSSetOver S :=
  let P := (coherentUnstraighteningFunctor φ).obj F.diagram
  MarkedSSetOver.mk
    { obj := P.left
      marked := {e | coherentUnstraighteningJoinedEdge φ F.diagram e ∈
        F.marked (straighteningEdgeLabel P.hom φ e)}
      const_mem x := by
        let v : (Δ[0] : SSet.{u}) ⟶ P.left := SSet.yonedaEquiv.symm x
        have h : stdSimplex.σ 0 ≫ v = (SSet.const x : (Δ[1] : SSet.{u}) ⟶ P.left) := by
          simp only [v, SSet.yonedaEquiv_symm_zero, SSet.comp_const]
        change coherentUnstraighteningJoinedEdge φ F.diagram (SSet.const x) ∈
          F.marked (straighteningEdgeLabel P.hom φ (SSet.const x))
        rw [← h]
        exact degenerate_unstraighteningJoinedEdge_mem φ F v }
    P.hom

/-- The marked unstraightening has the original simplicial set and structure map over the base. -/
@[simp] theorem coherentMarkedUnstraightening_forget (F : MarkedSimplicialPresheafDiagram B) :
    (MarkedSSet.forgetOver S).obj (coherentMarkedUnstraightening φ F) =
      (coherentUnstraighteningFunctor φ).obj F.diagram :=
  rfl

/-- The mark is tested at the original source label by the ordinary counit. -/
theorem mem_coherentMarkedUnstraightening_iff (F : MarkedSimplicialPresheafDiagram B)
    (e : (Δ[1] : SSet.{u}) ⟶ ((coherentUnstraighteningFunctor φ).obj F.diagram).left) :
    e ∈ (coherentMarkedUnstraightening φ F).left.marked ↔
      coherentUnstraighteningJoinedEdge φ F.diagram e ∈
        F.marked (straighteningEdgeLabel ((coherentUnstraighteningFunctor φ).obj F.diagram).hom φ e) :=
  Iff.rfl

private theorem cast_edge_comp_mem_iff (F : MarkedSimplicialPresheafDiagram B)
    {D : SimplicialPresheafDiagram B} (a : D ⟶ F.diagram) {x y : B} (h : x = y)
    (e : (Δ[1] : SSet.{u}) ⟶ D.presheaf.value x) :
    (e ≫ eqToHom (congrArg D.presheaf.value h)) ≫ SimplicialPresheafDiagram.component a y ∈
        F.marked y ↔
      e ≫ SimplicialPresheafDiagram.component a x ∈ F.marked x := by
  subst y
  simp

set_option backward.isDefEq.respectTransparency false in
private theorem joinedEdge_comp_mem_iff {P Q : Over S} (F : MarkedSimplicialPresheafDiagram B)
    (m : P ⟶ Q) (a : (coherentStraighteningFunctor φ).obj Q ⟶ F.diagram)
    (e : (Δ[1] : SSet.{u}) ⟶ P.left) :
    straighteningJoinedEdge P.hom φ e ≫
        SimplicialPresheafDiagram.component ((coherentStraighteningFunctor φ).map m ≫ a)
          (straighteningEdgeLabel P.hom φ e) ∈ F.marked (straighteningEdgeLabel P.hom φ e) ↔
      straighteningJoinedEdge Q.hom φ (e ≫ m.left) ≫
        SimplicialPresheafDiagram.component a (straighteningEdgeLabel Q.hom φ (e ≫ m.left)) ∈
          F.marked (straighteningEdgeLabel Q.hom φ (e ≫ m.left)) := by
  let m' : Over.mk P.hom ⟶ Over.mk Q.hom := Over.homMk m.left (Over.w m)
  rw [SimplicialPresheafDiagram.component_comp, ← Category.assoc]
  change (straighteningJoinedEdge P.hom φ e ≫
      SimplicialPresheafDiagram.component ((coherentStraighteningFunctor φ).map m') _) ≫
        SimplicialPresheafDiagram.component a _ ∈ _ ↔ _
  rw [straighteningJoinedEdge_naturality φ m' e]
  exact cast_edge_comp_mem_iff F a (straighteningEdgeLabel_map φ m' e) _

set_option backward.isDefEq.respectTransparency false in
/-- The map of marked unstraightenings is the ordinary unstraightening map. -/
@[expose] def coherentMarkedUnstraighteningMap {F G : MarkedSimplicialPresheafDiagram B}
    (a : F ⟶ G) :
    coherentMarkedUnstraightening φ F ⟶ coherentMarkedUnstraightening φ G :=
  let m := (coherentUnstraighteningFunctor φ).map a.hom
  Over.homMk
    { hom := m.left
      map_mem := by
        intro e he
        apply (mem_coherentMarkedUnstraightening_iff φ G _).2
        unfold coherentUnstraighteningJoinedEdge
        rw [← joinedEdge_comp_mem_iff φ G m ((coherentStraighteningAdjunction φ).counit.app G.diagram) e]
        have hn := (coherentStraighteningAdjunction φ).counit.naturality a.hom
        change (coherentStraighteningFunctor φ).map m ≫
          (coherentStraighteningAdjunction φ).counit.app G.diagram =
            (coherentStraighteningAdjunction φ).counit.app F.diagram ≫ a.hom at hn
        rw [hn, SimplicialPresheafDiagram.component_comp, ← Category.assoc]
        exact a.map_mem _ ((mem_coherentMarkedUnstraightening_iff φ F e).1 he) }
    (MarkedSSet.hom_ext (Over.w m))

set_option backward.isDefEq.respectTransparency false in
/-- The marked right adjoint acts by the original unstraightening map on each transformation. -/
@[expose] def coherentMarkedUnstraighteningFunctor :
    MarkedSimplicialPresheafDiagram B ⥤ MarkedSSetOver S where
  obj := coherentMarkedUnstraightening φ
  map a := coherentMarkedUnstraighteningMap φ a
  map_id F := by
    apply Over.OverMorphism.ext
    apply MarkedSSet.hom_ext
    exact congrArg Over.Hom.left ((coherentUnstraighteningFunctor φ).map_id F.diagram)
  map_comp a b := by
    apply Over.OverMorphism.ext
    apply MarkedSSet.hom_ext
    exact congrArg Over.Hom.left ((coherentUnstraighteningFunctor φ).map_comp a.hom b.hom)

set_option backward.isDefEq.respectTransparency false in
/-- Forgetting the right adjoint's markings recovers ordinary coherent unstraightening. -/
theorem coherentMarkedUnstraighteningFunctor_forget :
    coherentMarkedUnstraighteningFunctor φ ⋙ MarkedSSet.forgetOver S =
      MarkedSimplicialPresheafDiagram.forget ⋙ coherentUnstraighteningFunctor φ := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
  intro F G a
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

private theorem transpose_joinedEdge_mem_iff (M : MarkedSSetOver S)
    (F : MarkedSimplicialPresheafDiagram B)
    (m : (MarkedSSet.forgetOver S).obj M ⟶ (coherentUnstraighteningFunctor φ).obj F.diagram)
    (e : (Δ[1] : SSet.{u}) ⟶ M.left.obj) :
    straighteningJoinedEdge M.hom.hom φ e ≫
        SimplicialPresheafDiagram.component
          (((coherentStraighteningAdjunction φ).homEquiv _ F.diagram).symm m)
          (straighteningEdgeLabel M.hom.hom φ e) ∈ F.marked (straighteningEdgeLabel M.hom.hom φ e) ↔
      e ≫ m.left ∈ (coherentMarkedUnstraightening φ F).left.marked := by
  rw [Adjunction.homEquiv_counit, mem_coherentMarkedUnstraightening_iff,
    coherentUnstraighteningJoinedEdge]
  exact joinedEdge_comp_mem_iff φ F m _ e

set_option maxHeartbeats 650000 in
set_option backward.isDefEq.respectTransparency false in
/-- Marked straightening and unstraightening have the Hom equivalence obtained by restricting
the ordinary coherent straightening adjunction to marking-preserving maps. -/
def coherentMarkedStraighteningHomEquiv (M : MarkedSSetOver S)
    (F : MarkedSimplicialPresheafDiagram B) :
    ((coherentMarkedStraighteningFunctor φ).obj M ⟶ F) ≃
      (M ⟶ (coherentMarkedUnstraighteningFunctor φ).obj F) where
  toFun a := by
    let m := (coherentStraighteningAdjunction φ).homEquiv ((MarkedSSet.forgetOver S).obj M)
      F.diagram a.hom
    refine Over.homMk ⟨m.left, ?_⟩ (MarkedSSet.hom_ext (Over.w m))
    intro e he
    apply (transpose_joinedEdge_mem_iff φ M F m e).1
    dsimp only [m]
    rw [Equiv.symm_apply_apply]
    exact a.map_mem _ (straighteningJoinedEdge_mem M.left M.hom.hom φ he)
  invFun m := by
    let n := (MarkedSSet.forgetOver S).map m
    let a := ((coherentStraighteningAdjunction φ).homEquiv _ F.diagram).symm n
    refine ⟨a, ?_⟩
    intro x e he
    change e ∈ straighteningTranslatedEdges M.left M.hom.hom φ x at he
    obtain ⟨f, hf, g, rfl⟩ := he
    change (coherentStraighteningPresheaf M.hom.hom φ).translateSimplex g
      (straighteningJoinedEdge M.hom.hom φ f) ≫ SimplicialPresheafDiagram.component a x ∈ _
    rw [SimplicialPresheaf.translateSimplex_mapValue]
    exact F.action_mem g ((transpose_joinedEdge_mem_iff φ M F n f).2 (m.left.map_mem hf))
  left_inv a := by
    apply MarkedSimplicialPresheafDiagram.Hom.ext
    exact Equiv.symm_apply_apply
      ((coherentStraighteningAdjunction φ).homEquiv ((MarkedSSet.forgetOver S).obj M) F.diagram)
      a.hom
  right_inv m := by
    apply Over.OverMorphism.ext
    apply MarkedSSet.hom_ext
    exact congrArg Over.Hom.left
      (Equiv.apply_symm_apply ((coherentStraighteningAdjunction φ).homEquiv _ F.diagram)
        ((MarkedSSet.forgetOver S).map m))

set_option backward.isDefEq.respectTransparency false in
/-- HTT Corollary 3.2.1.5. Actual marked coherent straightening is left adjoint
to marked coherent unstraightening, including diagrams with arbitrary markings. -/
def coherentMarkedStraighteningAdjunction :
    coherentMarkedStraighteningFunctor φ ⊣ coherentMarkedUnstraighteningFunctor φ :=
  Adjunction.mkOfHomEquiv {
    homEquiv := coherentMarkedStraighteningHomEquiv φ
    homEquiv_naturality_left_symm := by
      intro M N F m n
      apply MarkedSimplicialPresheafDiagram.Hom.ext
      exact (coherentStraighteningAdjunction φ).homEquiv_naturality_left_symm
        ((MarkedSSet.forgetOver S).map m) ((MarkedSSet.forgetOver S).map n)
    homEquiv_naturality_right := by
      intro M F G a b
      apply Over.OverMorphism.ext
      apply MarkedSSet.hom_ext
      exact congrArg Over.Hom.left
        ((coherentStraighteningAdjunction φ).homEquiv_naturality_right
          (X := (MarkedSSet.forgetOver S).obj M) a.hom b.hom) }

set_option backward.isDefEq.respectTransparency false in
/-- Forgetting a marked transpose into unstraightening gives the original ordinary transpose. -/
theorem coherentMarkedStraighteningAdjunction_homEquiv_forget (M : MarkedSSetOver S)
    (F : MarkedSimplicialPresheafDiagram B) (a : (coherentMarkedStraighteningFunctor φ).obj M ⟶ F) :
    (MarkedSSet.forgetOver S).map ((coherentMarkedStraighteningAdjunction φ).homEquiv M F a) =
      (coherentStraighteningAdjunction φ).homEquiv ((MarkedSSet.forgetOver S).obj M) F.diagram a.hom := by
  rw [coherentMarkedStraighteningAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  exact Over.OverMorphism.ext rfl

set_option backward.isDefEq.respectTransparency false in
/-- The marked transpose out of straightening has the original ordinary enriched components. -/
theorem coherentMarkedStraighteningAdjunction_homEquiv_symm_hom (M : MarkedSSetOver S)
    (F : MarkedSimplicialPresheafDiagram B)
    (m : M ⟶ (coherentMarkedUnstraighteningFunctor φ).obj F) :
    (((coherentMarkedStraighteningAdjunction φ).homEquiv M F).symm m).hom =
      ((coherentStraighteningAdjunction φ).homEquiv ((MarkedSSet.forgetOver S).obj M) F.diagram).symm
        ((MarkedSSet.forgetOver S).map m) := by
  rw [coherentMarkedStraighteningAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  rfl

end HigherToposTheory
