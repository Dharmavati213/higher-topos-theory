module

import all HigherToposTheory.Chapter5.PresentableRepresentability.LocalRepresentingObject
import all HigherToposTheory.Chapter5.FactorizationSystems
import HigherToposTheory.Chapter5.FactorizationHelpers
import all HigherToposTheory.Chapter6.GrothendieckTopologies
import all HigherToposTheory.Chapter6.LeftExactLocalizations.TargetLimits
import LeanFormalizations.Quasicategories.RightFibrationTransportClass
import LeanFormalizations.Quasicategories.KanAndOneSidedFibrations
import LeanFormalizations.Quasicategories.EdgeTransport

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MorphismProperty Opposite SSet
open CartesianMonoidalCategory (fst lift lift_whiskerRight whiskerRight_fst_assoc)
open LeanFormalizations.Quasicategories LeanFormalizations.Quasicategories.KanHomotopyCategory
open HigherToposTheory.LocalEquivalences HigherToposTheory.InfinityGrothendieckTopology
open HigherToposTheory.ReflectiveTargetLimits
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.PresentableRepresentability

noncomputable section

private theorem initialEvaluation_rlp_of_reverseEdgeTransport {X Y : SSet.{u}} (p : X ⟶ Y)
    (hp : rightFibrations p) (f : Δ[1] ⟶ Y) (hf : IsIso (reverseEdgeTransport p hp f)) :
    (monomorphisms SSet.{u}).rlp (edgeSectionEvaluation p f 1) := by
  let : IsIso (reverseEdgeTransport p hp f) := hf
  let : IsIso (rightEdgeEvaluationClass p hp f 0) :=
    isIso_rightEdgeEvaluationClass_terminal p hp f
  have hi : IsIso (rightEdgeEvaluationClass p hp f 1) :=
    (isIso_comp_left_iff _ _).1 hf
  let A := rightEdgeSectionObj p hp f
  let B := rightVertexFiber p hp (stdSimplex.δ (1 : Fin 2) ≫ f)
  let r : A.obj ⟶ B.obj := edgeSectionEvaluation p f 1
  let : A.obj.KanComplex := A.isKan
  let : Fibration r := fibration_edgeSectionEvaluation_source_of_rightFibrations p hp f
  obtain ⟨s, ⟨H⟩, ⟨K⟩⟩ :=
    (isIso_classOf_iff_hasSimplicialHomotopyInverse (X := A) (Y := B) r).1 hi
  exact rlp_monomorphisms_of_fibration_of_homotopyInverse r s H K

set_option backward.isDefEq.respectTransparency false in
private theorem exists_overEdge_from_identity {C : SSet.{u}} [C.Quasicategory]
    {x : C _⦋0⦌} (f : (Δ[1] : SSet.{u}) ⟶ C) (hx : stdSimplex.δ 1 ≫ f = SSet.const x)
    (hf : IsIso (nativePrecomposition x f)) :
    ∃ a : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory (SSet.const x : Δ[0] ⟶ C),
      a ≫ simplicialOvercategoryProjection _ = f ∧
      stdSimplex.δ 1 ≫ a = SSet.const
        ((simplicialOvercategoryVertexEquiv (SSet.const x : Δ[0] ⟶ C)).symm
          ⟨SSet.const x, SSet.comp_const _ _⟩) := by
  let q : (Δ[0] : SSet.{u}) ⟶ C := SSet.const x
  let p := leftJoinExtensionsProjection q
  let w := (simplicialOvercategoryVertexEquiv q).symm ⟨SSet.const x, SSet.comp_const _ _⟩
  let i : (Δ[0] : SSet.{u}) ⟶ leftJoinExtensions q := SSet.const (pointOvercategoryIdentity x)
  have hi : i ≫ p = stdSimplex.δ 1 ≫ f := (pointOvercategoryIdentity_comp_projection x).trans hx.symm
  have hRLP : (monomorphisms SSet.{u}).rlp (edgeSectionEvaluation p f 1) :=
    initialEvaluation_rlp_of_reverseEdgeTransport p
      (rightFibrations_leftJoinExtensionsProjection _) f hf
  obtain ⟨s, _, hs, _, _, _⟩ := exists_coherentSection_of_rlp_monomorphisms hRLP
  let j := pullback.lift i (𝟙 (Δ[0] : SSet.{u})) (by rw [hi, Category.id_comp])
  let k := j ≫ s
  let b := (sectionSpaceHomEquiv p f Δ[0] k).val
  let v : (Δ[0] : SSet.{u}) ⟶ Δ[0] := SSet.const (stdSimplex.obj₀Equiv.symm 0)
  let a := lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from _) ≫ b
  have ha : a ≫ p = f := by
    change (_ ≫ b) ≫ p = f
    rw [Category.assoc, (sectionSpaceHomEquiv p f Δ[0] k).property]
    simp only [CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
  have ha₀ : stdSimplex.δ 1 ≫ a = i := by
    have h := edgeSectionEvaluation_fst_eq_family p f 1 k
    have hl : k ≫ edgeSectionEvaluation p f 1 ≫ pullback.fst p (stdSimplex.δ 1 ≫ f) = i := by
      dsimp only [k]
      rw [Category.assoc, reassoc_of% hs]
      exact pullback.lift_fst _ _ _
    have hr : lift v (𝟙 (Δ[0] : SSet.{u})) ≫ stdSimplex.δ (1 : Fin 2) ▷ Δ[0] =
        stdSimplex.δ (1 : Fin 2) ≫
          lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from _) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
          CartesianMonoidalCategory.lift_fst_assoc, Category.assoc, CartesianMonoidalCategory.lift_fst,
          Category.comp_id, show v = 𝟙 _ from stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hl, ← Category.assoc, hr, Category.assoc] at h
    exact h.symm
  let E := simplicialOvercategoryIsoShared q
  have hE : E.inv ≫ simplicialOvercategoryProjection q = p := by
    rw [← simplicialOvercategoryIsoShared_projection q, Iso.inv_hom_id_assoc]
  have hw : i ≫ E.inv = SSet.const w := by
    apply (simplicialOvercategoryHomEquiv q Δ[0]).injective
    apply Subtype.ext
    rw [← simplicialOvercategoryIsoShared_homEquiv, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      ← SSet.yonedaEquiv_symm_zero w, ← simplicialOvercategoryVertexEquiv_apply_val,
      show w = _ from rfl, Equiv.apply_symm_apply]
    let g := (simplicialJoinUnderRightAdjunction (Δ[0] : SSet.{u})).homEquiv Δ[0] (Under.mk q)
    have h := simplicialJoinUnderRight_homEquiv_app_right (g.symm i) (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0)
    change ((g (g.symm i)).app _ (stdSimplex.obj₀Equiv.symm 0)).right = _ at h
    rw [Equiv.apply_symm_apply] at h
    have hId : SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) =
        𝟙 (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hId, ← CategoryTheory.prod_id] at h
    have hmap : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (𝟙 ((Δ[0] : SSet.{u}), (Δ[0] : SSet.{u}))) = 𝟙 _ :=
      CategoryTheory.Functor.map_id _ _
    rw [hmap, Category.id_comp] at h
    have hiApp : i.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
        pointOvercategoryIdentity x := by
      have hc : ⦋0⦌.const ⦋0⦌ (0 : Fin 1) = 𝟙 ⦋0⦌ := by
        ext z
        fin_cases z
        rfl
      change (leftJoinExtensions q).map (⦋0⦌.const ⦋0⦌ (0 : Fin 1)).op
        (pointOvercategoryIdentity x) = pointOvercategoryIdentity x
      rw [hc, CategoryTheory.op_id]
      exact congrArg (fun k : (leftJoinExtensions q) _⦋0⦌ ⟶ (leftJoinExtensions q) _⦋0⦌ ↦
        k (pointOvercategoryIdentity x)) ((leftJoinExtensions q).map_id (op ⦋0⦌))
    exact h.symm.trans ((congrArg (fun z : (leftJoinExtensions q) _⦋0⦌ ↦ z.right) hiApp).trans
      (pointOvercategoryIdentity_right x))
  refine ⟨a ≫ E.inv, ?_, ?_⟩
  · rw [Category.assoc, hE, ha]
  · rw [← Category.assoc, ha₀]
    exact hw

private theorem isSplitMono_of_projected_triangle {C : SSet.{u}}
    {x y a b c : C _⦋0⦌} (e : C.Edge x y) (p : C.Edge a b)
    (r : C.Edge b c) (d : C.Edge a c) (he : p.edge = e.edge)
    (hd : d.edge = (SSet.Edge.id x).edge)
    (hr : HomotopyCategory.homMk p ≫ HomotopyCategory.homMk r = HomotopyCategory.homMk d) :
    IsSplitMono (HomotopyCategory.homMk e) := by
  have ha : a = x := by rw [← p.src_eq, he, e.src_eq]
  have hb : b = y := by rw [← p.tgt_eq, he, e.tgt_eq]
  have hc : c = x := by rw [← d.tgt_eq, hd, (SSet.Edge.id x).tgt_eq]
  subst a b c
  rw [SSet.Edge.ext he, SSet.Edge.ext hd, HomotopyCategory.homMk_id] at hr
  exact IsSplitMono.mk' ⟨HomotopyCategory.homMk r, hr⟩

set_option backward.isDefEq.respectTransparency false in
/-- Native locality makes the actual unit at the object invertible. -/
theorem isIso_unit_of_local {P C : SSet.{u}} [P.Quasicategory] [C.Quasicategory]
    {L : P ⟶ C} {G : C ⟶ P} (η : AdjunctionUnitTransformation L G)
    (hη : η.IsUnit) (hG : SimplicialMap.IsFullyFaithful G)
    (x : P _⦋0⦌) (hx : IsLocal {f | IsEquivalenceEdge (f ≫ L)} x) :
    IsIso (HomotopyCategory.homMk (η.component x)) := by
  apply unit_iso_of_split η hη hG x
  let e := η.component x
  let f := SSet.yonedaEquiv.symm e.edge
  have hf₀ : stdSimplex.δ 1 ≫ f = SSet.const x := by
    apply SSet.yonedaEquiv.injective
    rw [← δ_yonedaEquiv, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
    exact e.src_eq
  have hi : IsEquivalenceEdge (f ≫ L) := by
    have hm : (SSet.Edge.mk' (SSet.yonedaEquiv (f ≫ L))).edge = (e.map L).edge := by
      rw [SSet.Edge.mk'_edge, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rfl
    unfold IsEquivalenceEdge
    exact isIso_homMk_of_edge_eq (e.map L) _ hm.symm
      ((isIso_homMk_iff_nonempty_invStruct _).2 (η.component_map_invStruct hη hG x))
  obtain ⟨a, ha, ha₀⟩ := exists_overEdge_from_identity f hf₀
    ((isLocal_iff_nativePrecomposition _ _).1 hx f hi)
  let b := SSet.Edge.mk' (SSet.yonedaEquiv a)
  let w := (simplicialOvercategoryVertexEquiv (SSet.const x : Δ[0] ⟶ P)).symm
    ⟨SSet.const x, SSet.comp_const _ _⟩
  have hb₀ : (simplicialOvercategory _).δ 1 (SSet.yonedaEquiv a) = w := by
    rw [δ_yonedaEquiv, ha₀, SSet.yonedaEquiv_const]
  let b' := SSet.Edge.mk b.edge hb₀ rfl
  have hcompose := overEdge_comp_homMk x b'
  have he : (b'.map (simplicialOvercategoryProjection (SSet.const x : Δ[0] ⟶ P))).edge = e.edge := by
    change (simplicialOvercategoryProjection (SSet.const x : Δ[0] ⟶ P)).app _ (SSet.yonedaEquiv a) = e.edge
    rw [← SSet.yonedaEquiv_comp, ha, Equiv.apply_symm_apply]
  have hd : (overVertexEdgeStruct x w).edge = (SSet.Edge.id x).edge := by
    change SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
      (simplicialOvercategoryVertexEquiv (SSet.const x : Δ[0] ⟶ P) w).val) = _
    rw [show w = _ from rfl, Equiv.apply_symm_apply, SSet.comp_const, SSet.Edge.id_edge]
    rw [← yonedaEquiv_deg_const, SSet.comp_const]
  exact isSplitMono_of_projected_triangle e _ _ _ he hd hcompose

end
end HigherToposTheory.PresentableRepresentability
