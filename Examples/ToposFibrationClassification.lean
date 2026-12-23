module

import all HigherToposTheory.Chapter6.ToposFibrationClassification
import HigherToposTheory.Chapter6.ToposFibrationClassification.Complete
import all HigherToposTheory.Chapter2.FibrationClasses
import all HigherToposTheory.Chapter3.MarkedCartesianFibrations
import HigherToposTheory.Chapter4.CofinalKanComplex
import HigherToposTheory.Chapter5.FilteredContractible

open CategoryTheory Limits MorphismProperty Opposite SSet MonoidalClosed MonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial MonoidalCategory

/-!
The walking-arrow fixture collapses the first edge of the original two-simplex.
Its image contains both vertices of the original target and its coherent Cat∞
edge acts in the actual classifier pullback.
-/

namespace HigherToposTheory.ToposFibrationExamples
noncomputable section

private def source : SmallQuasicategory.{1} := ⟨(Δ[2] : SSet.{1}), inferInstance⟩
private def target : SmallQuasicategory.{1} := ⟨(Δ[1] : SSet.{1}), inferInstance⟩
private abbrev collapse : source.val ⟶ target.val := stdSimplex.σ (0 : Fin 2)

private def arrow : CoherentNerveEdge (show catInfinitySimplicial.{1} from source) target :=
  (catInfinity.edgeEquiv source target).symm collapse

example : toposCatSource arrow.val = source := arrow.property.1
example : toposCatTarget arrow.val = target := arrow.property.2

set_option backward.isDefEq.respectTransparency false in
private theorem catInfinityEdgeFunctor_heq {A B : SmallQuasicategory.{1}}
    (e : CoherentNerveEdge (show catInfinitySimplicial.{1} from A) B) :
    HEq (toposCatEdgeFunctor e.val) (catInfinity.edgeEquiv A B e) := by
  have h (f : (Δ[1] : SSet.{2}) ⟶ largeCatInfinity.{0}) (C D : SmallQuasicategory.{1})
      (hC : toposCatSource f = C) (hD : toposCatTarget f = D) :
      HEq (toposCatEdgeFunctor f) (catInfinity.edgeEquiv C D ⟨f, hC, hD⟩) := by
    subst C
    subst D
    rfl
  exact h e.val A B e.property.1 e.property.2

example : HEq (toposCatEdgeFunctor arrow.val) collapse := by
  exact (catInfinityEdgeFunctor_heq arrow).trans
    (heq_of_eq ((catInfinity.edgeEquiv source target).apply_symm_apply collapse))

example : (collapse.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (0 : Fin 3))) ≠
    (collapse.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (2 : Fin 3))) := by
  intro h
  have bad := congrArg stdSimplex.obj₀Equiv h
  change (0 : Fin 2) = 1 at bad
  exact (by decide : (0 : Fin 2) ≠ 1) bad

example : (nativeCatIntervalCorrespondence arrow.val).IsAssociatedRight
    ((SSet.uliftFunctor.{2,1}).map (toposCatEdgeFunctor arrow.val)) :=
  nativeCatIntervalCorrespondence_isAssociatedRight arrow.val

private abbrev initialVertexInclusion : (Δ[0] : SSet.{1}) ⟶ Δ[1] :=
  stdSimplex.δ (1 : Fin 2)

private theorem initialVertexCartesian : IsCartesianFibration initialVertexInclusion :=
  isRightFibration_stdSimplex_δ_one.isCartesianFibration

-- A classifying map of the initial vertex inclusion cannot factor through `rTop` (HTT Definition
-- 6.3.1.5): the original projection has no coCartesian lift of the walking arrow, so it is not a
-- topos fibration in the sense of `IsToposFibration` (HTT Definition 6.3.1.6).
example (χ : (largeClassifierBase (Δ[1] : SSet.{1})).op ⟶ largeCatInfinity.{0})
    (hχ : IsCartesianClassifiedByCatInfinity initialVertexCartesian χ) :
    ¬ ∃ d : (largeClassifierBase (Δ[1] : SSet.{1})).op ⟶ (ProperGeometricMorphisms.rTop.{0} : SSet.{2}),
      d ≫ ProperGeometricMorphisms.rTop.{0}.ι = χ := by
  intro h
  have hp := (isToposFibration_iff_cartesianClassifier_factorsThrough_rTop initialVertexCartesian χ hχ).2 h
  exact not_isCocartesianFibration_stdSimplex_δ_one hp.isCocartesian

private abbrev point : SSet.{2} := Δ[0]
private abbrev liftPoint : SSet.{3} := largeClassifierBase point
private theorem pCartesian : IsCartesianFibration (𝟙 point) :=
  isCartesianFibration_of_isIso _

private def pointCategory : SmallQuasicategory.{2} := ⟨point, inferInstance⟩

private def χ : liftPoint.op ⟶ largeCatInfinity.{1} :=
  SSet.const (catInfinity.vertexEquiv.symm pointCategory)

set_option backward.isDefEq.respectTransparency false in
/-- The actual marked classifier of the identity on an object isomorphic to a point. -/
private theorem terminalIdentityCartesianClassifier (B A : SSet.{2}) [A.Quasicategory]
    (i : point ≅ A) : IsCartesianClassifiedByCatInfinity
      (isCartesianFibration_of_isIso (𝟙 B))
      (SSet.const (catInfinity.vertexEquiv.symm ⟨A, inferInstance⟩) :
        (largeClassifierBase B).op ⟶ largeCatInfinity.{1}) := by
  let T := largeClassifierBase B
  let hp : IsCartesianFibration (𝟙 B) := isCartesianFibration_of_isIso _
  let pointCategory : SmallQuasicategory.{2} := ⟨A, inferInstance⟩
  let x := catInfinity.vertexEquiv.symm pointCategory
  let χ : T.op ⟶ largeCatInfinity.{1} := SSet.const x
  let b := catInfinity.oppositeIso.{2}.hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm x)
  have hLabel : ambientLabelOfCartesianClassifier χ = SSet.const b := by
    let t := (SSet.stdSimplex.isTerminalObj₀ : IsTerminal (Δ[0] : SSet.{3})).from T.op
    have ht : χ = t ≫ (SSet.const x : (Δ[0] : SSet.{3}) ⟶ _) := (SSet.comp_const t x).symm
    rw [ht, ambientLabelOfCartesianClassifier, Functor.map_comp,
      LeanFormalizations.Quasicategories.opFunctor_map_const_vertex]
    simp only [SSet.const_comp, SSet.comp_const]
    rfl
  let jA : (Δ[0] : SSet.{3}) ≅ largeClassifierBase A := (uliftStdIso.{2,3} ⦋0⦌).symm ≪≫
    (SSet.uliftFunctor.{3,2}).mapIso i
  let U := ambientMarkedUniversalProjection.{2}
  let a : (Δ[0] : SSet.{3}) ⟶ ambientOppositeCatInfinity.{2} := SSet.const b
  let q₀ := (Over.pullback a).obj ambientUniversalProjection.{2}
  have hV : ambientClassifiedValue b = largeClassifierBase A := by
    rw [ambientClassifiedValue_at_oppositeCatVertex, Equiv.apply_symm_apply]
  let g : (Δ[0] : SSet.{3}) ⟶ q₀.left :=
    jA.hom ≫ eqToHom hV.symm ≫ ambientClassifiedFiberComparison b
  have hg : categoricalEquivalences g :=
    categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
      (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
        (categoricalEquivalences_ambientClassifiedFiberComparison b))
  let y := SSet.yonedaEquiv (g ≫ pullback.fst ambientUniversalProjection.{2}.hom a)
  have hy : ambientUniversalProjection.{2}.hom.app (op ⦋0⦌) y = b := by
    change ambientUniversalProjection.{2}.hom.app (op ⦋0⦌)
      (SSet.yonedaEquiv (g ≫ pullback.fst ambientUniversalProjection.{2}.hom a)) = b
    rw [← SSet.yonedaEquiv_comp, Category.assoc, pullback.condition, ← Category.assoc]
    change SSet.yonedaEquiv ((_ ≫ _) ≫ SSet.const b) = b
    rw [SSet.comp_const, SSet.yonedaEquiv_const]
  let K := originalMarkedCartesianFibration hp
  let R := markedCartesianClassifierPullback χ
  let c : K.left ⟶ U.left := ⟨SSet.const y, by
    intro e _
    rw [SSet.comp_const]
    exact U.left.const_mem _⟩
  have hc : c ≫ U.hom = K.hom ≫ MarkedSSet.sharp.map (ambientLabelOfCartesianClassifier χ) := by
    apply MarkedSSet.hom_ext
    change SSet.const y ≫ ambientUniversalProjection.{2}.hom =
      K.hom.hom ≫ ambientLabelOfCartesianClassifier χ
    rw [hLabel, SSet.comp_const, SSet.const_comp, hy]
  let f : K ⟶ R := Over.homMk (pullback.lift c K.hom hc) (pullback.lift_snd _ _ _)
  have hK := MarkedSSet.rlp_markedAnodyne_naturalHom (isCartesianFibration_ulift (𝟙 B) hp)
  have hR := markedCartesianClassifierPullback_rlp χ
  refine ⟨_, f, (MarkedSSet.cartesianEquivalence_iff_underlying_vertexFibers hK hR f).2 ?_⟩
  let N := cartesianClassifierComparison f
  have hN : fibreEquivalences _ N := by
    intro s
    let G := (Over.pullback s).map N
    have hs : s ≫ ambientLabelOfCartesianClassifier χ = a := by
      rw [hLabel, SSet.comp_const]
    let J := cartesianClassifierRestrictionIso χ s hs
    let r : q₀.left ⟶ (Δ[0] : SSet.{3}) := q₀.hom
    let : IsIso ((Over.forget _).map J.hom) := (Over.forget _).map_isIso J.hom
    have hr : categoricalEquivalences r := by
      apply categoricalEquivalences.of_precomp g r hg
      rw [stdSimplex.isTerminalObj₀.hom_ext (g ≫ r) (𝟙 _)]
      exact categoricalEquivalences.id_mem _
    let t : pullback ((SSet.uliftFunctor.{3,2}).map (𝟙 B)) s ⟶ Δ[0] :=
      pullback.snd _ _
    let : IsIso ((SSet.uliftFunctor.{3,2}).map (𝟙 B)) := inferInstance
    let : IsIso t := inferInstanceAs (IsIso (pullback.snd ((SSet.uliftFunctor.{3,2}).map (𝟙 B)) s))
    have he : G.left ≫ J.hom.left ≫ r = t := stdSimplex.isTerminalObj₀.hom_ext _ _
    change categoricalEquivalences G.left
    apply categoricalEquivalences.of_postcomp G.left (J.hom.left ≫ r)
      (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso ((Over.forget _).map J.hom)) hr)
    rw [he]
    exact categoricalEquivalences.of_isIso t
  let J := (MarkedSSet.forgetBaseChangeIso (ambientLabelOfCartesianClassifier χ)).app
    ambientMarkedUniversalProjection.{2}
  have h := MorphismProperty.comp_mem (fibreEquivalences _) _ _ hN (fibreEquivalences_of_isIso J.inv)
  change fibreEquivalences T (((MarkedSSet.forgetOver T).map f ≫ J.hom) ≫ J.inv) at h
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h
  exact h


private theorem actualPointClassifier : IsCartesianClassifiedByCatInfinity pCartesian χ :=
  terminalIdentityCartesianClassifier point point (Iso.refl _)

private def coχ : liftPoint ⟶ largeCatInfinity.{1} :=
  SSet.const (catInfinity.vertexEquiv.symm pointCategory)

private theorem pCocartesian : IsCocartesianFibration (𝟙 point) := by
  change IsCartesianFibration (SSet.opFunctor.map (𝟙 point))
  rw [SSet.opFunctor.map_id]
  exact isCartesianFibration_of_isIso _

set_option backward.isDefEq.respectTransparency false in
private theorem terminalValueIdentityCocartesianClassifier (B : SSet.{2})
    (hp : IsCocartesianFibration (𝟙 B)) :
    IsCocartesianClassifiedByCatInfinity hp
      (SSet.const (catInfinity.vertexEquiv.symm pointCategory) : largeClassifierBase B ⟶ largeCatInfinity.{1}) := by
  let : point.op.Quasicategory := quasicategory_op
  let O := CatInfinityObjectwiseOpposite.objectwiseOpposite.{2}
  let η : largeClassifierBase B ⟶ largeCatInfinity.{1} :=
    SSet.const (catInfinity.vertexEquiv.symm pointCategory)
  have hχ : cartesianClassifierOfOpposite O η =
      (SSet.const (catInfinity.vertexEquiv.symm ⟨point.op, inferInstance⟩) :
        (largeClassifierBase B.op).op ⟶ largeCatInfinity.{1}) := by
    unfold cartesianClassifierOfOpposite η
    rw [← Category.assoc, SSet.comp_const, SSet.const_comp]
    apply congrArg SSet.const
    apply catInfinity.vertexEquiv.injective
    rw [Equiv.apply_symm_apply]
    change catInfinity.vertexEquiv
      (CatInfinityObjectwiseOpposite.objectwiseOpposite.{2}.app (op ⦋0⦌)
        (catInfinity.vertexEquiv.symm pointCategory)) = _
    rw [CatInfinityObjectwiseOpposite.objectwiseOpposite_vertex, Equiv.apply_symm_apply]
    rfl
  change IsCartesianClassifiedByCatInfinity hp (cartesianClassifierOfOpposite O η)
  rw [hχ]
  have H := terminalIdentityCartesianClassifier B.op point.op (SSet.stdSimplex.opIso ⦋0⦌).symm
  have hi : SSet.opFunctor.map (𝟙 B) = 𝟙 B.op := SSet.opFunctor.map_id B
  unfold IsCartesianClassifiedByCatInfinity at H ⊢
  cases hi
  exact H

private theorem actualCocartesianPointClassifier : IsCocartesianClassifiedByCatInfinity pCocartesian coχ :=
  terminalValueIdentityCocartesianClassifier point pCocartesian

private abbrev emptyShape : SSet.{0} := ((⊥ : (Δ[0] : SSet.{0}).Subcomplex) : SSet.{0})
private abbrev P : SSet.{2} := PresheafAmbient.presheaves.{0,2} emptyShape

set_option backward.isDefEq.respectTransparency false in
private def emptyPresheaves_isTerminal : IsTerminal P := by
  let O := SSet.opFunctor.{0}
  let L := SSet.uliftFunctor.{1,0}
  let W := PresheafAmbient.ambientLift.{0,2}
  let : O.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  let : PreservesColimitsOfSize.{0,0} L := by
    unfold L SSet.uliftFunctor
    infer_instance
  let : PreservesColimitsOfSize.{0,0} W := by
    unfold W PresheafAmbient.ambientLift SSet.uliftFunctor
    infer_instance
  let h₀ : IsInitial emptyShape := Subcomplex.isInitialBot
  let hA := ((h₀.isInitialObj O).isInitialObj L).isInitialObj W
  let A := W.obj (L.obj (O.obj emptyShape))
  let B := W.obj spaces.{0}
  let I := PresheafAmbient.presheavesIso.{0,2} emptyShape
  let hP : IsTerminal ((ihom A).obj B) :=
    IsTerminal.ofUniqueHom (fun X ↦ curry ((hA.isInitialObj (tensorRight X)).to B))
      (fun X f ↦
        (MonoidalClosed.curry_uncurry f).symm.trans
          (congrArg MonoidalClosed.curry ((hA.isInitialObj (tensorRight X)).hom_ext _ _)))
  exact hP.ofIso I.symm

set_option backward.isDefEq.respectTransparency false in
private theorem point_isTopos : IsInfinityTopos.{0,2} point := by
  let : emptyShape.Quasicategory := ⟨fun n i f _ _ ↦ by
    let x : Λ[n+2, i].toSSet _⦋0⦌ := ⟨stdSimplex.obj₀Equiv.symm 0, by simp⟩
    exact False.elim (f.app (op ⦋0⦌) x).property⟩
  have hId : categoricalEquivalences (𝟙 P) := categoricalEquivalences.id_mem P
  have hAdj : IsQuasicategoryLeftAdjoint (𝟙 P) (𝟙 P) :=
    isQuasicategoryLeftAdjoint_of_categoricalInverse hId (by
      rw [Category.id_comp]
      exact AreHomotopic.refl _)
  have hLocal : IsInfinityTopos.{0,2} P := by
    refine ⟨emptyShape, inferInstance, 𝟙 _, 𝟙 _, hAdj, ((SimplicialMap.isGeometricEquivalence_iff _).1
        (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hId)).1,
      isLeftExact_of_categoricalEquivalence hId, Cardinal.aleph0, ?_⟩
    refine ⟨inferInstance, inferInstance, Cardinal.isRegular_aleph0, ?_, ?_⟩
    · intro K _ hK d
      let x := SSet.yonedaEquiv (emptyPresheaves_isTerminal.from (Δ[0] : SSet.{2}))
      let q : simplicialRightCone K ⟶ P := SSet.const x
      exact ⟨q, emptyPresheaves_isTerminal.hom_ext _ _,
        isColimitDiagram_const_of_isWeaklyContractible hK.isWeaklyContractible x⟩
    · intro K _ _ c hc
      simpa only [Category.comp_id] using hc
  let i := emptyPresheaves_isTerminal.uniqueUpToIso (SSet.stdSimplex.isTerminalObj₀ : IsTerminal point)
  exact hLocal.of_categoricalEquivalence (categoricalEquivalences.of_isIso i.hom)

set_option backward.isDefEq.respectTransparency false in
private theorem identity_isToposFibration (B : SSet.{2}) :
    IsToposFibrationInAmbient.{0,2} (𝟙 B) := by
  have hCart : IsCartesianFibration (𝟙 B) := isCartesianFibration_of_isIso _
  have hCo : IsCocartesianFibration (𝟙 B) := by
    change IsCartesianFibration (SSet.opFunctor.map (𝟙 B))
    rw [SSet.opFunctor.map_id]
    exact isCartesianFibration_of_isIso _
  let : InnerFibration (𝟙 B) := hCart.innerFibration
  let fiberIso (s : B _⦋0⦌) :
      pullback (𝟙 B) (SSet.const s : Δ[0] ⟶ B) ≅ (Δ[0] : SSet.{2}) :=
    asIso (pullback.snd _ _)
  refine ⟨hCart, hCo, fun s ↦ ?_, fun e ↦ ?_⟩
  · let : (pullback (𝟙 B) (SSet.const s : Δ[0] ⟶ B)).Quasicategory :=
      quasicategory_of_innerFibration (pullback.snd (𝟙 B) (SSet.const s))
    exact point_isTopos.of_categoricalEquivalence (categoricalEquivalences.of_isIso (fiberIso s).inv)
  · let M := IntervalCorrespondence.ofEdge (𝟙 B) e
    have hME : IsCocartesianFibration M.projection :=
      (isCocartesianFibration_iff_shared _).2
        (cocartesianFibrations_of_isPullback (IsPullback.of_hasPullback (𝟙 B) e)
          ((isCocartesianFibration_iff_shared _).1 hCo))
    obtain ⟨F, hF⟩ := M.exists_isAssociatedLeft hME
    let hSrc := stdSimplex.isTerminalObj₀.ofIso (fiberIso (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))).symm
    let hDst := stdSimplex.isTerminalObj₀.ofIso (fiberIso (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))).symm
    let : IsIso F := isIso_of_isTerminal hSrc hDst F
    exact ⟨F, hF, isLeftExact_of_categoricalEquivalence (categoricalEquivalences.of_isIso F)⟩

-- The small indexing bound is 0, the actual base and fibre are in universe 2,
-- and the actual coherent classifying map lives in universe 3.
example : IsInfinityTopos.{0,2} point ∧ IsToposFibrationInAmbient.{0,2} (𝟙 point) ∧
    IsCartesianClassifiedByCatInfinity.{1} pCartesian χ ∧ IsCocartesianClassifiedByCatInfinity.{1} pCocartesian coχ :=
  ⟨point_isTopos, identity_isToposFibration point, actualPointClassifier, actualCocartesianPointClassifier⟩

example : ∃ f : liftPoint.op ⟶ (RTopInAmbient.{0,1} : SSet.{3}),
    f ≫ RTopInAmbient.{0,1}.ι = χ :=
  (isToposFibrationInAmbient_iff_cartesianClassifier_factorsThrough_RTop.{0,1}
    pCartesian χ actualPointClassifier).1 (identity_isToposFibration point)

example : ∃ f : liftPoint ⟶ (LTopInAmbient.{0,1} : SSet.{3}),
    f ≫ LTopInAmbient.{0,1}.ι = coχ :=
  (isToposFibrationInAmbient_iff_cocartesianClassifier_factorsThrough_LTop.{0,1}
    pCocartesian coχ actualCocartesianPointClassifier).1 (identity_isToposFibration point)

private abbrev walkingArrow : SSet.{2} := Δ[1]

private theorem walkingArrowCartesian : IsCartesianFibration (𝟙 walkingArrow) :=
  isCartesianFibration_of_isIso _

private theorem walkingArrowCocartesian : IsCocartesianFibration (𝟙 walkingArrow) := by
  change IsCartesianFibration (SSet.opFunctor.map (𝟙 walkingArrow))
  rw [SSet.opFunctor.map_id]
  exact isCartesianFibration_of_isIso _

private def walkingArrowRightClassifier : (largeClassifierBase walkingArrow).op ⟶ largeCatInfinity.{1} :=
  SSet.const (catInfinity.vertexEquiv.symm pointCategory)

private def walkingArrowLeftClassifier : largeClassifierBase walkingArrow ⟶ largeCatInfinity.{1} :=
  SSet.const (catInfinity.vertexEquiv.symm pointCategory)

example : ¬ ∃ v, (𝟙 walkingArrow : walkingArrow ⟶ walkingArrow) = SSet.const v := by
  rintro ⟨v, h⟩
  have hv (j : Fin 2) : stdSimplex.obj₀Equiv.symm j = v := by
    have hj := congrArg (fun f : walkingArrow ⟶ walkingArrow ↦
      SSet.yonedaEquiv (SSet.const (stdSimplex.obj₀Equiv.symm j) ≫ f : (Δ[0] : SSet.{2}) ⟶ walkingArrow)) h
    simpa only [Category.comp_id, SSet.comp_const, SSet.yonedaEquiv_const] using hj
  exact (by decide : (0 : Fin 2) ≠ 1)
    (stdSimplex.obj₀Equiv.symm.injective ((hv 0).trans (hv 1).symm))

-- The ambient subcategories are `rTop` and `LTop` in the adjacent universe.
example : RTopInAmbient.{0,0} = ProperGeometricMorphisms.rTop.{0} := RTopInAmbient_eq_rTop
example : LTopInAmbient.{0,0} = LTop.{0} := LTopInAmbient_eq_LTop

-- The identity of the point is a topos fibration in the sense of HTT Definition 6.3.1.6, and the
-- headline statements in terms of `IsToposFibration` move it to both factorizations.
private theorem identity_isToposFibration' : IsToposFibration.{0,2} (𝟙 point) :=
  (isToposFibrationInAmbient_iff_isToposFibration _).1 (identity_isToposFibration point)

example : ∃ f : liftPoint.op ⟶ (RTopInAmbient.{0,1} : SSet.{3}),
    f ≫ RTopInAmbient.{0,1}.ι = χ :=
  (isToposFibration_iff_cartesianClassifier_factorsThrough_RTopInAmbient.{0,1}
    pCartesian χ actualPointClassifier).1 identity_isToposFibration'

example : ∃ f : liftPoint ⟶ (LTopInAmbient.{0,1} : SSet.{3}),
    f ≫ LTopInAmbient.{0,1}.ι = coχ :=
  (isToposFibration_iff_cocartesianClassifier_factorsThrough_LTopInAmbient.{0,1}
    pCocartesian coχ actualCocartesianPointClassifier).1 identity_isToposFibration'

/-- Both literal classifiers of the original identity projection over the walking
arrow factor through the corresponding topos subcategory. -/
example :
    (∃ f : (largeClassifierBase walkingArrow).op ⟶ (RTopInAmbient.{0,1} : SSet.{3}),
      f ≫ RTopInAmbient.{0,1}.ι = walkingArrowRightClassifier) ∧
    (∃ f : largeClassifierBase walkingArrow ⟶ (LTopInAmbient.{0,1} : SSet.{3}),
      f ≫ LTopInAmbient.{0,1}.ι = walkingArrowLeftClassifier) := by
  have hCart : IsCartesianClassifiedByCatInfinity walkingArrowCartesian walkingArrowRightClassifier :=
    terminalIdentityCartesianClassifier walkingArrow point (Iso.refl _)
  have hCo : IsCocartesianClassifiedByCatInfinity walkingArrowCocartesian walkingArrowLeftClassifier :=
    terminalValueIdentityCocartesianClassifier walkingArrow walkingArrowCocartesian
  have hTopos := identity_isToposFibration walkingArrow
  exact ⟨(isToposFibrationInAmbient_iff_cartesianClassifier_factorsThrough_RTop.{0,1}
      walkingArrowCartesian walkingArrowRightClassifier hCart).1 hTopos,
    (isToposFibrationInAmbient_iff_cocartesianClassifier_factorsThrough_LTop.{0,1}
      walkingArrowCocartesian walkingArrowLeftClassifier hCo).1 hTopos⟩

/-- Pulling the terminal fibre's LTop factorization back to the walking arrow
certifies left exactness on the original, nondegenerate edge. -/
example : HasLeftExactToposTransition (𝟙 walkingArrow) (𝟙 walkingArrow) := by
  obtain ⟨f, hf⟩ :=
    (isToposFibrationInAmbient_iff_cocartesianClassifier_factorsThrough_LTop.{0,1}
      pCocartesian coχ actualCocartesianPointClassifier).1 (identity_isToposFibration point)
  let t : largeClassifierBase walkingArrow ⟶ liftPoint :=
    (stdSimplex.isTerminalObj₀.ofIso (uliftStdIso.{2,3} ⦋0⦌).symm).from _
  have hχ : (t ≫ f) ≫ LTopInAmbient.{0,1}.ι = walkingArrowLeftClassifier := by
    rw [Category.assoc, hf]
    exact SSet.comp_const t _
  have hCo : IsCocartesianClassifiedByCatInfinity walkingArrowCocartesian walkingArrowLeftClassifier :=
    terminalValueIdentityCocartesianClassifier walkingArrow walkingArrowCocartesian
  have h := (isToposFibrationInAmbient_iff_cocartesianClassifier_factorsThrough_LTop.{0,1}
    walkingArrowCocartesian walkingArrowLeftClassifier hCo).2 ⟨t ≫ f, hχ⟩
  exact h.2.2.2 (𝟙 walkingArrow)

end
end HigherToposTheory.ToposFibrationExamples
