module

public import HigherToposTheory.Chapter6.GeneratedGroupoidResolution
import all HigherToposTheory.Chapter6.GeneratedGroupoidResolution
import all HigherToposTheory.Chapter6.GroupoidResolutionAugmentation
import all HigherToposTheory.Chapter6.GroupoidResolutionMappings
import LeanFormalizations.Quasicategories.CoherentIsomorphismExtensions
import LeanFormalizations.Quasicategories.KanFibrationAnodyneBaseChange
import LeanFormalizations.Quasicategories.KanPullbackCospans
import LeanFormalizations.Quasicategories.OneSidedFibrationsKanBase

/-!
# Generated groupoid resolutions under effectiveness

For the source of HTT Proposition 6.1.4.2, effectiveness gives a construction
using only geometric realizations and Čech extensions. The ordinary restriction
of a colimit augmentation and the degree-zero restriction of a Čech extension
give the two mapping-space comparisons.
-/

public section

open CategoryTheory Limits MonoidalClosed MorphismProperty Opposite SSet
open HomotopicalAlgebra
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.GroupoidResolution

open SSet.HomotopyCategory (homMk)

private theorem bijective_map_hom_of_mappingSpace {A B : SSet.{u}}
    [A.Quasicategory] [B.Quasicategory] (F : A ⟶ B) (x y : A _⦋0⦌)
    (h : simplicialGeometricWeakEquivalences (HigherToposTheory.rightMappingSpaceMap F x y)) :
    Function.Bijective ((SSet.mapHomotopyCategory F).map :
      (SSet.HomotopyCategory.mk x ⟶ SSet.HomotopyCategory.mk y) → _) := by
  let k (v w : A _⦋0⦌) := (rightMappingSpaceIso v w).hom ≫ rightMappingSpaceToCylinderFiber v w
  let k' := (rightMappingSpaceIso (F.app (op ⦋0⦌) x) (F.app (op ⦋0⦌) y)).hom ≫
    rightMappingSpaceToCylinderFiber (F.app (op ⦋0⦌) x) (F.app (op ⦋0⦌) y)
  let m := HigherToposTheory.rightMappingSpaceMap F x y
  have hw : m ≫ k' = k x y ≫ cylinderMappingFiberMap F x y := by
    dsimp only [k, k', m]
    rw [← Category.assoc, rightMappingSpaceIso_naturality, Category.assoc, Category.assoc,
      ← rightMappingSpaceToCylinderFiber_naturality]
  let E := rightMappingComponentsEquiv x y
  let E' := rightMappingComponentsEquiv (F.app (op ⦋0⦌) x) (F.app (op ⦋0⦌) y)
  have hπ := bijective_mapπ₀_of_localized_isIso toKanHomotopyCategory m
    (isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences m h)
  let J := (E.symm.trans (Equiv.ofBijective (mapπ₀ m) hπ)).trans E'
  have hJ (a : SSet.HomotopyCategory.mk x ⟶ SSet.HomotopyCategory.mk y) :
      J a = (SSet.mapHomotopyCategory F).map a := by
    obtain ⟨c, rfl⟩ := E.surjective a
    change E' (mapπ₀ m (E.symm (E c))) = _
    rw [Equiv.symm_apply_apply]
    change cylinderMappingFiberComponentsEquiv _ _ (mapπ₀ k' (mapπ₀ m c)) =
      (SSet.mapHomotopyCategory F).map (cylinderMappingFiberComponentsEquiv _ _ (mapπ₀ (k x y) c))
    rw [← mapπ₀_comp_apply, hw, mapπ₀_comp_apply, cylinderMappingFiberComponentsEquiv_naturality]
  have hfun : ⇑J = (SSet.mapHomotopyCategory F).map := funext hJ
  exact hfun ▸ J.bijective

private theorem kanFibration_pullback_of_iso_edge {A B : SSet.{u}}
    [B.Quasicategory] (p : A ⟶ B) (hp : rightFibrations p)
    (f : (Δ[1] : SSet.{u}) ⟶ B) (hf : IsIso (homMk (SSet.Edge.mk' (SSet.yonedaEquiv f)))) :
    Fibration (pullback.snd p f) := by
  let j : (Δ[1] : SSet.{u}) ⟶ coherentIso.{u} := SSet.yonedaEquiv.symm coherentIso.hom.edge
  obtain ⟨k, hk⟩ := (nonempty_invStruct_iff_exists_coherentIso_extension f).1
    ((isIso_homMk_iff_nonempty_invStruct _).1 hf)
  change j ≫ k = f at hk
  let : (coherentIso.{u}).KanComplex := coherentIso_kanComplex
  let q := pullback.snd p k
  let : Fibration q := fibration_of_rightFibrations_of_kanComplex _ (rightFibrations.pullback_snd p k hp)
  let E := pullbackLeftPullbackSndIso p k j ≪≫ pullback.congrHom rfl hk
  have h : E.inv ≫ pullback.snd q j = pullback.snd p f := by
    rw [Iso.inv_comp_eq]
    simp [E, q, pullback.congrHom]
  rw [← h]
  let : Fibration (pullback.snd q j) := kanFibration_pullback_snd q j
  infer_instance

private theorem isIso_precomposition_of_iso_edge {A : SSet.{u}} [A.Quasicategory]
    (f : (Δ[1] : SSet.{u}) ⟶ A) (hf : IsIso (homMk (SSet.Edge.mk' (SSet.yonedaEquiv f))))
    (w : A _⦋0⦌) : IsIso (precomposition f w) := by
  let p := mappingProjection w
  let q := pullback.snd p f
  let : Fibration q := kanFibration_pullback_of_iso_edge p (mappingProjection_rightFibrations w) f hf
  let d : (Δ[0] : SSet.{u}) ⟶ Δ[1] := stdSimplex.δ (0 : Fin 2)
  let i : Over.mk d ⟶ Over.mk (𝟙 (Δ[1] : SSet.{u})) := Over.homMk d (Category.comp_id _)
  let m := ((Over.pullback q).map i).left
  let a := (pullbackLeftPullbackSndIso p f d).symm ≪≫ pullbackSymmetry q d
  let b := asIso (pullback.snd (𝟙 (Δ[1] : SSet.{u})) q)
  have hm : IsIso (toKanHomotopyCategory.map m) :=
    isIso_toKanHomotopyCategory_map_slicePullback_of_anodyne_of_kanFibration q i
      (rightAnodyneExtensions_le_anodyneExtensions _ rightAnodyneExtensions_terminalEndpoint)
  have h : a.hom ≫ m ≫ b.hom = edgeVertexFiberInclusion p f 0 := by
    apply pullback.hom_ext
    · simp [a, b, m, i, d, Category.assoc, q]
    · simp [a, b, m, i, d, Category.assoc, q]
  have hj : IsIso (toKanHomotopyCategory.map (edgeVertexFiberInclusion p f 0)) := by
    rw [← h, Functor.map_comp, Functor.map_comp]
    infer_instance
  let : IsIso (toKanHomotopyCategory.map (edgeVertexFiberInclusion p f 1)) :=
    isIso_initialMappingFiberInclusion f w
  apply (isIso_comp_right_iff _ (toKanHomotopyCategory.map (edgeVertexFiberInclusion p f 1))).1
  rw [precomposition_initial_inclusion]
  exact hj

set_option backward.isDefEq.respectTransparency false in
/-- If groupoid objects are effective, a simplicial resolution has a generated
groupoid resolution. This construction uses the colimit augmentation of the
Čech extension of the original degree-zero truncation. -/
theorem exists_exhibitsGroupoidResolution_of_effective {C : SSet.{u}} [C.Quasicategory]
    (hLimits : HasZeroTruncationLimits C)
    (hEffective : ∀ W : SimplicialObjectIn C, IsGroupoidObject W → IsEffectiveGroupoid W)
    (U : AugmentedSimplicialObjectIn C) (hU : IsResolution U) :
    ∃ f : (Δ[1] : SSet.{u}) ⟶ augmentedSimplicialObjectCategory C,
      endpointDiagram f 1 = U ∧ ExhibitsGroupoidResolution f := by
  let B := augmentedSimplicialObjectIndex.{u}
  let : B.Quasicategory := by dsimp [B, augmentedSimplicialObjectIndex]; infer_instance
  let i := truncatedAugmentedSimplexInclusion.{u} 0
  let T₀ := (pre i).app C
  let R₀ := forgetMap C
  let T := SSet.mapHomotopyCategory T₀
  let R := SSet.mapHomotopyCategory R₀
  let v (W : AugmentedSimplicialObjectIn C) := SSet.HomotopyCategory.mk (functionSpaceVertexEquiv B C W)
  obtain ⟨V, hPrefix, hV⟩ := exists_cechNerve_of_zeroTruncationLimits hLimits (i ≫ U)
  obtain ⟨W, hW, hCech⟩ := hEffective V.forget ((isCechNerve_iff V).1 hV).1
  have hWR : IsResolution W := hW.2
  have hRobj : R.obj (v W) = R.obj (v V) := by
    dsimp only [v, R, R₀]
    rw [SSet.mapHomotopyCategory_obj_mk, SSet.mapHomotopyCategory_obj_mk,
      forgetMap_vertex, forgetMap_vertex, hW.1]
  have hTobj : T.obj (v U) = T.obj (v V) := by
    dsimp only [v, T, T₀]
    rw [SSet.mapHomotopyCategory_obj_mk, SSet.mapHomotopyCategory_obj_mk,
      functionSpaceVertexEquiv_pre, functionSpaceVertexEquiv_pre, hPrefix]
  have hR (X Y : AugmentedSimplicialObjectIn C) (hX : IsResolution X) :
      Function.Bijective (R.map : (v X ⟶ v Y) → _) := by
    apply bijective_map_hom_of_mappingSpace R₀
    apply simplicialGeometricWeakEquivalences_of_homotopyInverse
    apply hasSimplicialHomotopyInverse_of_rlp_monomorphisms
    rw [SSet.rlp_monomorphisms]
    exact trivialKanFibrations_forgetMap X Y hX
  have hT (X Y : AugmentedSimplicialObjectIn C) (hY : IsCechNerve Y) :
      Function.Bijective (T.map : (v X ⟶ v Y) → _) :=
    bijective_map_hom_of_mappingSpace T₀ _ _
      (geometric_rightMappingSpace_pre_of_pointwiseRightKan _ X Y hY)
  -- Forgetting the colimit augmentations compares the Čech extension and its
  -- realization by the identity and lifts the map out of the source resolution.
  obtain ⟨e, he⟩ := (hR W V hWR).surjective (eqToHom hRobj)
  let : IsIso (R.map e) := by rw [he]; infer_instance
  obtain ⟨r, hr⟩ := (hT U V hV).surjective (eqToHom hTobj)
  obtain ⟨k, hk⟩ := (hR U W hU).surjective (R.map r ≫ inv (R.map e))
  have hke : k ≫ e = r := (hR U V hU).injective (by
    rw [Functor.map_comp, hk, Category.assoc, IsIso.inv_hom_id, Category.comp_id])
  -- Both targets are Čech nerves, so the inverse is detected on the
  -- degree-zero restriction on one side and on the ordinary restriction on the other.
  obtain ⟨s, hs⟩ := (hT V W hCech).surjective (eqToHom hTobj.symm ≫ T.map k)
  have hse : s ≫ e = 𝟙 (v V) := (hT V V hV).injective (by
    rw [Functor.map_comp, hs, Category.assoc, ← Functor.map_comp, hke, hr,
      T.map_id, eqToHom_trans, eqToHom_refl])
  have hes : e ≫ s = 𝟙 (v W) := (hR W W hWR).injective (by
    apply (cancel_mono (R.map e)).1
    rw [Functor.map_comp, R.map_id, Category.assoc, ← Functor.map_comp, hse,
      R.map_id, Category.comp_id, Category.id_comp])
  let : IsIso e := ⟨⟨s, hes, hse⟩⟩
  have hTk : IsIso (T.map k) := by
    apply (isIso_comp_right_iff (T.map k) (T.map e)).1
    rw [← Functor.map_comp, hke, hr]
    infer_instance
  have hEdge : ∃ d : (augmentedSimplicialObjectCategory C).Edge
      (functionSpaceVertexEquiv B C U) (functionSpaceVertexEquiv B C W), homMk d = k :=
    exists_edge_of_homotopyCategory_hom k
  obtain ⟨d, hd⟩ := hEdge
  let f := SSet.yonedaEquiv.symm d.edge
  obtain ⟨hSource, hTarget⟩ := endpointDiagram_edge d
  have hIso : IsIso (homMk (SSet.Edge.mk' (SSet.yonedaEquiv (f ≫ T₀)))) := by
    have hh : IsIso (homMk (d.map T₀)) := by
      rw [← SSet.mapHomotopyCategory_map_homMk, hd]
      exact hTk
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv.apply_symm_apply]
    obtain ⟨inv⟩ := (isIso_homMk_iff_nonempty_invStruct _).1 hh
    exact (isIso_homMk_iff_nonempty_invStruct _).2 ⟨inv.ofEq rfl⟩
  refine ⟨f, hSource, hSource.symm ▸ hU, ?_, ?_⟩
  · exact hTarget.symm ▸ ⟨hWR, ((isCechNerve_iff W).1 hCech).1⟩
  · intro Z hZ
    have hz := hZ.isCechNerve (hEffective Z.forget hZ.2)
    apply (precomposition_isIso_iff_of_geometric_restriction T₀ _ f _).2
    · exact isIso_precomposition_of_iso_edge (f ≫ T₀) hIso _
    · intro j
      rw [← endpointDefinition f j]
      exact geometric_rightMappingSpace_pre_of_pointwiseRightKan _ (endpointDiagram f j) Z hz

end HigherToposTheory.GroupoidResolution
