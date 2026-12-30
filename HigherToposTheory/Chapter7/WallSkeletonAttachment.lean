module
public import HigherToposTheory.Chapter7.WallSkeletonDomination
import all HigherToposTheory.Chapter7.WallSkeletonDomination
import all HigherToposTheory.Chapter5.WallCoveredRetargeting
import HigherToposTheory.Chapter5.FiniteWeakEquivalenceModels
import HigherToposTheory.Chapter1.RealizedWhitehead
import HigherToposTheory.Chapter5.SimplicialCoverRealization
public import HigherToposTheory.Chapter5.WallTerminalActualClosure
public import HigherToposTheory.Chapter5.WallCoverDiskKilling
public import HigherToposTheory.Chapter7.SpaceHomotopyDimensionComplete
import all HigherToposTheory.Chapter5.ConnectedWallFiniteStageInduction
import HigherToposTheory.Chapter5.FiniteFundamentalGroup
import HigherToposTheory.Chapter5.FundamentalGroupHomotopy
import HigherToposTheory.Chapter5.WallPiOneDomination
import HigherToposTheory.Chapter5.WallFiniteProjectedDisks
import HigherToposTheory.Chapter5.RealizedMappingCylinder
import HigherToposTheory.Chapter5.HomologicalWhitehead

/-!
# Realizing the stabilized basis by disks

For [HTT Example 7.2.1.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=736),
follow [Yonoha’s argument](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3586#issuecomment-8027980770)
through Wall’s attachment of the final cells. The realized disk comparison
uses the counit homotopy equivalence of the realized source, so the families
of spheres and disks can both be infinite.
-/

public section

open CategoryTheory Limits SSet HomologicalComplex Opposite
open scoped Simplicial Topology

universe u

namespace HigherToposTheory.WallSkeleton

open ConnectedWallConverseAssembly WallBoundary ConnectedWallInduction
open NullCellStabilization RelativeDiskAttachment

private theorem connectedSkeleton (X : SSet.{u}) [X.IsConnected] (m : ℕ) (hm : 2 ≤ m)
    (z : (X.skeleton (m + 1) : SSet.{u}) _⦋0⦌) :
    PathConnectedSpace (toTop.obj (X.skeleton (m + 1) : SSet.{u})) := by
  let K : SSet.{u} := X.skeleton (m + 1)
  let v : X _⦋0⦌ → K _⦋0⦌ := fun x ↦ ⟨x, by
    rw [X.skeleton_obj_eq_top (by omega : 0 < m + 1)]
    trivial⟩
  let r : π₀ X → π₀ K := π₀.lift (fun x ↦ π₀.mk (v x)) (by
    intro x y e
    apply π₀.sound
    exact ⟨⟨e.edge, by
      change e.edge ∈ (X.skeleton (m + 1)).obj (op ⦋1⦌)
      rw [X.skeleton_obj_eq_top (by omega : 1 < m + 1)]
      trivial⟩, Subtype.ext e.src_eq, Subtype.ext e.tgt_eq⟩)
  have h : ∀ c : π₀ K, c = π₀.mk z := by
    intro c
    obtain ⟨x, rfl⟩ := π₀.mk_surjective c
    exact congrArg r (Subsingleton.elim (π₀.mk x.val) (π₀.mk z.val))
  let : K.IsConnected := (SSet.isConnected_iff_nonempty_unique K).2 ⟨⟨⟨π₀.mk z⟩, h⟩⟩
  exact ConnectedWallInduction.pathConnectedSpace_toTop_of_isConnected K

private theorem bijectiveSkeleton (X : SSet.{u}) (m : ℕ) (hm : 2 ≤ m)
    (z : (X.skeleton (m + 1) : SSet.{u}) _⦋0⦌) :
    Function.Bijective (FundamentalGroup.map
      (toTop.map (X.skeleton (m + 1)).ι).hom (realizedVertex z)) := by
  let i := (X.skeleton (m + 1)).ι
  have h : IsIso ((truncation 2).map i) := by
    rw [NatTrans.isIso_iff_isIso_app]
    rintro ⟨⟨⟨k⟩, hk⟩⟩
    have hk' : k ≤ 2 := hk
    change IsIso (i.app (op ⦋k⦌))
    apply (isIso_iff_bijective _).mpr
    refine ⟨Subtype.val_injective, fun x ↦ ⟨⟨x, ?_⟩, rfl⟩⟩
    rw [X.skeleton_obj_eq_top (by omega : k < m + 1)]
    trivial
  have := SSet.isEquivalence_mapFundamentalGroupoid i h
  apply (bijective_mapFundamentalGroupoid_mapEnd_iff_realized i z).1
  let F := Functor.FullyFaithful.ofFullyFaithful (SSet.mapFundamentalGroupoid i)
  exact (F.mulEquivEnd (SSet.FundamentalGroupoid.mk z)).bijective


/-- The collapse of the new spheres preserves the fundamental group,
including for the two-dimensional spheres in the case of dimension three. -/
theorem stabilizedCover (X : SSet.{u}) [X.KanComplex] [X.IsConnected]
    (m : ℕ) (hm : 2 ≤ m) (z : (X.skeleton (m + 1) : SSet.{u}) _⦋0⦌) (J : Type u) :
    let g := NullCellStabilization.extend _ z m J (X.skeleton (m + 1)).ι
    let α := pulledBackSingularClassifier X z.val
    PathConnectedSpace (toTop.obj (nullCellStabilization _ z m J)) ∧
    Function.Bijective (FundamentalGroup.map (toTop.map g).hom
      (toTop.map (NullCellStabilization.inclusion _ z m J) (realizedVertex z))) ∧
    SimplyConnectedSpace (toTop.obj (simplicialCover (g ≫ α))) := by
  intro g α
  let K : SSet.{u} := X.skeleton (m + 1)
  let K' := nullCellStabilization K z m J
  let i := toTop.map (NullCellStabilization.inclusion K z m J)
  let cells := realizedNullCellAttachment K z m J
  let : PathConnectedSpace (toTop.obj K) := connectedSkeleton X m hm z
  let : PathConnectedSpace (toTop.obj K') := by
    refine ⟨⟨i (realizedVertex z)⟩, fun b c ↦ ?_⟩
    obtain ⟨b', hb⟩ := DiskAttachment.exists_joined_oldIn cells hm b
    obtain ⟨c', hc⟩ := DiskAttachment.exists_joined_oldIn cells hm c
    exact hb.symm.trans (((PathConnectedSpace.joined (X := toTop.obj K) b' c').map i.hom.continuous).trans hc)
  have hComp : i ≫ toTop.map g = toTop.map (X.skeleton (m + 1)).ι := by
    rw [← Functor.map_comp, NullCellStabilization.inclusion_comp_extend]
  have hπ : Function.Bijective (FundamentalGroup.map (toTop.map g).hom (i (realizedVertex z))) := by
    refine fundamentalGroupMap_bijective_of_diskAttachment (toTop.map g) cells hm (realizedVertex z) ∅ ?_ ?_ ?_
    · rw [hComp]; exact (bijectiveSkeleton X m hm z).surjective
    · rw [hComp, Subgroup.normalClosure_empty]
      exact MonoidHom.ker_eq_bot _ (bijectiveSkeleton X m hm z).injective
    · simp
  refine ⟨inferInstanceAs (PathConnectedSpace (toTop.obj K')), hπ, ?_⟩
  obtain ⟨b, ⟨p⟩⟩ := WallPiOneDomination.exists_realizedVertex_path (i (realizedVertex z))
  have hEnd := (bijective_mapFundamentalGroupoid_mapEnd_iff_realized g b).2
    ((fundamentalGroup_map_bijective_iff_of_path (toTop.map g).hom p).2 hπ)
  exact simplyConnectedSpace_toTop_simplicialCover_of_bijective_based_end α z.val
    (bijective_mapHomotopyCategory_pulledBackSingularClassifier X z.val) g b
    (End.homEquiv.bijective.comp (hEnd.comp End.homEquiv.symm.bijective))

open RealizedMappingCylinder

set_option maxHeartbeats 400000 in
/-- Relative Hurewicz supplies a representative disk for every member of an
arbitrary basis of the lifted cylinder's first nonzero relative homology. -/
theorem basisDisks {G : Type u} [Group G] {A X : SSet.{u}} (f : A ⟶ X) (α : X ⟶ BG G)
    (hA : SimplyConnectedSpace (toTop.obj (simplicialCover (f ≫ α))))
    (hX : SimplyConnectedSpace (toTop.obj (simplicialCover α)))
    {m : ℕ} (hm : 0 < m)
    (hOther : ∀ k, k ≠ m + 1 → IsZero ((liftedCylinderRelativeChains f α).homology k))
    {J : Type u} (b : Module.Basis J (MonoidAlgebra ℤ G)
      ((liftedCylinderRelativeChains f α).homology (m + 1))) :
    ∃ lift : J → RealizedRelativeDisk
      (realizedPairArrow (simplicialCover.liftedMappingCylinderPair f α)) (m + 1),
      ∀ j, (liftedCylinderRelativeHomologyIso f α (m + 1)).inv
        (liftedDiskClass f α (lift j)) = b j := by
  let fCov := simplicialCover.map f α
  have hSource := simplyConnectedSpace_sourceSubspace fCov
  have hCyl := simplyConnectedSpace_cylinder fCov
  have hLower : ∀ k < m, ∀ a : sourceSubspace fCov,
      Subsingleton (RelHomotopySet (Fin k) (basedCylinderRange fCov a)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      cases k with
      | zero => exact cylinderRange_relativeDegreeOne fCov
      | succ k =>
        apply firstNonzeroRelativeVanishing_cylinderRange fCov hCyl hSource (k + 1) (Nat.succ_pos k)
        · intro j hj
          exact ih j hj (lt_trans hj hk)
        · let I := AddCommGrpCat.of (ULift.{u} ℤ)
          let e := (relativeSimplicialHomologyIsoSingularHomology I (k + 2)).app
            (mappingCylinderPair fCov)
          let e' := (SSetPair.homologyFunctor I (k + 2)).mapIso (singularPairIsoSubspace fCov)
          exact ((isZero_coverNormalizedRelative_iff_mappingCylinderPair f α (k + 2)).mp
            (hOther _ (by omega))).of_iso (e ≪≫ e').symm
  let e := liftedCylinderRelativeHomologyIso f α (m + 1)
  choose lift hlift using fun j ↦
    liftedDiskClass_surjective f α m hm hSource inferInstance hLower (e.hom (b j))
  exact ⟨lift, fun j ↦ (congrArg (fun x ↦ e.inv x) (hlift j)).trans
    (ConcreteCategory.congr_hom e.hom_inv_id (b j))⟩

open WallCoverDiskKilling AttachmentHomotopy

private theorem counitHE (A : SSet.{u}) : HE (sSetTopAdj.counit.app (toTop.obj A)).hom :=
  (he_iff_nonempty_homotopyEquiv _).mpr
    ⟨realizedSingularCounitHomotopyEquiv A, realizedSingularCounitHomotopyEquiv_toFun A⟩

set_option backward.isDefEq.respectTransparency false in
/-- Apply covered Whitehead to the extension of the chosen disks. The
comparison with a simplicial realization uses the same map to the original
target, up to the displayed homotopy, and needs no finite model. -/
theorem projectedEquivalence {A X : SSet.{u}} [X.KanComplex] [X.IsConnected]
    [PathConnectedSpace (toTop.obj A)] (f : A ⟶ X) (a : toTop.obj A)
    (hf : Function.Bijective (FundamentalGroup.map (toTop.map f).hom a))
    (x : X _⦋0⦌) {J : Type u} {d : ℕ} (hd : 3 ≤ d)
    (disks : J → RealizedRelativeDisk (realizedPairArrow (mappingCylinderPair f)) d)
    (hZero : ∀ k, IsZero ((homotopyCofiber (coverNormalizedChainComplexMap
      (TopCat.toSSet.map (RelativeDiskAttachment.extend disks))
      (TopCat.toSSet.map (RealizedMappingCylinder.projection f) ≫ singularClassifier X x))).homology k)) :
    HE (RelativeDiskAttachment.extend disks ≫ RealizedMappingCylinder.projection f).hom := by
  let i := oldIn disks
  let q := RelativeDiskAttachment.extend disks ≫ RealizedMappingCylinder.projection f
  let cells := arbitraryDiskAttachment disks
  have hfactor : i ≫ q = toTop.map f :=
    (oldIn_comp_extend_assoc disks (RealizedMappingCylinder.projection f)).trans
      (RealizedMappingCylinder.source_comp_projection f)
  have hqπ : Function.Bijective (FundamentalGroup.map q.hom (i a)) := by
    refine fundamentalGroupMap_bijective_of_diskAttachment q cells (by omega) a ∅ ?_ ?_ ?_
    · rw [hfactor]; exact hf.surjective
    · rw [hfactor, Subgroup.normalClosure_empty]
      exact MonoidHom.ker_eq_bot _ hf.injective
    · simp
  have hjoined (b c : attachment disks) : Joined b c := by
    obtain ⟨b', hb⟩ := DiskAttachment.exists_joined_oldIn cells (by omega) b
    obtain ⟨c', hc⟩ := DiskAttachment.exists_joined_oldIn cells (by omega) c
    exact hb.symm.trans (((PathConnectedSpace.joined (X := toTop.obj A) b' c').map i.hom.continuous).trans hc)
  let K := simplicialAttachment disks
  obtain ⟨e, -⟩ := (he_iff_nonempty_homotopyEquiv _).mp
    (realizeComparison_he_of_counit disks (counitHE A))
  let : PathConnectedSpace (toTop.obj K) := by
    refine ⟨⟨e.symm (i a)⟩, fun b c ↦ ?_⟩
    obtain ⟨H⟩ := e.left_inv
    exact (show Joined (e.symm (e b)) b from ⟨H.evalAt b⟩).symm.trans
      (((hjoined (e b) (e c)).map e.invFun.continuous).trans ⟨H.evalAt c⟩)
  let φ : toTop.obj K ⟶ attachment disks := TopCat.ofHom e.toFun
  obtain ⟨g, hg, -⟩ := exists_originalKan_map_realizationClass (φ ≫ q)
  have hinv : ((toTop.map g).hom.comp e.invFun).Homotopic q.hom :=
    (hg.comp (.refl e.invFun)).trans (by
      change ((q.hom.comp e.toFun).comp e.invFun).Homotopic q.hom
      simpa only [ContinuousMap.comp_assoc, ContinuousMap.comp_id] using
        (ContinuousMap.Homotopic.refl q.hom).comp e.right_inv)
  have hgπ : Function.Bijective (FundamentalGroup.map (toTop.map g).hom (e.symm (i a))) :=
    (fundamentalGroup_map_bijective_iff_of_homotopic_comp_homotopyEquiv e.symm
      hinv.symm (i a)).mp hqπ
  obtain ⟨b, ⟨p⟩⟩ := WallPiOneDomination.exists_realizedVertex_path (e.symm (i a))
  have hEnd := (bijective_mapFundamentalGroupoid_mapEnd_iff_realized g b).2
    ((fundamentalGroup_map_bijective_iff_of_path (toTop.map g).hom p).2 hgπ)
  let β := singularClassifier X x
  let α := pulledBackSingularClassifier X x
  have hα := bijective_mapHomotopyCategory_pulledBackSingularClassifier X x
  have hCoverK := simplyConnectedSpace_toTop_simplicialCover_of_bijective_based_end α x hα g b
    (End.homEquiv.bijective.comp (hEnd.comp End.homEquiv.symm.bijective))
  have hCoverX := simplicialCover.simplyConnectedSpace_toTop_of_kan_of_bijective_based_end α x hα
  have hwe : simplicialGeometricWeakEquivalences g := by
    let v := TopCat.toSSet.map (RealizedMappingCylinder.projection f)
    let u := TopCat.toSSet.map (RelativeDiskAttachment.extend disks)
    let j := sSetTopAdj.homEquiv K (attachment disks) φ
    obtain ⟨H⟩ := exists_projectedAttachmentRetargetingHomotopy disks e g hg
    have : (TopCat.toSSet.obj (attachment disks)).KanComplex := singularSet_kanComplex _
    have : (TopCat.toSSet.obj (toTop.obj X)).KanComplex := singularSet_kanComplex _
    obtain ⟨l, r, _, _, ⟨h⟩⟩ := exists_normalizedCoverHomotopySquare g (u ≫ v) j
      (sSetTopAdj.unit.app X)
      (FiniteCWSimplicialModels.simplicialGeometricWeakEquivalences_of_homotopyEquiv e)
      (simplicialGeometricWeakEquivalences_unit X) H β
    obtain ⟨w⟩ := exists_realizedAttachmentCoverConeProjection disks β
    let _ := l.quasiIso_hom
    let _ := r.quasiIso_hom
    let _ := quasiIso_wallRelativeConeMapOfHomotopy h
    refine simplicialGeometricWeakEquivalences_of_isZero_homotopyCofiber g α hCoverK hCoverX ?_
    intro k
    exact (hZero k).of_iso (isoOfQuasiIsoAt (wallRelativeConeMapOfHomotopy h) k ≪≫
      (w.toHomologyIso k).symm)
  let E := e.symm.trans (realizedWhitehead (toTop.map g) hwe)
  have hE : E.toFun.Homotopic q.hom := by
    change ((realizedWhitehead (toTop.map g) hwe).toFun.comp e.invFun).Homotopic q.hom
    rw [realizedWhitehead_toFun]
    exact hinv
  apply (he_iff_nonempty_homotopyEquiv _).mpr
  exact ⟨⟨q.hom, E.invFun, ((ContinuousMap.Homotopic.refl E.invFun).comp hE.symm).trans E.left_inv,
    (hE.symm.comp (.refl E.invFun)).trans E.right_inv⟩, rfl⟩

open HomotopicalAlgebra

/-- The actual simultaneous attachment of the basis disks on a connected
component has the prescribed dimension and is homotopy equivalent to the
original target by the extension followed by cylinder projection. -/
theorem existsAttachment (X : KanCat.{u}) [X.obj.IsConnected] (m : ℕ) (hm : 2 ≤ m)
    (h : IsHomotopyRetractOfCWComplex (toTop.obj X.obj) (m + 1 : ℕ)) :
    ∃ (A : SSet.{u}) (_ : A.HasDimensionLT (m + 1)) (L : TopCat.{u})
      (i : toTop.obj A ⟶ L),
      Nonempty (AttachCells.{u} (TopCat.RelativeCWComplex.basicCell (m + 1)) i) ∧
      Nonempty (ContinuousMap.HomotopyEquiv L (toTop.obj X.obj)) := by
  let : X.obj.KanComplex := X.property
  let K : SSet.{u} := X.obj.skeleton (m + 1)
  obtain ⟨x, -⟩ := π₀.mk_surjective (Classical.arbitrary (π₀ X.obj))
  let z : K _⦋0⦌ := ⟨x, by
    rw [X.obj.skeleton_obj_eq_top (by omega : 0 < m + 1)]
    trivial⟩
  let α := pulledBackSingularClassifier X.obj x
  obtain ⟨J, hFree, hOther⟩ := stabilizedHomology X m h α z
  let A := nullCellStabilization K z m J
  let g := NullCellStabilization.extend K z m J (X.obj.skeleton (m + 1)).ι
  let a := toTop.map (NullCellStabilization.inclusion K z m J) (realizedVertex z)
  obtain ⟨hA, hπ, hCoverA⟩ := stabilizedCover X.obj m hm z J
  have hCoverX := simplicialCover.simplyConnectedSpace_toTop_of_kan_of_bijective_based_end
    α x (bijective_mapHomotopyCategory_pulledBackSingularClassifier X.obj x)
  let R := MonoidAlgebra ℤ (singularClassifierGroup X.obj x)
  let H := (liftedCylinderRelativeChains g α).homology (m + 1)
  let : Module.Free R H := hFree
  let b := Module.Free.chooseBasis R H
  obtain ⟨lift, hlift⟩ := basisDisks g α hCoverA hCoverX (by omega : 0 < m) hOther b
  let disks := fun j ↦ projectLiftedCylinderDisk g α (lift j)
  have hz := isZero_attachmentCoverCone_of_basisLifts_of_counit g (singularClassifier X.obj x)
    (counitHE A) hCoverA hCoverX hOther b lift hlift
  obtain ⟨e, -⟩ := (he_iff_nonempty_homotopyEquiv _).mp
    (projectedEquivalence g a hπ x (by omega : 3 ≤ m + 1) disks hz)
  refine ⟨A, ?_, attachment disks, oldIn disks, ⟨arbitraryDiskAttachment disks⟩, ⟨e⟩⟩
  let : K.HasDimensionLT (m + 1) := dimension X.obj _
  simpa only [max_self] using NullCellStabilization.hasDimensionLT K z m J (m + 1)

end HigherToposTheory.WallSkeleton
