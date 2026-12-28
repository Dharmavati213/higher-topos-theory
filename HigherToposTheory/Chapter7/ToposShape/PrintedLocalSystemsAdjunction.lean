module

public import HigherToposTheory.Chapter7.ToposShape.AlgebraicLocalSystemsProjection
public import HigherToposTheory.Chapter7.ToposShape.ActualSliceFullFaithfulness
public import HigherToposTheory.Chapter7.ToposShape.PrintedLocalSystemsComparison
import all HigherToposTheory.Chapter7.ToposShape.PrintedLocalSystemsComparison
import all HigherToposTheory.Chapter7.ToposShape.CofilteredSliceLimitReceiver
import all HigherToposTheory.Chapter7.ToposShape.CofilteredSliceConeComparison
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.HomotopicCones
import HigherToposTheory.Chapter6.UniversalArrows
import HigherToposTheory.Chapter5.KappaFilteredColimitObjects
import HigherToposTheory.Chapter5.PresheafColimitAdjunction
import HigherToposTheory.Chapter5.PresentableSubcategories
import HigherToposTheory.Chapter5.RightAdjointUniqueness
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter6.FinalInfinityTopos
import HigherToposTheory.Chapter6.ToposAdjointFunctors
import HigherToposTheory.Chapter6.SlicePresentability
import HigherToposTheory.Chapter2.UniverseLiftLimitDiagrams
import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability

/-!
# The printed local-systems right adjoint (HTT Remark 7.1.6.15)

The two fully faithful embeddings of spaces into topoi and pro-spaces
restrict the shape adjunction to spaces. Its left adjoint preserves
colimits and the point, so both restricted functors are equivalent to
the identity. The resulting comparison is on the entire original
classifier. In particular it restricts along the same small coinitial
map used to present the given pro-space.
-/

public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.ProperGeometricMorphisms HigherToposTheory.EtaleSliceFibration
open LeanFormalizations.Quasicategories
open scoped Simplicial
universe u
namespace HigherToposTheory.ToposShape

private theorem nonempty_iso_coherentLocalSystems_spaceSliceVertex (K : spaces.{u} _⦋0⦌) :
    Nonempty (HomotopyCategory.mk
      ((spacesToProSpacesLifted.{u} ≫ coherentLocalSystemsFunctor.{u}).app (op ⦋0⦌) (ULift.up K)) ≅
        HomotopyCategory.mk (spaceSliceVertex K)) := by
  let F := coherentShapeFunctor.{u}
  let y := spacesToProSpacesLifted.{u}.app (op ⦋0⦌) (ULift.up K)
  let p : (Δ[0] : SSet.{u + 2}) ⟶ proSpacesLifted.{u} := SSet.const y
  let : proSpacesLifted.{u}.Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : (arrowsInto F y).Quasicategory := quasicategory_arrowsInto F y
  obtain ⟨w, hSource, hw⟩ := fixedSliceRepresentability K
  let j := simplicialOvercategoryPullbackIsoShared p F
  let z : (arrowsInto F y) _⦋0⦌ := j.hom.app (op ⦋0⦌) w
  have hz : IsFinal (arrowsInto F y) z := hw.map_iso j
  have hTarget : (arrowsIntoProjection F y).app (op ⦋0⦌) z = spaceSliceVertex K :=
    (ConcreteCategory.congr_hom
      (NatTrans.congr_app (simplicialOvercategoryPullbackIsoShared_hom_snd p F) (op ⦋0⦌)) w).trans hSource
  obtain ⟨ε, hε⟩ :=
    isQuasicategoryLeftAdjoint_coherentShape_coherentLocalSystems.{u}.exists_isUniversalArrowTo
  let c := SliceClassification.homEdge ε y
  have hc : IsFinal (arrowsInto F y) (arrowsIntoVertex F c) :=
    (isUniversalArrowTo_iff_isFinal F c).1 (hε y)
  obtain ⟨e⟩ := nonempty_iso_of_isFinal hc hz
  have i := (mapHomotopyCategory (arrowsIntoProjection F y)).mapIso e
  rw [mapHomotopyCategory_obj_mk, mapHomotopyCategory_obj_mk, arrowsIntoVertex_projection, hTarget] at i
  exact ⟨i⟩

set_option backward.isDefEq.respectTransparency false in
private theorem areHomotopic_restrictedRightAdjoint_id
    (f g : spacesLifted.{u} ⟶ spacesLifted.{u}) (h : IsQuasicategoryLeftAdjoint f g)
    (hx : IsFinal spacesLifted.{u} (f.app (op ⦋0⦌) (ULift.up (spaces.ofKan onePointSpace.{u})))) :
    AreHomotopic g (𝟙 spacesLifted.{u}) := by
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  let ff := fullyFaithfulSSetULift.{u + 1, u + 2}
  let F : spaces.{u} ⟶ spaces.{u} := ff.preimage f
  let G : spaces.{u} ⟶ spaces.{u} := ff.preimage g
  have hf : U.map F = f := ff.map_preimage _
  have hg : U.map G = g := ff.map_preimage _
  have ha : IsQuasicategoryLeftAdjoint F G :=
    isQuasicategoryLeftAdjoint_of_uliftFunctor_map (by rw [hf, hg]; exact h)
  rw [← hf] at hx
  have hF := (isInfinityTopos_spaces.isInverseImageFunctor_from_spaces_iff F).2
    ⟨preservesSmallColimits_of_isQuasicategoryLeftAdjoint ha, (isFinal_ulift_iff.{u + 1, u + 2}).1 hx⟩
  have hi : IsQuasicategoryLeftAdjoint (𝟙 spaces.{u}) (𝟙 spaces.{u}) :=
    isQuasicategoryLeftAdjoint_of_areHomotopic_id (by rw [Category.id_comp]; exact .refl _)
      (by rw [Category.id_comp]; exact .refl _)
  have hI := (isInfinityTopos_spaces.isInverseImageFunctor_from_spaces_iff (𝟙 spaces.{u})).2
    ⟨preservesSmallColimits_of_isQuasicategoryLeftAdjoint hi, isFinal_onePointSpace⟩
  have hL := isInfinityTopos_spaces.areHomotopic_of_isInverseImageFunctor_from_spaces hF hI
  have hG := (ha.of_areHomotopic_left hL).areHomotopic_rightAdjoint hi
  have hLift := areHomotopic_uliftFunctor_map.{u + 1, u + 2} hG
  rw [CategoryTheory.Functor.map_id] at hLift
  rw [← hg]
  exact hLift

set_option backward.isDefEq.respectTransparency false in
/-- On representables the right adjoint agrees with the entire certified
slice diagram, including its Cartesian transitions. -/
theorem areHomotopic_coherentLocalSystems_representableSliceFunctor
    {ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2})}
    (hψ : ClassifiesCartesianFibration (targetEval spaces.{u})
      (oppositeOfClassifier (ψ ≫ LTop.{u}.ι))) :
    AreHomotopic (spacesToProSpacesLifted.{u} ≫ coherentLocalSystemsFunctor.{u})
      (SuppliedRepresentableSliceFunctor.ofLTop ψ).toRTop := by
  let i := (SuppliedRepresentableSliceFunctor.ofLTop ψ).toRTop
  let j := spacesToProSpacesLifted.{u}
  let F := coherentShapeFunctor.{u}
  let G := coherentLocalSystemsFunctor.{u}
  let : spacesLifted.{u}.Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : proSpacesLifted.{u}.Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  have hi := isFullyFaithful_representableSliceFunctor hψ
  have hj : SimplicialMap.IsFullyFaithful j :=
    (isFullyFaithful_ulift_iff.{u + 1, u + 2} spacesToProSpaces.{u}).2 spacesToProSpaces_isFullyFaithful
  have hObj (x : spacesLifted.{u} _⦋0⦌) :
      Nonempty (HomotopyCategory.mk ((i ≫ F).app (op ⦋0⦌) x) ≅ HomotopyCategory.mk (j.app (op ⦋0⦌) x)) := by
    obtain ⟨K⟩ := x
    obtain ⟨e⟩ := nonempty_iso_representableSliceFunctor_spaceSliceVertex hψ K
    obtain ⟨u⟩ := nonempty_coherentShapeFunctor_spaceSliceVertex_iso K
    exact ⟨(mapHomotopyCategory F).mapIso e ≪≫ u⟩
  obtain ⟨f, hf⟩ := exists_areHomotopic_comp_of_essentialImage hj (i ≫ F) fun x ↦ by
    obtain ⟨e⟩ := hObj x
    exact ⟨HomotopyCategory.mk x, ⟨e.symm⟩⟩
  obtain ⟨g, hg⟩ := exists_areHomotopic_comp_of_essentialImage hi (j ≫ G) fun x ↦ by
    obtain ⟨K⟩ := x
    obtain ⟨e⟩ := nonempty_iso_representableSliceFunctor_spaceSliceVertex hψ K
    obtain ⟨w⟩ := nonempty_iso_coherentLocalSystems_spaceSliceVertex K
    exact ⟨HomotopyCategory.mk (ULift.up K), ⟨e ≪≫ w.symm⟩⟩
  have ha := isQuasicategoryLeftAdjoint_of_fullyFaithful hi hj
    isQuasicategoryLeftAdjoint_coherentShape_coherentLocalSystems hf.symm hg.symm
  let x : spacesLifted.{u} _⦋0⦌ := ULift.up (spaces.ofKan onePointSpace.{u})
  obtain ⟨e⟩ := hf.nonempty_iso_app x
  obtain ⟨w⟩ := hObj x
  have hPoint : IsFinal spacesLifted.{u} (f.app (op ⦋0⦌) x) :=
    isFinal_of_nonempty_iso ((isFinal_ulift_iff.{u + 1, u + 2}).2 isFinal_onePointSpace)
      ⟨hj.ordinary.some.preimageIso (e ≪≫ w).symm⟩
  have hG := areHomotopic_restrictedRightAdjoint_id f g ha hPoint
  exact hg.symm.trans (by simpa only [Category.id_comp] using hG.comp_right i)

/-- The value of the coherent right adjoint is the limit of the printed
local-systems diagram on the literal classifier of the pro-space. -/
theorem nonempty_iso_coherentLocalSystems_printedLimit
    {ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2})}
    (hψ : ClassifiesCartesianFibration (targetEval spaces.{u})
      (oppositeOfClassifier (ψ ≫ LTop.{u}.ι)))
    {F : spaces.{u} ⟶ spaces.{u}} (hF : IsProSpace F)
    (L : CofilteredRTopLimitCone ((SSet.uliftFunctor.{u + 2, u + 1}).map
      (proSpaceClassifierProjection F) ≫ (SuppliedRepresentableSliceFunctor.ofLTop ψ).toRTop)) :
    Nonempty (HomotopyCategory.mk
      (coherentLocalSystemsFunctor.{u}.app (op ⦋0⦌) (ULift.up (proVertex F hF))) ≅
      HomotopyCategory.mk L.apex) := by
  obtain ⟨κ, hκ⟩ := hF.isAccessible
  obtain ⟨I, j, q, hI, _, he, _, _, hbase, hlim, _, ht⟩ :=
    hF.exists_small_limitCone_printedClassifier ((isSmallKappaContinuous_iff_isKappaContinuousOfSize F κ).2 hκ)
  let e := j ≫ pullback.fst (proSpaceClassifierProjection F)
    (presentableCompactSubcategory spaces.{u} κ).ι
  let T : CofilteredProSpacePresentation (proVertex F hF) :=
    ⟨I, hI, e ≫ proSpaceClassifierProjection F, simplicialLeftConeFunctor.map e ≫ q, hbase, ht, hlim⟩
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  let L' := reindexCofilteredRTopLimitCone (U.map e) (isCofinal_op_liftClassifierRestriction e he) L
  let G := coherentLocalSystemsFunctor.{u}
  have hLimit : IsLimitDiagram (T.liftedCone ≫ G) :=
    isQuasicategoryLeftAdjoint_coherentShape_coherentLocalSystems.isLimitDiagram_comp _ T.isLimit_liftedCone
  have hCone : AreHomotopic (T.liftedCone ≫ G) L'.cone := by
    apply hLimit.areHomotopic L'.isLimitInRTop
    have hb : simplicialLeftConeDiagram.app T.sliceIndex.liftedIndex ≫ L'.cone =
        U.map e ≫ U.map (proSpaceClassifierProjection F) ≫
          (SuppliedRepresentableSliceFunctor.ofLTop ψ).toRTop := L'.cone_base
    rw [hb]
    erw [← Category.assoc _ T.liftedCone G, T.liftedCone_base, Category.assoc]
    change AreHomotopic (U.map (e ≫ proSpaceClassifierProjection F) ≫
      spacesToProSpacesLifted ≫ G)
      (U.map e ≫ U.map (proSpaceClassifierProjection F) ≫
        (SuppliedRepresentableSliceFunctor.ofLTop ψ).toRTop)
    rw [← Category.assoc (U.map e), ← CategoryTheory.Functor.map_comp]
    exact (areHomotopic_coherentLocalSystems_representableSliceFunctor hψ).comp_left _
  have hApex := hCone.nonempty_iso_app (simplicialLeftConeVertex T.sliceIndex.liftedIndex)
  have ht' : T.liftedCone.app (op ⦋0⦌) (simplicialLeftConeVertex T.sliceIndex.liftedIndex) =
      ULift.up (proVertex F hF) := T.liftedCone_apex
  change Nonempty (HomotopyCategory.mk (G.app (op ⦋0⦌)
    (T.liftedCone.app (op ⦋0⦌) (simplicialLeftConeVertex T.sliceIndex.liftedIndex))) ≅
      HomotopyCategory.mk L'.apex) at hApex
  rw [ht'] at hApex
  obtain ⟨a⟩ := hApex
  obtain ⟨k⟩ := nonempty_iso_apex_of_op_cofinal (U.map e)
    (isCofinal_op_liftClassifierRestriction e he) L L'
  exact ⟨a ≪≫ k.symm⟩

/-- HTT Remark 7.1.6.15. Coherent shape has a right adjoint whose
values are the actual local-systems limits of the printed diagrams. -/
theorem coherentLocalSystems_printedAdjunction :
    IsQuasicategoryLeftAdjoint coherentShapeFunctor.{u} coherentLocalSystemsFunctor.{u} ∧
    ∀ (F : spaces.{u} ⟶ spaces.{u}) (hF : IsProSpace F),
      ∃ (ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2}))
        (_ : ClassifiesCartesianFibration (targetEval spaces.{u})
          (oppositeOfClassifier (ψ ≫ LTop.{u}.ι)))
        (L : CofilteredRTopLimitCone (printedLocalSystemsDiagram F ψ)),
        Nonempty (HomotopyCategory.mk
          (coherentLocalSystemsFunctor.{u}.app (op ⦋0⦌) (ULift.up (proVertex F hF))) ≅
          HomotopyCategory.mk L.apex) := by
  refine ⟨isQuasicategoryLeftAdjoint_coherentShape_coherentLocalSystems, ?_⟩
  intro F hF
  obtain ⟨ψ, hψ, L, _⟩ := exists_isAlgebraic_printedLocalSystemsProjection hF
  exact ⟨ψ, hψ, L, nonempty_iso_coherentLocalSystems_printedLimit hψ hF L⟩

end HigherToposTheory.ToposShape
