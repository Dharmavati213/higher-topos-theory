module

public import HigherToposTheory.Chapter7.ToposShape.ActualSliceCoefficientSection
import all HigherToposTheory.Chapter7.ToposShape.ActualSliceCoefficientSection
import all HigherToposTheory.Chapter7.ToposShape.SpacesSliceClassifier
import all HigherToposTheory.Chapter6.SpacesDescent.OriginalCartesianMate
import HigherToposTheory.Chapter6.SlicePresentability
import all HigherToposTheory.Chapter7.ToposShape.LTopCoefficientFibrations
import HigherToposTheory.Chapter6.LeftExactInfinityCategories

/-!
# Inverse image in the actual coefficient family

The coefficient functor at a space is the pullback of a varying space over
the point. This identifies the inverse image condition for the chosen coherent
coefficient family before passing to the classifier.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory LeanFormalizations.Quasicategories
open HigherToposTheory.EtaleSliceFibration HigherToposTheory.SliceClassification
open scoped Simplicial

universe u

namespace HigherToposTheory.ToposShape
noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The edge from a parameter space to the point, as chosen by the terminal
arrow family used to construct the bivariate coefficients. -/
def actualSliceCoefficientBaseEdge
    (j : spaces.{u} ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u})
    (k : spaces.{u} _⦋0⦌) : (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} :=
  lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const k) ≫ uncurry j

/-- The base edge records the endpoints of the chosen terminal arrow. -/
theorem actualSliceCoefficientBaseEdge_endpoint
    (j : spaces.{u} ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u})
    (k : spaces.{u} _⦋0⦌) (i : Fin 2) :
    edgeEndpointPoint (actualSliceCoefficientBaseEdge j k) i =
      SSet.const ((j ≫ arrowEndpoint spaces.{u} i).app (op ⦋0⦌) k) := by
  let C := spaces.{u}
  let a := actualSliceCoefficientBaseEdge j k
  have h₀ : edgeEndpointPoint a i = stdSimplex.δ i.rev ≫ a := by
    fin_cases i
    · exact edgeEndpointPoint_zero a
    · exact edgeEndpointPoint_one a
  have hd : (stdSimplex.δ i.rev : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) =
      SSet.const (stdSimplex.obj₀Equiv.symm i) := by
    fin_cases i
    · exact stdSimplex.δ_one_eq_const
    · exact stdSimplex.δ_zero_eq_const
  have h₁ : (stdSimplex.δ i.rev : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫
      lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const k) =
        (SSet.const k : (Δ[0] : SSet.{u + 1}) ⟶ C) ≫ leftCylinderEndpoint i C := by
    rw [hd]
    apply CartesianMonoidalCategory.hom_ext
    · simp [leftCylinderEndpoint, SSet.comp_const]
      exact (lift_fst _ _).symm
    · simp [leftCylinderEndpoint, SSet.comp_const]
  change edgeEndpointPoint a i = _
  rw [h₀]
  change stdSimplex.δ i.rev ≫ actualSliceCoefficientBaseEdge j k = _
  rw [actualSliceCoefficientBaseEdge, ← Category.assoc, h₁, Category.assoc,
    ← curry_arrowEndpoint, curry_uncurry, SSet.const_comp]

/-- The interval of the bivariate coefficient family at a fixed parameter. -/
def actualSliceCoefficientCylinder
    (l : (Δ[1] : SSet.{u + 1}) ⟶
      (ihom (spaces.{u} ⊗ spaces.{u})).obj ((ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u}))
    (k : spaces.{u} _⦋0⦌) :
    spaces.{u} ⊗ (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u} :=
  ((lift (SSet.const k) (𝟙 spaces.{u}) : spaces.{u} ⟶ spaces.{u} ⊗ spaces.{u}) ▷
    (Δ[1] : SSet.{u + 1})) ≫ uncurry l

theorem actualSliceCoefficientCylinder_over
    (j : spaces.{u} ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u})
    (l : (Δ[1] : SSet.{u + 1}) ⟶
      (ihom (spaces.{u} ⊗ spaces.{u})).obj ((ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u}))
    (hl : l ≫ (ihom (spaces.{u} ⊗ spaces.{u})).map (targetEval spaces.{u}) =
      swapFamily (fst spaces.{u} spaces.{u} ≫ j)) (k : spaces.{u} _⦋0⦌) :
    actualSliceCoefficientCylinder l k ≫ targetEval spaces.{u} =
      snd spaces.{u} (Δ[1] : SSet.{u + 1}) ≫ actualSliceCoefficientBaseEdge j k := by
  rw [actualSliceCoefficientCylinder, Category.assoc, ← uncurry_natural_right, hl, swapFamily,
    uncurry_curry, uncurry_natural_left, actualSliceCoefficientBaseEdge]
  simp only [← Category.assoc]
  refine congrArg (· ≫ uncurry j) ?_
  apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]

/-- The source or target of the actual coefficient cylinder, regarded as a
functor into the strict arrow fiber over the corresponding base space. -/
def actualSliceCoefficientFiberFunctor
    (j : spaces.{u} ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u})
    (l : (Δ[1] : SSet.{u + 1}) ⟶
      (ihom (spaces.{u} ⊗ spaces.{u})).obj ((ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u}))
    (hl : l ≫ (ihom (spaces.{u} ⊗ spaces.{u})).map (targetEval spaces.{u}) =
      swapFamily (fst spaces.{u} spaces.{u} ≫ j)) (k : spaces.{u} _⦋0⦌)
    (i : Fin 2) :
    spaces.{u} ⟶ fixedTargetArrowFiber (edgeEndpointPoint (actualSliceCoefficientBaseEdge j k) i) :=
  pullback.lift (IntervalCorrespondence.intervalFace spaces.{u} i ≫ actualSliceCoefficientCylinder l k)
    (stdSimplex.isTerminalObj₀.from spaces.{u}) (by
      rw [Category.assoc, actualSliceCoefficientCylinder_over j l hl, ← Category.assoc]
      unfold IntervalCorrespondence.intervalFace
      rw [lift_snd, SSet.const_comp]
      exact (SSet.comp_const _ _).symm)

/-- Forgetting the slice coordinate recovers the literal restriction of the
raw bivariate section to the coefficient variable at the chosen base vertex. -/
theorem actualSliceCoefficientFiberFunctor_zero_fst
    (j : spaces.{u} ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u})
    (l : (Δ[1] : SSet.{u + 1}) ⟶
      (ihom (spaces.{u} ⊗ spaces.{u})).obj ((ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u}))
    (hl : l ≫ (ihom (spaces.{u} ⊗ spaces.{u})).map (targetEval spaces.{u}) =
      swapFamily (fst spaces.{u} spaces.{u} ≫ j)) (k : spaces.{u} _⦋0⦌) :
    actualSliceCoefficientFiberFunctor j l hl k 0 ≫ pullback.fst (targetEval spaces.{u})
        (edgeEndpointPoint (actualSliceCoefficientBaseEdge j k) 0) =
      (lift (SSet.const k) (𝟙 spaces.{u}) : spaces.{u} ⟶ spaces.{u} ⊗ spaces.{u}) ≫
        SSet.ι₀ ≫ uncurry l := by
  let C := spaces.{u}
  let m : C ⟶ C ⊗ C := lift (SSet.const k) (𝟙 C)
  have hface : IntervalCorrespondence.intervalFace C 0 ≫ (m ▷ (Δ[1] : SSet.{u + 1})) =
      m ≫ SSet.ι₀ := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [IntervalCorrespondence.intervalFace,
      SSet.ι₀, SSet.comp_const]
  unfold actualSliceCoefficientFiberFunctor actualSliceCoefficientCylinder
  rw [pullback.lift_fst, ← Category.assoc, hface, Category.assoc]

private theorem actualSliceCoefficientFiberFunctor_one_categoricalEquivalence
    (j : spaces.{u} ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u})
    (l : (Δ[1] : SSet.{u + 1}) ⟶
      (ihom (spaces.{u} ⊗ spaces.{u})).obj ((ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u}))
    (hj₀ : j ≫ arrowEndpoint spaces.{u} 0 = 𝟙 _)
    (hj₁ : j ≫ targetEval spaces.{u} = SSet.const (spaces.ofKan onePointSpace.{u}))
    (hl₀ : stdSimplex.δ 0 ≫ l = functionSpaceDiagramPoint (snd _ _ ≫ j))
    (hlp : l ≫ (ihom (spaces.{u} ⊗ spaces.{u})).map (targetEval spaces.{u}) =
      swapFamily (fst _ _ ≫ j))
    (k : spaces.{u} _⦋0⦌) :
    SSet.categoricalEquivalences (actualSliceCoefficientFiberFunctor j l hlp k 1) := by
  let C := spaces.{u}
  let p := targetEval C
  let a := actualSliceCoefficientBaseEdge j k
  let z := edgeEndpointPoint a 1
  let s : fixedTargetArrowFiber z ⟶ C := pullback.fst p z ≫ arrowEndpoint C 0
  have hs : SSet.categoricalEquivalences s := by
    apply SSet.categoricalEquivalences.of_precomp (overcategoryToFixedTargetArrowFiber z) _
      (categoricalEquivalences_overcategoryToFixedTargetArrowFiber z)
    change SSet.categoricalEquivalences
      (overcategoryToFixedTargetArrowFiber z ≫ pullback.fst (arrowEndpoint C 1) z ≫ arrowEndpoint C 0)
    rw [overcategoryToFixedTargetArrowFiber_source]
    dsimp only [z, a]
    have hz : edgeEndpointPoint (actualSliceCoefficientBaseEdge j k) 1 =
        SSet.const (spaces.ofKan onePointSpace.{u}) := by
      rw [actualSliceCoefficientBaseEdge_endpoint]
      change SSet.const ((j ≫ p).app (op ⦋0⦌) k) = _
      rw [hj₁]
      rfl
    rw [hz]
    exact categoricalEquivalences_simplicialOvercategoryProjection_of_isFinal isFinal_onePointSpace
  apply SSet.categoricalEquivalences.of_postcomp _ s hs
  change SSet.categoricalEquivalences (actualSliceCoefficientFiberFunctor j l hlp k 1 ≫
    pullback.fst p z ≫ arrowEndpoint C 0)
  have he : IntervalCorrespondence.intervalFace C 1 ≫ actualSliceCoefficientCylinder l k = j := by
    unfold actualSliceCoefficientCylinder
    let m : C ⟶ C ⊗ C := lift (SSet.const k) (𝟙 C)
    have hface : IntervalCorrespondence.intervalFace C 1 ≫ (m ▷ (Δ[1] : SSet.{u + 1})) =
        m ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [IntervalCorrespondence.intervalFace,
        SSet.ι₁, SSet.comp_const]
    change IntervalCorrespondence.intervalFace C 1 ≫ (m ▷ (Δ[1] : SSet.{u + 1})) ≫
      uncurry l = j
    -- Reassociate only the whiskered family, leaving the endpoint explicit.
    rw [← Category.assoc, hface, Category.assoc, uncurry_endpoint _ _ hl₀,
      ← Category.assoc, lift_snd, Category.id_comp]
  rw [← Category.assoc]
  unfold actualSliceCoefficientFiberFunctor
  rw [pullback.lift_fst, he, hj₀]
  exact SSet.categoricalEquivalences.id_mem _

set_option maxHeartbeats 800000 in
/-- At every parameter vertex the actual cylinder gives an inverse image
functor, with source the spaces and target the slice over the parameter. -/
theorem isInverseImageFunctor_actualSliceCoefficientFiberFunctor
    (j : spaces.{u} ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u})
    (l : (Δ[1] : SSet.{u + 1}) ⟶
      (ihom (spaces.{u} ⊗ spaces.{u})).obj ((ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u}))
    (hj₀ : j ≫ arrowEndpoint spaces.{u} 0 = 𝟙 _)
    (hj₁ : j ≫ targetEval spaces.{u} = SSet.const (spaces.ofKan onePointSpace.{u}))
    (hl₀ : stdSimplex.δ 0 ≫ l = functionSpaceDiagramPoint (snd _ _ ≫ j))
    (hlp : l ≫ (ihom (spaces.{u} ⊗ spaces.{u})).map (targetEval spaces.{u}) =
      swapFamily (fst _ _ ≫ j))
    (hl : IsCartesianEdge ((ihom (spaces.{u} ⊗ spaces.{u})).map (targetEval spaces.{u})) l)
    (k : spaces.{u} _⦋0⦌) :
    IsInverseImageFunctor (actualSliceCoefficientFiberFunctor j l hlp k 0) := by
  let C := spaces.{u}
  let p := targetEval C
  let a := actualSliceCoefficientBaseEdge j k
  let M := arrowPullbackCorrespondence a
  let B (i : Fin 2) := fixedTargetArrowFiber (edgeEndpointPoint a i)
  let F (i : Fin 2) : C ⟶ B i := actualSliceCoefficientFiberFunctor j l hlp k i
  let H := actualSliceCoefficientCylinder l k
  let J : C ⊗ (Δ[1] : SSet.{u + 1}) ⟶ M.total :=
    pullback.lift H (snd _ _) (actualSliceCoefficientCylinder_over j l hlp k)
  have hS : IntervalCorrespondence.intervalFace C 0 ≫ J = F 0 ≫ M.sourceInclusion := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.assoc]
      have h : M.sourceInclusion ≫ pullback.fst p a = pullback.fst p (edgeEndpointPoint a 0) :=
        ofEdge_sourceInclusion_fst p a
      exact (pullback.lift_fst _ _ _).symm.trans (congrArg (F 0 ≫ ·) h.symm)
    · rw [Category.assoc, pullback.lift_snd, Category.assoc]
      have h : M.sourceInclusion ≫ pullback.snd p a =
          SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
        change M.source ≫ pullback.fst M.projection _ ≫ M.projection = _
        rw [pullback.condition, SSet.comp_const, SSet.comp_const]
      rw [h, SSet.comp_const]
      exact lift_snd _ _
  have hT : IntervalCorrespondence.intervalFace C 1 ≫ J = F 1 ≫ M.targetInclusion := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.assoc]
      have h : M.targetInclusion ≫ pullback.fst p a = pullback.fst p (edgeEndpointPoint a 1) :=
        ofEdge_targetInclusion_fst p a
      exact (pullback.lift_fst _ _ _).symm.trans (congrArg (F 1 ≫ ·) h.symm)
    · rw [Category.assoc, pullback.lift_snd, Category.assoc]
      have h : M.targetInclusion ≫ pullback.snd p a =
          SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
        change M.target ≫ pullback.fst M.projection _ ≫ M.projection = _
        rw [pullback.condition, SSet.comp_const, SSet.comp_const]
      rw [h, SSet.comp_const]
      exact lift_snd _ _
  have hP : IsPullback (pullback.fst p a) M.projection p a := IsPullback.of_hasPullback _ _
  have hp := isCartesianFibration_targetEval isInfinityTopos_spaces.{u}
  have hM := isCartesianFibration_of_isPullback hP hp
  have hJ (x : C _⦋0⦌) :
      IsCartesianEdge M.projection (IntervalCorrespondence.intervalEdge x ≫ J) := by
    apply isCartesianEdge_of_isPullback hP
    rw [Category.assoc, pullback.lift_fst]
    let m : C ⟶ C ⊗ C := lift (SSet.const k) (𝟙 C)
    have hedge : IntervalCorrespondence.intervalEdge x ≫ (m ▷ (Δ[1] : SSet.{u + 1})) =
        IntervalCorrespondence.intervalEdge (m.app (op ⦋0⦌) x) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.const_comp]
    change IsCartesianEdge p (IntervalCorrespondence.intervalEdge x ≫
      (m ▷ (Δ[1] : SSet.{u + 1})) ≫ uncurry l)
    rw [← Category.assoc, hedge, ← comp_evalAtVertex]
    exact (isCartesianEdge_ihom_map_iff hp (C ⊗ C) l).1 hl _
  have hF : SSet.categoricalEquivalences (F 1) :=
    actualSliceCoefficientFiberFunctor_one_categoricalEquivalence j l hj₀ hj₁ hl₀ hlp k
  let : (B 0).Quasicategory :=
    (isInfinityTopos_targetEvalFiber isInfinityTopos_spaces.{u} (edgeVertex a 0)).quasicategory
  let : (B 1).Quasicategory :=
    (isInfinityTopos_targetEvalFiber isInfinityTopos_spaces.{u} (edgeVertex a 1)).quasicategory
  obtain ⟨g, hg⟩ := exists_arrowPullbackFunctor hp a
  obtain ⟨f, hf⟩ := exists_slicePullbackFunctor hp a
  have h₀ : SSet.categoricalEquivalences (𝟙 (B 0)) := SSet.categoricalEquivalences.id_mem _
  have hAssoc : (M.rechart (𝟙 (B 0)) (F 1) h₀ hF).IsAssociatedRight (F 0) := by
    refine ⟨⟨J, pullback.lift_snd _ _ _, ?_, hT⟩, hJ⟩
    simpa only [IntervalCorrespondence.sourceInclusion, IntervalCorrespondence.rechart,
      Category.id_comp] using hS
  have hCompare : AreEquivalentFunctors (F 0) g := by
    refine ⟨F 1, 𝟙 (B 0), hF, h₀, ?_⟩
    exact M.areHomotopic_rechart_right hM h₀ hF hg hAssoc
  have hEq := (equivalent_to_strictFiberPullback a hg hf).trans hCompare.symm
  have hi := isInverseImageFunctor_slicePullback isInfinityTopos_spaces.{u} a hf
  let := quasicategory_simplicialOvercategory (edgeEndpointPoint a 0)
  let := quasicategory_simplicialOvercategory (edgeEndpointPoint a 1)
  exact ⟨hEq.preservesSmallColimits_iff.mp hi.1, hEq.isLeftExact_iff.mp hi.2⟩

end
end HigherToposTheory.ToposShape
