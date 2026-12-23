module

public import HigherToposTheory.Chapter6.LTopPushouts
public import HigherToposTheory.Chapter6.SlicePushouts
public import HigherToposTheory.Chapter6.SliceClassifyingTopos
import HigherToposTheory.Chapter6.SliceInverseImages
import LeanFormalizations.Quasicategories.EquivalenceCoreCategoricalEquivalence
import LeanFormalizations.Quasicategories.InternalHomPushout
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import LeanFormalizations.Quasicategories.KanPullbackCospans

/-!
# Slices of ∞-topoi and pushouts in `LTop`

-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

open SliceClassification

noncomputable section

/-! ### Restriction along monomorphisms -/

private theorem categoricalEquivalences_iso_hom {A B : SSet.{u}} (e : A ≅ B) :
    categoricalEquivalences e.hom :=
  categoricalEquivalences.of_isIso _

private theorem isIsofibration_of_comp_mono {A B C : SSet.{u}} {f : A ⟶ B} {j : B ⟶ C} [Mono j]
    (h : quasicategoryIsofibrations (f ≫ j)) : quasicategoryIsofibrations f := by
  have key {K L : SSet.{u}} {a : K ⟶ L} (ha : HasLiftingProperty a (f ≫ j)) :
      HasLiftingProperty a f := by
    refine ⟨fun {s t} sq ↦ ?_⟩
    have sq' : CommSq s a (f ≫ j) (t ≫ j) := ⟨by rw [← Category.assoc, sq.w, Category.assoc]⟩
    exact ⟨⟨⟨sq'.lift, sq'.fac_left,
      (cancel_mono j).1 (by rw [Category.assoc, sq'.fac_right])⟩⟩⟩
  rw [quasicategoryIsofibrations_iff, innerFibration_iff] at h ⊢
  exact ⟨fun _ _ a ha ↦ key (h.1 a ha), key h.2⟩

/-- A full subcategory which is closed under equivalences is included by an isofibration. -/
private theorem isIsofibration_fullSubcategory_ι {C : SSet.{u}} [C.Quasicategory]
    (P : ObjectProperty C.HomotopyCategory) (hP : ∀ {v w}, (v ≅ w) → P v → P w) :
    quasicategoryIsofibrations (fullSubcategory C P).ι := by
  refine (quasicategoryIsofibrations_iff _).2 ⟨innerFibration_fullSubcategory_ι P,
    ⟨fun {s b} sq ↦ ?_⟩⟩
  have h₀ : P (HomotopyCategory.mk (b.app (op ⦋0⦌) coherentIso.x₀)) := by
    have h := congrArg SSet.yonedaEquiv sq.w
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, coherentIso.sourceInclusion_eq_const,
      SSet.yonedaEquiv_const] at h
    rw [← h]
    exact (mem_fullSubcategory_obj_zero P _).1 (SSet.yonedaEquiv s).property
  have h₁ : P (HomotopyCategory.mk (b.app (op ⦋0⦌) coherentIso.x₁)) := by
    have : IsIso (HomotopyCategory.homMk coherentIso.hom.{u}) :=
      (isIso_homMk_iff_nonempty_invStruct _).2 ⟨coherentIso.invStructHom⟩
    exact hP ((mapHomotopyCategory b).mapIso (asIso (HomotopyCategory.homMk coherentIso.hom))) h₀
  have hb : Subcomplex.range b ≤ fullSubcategory C P := by
    refine range_le_fullSubcategory_of_vertices _ _ fun z ↦ ?_
    have hz : z = coherentIso.x₀ ∨ z = coherentIso.x₁ := by
      have hw : ∀ w : WalkingIso.{u}, w = WalkingIso.zero ∨ w = WalkingIso.one := by
        rintro ⟨⟨b⟩⟩
        cases b
        · exact Or.inl rfl
        · exact Or.inr rfl
      exact (hw (nerveEquiv z)).imp (nerveEquiv.injective ·) (nerveEquiv.injective ·)
    obtain rfl | rfl := hz
    · exact h₀
    · exact h₁
  exact ⟨⟨⟨Subcomplex.lift b hb, (cancel_mono (fullSubcategory C P).ι).1
    (by rw [Category.assoc, Subcomplex.lift_ι, sq.w]), Subcomplex.lift_ι _ _⟩⟩⟩

/-- Inverse image functors are closed under natural equivalences. -/
private theorem isIsofibration_inverseImageFunctors_ι {M Z : SSet.{u + 1}} [Z.Quasicategory]
    (hM : IsInfinityTopos.{u, u + 1} M) :
    quasicategoryIsofibrations (inverseImageFunctors M Z).ι := by
  have := functorSimplicialSet_quasicategory M Z
  obtain ⟨P, hP⟩ := exists_inverseImageFunctors_eq M Z
  have hP' (v : ((ihom M).obj Z) _⦋0⦌) : P (HomotopyCategory.mk v) ↔
      IsInverseImageFunctor ((functionSpaceVertexEquiv M Z).symm v) := by
    rw [← mem_inverseImageFunctors, hP, mem_fullSubcategory_obj_zero]
  rw [hP]
  refine isIsofibration_fullSubcategory_ι P fun {v w} e hv ↦ ?_
  obtain ⟨v, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective v
  obtain ⟨w, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective w
  obtain ⟨f, rfl⟩ := (functionSpaceVertexEquiv M Z).surjective v
  obtain ⟨g, rfl⟩ := (functionSpaceVertexEquiv M Z).surjective w
  refine (hP' _).2 ?_
  have hf := (hP' _).1 hv
  rw [Equiv.symm_apply_apply, isInverseImageFunctor_iff_isLTopMorphism hM] at hf ⊢
  refine (isLTopMorphism_iff_of_areHomotopic ?_).1 hf
  exact ⟨by
    rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
    exact e⟩

/-- Restriction of inverse image functors along a monomorphism is an isofibration. -/
theorem isIsofibration_inverseImageRestriction {X M Z : SSet.{u + 1}} [Z.Quasicategory]
    (hM : IsInfinityTopos.{u, u + 1} M) {i : X ⟶ M} [Mono i] (hi : IsInverseImageFunctor i) :
    quasicategoryIsofibrations (inverseImageRestriction hi Z) := by
  apply isIsofibration_of_comp_mono (j := (inverseImageFunctors X Z).ι)
  rw [inverseImageRestriction_ι]
  exact quasicategoryIsofibrations.comp_mem _ _ (isIsofibration_inverseImageFunctors_ι hM)
    (quasicategoryIsofibrations_pre_of_mono i Z)

section SectionSquare

variable {X Y M D Z : SSet.{u + 1}} {g : X ⟶ Y} {i : X ⟶ M} {r : Y ⟶ D} {k : M ⟶ D}
  (hg : IsInverseImageFunctor g) (hi : IsInverseImageFunctor i) (hr : IsInverseImageFunctor r)
  (hk : IsInverseImageFunctor k) (w : g ≫ r = i ≫ k) {U : X _⦋0⦌} {o : M _⦋0⦌}
  (α : Edge o (i.app (op ⦋0⦌) U)) (ho : IsFinal M o)

include w in
private theorem square_vertex :
    k.app (op ⦋0⦌) (i.app (op ⦋0⦌) U) = r.app (op ⦋0⦌) (g.app (op ⦋0⦌) U) :=
  (ConcreteCategory.congr_hom (congr_app w (op ⦋0⦌)) U).symm

include w hi hr in
private theorem inverseImageRestriction_square :
    inverseImageRestriction hk Z ≫ inverseImageRestriction hi Z =
      inverseImageRestriction hr Z ≫ inverseImageRestriction hg Z := by
  apply (cancel_mono (inverseImageFunctors X Z).ι).1
  simp only [Category.assoc, inverseImageRestriction_ι, inverseImageRestriction_ι_assoc]
  have h {A B C : SSet.{u + 1}} (a : A ⟶ B) (b : B ⟶ C) :
      (pre b).app Z ≫ (pre a).app Z = (pre (a ≫ b)).app Z := by
    rw [pre_map]
    rfl
  rw [h, h, w]

/-- The image under `k` of a section over `M`, as a section over `D`. -/
def squareSection : Edge (k.app (op ⦋0⦌) o) (r.app (op ⦋0⦌) (g.app (op ⦋0⦌) U)) :=
  (α.map k).ofEq rfl (square_vertex w)

theorem squareSection_edge : (squareSection w α).edge = k.app (op ⦋1⦌) α.edge := by
  rfl

/-- The comparison functors to the pairs of an inverse image functor and a section are compatible
with a strictly commutative square. -/
private theorem sectionComparison_square {m : sectionPairs (g.app (op ⦋0⦌) U) Z ⟶ sectionPairs U Z}
    (h₁ : m ≫ pullback.fst _ _ = pullback.fst _ _)
    (h₂ : m ≫ pullback.snd _ _ = pullback.snd _ _ ≫ inverseImageRestriction hg Z) :
    inverseImageRestriction hk Z ≫ sectionComparison hi α ho Z =
      sectionComparison hr (squareSection w α) (hk.isFinal ho) Z ≫ m := by
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, h₁, sectionComparison_fst, sectionComparison_fst]
    apply (cancel_mono (pointedObjects Z).ι).1
    rw [Category.assoc, inverseImagePointedEvaluation_ι, inverseImagePointedEvaluation_ι,
      inverseImageRestriction_ι_assoc]
    refine congrArg (_ ≫ ·) ?_
    have h : SSet.yonedaEquiv.symm (squareSection w α).edge = SSet.yonedaEquiv.symm α.edge ≫ k := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rfl
    rw [h, pre_map]
    rfl
  · rw [Category.assoc, Category.assoc, h₂, sectionComparison_snd, sectionComparison_snd_assoc]
    exact inverseImageRestriction_square hg hi hr hk w

/-- The pairs on maximal Kan complexes. -/
private theorem isPullback_core_sectionPairs (hZ : IsInfinityTopos.{u, u + 1} Z)
    {m : sectionPairs (g.app (op ⦋0⦌) U) Z ⟶ sectionPairs U Z}
    (hm : IsPullback m (pullback.snd _ _) (pullback.snd _ _) (inverseImageRestriction hg Z)) :
    IsPullback (equivalenceCoreMap m)
      (equivalenceCoreMap (pullback.snd (pointedObjectsTarget Z) (inverseImageEvaluation _ Z)))
      (equivalenceCoreMap (pullback.snd (pointedObjectsTarget Z) (inverseImageEvaluation U Z)))
      (inverseImageCoreRestriction hg Z) := by
  have := IsInfinityTopos.quasicategory_ambient hZ
  have := quasicategory_inverseImageFunctors X Z
  have := quasicategory_inverseImageFunctors Y Z
  have : (sectionPairs U Z).Quasicategory := quasicategory_sectionPairs hZ U
  have : (sectionPairs (g.app (op ⦋0⦌) U) Z).Quasicategory := quasicategory_sectionPairs hZ _
  refine IsPullback.of_right (h₁₂ := (equivalenceCore _).ι) (h₂₂ := (equivalenceCore _).ι)
    (v₁₃ := pullback.snd _ _) ?_ ?_ (isLeftFibration_sectionPairs_snd hZ U).isPullback_equivalenceCoreMap
  · rw [inverseImageCoreRestriction, equivalenceCoreMap_ι, equivalenceCoreMap_ι]
    exact (isLeftFibration_sectionPairs_snd hZ _).isPullback_equivalenceCoreMap.paste_horiz hm
  · exact (equivalenceCoreFunctor.map_comp m _).symm.trans
      ((congrArg equivalenceCoreMap hm.w).trans (equivalenceCoreFunctor.map_comp _ _))

/-- **The homotopy pullback of mapping spaces.** Suppose that inverse image functors `M ⟶ Z` are the
pairs of `φ : X ⟶ Z` and an arrow `1 ⟶ φ(U)`, and that inverse image functors `D ⟶ Z` are the pairs
of `ψ : Y ⟶ Z` and an arrow `1 ⟶ ψ(g(U))`, by the same section. Then the mapping space from `D` is
the strict pullback of the ones from `M` and `Y`, if the restriction from `M` to `X` is a
fibration. -/
private theorem exists_map_pullback_core [M.Quasicategory] [D.Quasicategory]
    (hZ : IsInfinityTopos.{u, u + 1} Z)
    (hfib : Fibration (inverseImageCoreRestriction hi Z))
    (hM : categoricalEquivalences (sectionComparison hi α ho Z))
    (hD : categoricalEquivalences
      (sectionComparison hr (squareSection w α) (hk.isFinal ho) Z)) :
    ∃ c : inverseImageCore D Z ⟶
        pullback (inverseImageCoreRestriction hi Z) (inverseImageCoreRestriction hg Z),
      HasSimplicialHomotopyInverse c ∧
      c ≫ pullback.fst _ _ = inverseImageCoreRestriction hk Z ∧
      c ≫ pullback.snd _ _ = inverseImageCoreRestriction hr Z := by
  have := IsInfinityTopos.quasicategory_ambient hZ
  have := quasicategory_inverseImageFunctors X Z
  have := quasicategory_inverseImageFunctors Y Z
  have := quasicategory_inverseImageFunctors M Z
  have := quasicategory_inverseImageFunctors D Z
  have : (sectionPairs U Z).Quasicategory := quasicategory_sectionPairs hZ U
  have : (sectionPairs (g.app (op ⦋0⦌) U) Z).Quasicategory := quasicategory_sectionPairs hZ _
  have := kanComplex_inverseImageCore X Z
  have := kanComplex_inverseImageCore Y Z
  have := kanComplex_inverseImageCore M Z
  have := kanComplex_inverseImageCore D Z
  have := equivalenceCore_kanComplex (sectionPairs U Z)
  have := equivalenceCore_kanComplex (sectionPairs (g.app (op ⦋0⦌) U) Z)
  obtain ⟨m, h₁, hm⟩ := exists_isPullback_sectionPairs hg U Z
  have hP := isPullback_core_sectionPairs hg hZ hm
  let q : (equivalenceCore (sectionPairs U Z) : SSet.{u + 1}) ⟶ inverseImageCore X Z :=
    equivalenceCoreMap (pullback.snd (pointedObjectsTarget Z) (inverseImageEvaluation U Z))
  have hq : Fibration q := (isLeftFibration_sectionPairs_snd hZ U).fibration_equivalenceCoreMap
  let Φ : inverseImageCore M Z ⟶ (equivalenceCore (sectionPairs U Z) : SSet.{u + 1}) :=
    equivalenceCoreMap (sectionComparison hi α ho Z)
  have hΦ : HasSimplicialHomotopyInverse Φ :=
    hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences hM
  have hΦq : Φ ≫ q = inverseImageCoreRestriction hi Z :=
    (equivalenceCoreFunctor.map_comp _ _).symm.trans
      (congrArg equivalenceCoreMap (sectionComparison_snd _ _ _ _))
  let Ψ : inverseImageCore D Z ⟶
      (equivalenceCore (sectionPairs (g.app (op ⦋0⦌) U) Z) : SSet.{u + 1}) :=
    equivalenceCoreMap (sectionComparison hr (squareSection w α) (hk.isFinal ho) Z)
  have hΨ : HasSimplicialHomotopyInverse Ψ :=
    hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences hD
  let c : inverseImageCore D Z ⟶
      pullback (inverseImageCoreRestriction hi Z) (inverseImageCoreRestriction hg Z) :=
    pullback.lift (inverseImageCoreRestriction hk Z) (inverseImageCoreRestriction hr Z)
      ((equivalenceCoreFunctor.map_comp _ _).symm.trans
        ((congrArg equivalenceCoreMap (inverseImageRestriction_square hg hi hr hk w)).trans
          (equivalenceCoreFunctor.map_comp _ _)))
  refine ⟨c, ?_, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  let e := kanPullbackMapOver Φ hΦq (inverseImageCoreRestriction hg Z)
  have he : HasSimplicialHomotopyInverse e :=
    hasSimplicialHomotopyInverse_pullbackMap_of_kanFibrations Φ hΦq _ hΦ
  have hce : c ≫ e = Ψ ≫ hP.isoPullback.hom := by
    apply pullback.hom_ext
    · refine Eq.trans ?_ ((congrArg (Ψ ≫ ·) hP.isoPullback_hom_fst).symm.trans
        (Category.assoc _ _ _).symm)
      refine (Category.assoc _ _ _).trans ((congrArg (c ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Φ) (pullback.lift_fst _ _ _)).trans ?_)
      exact (equivalenceCoreFunctor.map_comp _ _).symm.trans ((congrArg equivalenceCoreMap
        (sectionComparison_square hg hi hr hk w α ho h₁ hm.w)).trans
          (equivalenceCoreFunctor.map_comp _ _))
    · refine Eq.trans ?_ ((congrArg (Ψ ≫ ·) hP.isoPullback_hom_snd).symm.trans
        (Category.assoc _ _ _).symm)
      refine (Category.assoc _ _ _).trans ((congrArg (c ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
      refine (pullback.lift_snd _ _ _).trans ?_
      exact (congrArg equivalenceCoreMap (sectionComparison_snd _ _ _ _)).symm.trans
        (equivalenceCoreFunctor.map_comp _ _)
  have : (pullback (inverseImageCoreRestriction hi Z) (inverseImageCoreRestriction hg Z)).KanComplex :=
    have := kanFibration_pullback_snd (inverseImageCoreRestriction hi Z)
      (inverseImageCoreRestriction hg Z)
    isFibrant_of_fibration (pullback.snd _ _)
  have : (pullback q (inverseImageCoreRestriction hg Z)).KanComplex :=
    have := kanFibration_pullback_snd q (inverseImageCoreRestriction hg Z)
    isFibrant_of_fibration (pullback.snd _ _)
  rw [← categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan] at he hΨ ⊢
  refine categoricalEquivalences.of_postcomp _ _ he ?_
  rw [hce]
  exact categoricalEquivalences.comp_mem _ _ hΨ
    (categoricalEquivalences_iso_hom hP.isoPullback)

end SectionSquare

end

end HigherToposTheory
