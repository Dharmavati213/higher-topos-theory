module

public import HigherToposTheory.Chapter3.CartesianMappingSimplexBaseChange
import all HigherToposTheory.Chapter3.CartesianMappingSimplexComparison
public import HigherToposTheory.Chapter2.CartesianFibrations
public import LeanFormalizations.Quasicategories.CovariantMappingSimplexInnerHorn
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import LeanFormalizations.Quasicategories.BoundaryFactorization
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration
import LeanFormalizations.Quasicategories.CategoricalAnodyneSequential
import LeanFormalizations.Quasicategories.SimplicialSlicePullbackLifting
import LeanFormalizations.Quasicategories.SimplicialDependentProduct
public import HigherToposTheory.Chapter2.InnerAnodyneRightFibrationExtension
import all HigherToposTheory.Chapter2.InnerAnodyneRightFibrationExtension
public import LeanFormalizations.Quasicategories.SimplicialSlicePullbackLifting
import all LeanFormalizations.Quasicategories.OneSidedFibrationFiberwiseEquivalence
import LeanFormalizations.Quasicategories.InnerAnodyneVertices

/-!
# Pullbacks of inner anodyne extensions

The pullback of an inner anodyne map along a Cartesian fibration is a categorical
equivalence. For horn inclusions, the Cartesian mapping simplex comparison
reduces the claim to the corresponding horn computation for covariant mapping
simplices. The pullback of an inner anodyne map along a left fibration is also
left anodyne. Combining this with strict extension of left fibrations gives
compatible left anodyne vertex replacements across an inner anodyne map.

These are the inner-anodyne cases of
[Hebestreit–Heuts–Ruit, Propositions 5.9 and 5.12](https://arxiv.org/pdf/2111.00069#page=28).
-/

public section

section

open CategoryTheory Limits MorphismProperty SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

private theorem categoricalEquivalences_pullbackFst_of_isoCospans
    {A B C A' B' C' : SSet.{u}} {f : A ⟶ C} {g : B ⟶ C} {f' : A' ⟶ C'} {g' : B' ⟶ C'}
    (e : A ≅ A') (d : B ≅ B') (c : C ≅ C')
    (hf : f ≫ c.hom = e.hom ≫ f') (hg : g ≫ c.hom = d.hom ≫ g') :
    categoricalEquivalences (pullback.fst f g) ↔ categoricalEquivalences (pullback.fst f' g') := by
  let p := pullback.map f g f' g' e.hom d.hom c.hom hf hg
  have hp : p ≫ pullback.fst f' g' = pullback.fst f g ≫ e.hom :=
    pullback.lift_fst _ _ _
  rw [← categoricalEquivalences.cancel_right_of_respectsIso (pullback.fst f g) e.hom, ← hp]
  exact categoricalEquivalences.cancel_left_of_respectsIso p _

private theorem categoricalEquivalences_pullbackFst_op
    {A B C : SSet.{u}} (f : A ⟶ C) (g : B ⟶ C) :
    categoricalEquivalences (pullback.fst f g) ↔
      categoricalEquivalences (pullback.fst (opFunctor.map f) (opFunctor.map g)) := by
  let F := opFunctor.{u}
  let : opFunctor.{u}.IsEquivalence := opEquivalence.isEquivalence_functor
  let e := PreservesPullback.iso F f g
  have he : e.hom ≫ pullback.fst (F.map f) (F.map g) = F.map (pullback.fst f g) :=
    PreservesPullback.iso_hom_fst F f g
  rw [← categoricalEquivalences_op_iff (pullback.fst f g)]
  change categoricalEquivalences (F.map (pullback.fst f g)) ↔ _
  rw [← he]
  exact categoricalEquivalences.cancel_left_of_respectsIso e.hom _

set_option backward.isDefEq.respectTransparency false in
private theorem categoricalEquivalences_horn_pullback_cartesianMappingSimplex
    {n : ℕ} (D : (Fin (n + 2))ᵒᵖ ⥤ SSet.{u}) (k : Fin (n + 2))
    (hk₀ : 0 < k) (hk₁ : k < Fin.last (n + 1)) :
    categoricalEquivalences (pullback.fst (cartesianMappingSimplexProjection D) (horn (n + 1) k).ι) := by
  let F := opFunctor.{u}
  let : opFunctor.{u}.IsEquivalence := opEquivalence.isEquivalence_functor
  let M := cartesianMappingSimplex D
  let q := cartesianMappingSimplexProjection D
  let H := opHornIso.{u} (n + 1) k
  let comparison := cartesianMappingSimplexOppositeComparison D (𝟙 M)
  let : IsIso comparison := by
    unfold comparison cartesianMappingSimplexOppositeComparison
    rw [Category.comp_id]
    infer_instance
  let d : F.obj M ≅ covariantMappingSimplex (cartesianMappingSimplexCovariantDiagram D) :=
    (asIso comparison).symm
  let e := stdSimplex.opIso.{u} ⦋n + 1⦌
  have hd : F.map q ≫ e.hom = d.hom ≫ covariantMappingSimplexProjection
      (cartesianMappingSimplexCovariantDiagram D) := by
    apply (cancel_epi comparison).1
    change comparison ≫ cartesianMappingSimplexOppositeBaseMap q = _
    rw [cartesianMappingSimplexOppositeComparison_overBase D q (𝟙 M) (Category.id_comp q),
      ← Category.assoc, show comparison ≫ d.hom = 𝟙 _ from (asIso comparison).hom_inv_id,
      Category.id_comp]
  have hh : F.map (horn (n + 1) k).ι ≫ e.hom = H.hom.left ≫ (horn (n + 1) k.rev).ι :=
    Arrow.w H.hom
  have hkRev₀ : 0 < k.rev := by
    have h : k.rev ≠ 0 := by
      intro hzero
      have := congrArg Fin.rev hzero
      simp at this
      exact hk₁.ne this
    exact Fin.pos_iff_ne_zero.2 h
  have hkRev₁ : k.rev < Fin.last (n + 1) := by
    apply Fin.lt_last_iff_ne_last.2
    intro hlast
    have := congrArg Fin.rev hlast
    simp at this
    exact hk₀.ne' this
  apply (categoricalEquivalences_pullbackFst_op q _).2
  exact (categoricalEquivalences_pullbackFst_of_isoCospans d (asIso H.hom.left) e hd hh).2
    (innerAnodyneExtensions_covariantMappingSimplex_horn
      (cartesianMappingSimplexCovariantDiagram D) k.rev hkRev₀ hkRev₁).categoricalEquivalence

private theorem categoricalEquivalences_horn_pullback_cartesianFibration
    {n : ℕ} {X : SSet.{u}} {p : X ⟶ Δ[n + 1]} (hp : IsCartesianFibration p)
    (k : Fin (n + 2)) (hk₀ : 0 < k) (hk₁ : k < Fin.last (n + 1)) :
    categoricalEquivalences (pullback.fst p (horn (n + 1) k).ι) := by
  obtain ⟨D, q, hq⟩ := exists_cartesianMappingSimplexQuasiEquivalence hp
  let h := (horn (n + 1) k).ι
  have hf : categoricalEquivalences (baseChangeMap hq.overBase h) :=
    hq.categoricalEquivalences_baseChangeMap h
  have htotal : categoricalEquivalences q := categoricalEquivalence_cartesianMappingSimplexQuasiEquivalence hq
  exact categoricalEquivalences.of_precomp (baseChangeMap hq.overBase h) (pullback.fst p h) hf (by
    rw [baseChangeMap_fst]
    exact categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences_horn_pullback_cartesianMappingSimplex D k hk₀ hk₁) htotal)

open MonoidalClosed

private theorem categoricalFibrations_llp_eq_categoricalAnodyneExtensions :
    categoricalFibrations.{u}.llp = categoricalAnodyneExtensions.{u} := by
  apply le_antisymm
  · intro A B f hf
    refine ⟨?_, (categoricalEquivalences_iff_pre f).2 ?_⟩
    · rw [← SSet.boundary_rlp_llp_eq_monomorphisms, ← SSet.rlp_monomorphisms]
      intro U V p hp
      exact hf p (fun _ _ i hi ↦ hp i hi.1)
    · intro Q hQ
      apply categoricalEquivalence_of_rlp_monomorphisms
      intro U V j hj
      let : Mono j := hj
      have ht := categoricalFibrations_of_quasicategoryIsofibrations
        (quasicategoryIsofibrations_pre_of_mono j Q)
      exact hasLiftingProperty_pre_swap j f (hf _ ht)
  · intro A B f hf U V p hp
    exact hp f hf

/-- A pullback of an inner anodyne extension along a Cartesian fibration is a categorical equivalence. -/
theorem categoricalEquivalences_pullback_innerAnodyne_cartesianFibration
    {A X Y : SSet.{u}} {f : A ⟶ Y} (p : X ⟶ Y) (hf : innerAnodyneExtensions f)
    (hp : IsCartesianFibration p) : categoricalEquivalences (pullback.fst p f) := by
  let I : Over.mk f ⟶ Over.mk (𝟙 Y) := Over.homMk f (by simp)
  let m := ((Over.pullback p).map I).left
  have hCat : categoricalAnodyneExtensions m := by
    rw [← categoricalFibrations_llp_eq_categoricalAnodyneExtensions]
    apply (slicePullback_llp_iff_generators p innerHornInclusions categoricalFibrations).2 _ I hf
    rintro U V j ⟨k, hk₀, hk₁⟩ b
    rw [categoricalFibrations_llp_eq_categoricalAnodyneExtensions]
    let j := (horn _ k).ι
    let q := pullback.fst b p
    let i : Over.mk (j ≫ b) ⟶ Over.mk b := Over.homMk j rfl
    have hq : IsCartesianFibration q :=
      isCartesianFibration_of_isPullback (IsPullback.of_hasPullback b p).flip hp
    let e := pullbackRightPullbackFstIso b p j
    have he : e.inv ≫ pullback.snd j q = ((Over.pullback p).map i).left := by
      apply pullback.hom_ext <;> simp [e, i, q, Over.pullback_map_left]
    have hqHorn := categoricalEquivalences_horn_pullback_cartesianFibration hq k hk₀ hk₁
    have hqSwap : categoricalEquivalences (pullback.snd j q) := by
      rw [← pullbackSymmetry_hom_comp_fst j q]
      exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _) hqHorn
    have hqAnodyne : categoricalAnodyneExtensions ((Over.pullback p).map i).left := by
      rw [← he]
      exact ⟨mono_comp _ _, categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _) hqSwap⟩
    exact hqAnodyne
  have he : m ≫ pullback.snd (𝟙 Y) p = pullback.snd f p := by
    simp [m, I, Over.pullback_map_left]
  rw [← pullbackSymmetry_hom_comp_snd p f, ← he]
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
    (categoricalEquivalences.comp_mem _ _ hCat.2 (categoricalEquivalences.of_isIso _))

/-- A pullback of an inner anodyne extension along a left fibration is a categorical equivalence. -/
theorem categoricalEquivalences_pullback_innerAnodyne_leftFibration
    {A X Y : SSet.{u}} {f : A ⟶ Y} (p : X ⟶ Y) (hf : innerAnodyneExtensions f)
    (hp : leftFibrations p) : categoricalEquivalences (pullback.fst p f) := by
  apply (categoricalEquivalences_pullbackFst_op p f).2
  have hp' : rightFibrations (opFunctor.map p) := (leftFibrations_iff_op_rightFibrations p).1 hp
  have hCart := ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1
    ((isRightFibration_iff_rightFibrations _).2 hp')).1
  exact categoricalEquivalences_pullback_innerAnodyne_cartesianFibration _ (innerAnodyneExtensions_op hf) hCart

end HigherToposTheory

end

section

open CategoryTheory Limits MorphismProperty Opposite SSet
open scoped Simplicial
open LeanFormalizations.Quasicategories

universe u

namespace HigherToposTheory

private theorem leftAnodyne_pullback_innerHorn_of_leftFibration
    {n : ℕ} (k : Fin (n + 2)) (hk₀ : 0 < k) (hk₁ : k < Fin.last (n + 1))
    {Q : SSet.{u}} (q : Q ⟶ Δ[n + 1]) (hq : leftFibrations q) :
    leftAnodyneExtensions (pullback.snd (horn (n + 1) k).ι q) := by
  let a := (horn (n + 1) k).ι
  let X := pullback a q
  let x : X ⟶ Λ[n + 1, k] := pullback.fst a q
  let d : X ⟶ Q := pullback.snd a q
  have hx : leftFibrations x := leftFibrations.of_isPullback (IsPullback.of_hasPullback a q).flip hq
  let D := factorizationData leftAnodyneExtensions leftFibrations d
  let F : MapFactorizationData leftAnodyneExtensions leftFibrations (x ≫ a) :=
    { Z := D.Z
      i := D.i
      p := D.p ≫ q
      fac := by rw [← Category.assoc, D.fac]; exact pullback.condition.symm
      hi := D.hi
      hp := leftFibrations.comp_mem _ _ D.hp hq }
  let j := factoredBaseChangeUnit a x F
  have hj : leftAnodyneExtensions j.left := leftAnodyne_innerHorn_unit k hk₀ hk₁ x hx F
  let M : Over (Δ[n + 1] : SSet.{u}) := Over.mk F.p
  let N : Over (Δ[n + 1] : SSet.{u}) := Over.mk q
  let v : M ⟶ N := Over.homMk D.p rfl
  let W := (Over.pullback a).obj N
  let r := (Over.pullback a).map v
  let e : pullback q a ≅ X := pullbackSymmetry _ _
  let w : Over.mk x ≅ W := Over.isoMk e.symm (by
    change e.inv ≫ pullback.snd q a = x
    exact pullbackSymmetry_inv_comp_snd _ _)
  have hwr : j ≫ r = w.hom := by
    apply Over.OverMorphism.ext
    change j.left ≫ ((Over.pullback a).map v).left = e.inv
    apply pullback.hom_ext
    · change (j.left ≫ r.left) ≫ pullback.fst q a = e.inv ≫ pullback.fst q a
      have hfst : r.left ≫ pullback.fst q a = pullback.fst F.p a ≫ D.p := by
        simp [r, v, M, N, Over.pullback_map_left]
      rw [Category.assoc, hfst, ← Category.assoc, factoredBaseChangeUnit_fst]
      exact D.fac.trans (pullbackSymmetry_inv_comp_fst _ _).symm
    · change (j.left ≫ r.left) ≫ W.hom = e.inv ≫ pullback.snd q a
      rw [Category.assoc, Over.w r]
      exact (factoredBaseChangeUnit_snd a x F).trans (pullbackSymmetry_inv_comp_snd _ _).symm
  have hjZ : leftFibrations ((Over.pullback a).obj M).hom := leftFibrations.pullback_snd _ _ F.hp
  have hrFib : ∀ z : (Δ[0] : SSet.{u}) ⟶ Λ[n + 1, k],
      IsIso (toKanHomotopyCategory.map ((Over.pullback z).map r).left) := by
    intro z
    let H := Over.pullback z ⋙ Over.forget (Δ[0] : SSet.{u}) ⋙ toKanHomotopyCategory
    let : IsIso (H.map j) := kanIso_pullback_of_leftAnodyne_of_leftFibrations j hx hjZ hj z
    have hrw : IsIso (H.map j ≫ H.map r) := by
      rw [← H.map_comp, hwr]
      infer_instance
    exact IsIso.of_isIso_comp_left (H.map j) (H.map r)
  have hR := rlp_monomorphisms_of_leftFibration_comparison r
    (leftFibrations.of_isPullback (pullback_comparison_isPullback a v).flip D.hp)
    (leftFibrations.pullback_snd _ _ hq) hrFib
  have hLift : (monomorphisms SSet.{u}).rlp D.p := by
    apply rlp_monomorphisms_of_leftFibrations_of_trivial_vertexFibers _ D.hp
    intro y
    have hv : SSet.yonedaEquiv (y ≫ q) ∈ (horn (n + 1) k).obj (op ⦋0⦌) := by
      obtain ⟨⟨v, hv⟩, hval⟩ := (innerAnodyneExtensions.horn_ι hk₀ hk₁).bijective_app_zero.2
        (SSet.yonedaEquiv (y ≫ q))
      change v = SSet.yonedaEquiv (y ≫ q) at hval
      exact hval ▸ hv
    let yr : (Δ[0] : SSet.{u}) ⟶ Λ[n + 1, k] := SSet.yonedaEquiv.symm ⟨SSet.yonedaEquiv (y ≫ q), hv⟩
    have hyr : yr ≫ a = y ≫ q := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rfl
    let yw := pullback.lift y yr hyr.symm
    have hs : IsPullback (pullback.fst r.left yw ≫ pullback.fst F.p a)
        (pullback.snd r.left yw) D.p y := by
      have comp := (IsPullback.of_hasPullback r.left yw).paste_horiz
        (pullback_comparison_isPullback a v).flip
      change IsPullback _ _ D.p (yw ≫ pullback.fst q a) at comp
      rwa [pullback.lift_fst] at comp
    let T := (monomorphisms SSet.{u}).rlp
    let pt := stdSimplex.isTerminalObj₀.{u}.uniqueUpToIso terminalIsTerminal
    have he : terminal.from (pullback D.p y) =
        hs.isoPullback.inv ≫ pullback.snd r.left yw ≫ pt.hom :=
      terminalIsTerminal.hom_ext _ _
    rw [he]
    exact T.comp_mem _ _ (T.of_isIso _)
      (T.comp_mem _ _ (T.of_isPullback (IsPullback.of_hasPullback r.left yw) hR) (T.of_isIso _))
  have : Mono d := inferInstanceAs (Mono (pullback.snd a q))
  have := hLift d inferInstance
  exact leftFibrations.llp.of_retract (RetractArrow.ofLeftLiftingProperty D.fac) D.hi

/-- Left-fibration pullbacks of inner anodyne extensions are left anodyne. -/
theorem leftAnodyne_pullback_of_innerAnodyne_of_leftFibrations
    {A X Y : SSet.{u}} (f : A ⟶ Y) (p : X ⟶ Y)
    (hf : innerAnodyneExtensions f) (hp : leftFibrations p) :
    leftAnodyneExtensions (pullback.snd f p) :=
  leftAnodyne_pullback_of_innerAnodyne_of_leftFibrations_of_hornTests
    (by intro n k hk hn Q q hq; exact leftAnodyne_pullback_innerHorn_of_leftFibration k hk hn q hq)
    f p hf hp

/-- Choose compatible left-fibration replacements of a vertex across an inner
anodyne extension. The maps from the vertex to both replacements are left anodyne. -/
theorem exists_leftFibrationVertexPair_of_innerAnodyne
    {S T : SSet.{u}} {i : S ⟶ T} (hi : innerAnodyneExtensions i) (a : (Δ[0] : SSet.{u}) ⟶ S) :
    ∃ (D R : SSet.{u}) (p : D ⟶ S) (q : R ⟶ T) (m : D ⟶ R) (v : (Δ[0] : SSet.{u}) ⟶ D),
      leftFibrations p ∧ leftFibrations q ∧ IsPullback m p q i ∧
      leftAnodyneExtensions v ∧ leftAnodyneExtensions (v ≫ m) ∧ v ≫ p = a := by
  let F := factorizationData leftAnodyneExtensions leftFibrations a
  obtain ⟨R, q, m, hq, hm⟩ := innerAnodyneExtensions_le_admitsLeftFibrationExtensions i hi F.p F.hp
  let P := leftFibrations.llp
  let compare : Arrow.mk m ≅ Arrow.mk (pullback.snd i q) :=
    Arrow.isoMk hm.flip.isoPullback (Iso.refl _)
      (by rw [Iso.refl_hom, Category.comp_id]; exact hm.flip.isoPullback_hom_snd)
  have hv : P m := (P.arrow_mk_iso_iff compare).2
    (leftAnodyne_pullback_of_innerAnodyne_of_leftFibrations i q hi hq)
  exact ⟨F.Z, R, F.p, q, m, F.i, F.hp, hq, hm, F.hi, P.comp_mem _ _ F.hi hv, F.fac⟩

end HigherToposTheory

end
