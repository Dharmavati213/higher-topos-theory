module

public import HigherToposTheory.Chapter2.ContravariantModelStructure
public import HigherToposTheory.Chapter2.RightFibrationPointwiseEquivalences

import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory.Chapter2.SimplicialFactorizations
import HigherToposTheory.Chapter4.ContravariantRightFibrationRecognition
import LeanFormalizations.Quasicategories.TrivialFibrationIsoClasses
import all LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
import LeanFormalizations.Quasicategories.CofinalRestriction
import all LeanFormalizations.Quasicategories.OneSidedFibrationFiberwiseEquivalence

/-!
# Contravariant equivalences of right fibrations

[HTT Corollary 2.2.3.13](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=104)
(April 9, 2017, printed p. 86). A map of right fibrations over an arbitrary
simplicial base is a contravariant equivalence exactly when it is an equivalence on
the strict pullback fibers of the original maps.
-/

public section

open CategoryTheory Limits MorphismProperty MonoidalCategory
open CartesianMonoidalCategory (fst)
open LeanFormalizations.Quasicategories SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

variable {S : SSet.{u}} {P Q R : Over S}

/-- Printed contravariant equivalences compose. -/
theorem contravariantHEquivalences_of_comp {f : P ⟶ Q} {g : Q ⟶ R}
    (hf : contravariantHEquivalences S f) (hg : contravariantHEquivalences S g) :
    contravariantHEquivalences S (f ≫ g) := by
  rw [contravariantHEquivalences_iff, covariantHEquivalences_iff] at hf hg ⊢
  rw [← simplicialRelativeLeftConeFunctor_map, Functor.map_comp, Functor.map_comp]
  exact hf.comp hg

/-- A printed contravariant equivalence cancels on the left of a composite. -/
theorem contravariantHEquivalences_of_precomp {f : P ⟶ Q} {g : Q ⟶ R}
    (hf : contravariantHEquivalences S f) (hfg : contravariantHEquivalences S (f ≫ g)) :
    contravariantHEquivalences S g := by
  rw [contravariantHEquivalences_iff, covariantHEquivalences_iff] at hf hfg ⊢
  rw [← simplicialRelativeLeftConeFunctor_map, Functor.map_comp, Functor.map_comp] at hfg
  exact hf.of_precomp hfg

private theorem contravariantHEquivalences_id (P : Over S) :
    contravariantHEquivalences S (𝟙 P) := by
  rw [contravariantHEquivalences_iff, covariantHEquivalences_iff,
    ← simplicialRelativeLeftConeFunctor_map]
  let F := overOpFunctor S ⋙ simplicialRelativeLeftConeFunctor S.op
  change SimplicialMap.IsCategoricalEquivalence (F.map (𝟙 P))
  rw [F.map_id]
  exact SimplicialMap.IsCategoricalEquivalence.id _

/-- A trivial Kan fibration over any base is an equivalence in the printed
contravariant sense. -/
theorem contravariantHEquivalences_of_rlp_monomorphisms (f : P ⟶ Q)
    (hf : (monomorphisms SSet.{u}).rlp f.left) : contravariantHEquivalences S f := by
  let i : (⊥_ SSet.{u}) ⟶ Q.left := initial.to _
  have hs' : HasLiftingProperty i f.left := hf _ inferInstance
  let square : CommSq (initial.to P.left) i f.left (𝟙 Q.left) :=
    ⟨initial.hom_ext _ _⟩
  obtain ⟨l⟩ := (hs'.sq_hasLift square).exists_lift
  let s := l.l
  have hs : s ≫ f.left = 𝟙 _ := l.fac_right
  let r : Q ⟶ P := Over.homMk s (by rw [← f.w, ← Category.assoc, hs, Category.id_comp])
  have hr : contravariantHEquivalences S r :=
    contravariantHEquivalences_of_isRightAnodyne _
      ((isRightAnodyne_iff_rightAnodyneExtensions _).2 (rightAnodyneExtensions_of_section hf s hs))
  apply contravariantHEquivalences_of_precomp hr
  have hrf : r ≫ f = 𝟙 Q := Over.OverMorphism.ext hs
  rw [hrf]
  exact contravariantHEquivalences_id Q

private theorem strictFiberMap_eq_pullback_left (f : P ⟶ Q) (v : (Δ[0] : SSet.{u}) ⟶ S) :
    vertexFiberMap P.hom Q.hom f.left f.w v = ((Over.pullback v).map f).left := by
  apply pullback.hom_ext
  · exact (pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- A pointwise equivalence between right fibrations over an arbitrary base
induces a categorical equivalence of the actual reversed relative cones. -/
theorem contravariantHEquivalences_of_rightFibrationPointwiseEquivalence
    (f : P ⟶ Q) (hp : rightFibrations P.hom) (hq : rightFibrations Q.hom)
    (hf : RightFibrationPointwiseEquivalence f) : contravariantHEquivalences S f := by
  have h (v : (Δ[0] : SSet.{u}) ⟶ S) : IsIso (toKanHomotopyCategory.map ((Over.pullback v).map f).left) := by
    rw [← strictFiberMap_eq_pullback_left]
    exact isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
      (simplicialGeometricWeakEquivalences_of_homotopyInverse (hf v))
  obtain ⟨M, a, g, fac, _, ha, hg⟩ := factors_rightFibration_comparison f hp hq h
  rw [← fac]
  exact contravariantHEquivalences_of_comp
    (contravariantHEquivalences_of_isRightAnodyne _
      ((isRightAnodyne_iff_rightAnodyneExtensions _).2 ha))
    (contravariantHEquivalences_of_rlp_monomorphisms g hg)

private theorem contravariantHEquivalences_of_postcomp {f : P ⟶ Q} {g : Q ⟶ R}
    (hg : contravariantHEquivalences S g) (hfg : contravariantHEquivalences S (f ≫ g)) :
    contravariantHEquivalences S f := by
  rw [contravariantHEquivalences_iff, covariantHEquivalences_iff] at hg hfg ⊢
  rw [← simplicialRelativeLeftConeFunctor_map, Functor.map_comp, Functor.map_comp] at hfg
  exact hg.of_postcomp hfg

private theorem factor_contravariantHEquivalence
    (f : P ⟶ Q) (hf : contravariantHEquivalences S f) :
    ∃ (M : Over S) (i : P ⟶ M) (t : M ⟶ Q), i ≫ t = f ∧
      Mono i.left ∧ contravariantHEquivalences S i ∧ (monomorphisms SSet.{u}).rlp t.left := by
  let F := factorizationData (monomorphisms SSet.{u}) trivialKanFibrations f.left
  let M := Over.mk (F.p ≫ Q.hom)
  let i : P ⟶ M := Over.homMk F.i (by
    change F.i ≫ F.p ≫ Q.hom = P.hom
    rw [← Category.assoc, F.fac]
    exact f.w)
  let t : M ⟶ Q := Over.homMk F.p rfl
  have ht : (monomorphisms SSet.{u}).rlp t.left := by
    rw [SSet.rlp_monomorphisms]
    exact F.hp
  have hti : i ≫ t = f := Over.OverMorphism.ext F.fac
  exact ⟨M, i, t, hti, F.hi,
    contravariantHEquivalences_of_postcomp (contravariantHEquivalences_of_rlp_monomorphisms t ht)
      (hti ▸ hf), ht⟩

private theorem slice_homotopyInverse_of_contravariant_mono
    (f : P ⟶ Q) [Mono f.left] (hf : contravariantHEquivalences S f)
    (hp : rightFibrations P.hom) (hq : rightFibrations Q.hom) :
    HasSimplicialHomotopyInverseOver f := by
  obtain ⟨r, hr⟩ := extends_into_rightFibration_of_contravariantHEquivalence f hf hp (𝟙 P)
  -- Model the homotopy relative to the source by factoring the fold of the pushout.
  let W := Over.mk (pushout.desc Q.hom Q.hom (rfl : f.left ≫ Q.hom = f.left ≫ Q.hom))
  let a : Q ⟶ W := Over.homMk (pushout.inl f.left f.left) (pushout.inl_desc _ _ _)
  let b : Q ⟶ W := Over.homMk (pushout.inr f.left f.left) (pushout.inr_desc _ _ _)
  have hW : IsPushout f.left f.left a.left b.left := IsPushout.of_hasPushout _ _
  have hb := contravariantHEquivalences_of_isPushout_of_mono hW hf
  let d : W ⟶ Q := Over.homMk (hW.desc (𝟙 _) (𝟙 _) rfl) (by
    apply hW.hom_ext
    · rw [hW.inl_desc_assoc, Category.id_comp]
      exact a.w.symm
    · rw [hW.inr_desc_assoc, Category.id_comp]
      exact b.w.symm)
  have had : a ≫ d = 𝟙 Q := Over.OverMorphism.ext (hW.inl_desc _ _ _)
  have hbd : b ≫ d = 𝟙 Q := Over.OverMorphism.ext (hW.inr_desc _ _ _)
  have hd : contravariantHEquivalences S d := contravariantHEquivalences_of_precomp hb
    (hbd ▸ contravariantHEquivalences_id Q)
  obtain ⟨M, i, t, hti, hMono, hi, ht⟩ := factor_contravariantHEquivalence d hd
  have hComm : f.left ≫ (r ≫ f).left = f.left ≫ 𝟙 Q.left := by
    have eq : f ≫ (r ≫ f) = f ≫ 𝟙 Q := by rw [← Category.assoc, hr, Category.id_comp, Category.comp_id]
    exact congrArg Over.Hom.left eq
  let c : W ⟶ Q := Over.homMk (hW.desc (r ≫ f).left (𝟙 Q.left) hComm) (by
    apply hW.hom_ext
    · rw [hW.inl_desc_assoc, Over.w (r ≫ f)]
      exact a.w.symm
    · rw [hW.inr_desc_assoc, Category.id_comp]
      exact b.w.symm)
  let : Mono i.left := hMono
  obtain ⟨l, hl⟩ := extends_into_rightFibration_of_contravariantHEquivalence i hi hq c
  have h₀ : (a ≫ i).left ≫ t.left = 𝟙 Q.left := by
    have he : (a ≫ i) ≫ t = 𝟙 Q := by rw [Category.assoc, hti, had]
    exact congrArg Over.Hom.left he
  have h₁ : (b ≫ i).left ≫ t.left = 𝟙 Q.left := by
    have he : (b ≫ i) ≫ t = 𝟙 Q := by rw [Category.assoc, hti, hbd]
    exact congrArg Over.Hom.left he
  obtain ⟨H, H₀, H₁, hH⟩ := SSet.exists_coherentHomotopy_over_of_rlp_monomorphisms ht h₀ h₁
  refine ⟨r, ?_, ?_⟩
  · rw [hr]
    refine ⟨⟨fst P.left Δ[1], SSet.ι₀_fst _, SSet.ι₁_fst _, ?_⟩, rfl⟩
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    rintro ⟨x, _⟩
    exact x.property.elim
  · have q₀ : (a ≫ i).left ≫ l.left = (r ≫ f).left := by
      have h : (a ≫ i) ≫ l = a ≫ c := by rw [Category.assoc, hl]
      exact (congrArg Over.Hom.left h).trans (hW.inl_desc _ _ _)
    have q₁ : (b ≫ i).left ≫ l.left = 𝟙 Q.left := by
      have h : (b ≫ i) ≫ l = b ≫ c := by rw [Category.assoc, hl]
      exact (congrArg Over.Hom.left h).trans (hW.inr_desc _ _ _)
    let H' := homotopyOfCoherentCylinder (H ≫ l.left)
      (by rw [← Category.assoc, H₀, q₀]) (by rw [← Category.assoc, H₁, q₁])
    refine ⟨H', ?_⟩
    let edge : (Δ[1] : SSet.{u}) ⟶ coherentIso.{u} := SSet.yonedaEquiv.symm coherentIso.hom.edge
    change (Q.left ◁ edge ≫ H ≫ l.left) ≫ Q.hom = _
    rw [Category.assoc, Category.assoc, l.w, ← t.w]
    rw [← Category.assoc H, hH, Category.comp_id, CartesianMonoidalCategory.whiskerLeft_fst_assoc]

/-- A contravariant equivalence between right fibrations over a simplicial set
induces simplicial homotopy equivalences on every strict vertex fiber. -/
theorem rightFibrationPointwiseEquivalence_of_contravariantHEquivalences
    (f : P ⟶ Q) (hp : rightFibrations P.hom) (hq : rightFibrations Q.hom)
    (hf : contravariantHEquivalences S f) : RightFibrationPointwiseEquivalence f := by
  obtain ⟨M, i, t, hti, hMono, hi, ht⟩ := factor_contravariantHEquivalence f hf
  have hMt : rightFibrations t.left := by
    rintro _ _ _ ⟨_, _⟩
    exact ht _ inferInstance
  have hM : rightFibrations M.hom := t.w ▸ rightFibrations.comp_mem _ _ hMt hq
  let : Mono i.left := hMono
  have hi' : RightFibrationPointwiseEquivalence i :=
    ((rightFibrationPointwiseEquivalence_tfae i hp hM).out 1 2).2
      (slice_homotopyInverse_of_contravariant_mono i hi hp hM)
  rw [← hti]
  intro v
  change HasSimplicialHomotopyInverse (vertexFiberMap P.hom Q.hom (i.left ≫ t.left) (i ≫ t).w v)
  rw [← vertexFiberMap_comp P.hom M.hom Q.hom i.left t.left i.w t.w v]
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  let A : KanHomotopyCategory.{u} := ⟨pullback P.hom v, kanComplex_pullback_of_rightFibrations _ hp _⟩
  let B : KanHomotopyCategory.{u} := ⟨pullback M.hom v, kanComplex_pullback_of_rightFibrations _ hM _⟩
  let C : KanHomotopyCategory.{u} := ⟨pullback Q.hom v, kanComplex_pullback_of_rightFibrations _ hq _⟩
  apply (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse (X := A) (Y := C) _).1
  rw [KanHomotopyCategory.classOf_comp (Y := B)]
  have : IsIso (KanHomotopyCategory.classOf (X := A) (Y := B) (vertexFiberMap P.hom M.hom i.left i.w v)) :=
    (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 (hi' v)
  have : IsIso (KanHomotopyCategory.classOf (X := B) (Y := C) (vertexFiberMap M.hom Q.hom t.left t.w v)) :=
    (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse _).2
      (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
        ((monomorphisms SSet.{u}).rlp.of_isPullback (isPullback_vertexFiberMap _ _ _ t.w v) ht))
  infer_instance

/-- HTT Corollary 2.2.3.13. A map between right fibrations over any simplicial
base is a contravariant equivalence if and only if the induced map on every
strict vertex fiber is a homotopy equivalence. -/
theorem contravariantHEquivalences_iff_rightFibrationPointwiseEquivalence
    (f : P ⟶ Q) (hp : rightFibrations P.hom) (hq : rightFibrations Q.hom) :
    contravariantHEquivalences S f ↔ RightFibrationPointwiseEquivalence f :=
  ⟨rightFibrationPointwiseEquivalence_of_contravariantHEquivalences f hp hq,
    contravariantHEquivalences_of_rightFibrationPointwiseEquivalence f hp hq⟩

end HigherToposTheory
