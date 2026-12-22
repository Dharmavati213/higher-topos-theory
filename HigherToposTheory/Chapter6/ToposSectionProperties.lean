module

public import HigherToposTheory.Chapter6.GeometricMorphismComposition
public import HigherToposTheory.Chapter5.CartesianCocartesianAdjoints
public import HigherToposTheory.Chapter5.RightExactInvariance
public import HigherToposTheory.Chapter5.RightExactColimits
public import HigherToposTheory.Chapter5.KappaContinuity
public import HigherToposTheory.Chapter5.LocalizationUnitCriterion
public import HigherToposTheory.Chapter5.LocalizationColimits
public import HigherToposTheory.Chapter5.PresheafLimitsColimits
public import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
public import HigherToposTheory.Chapter5.ProductColimits
public import HigherToposTheory.Chapter5.FactorizationHelpers
public import HigherToposTheory.Chapter5.AdjunctionEquivalences
public import HigherToposTheory.Chapter5.JoyalHomotopyPullbacks
public import HigherToposTheory.Chapter6.UniversalColimits
public import HigherToposTheory.Chapter6.LeftExactLocalizations.LocalizationLimitReflection
public import HigherToposTheory.Chapter6.LeftExactLocalizations.TargetLimits
public import HigherToposTheory.Chapter2.JoyalModelCategory
public import HigherToposTheory.Chapter4.FunctorSimplicialSetEquivalences

import all HigherToposTheory.Chapter5.PresheafSequentialColimits
import all HigherToposTheory.Chapter5.LocalizationUniversalProperty
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter4.GeometricUniverseLift
import HigherToposTheory.Chapter4.CofinalUndercategories
import LeanFormalizations.Quasicategories.CategoricalInverses
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import LeanFormalizations.Quasicategories.CategoricalProducts
import LeanFormalizations.Quasicategories.CocartesianBaseChange
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.CategoryTheory.Monoidal.Closed.InternalCurrying

/-!
# Topos fibrations and closure properties of ∞-topoi

This module defines topos fibrations
([HTT Definition 6.3.1.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=619))
and establishes the unconditional closure properties of `IsInfinityTopos` needed
for [HTT Lemma 6.3.3.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=622):
invariance under categorical equivalences, base change of topos fibrations,
the terminal ∞-topos `Δ[0]`, functor ∞-topoi `Fun(K, X)` for degreewise-small `K`
(conditions (b) and (c) of Proposition 5.4.7.11 for `LTop`), and small products
of ∞-topoi (HTT Proposition 6.3.2.1).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

/-! ### Auxiliary helpers -/

/-- A simplicial set isomorphic to a quasicategory is a quasicategory. -/
theorem quasicategory_of_iso {X Y : SSet.{w}} (e : X ≅ Y) [Y.Quasicategory] :
    X.Quasicategory := by
  let : InnerFibration e.hom := (innerFibration_iff e.hom).2 (innerFibrations.of_isIso e.hom)
  exact SSet.quasicategory_of_innerFibration e.hom

private theorem finite_op {K : SSet.{w}} [K.Finite] : K.op.Finite :=
  ⟨Finite.of_injective _ (SSet.N.opEquiv (X := K)).injective⟩

/-- Every finite simplicial set is degreewise `u`-small. -/
theorem small_of_finite (K : SSet.{w}) (hK : K.Finite) : FunctorToTypes.Small.{u} K := by
  have : K.Finite := hK
  intro d
  obtain ⟨n⟩ := d
  have : Finite (K.obj (op n)) := inferInstance
  exact inferInstance

private def hornVertex {n : ℕ} (i : Fin (n + 3)) (hi0 : 0 < i) (hin : i < Fin.last (n + 2))
    (v : Fin (n + 3)) : (horn (n + 2) i : SSet.{w}) _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm v, (SSet.mem_horn_iff_notMem_range _ i).2 <| by
    by_cases hv : v = 0
    · refine ⟨Fin.last (n + 2), Fin.ne_of_val_ne (by simp; omega), ?_⟩
      rintro ⟨t, ht⟩
      have ht0 : t = 0 := Fin.eq_zero t
      subst ht0; subst hv
      change (0 : Fin (n + 3)) = Fin.last (n + 2) at ht
      exact Fin.ne_of_val_ne (by simp) ht
    · refine ⟨0, Fin.ne_of_val_ne (by omega), ?_⟩
      rintro ⟨t, ht⟩
      have ht0 : t = 0 := Fin.eq_zero t
      subst ht0
      change v = 0 at ht
      exact hv ht⟩

private theorem isIso_homMk_ofEq_iff {C : SSet.{w}} {x y x' y' : C _⦋0⦌}
    (e : SSet.Edge x y) (hx : x = x') (hy : y = y') :
    IsIso (SSet.HomotopyCategory.homMk (e.ofEq hx hy)) ↔
      IsIso (SSet.HomotopyCategory.homMk e) := by
  subst hx; subst hy; rfl

/-! ### Topos fibrations (HTT Definition 6.3.1.6) -/

set_option linter.checkUnivs false in
/-- **HTT Definition 6.3.1.6.** A map `p : X ⟶ S` of simplicial sets is a
*topos fibration* if it is both a Cartesian fibration and a coCartesian
fibration, every strict fiber `X ×_S {s}` is an ∞-topos, and every associated
coCartesian pushforward functor along an edge of `S` is left exact. -/
structure IsToposFibration {X S : SSet.{max (u + 1) v}} (p : X ⟶ S) : Prop where
  /-- The map is a Cartesian fibration. -/
  cartesian : IsCartesianFibration p
  /-- The map is a coCartesian fibration. -/
  cocartesian : IsCocartesianFibration p
  /-- Every strict fiber is an ∞-topos. -/
  fiberTopos : ∀ s : S _⦋0⦌,
    IsInfinityTopos.{u, v} (pullback p (SSet.const s : (Δ[0] : SSet.{max (u + 1) v}) ⟶ S))
  /-- For every edge of the base, every associated coCartesian pushforward functor
  between the strict endpoint fibers is left exact. -/
  edgeLeftExact : ∀ (e : (Δ[1] : SSet.{max (u + 1) v}) ⟶ S)
    (F : pullback p (SSet.const (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) : Δ[0] ⟶ S) ⟶
      pullback p (SSet.const (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) : Δ[0] ⟶ S)),
    (IntervalCorrespondence.ofEdge p e).IsAssociatedLeft F → IsLeftExact F

/-! ### Morphisms of `LTop` (left exact and small-colimit-preserving functors) -/

/-- A functor between quasicategories that is left exact and preserves all
`u`-small colimit diagrams (the morphisms of `LTop`, HTT Definition 6.3.1.5(2)). -/
structure IsLTopMorphism {X Y : SSet.{v}} (F : X ⟶ Y) : Prop where
  /-- The functor is left exact. -/
  leftExact : IsLeftExact F
  /-- The functor preserves all degreewise `u`-small colimit diagrams. -/
  preservesSmallColimits : ∀ {K : SSet.{v}} [FunctorToTypes.Small.{u} K]
    (c : simplicialJoin K (Δ[0] : SSet.{v}) ⟶ X), IsColimitDiagram c → IsColimitDiagram (c ≫ F)

theorem isLTopMorphism_id {X : SSet.{v}} [X.Quasicategory] :
    IsLTopMorphism.{u, v} (𝟙 X) where
  leftExact := by
    let : X.op.Quasicategory := quasicategory_op
    exact (isKappaLeftExact_iff_op _ _).2
      (isKappaRightExact_of_isIso Cardinal.isRegular_aleph0 (opFunctor.map (𝟙 X)))
  preservesSmallColimits c hc := by simpa only [Category.comp_id] using hc

theorem IsLTopMorphism.comp {X Y Z : SSet.{v}} {F : X ⟶ Y} {G : Y ⟶ Z}
    (hF : IsLTopMorphism.{u, v} F) (hG : IsLTopMorphism.{u, v} G) :
    IsLTopMorphism.{u, v} (F ≫ G) where
  leftExact := hF.leftExact.comp hG.leftExact
  preservesSmallColimits c hc := by
    rw [← Category.assoc]
    exact hG.preservesSmallColimits _ (hF.preservesSmallColimits c hc)

theorem isLeftExact_of_categoricalEquivalences {X Y : SSet.{v}}
    [X.Quasicategory] [Y.Quasicategory] {F : X ⟶ Y}
    (hF : SSet.categoricalEquivalences F) : IsLeftExact F := by
  let : X.op.Quasicategory := quasicategory_op
  let : Y.op.Quasicategory := quasicategory_op
  exact (isKappaLeftExact_iff_op F Cardinal.aleph0).2
    (isKappaRightExact_of_categoricalEquivalence Cardinal.isRegular_aleph0
      ((categoricalEquivalences_op_iff F).2 hF))

theorem isLTopMorphism_of_categoricalEquivalences {X Y : SSet.{v}}
    [X.Quasicategory] [Y.Quasicategory] {F : X ⟶ Y}
    (hF : SSet.categoricalEquivalences F) : IsLTopMorphism.{u, v} F where
  leftExact := isLeftExact_of_categoricalEquivalences hF
  preservesSmallColimits c hc :=
    (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
      ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences F).2 hF) c).2 hc

theorem isLTopMorphism_of_isIso {X Y : SSet.{v}}
    [X.Quasicategory] [Y.Quasicategory] (F : X ⟶ Y) [IsIso F] :
    IsLTopMorphism.{u, v} F :=
  isLTopMorphism_of_categoricalEquivalences (categoricalEquivalences.of_isIso F)

theorem isLTopMorphism_of_isQuasicategoryLeftAdjoint {X Y : SSet.{v}}
    {F : X ⟶ Y} {G : Y ⟶ X} (hAdj : IsQuasicategoryLeftAdjoint F G)
    (hL : IsLeftExact F) : IsLTopMorphism.{u, v} F where
  leftExact := hL
  preservesSmallColimits c hc := hAdj.isColimitDiagram_comp c hc

/-! ### Invariance of `IsInfinityTopos` under categorical equivalences -/

theorem IsInfinityTopos.quasicategory {X : SSet.{max (u + 1) v}}
    (hX : IsInfinityTopos.{u, v} X) : X.Quasicategory := by
  obtain ⟨_, _, _, _, ⟨M, _, _⟩, _⟩ := hX
  exact M.targetQuasicategory

theorem IsKappaContinuousOfSize.of_areHomotopic {C D : SSet.{w}} {F G : C ⟶ D}
    {κ : Cardinal.{u}} (hF : IsKappaContinuousOfSize F κ) (h : AreHomotopic F G) :
    IsKappaContinuousOfSize G κ where
  sourceQuasicategory := hF.sourceQuasicategory
  targetQuasicategory := hF.targetQuasicategory
  isRegular := hF.isRegular
  exists_colimit hK d := hF.exists_colimit hK d
  preserves_colimit hK c hc := by
    let := hF.targetQuasicategory
    exact (isColimitDiagram_iff_of_areHomotopic (h.comp_left c)).1 (hF.preserves_colimit hK c hc)

theorem IsInfinityTopos.of_categoricalEquivalences {X Y : SSet.{max (u + 1) v}}
    [Y.Quasicategory] (hX : IsInfinityTopos.{u, v} X) {e : X ⟶ Y}
    (he : SSet.categoricalEquivalences e) : IsInfinityTopos.{u, v} Y := by
  let : X.Quasicategory := hX.quasicategory
  obtain ⟨C, hC, L, R, hAdj, hR, hL, κ, hκ⟩ := hX
  let : (PresheafAmbient.presheaves.{u, v} C).Quasicategory := by
    obtain ⟨M, _, _⟩ := hAdj; exact M.sourceQuasicategory
  obtain ⟨eInv, he₁, he₂⟩ := (categoricalEquivalences_iff_exists_inverse e).1 he
  have hAdjE : IsQuasicategoryLeftAdjoint e eInv :=
    isQuasicategoryLeftAdjoint_of_areHomotopic_id
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 he₁)
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 he₂)
  have heInvCat : SSet.categoricalEquivalences eInv :=
    (categoricalEquivalences_iff_exists_inverse eInv).2 ⟨e, he₂, he₁⟩
  have heInvFF : SimplicialMap.IsFullyFaithful eInv :=
    ((SimplicialMap.isGeometricEquivalence_iff eInv).1
      ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences eInv).2 heInvCat)).1
  refine ⟨C, hC, L ≫ e, eInv ≫ R,
    isQuasicategoryLeftAdjoint_comp L e R eInv hAdj hAdjE,
    SimplicialMap.IsFullyFaithful.comp heInvFF hR,
    hL.comp (isLeftExact_of_categoricalEquivalences he), κ, ?_⟩
  have hHom : AreHomotopic (L ≫ R) ((L ≫ e) ≫ (eInv ≫ R)) := by
    have h1 : AreHomotopic (𝟙 X) (e ≫ eInv) :=
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 he₁).symm
    have h2 : AreHomotopic ((𝟙 X) ≫ R) ((e ≫ eInv) ≫ R) := h1.comp_right R
    have h3 : AreHomotopic (L ≫ (𝟙 X ≫ R)) (L ≫ ((e ≫ eInv) ≫ R)) := h2.comp_left L
    simpa only [Category.id_comp, Category.assoc] using h3
  exact hκ.of_areHomotopic hHom

theorem IsInfinityTopos.of_isCategoricalEquivalence {X Y : SSet.{max (u + 1) v}}
    [Y.Quasicategory] (hX : IsInfinityTopos.{u, v} X) {e : X ⟶ Y}
    (he : SimplicialMap.IsCategoricalEquivalence e) : IsInfinityTopos.{u, v} Y :=
  hX.of_categoricalEquivalences he.categoricalEquivalences

theorem IsInfinityTopos.of_iso {X Y : SSet.{max (u + 1) v}}
    (hX : IsInfinityTopos.{u, v} X) (e : X ≅ Y) : IsInfinityTopos.{u, v} Y := by
  let : X.Quasicategory := hX.quasicategory
  let : Y.Quasicategory := quasicategory_of_iso e.symm
  exact hX.of_categoricalEquivalences (categoricalEquivalences.of_isIso e.hom)

theorem IsInfinityTopos.of_trivialKanFibrations {X Y : SSet.{max (u + 1) v}}
    [Y.Quasicategory] (hX : IsInfinityTopos.{u, v} X) {e : X ⟶ Y}
    (he : trivialKanFibrations e) : IsInfinityTopos.{u, v} Y :=
  hX.of_categoricalEquivalences
    (categoricalEquivalence_of_rlp_monomorphisms
      (by rwa [← trivialKanFibrations_eq_rlp_monomorphisms]))

/-! ### Base change of a topos fibration -/

/-- The canonical isomorphism between the strict fiber of a pulled-back map and
the strict fiber of the original map over the image vertex. -/
def strictFiberPullbackIso {X S T : SSet.{w}} (p : X ⟶ S) (g : T ⟶ S) (t : T _⦋0⦌) :
    pullback (pullback.snd p g) (SSet.const t : (Δ[0] : SSet.{w}) ⟶ T) ≅
      pullback p (SSet.const (g.app (op ⦋0⦌) t) : (Δ[0] : SSet.{w}) ⟶ S) where
  hom := pullback.lift (pullback.fst _ _ ≫ pullback.fst p g) (pullback.snd _ _) (by
    rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition, Category.assoc,
      SSet.const_comp])
  inv := pullback.lift
    (pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ SSet.const t) (by
      rw [pullback.condition, Category.assoc, SSet.const_comp]))
    (pullback.snd _ _) (by simp)
  hom_inv_id := by
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · simp
      · simp [pullback.condition]
    · simp
  inv_hom_id := by
    apply pullback.hom_ext <;> simp

private theorem isCocartesianFibration_of_isPullback_local {X' X S' S : SSet.{w}}
    {fst : X' ⟶ X} {p' : X' ⟶ S'} {p : X ⟶ S} {g : S' ⟶ S}
    (sq : IsPullback fst p' p g) (hp : IsCocartesianFibration p) :
    IsCocartesianFibration p' :=
  (isCocartesianFibration_iff_shared p').2
    (cocartesianFibrations_of_isPullback sq ((isCocartesianFibration_iff_shared p).1 hp))

private theorem edgeEndpointFiberIso_inv_fst_fst {X S : SSet.{w}} (p : X ⟶ S)
    (e : (Δ[1] : SSet.{w}) ⟶ S) (i : Fin 2) :
    (SimplicialCorrespondence.edgeEndpointFiberIso p e i).inv ≫
        pullback.fst (pullback.snd p e) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫
        pullback.fst p e =
      pullback.fst p (SSet.const (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i))) := by
  have h := congrArg ((SimplicialCorrespondence.edgeEndpointFiberIso p e i).inv ≫ ·)
    (SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst p e i)
  simpa only [Iso.inv_hom_id_assoc, Category.assoc] using h.symm

set_option backward.isDefEq.respectTransparency false in
theorem IsToposFibration.baseChange {X S T : SSet.{max (u + 1) v}} {p : X ⟶ S}
    (hp : IsToposFibration.{u, v} p) (g : T ⟶ S) :
    IsToposFibration.{u, v} (pullback.snd p g) where
  cartesian := isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p g) hp.cartesian
  cocartesian := isCocartesianFibration_of_isPullback_local
    (IsPullback.of_hasPullback p g) hp.cocartesian
  fiberTopos t := (hp.fiberTopos (g.app (op ⦋0⦌) t)).of_iso (strictFiberPullbackIso p g t).symm
  edgeLeftExact e F hF := by
    let p' : pullback p g ⟶ T := pullback.snd p g
    let e₀ := strictFiberPullbackIso p g (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
    let e₁ := strictFiberPullbackIso p g (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))
    let totalIso : pullback p' e ≅ pullback p (e ≫ g) :=
      { hom := pullback.lift (pullback.fst p' e ≫ pullback.fst p g) (pullback.snd p' e) (by
          rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition,
            Category.assoc])
        inv := pullback.lift
          (pullback.lift (pullback.fst p (e ≫ g)) (pullback.snd p (e ≫ g) ≫ e) (by
            rw [pullback.condition, Category.assoc]))
          (pullback.snd p (e ≫ g)) (by simp [p'])
        hom_inv_id := by
          apply pullback.hom_ext
          · apply pullback.hom_ext
            · simp
            · rw [Category.assoc, Category.assoc, pullback.lift_fst_assoc, pullback.lift_snd,
                pullback.lift_snd_assoc, Category.id_comp]
              exact (pullback.condition (f := p') (g := e)).symm
          · simp
        inv_hom_id := by
          apply pullback.hom_ext <;> simp }
    have hsrc : e₀.inv ≫ (IntervalCorrespondence.ofEdge p' e).sourceInclusion ≫ totalIso.hom =
        (IntervalCorrespondence.ofEdge p (e ≫ g)).sourceInclusion := by
      apply pullback.hom_ext
      · have h1 := edgeEndpointFiberIso_inv_fst_fst p' e 0
        have h2 := edgeEndpointFiberIso_inv_fst_fst p (e ≫ g) 0
        have ht : totalIso.hom ≫ pullback.fst p (e ≫ g) = pullback.fst p' e ≫ pullback.fst p g :=
          pullback.lift_fst _ _ _
        have he0 : e₀.inv ≫ pullback.fst p' _ ≫ pullback.fst p g =
            pullback.fst p (SSet.const ((e ≫ g).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) := by
          dsimp only [e₀, strictFiberPullbackIso, p']
          rw [pullback.lift_fst_assoc, pullback.lift_fst]
          rfl
        calc (e₀.inv ≫ (IntervalCorrespondence.ofEdge p' e).sourceInclusion ≫ totalIso.hom) ≫
              pullback.fst p (e ≫ g)
            = e₀.inv ≫ ((SimplicialCorrespondence.edgeEndpointFiberIso p' e 0).inv ≫
                pullback.fst (pullback.snd p' e) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
                (totalIso.hom ≫ pullback.fst p (e ≫ g))) := by
                  simp only [IntervalCorrespondence.ofEdge, IntervalCorrespondence.sourceInclusion,
                    Category.assoc]
          _ = e₀.inv ≫ (((SimplicialCorrespondence.edgeEndpointFiberIso p' e 0).inv ≫
                pullback.fst (pullback.snd p' e) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
                pullback.fst p' e) ≫ pullback.fst p g) := by rw [ht]; simp only [Category.assoc]
          _ = e₀.inv ≫ pullback.fst p' _ ≫ pullback.fst p g := by rw [h1]
          _ = pullback.fst p (SSet.const ((e ≫ g).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) := he0
          _ = (SimplicialCorrespondence.edgeEndpointFiberIso p (e ≫ g) 0).inv ≫
                pullback.fst (pullback.snd p (e ≫ g)) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
                pullback.fst p (e ≫ g) := h2.symm
          _ = _ := by simp only [IntervalCorrespondence.ofEdge,
                IntervalCorrespondence.sourceInclusion, Category.assoc]
      · have hsnd1 : (e₀.inv ≫ (SimplicialCorrespondence.edgeEndpointFiberIso p' e 0).inv ≫
            pullback.fst (pullback.snd p' e) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
            pullback.snd p' e) =
            pullback.snd p _ ≫ SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
          rw [pullback.condition]
          have hterm : (e₀.inv ≫ (SimplicialCorrespondence.edgeEndpointFiberIso p' e 0).inv ≫
              pullback.snd (pullback.snd p' e) (SSet.const (stdSimplex.obj₀Equiv.symm 0))) =
              pullback.snd p _ := stdSimplex.isTerminalObj₀.hom_ext _ _
          simpa only [Category.assoc] using
            congrArg (· ≫ SSet.const (stdSimplex.obj₀Equiv.symm 0)) hterm
        have hsnd2 : ((SimplicialCorrespondence.edgeEndpointFiberIso p (e ≫ g) 0).inv ≫
            pullback.fst (pullback.snd p (e ≫ g)) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
            pullback.snd p (e ≫ g)) =
            pullback.snd p _ ≫ SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
          rw [pullback.condition]
          have hterm : ((SimplicialCorrespondence.edgeEndpointFiberIso p (e ≫ g) 0).inv ≫
              pullback.snd (pullback.snd p (e ≫ g)) (SSet.const (stdSimplex.obj₀Equiv.symm 0))) =
              pullback.snd p _ := stdSimplex.isTerminalObj₀.hom_ext _ _
          simpa only [Category.assoc] using
            congrArg (· ≫ SSet.const (stdSimplex.obj₀Equiv.symm 0)) hterm
        have ht : totalIso.hom ≫ pullback.snd p (e ≫ g) = pullback.snd p' e :=
          pullback.lift_snd _ _ _
        calc (e₀.inv ≫ (IntervalCorrespondence.ofEdge p' e).sourceInclusion ≫ totalIso.hom) ≫
              pullback.snd p (e ≫ g)
            = e₀.inv ≫ (SimplicialCorrespondence.edgeEndpointFiberIso p' e 0).inv ≫
                pullback.fst (pullback.snd p' e) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
                (totalIso.hom ≫ pullback.snd p (e ≫ g)) := by
                  simp only [IntervalCorrespondence.ofEdge, IntervalCorrespondence.sourceInclusion,
                    Category.assoc]
          _ = e₀.inv ≫ (SimplicialCorrespondence.edgeEndpointFiberIso p' e 0).inv ≫
                pullback.fst (pullback.snd p' e) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
                pullback.snd p' e := by rw [ht]
          _ = pullback.snd p _ ≫ SSet.const (stdSimplex.obj₀Equiv.symm 0) := hsnd1
          _ = (SimplicialCorrespondence.edgeEndpointFiberIso p (e ≫ g) 0).inv ≫
                pullback.fst (pullback.snd p (e ≫ g)) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
                pullback.snd p (e ≫ g) := hsnd2.symm
          _ = _ := by simp only [IntervalCorrespondence.ofEdge,
                IntervalCorrespondence.sourceInclusion, Category.assoc]
    have htgt : e₁.inv ≫ (IntervalCorrespondence.ofEdge p' e).targetInclusion ≫ totalIso.hom =
        (IntervalCorrespondence.ofEdge p (e ≫ g)).targetInclusion := by
      apply pullback.hom_ext
      · have h1 := edgeEndpointFiberIso_inv_fst_fst p' e 1
        have h2 := edgeEndpointFiberIso_inv_fst_fst p (e ≫ g) 1
        have ht : totalIso.hom ≫ pullback.fst p (e ≫ g) = pullback.fst p' e ≫ pullback.fst p g :=
          pullback.lift_fst _ _ _
        have he1 : e₁.inv ≫ pullback.fst p' _ ≫ pullback.fst p g =
            pullback.fst p (SSet.const ((e ≫ g).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) := by
          dsimp only [e₁, strictFiberPullbackIso, p']
          rw [pullback.lift_fst_assoc, pullback.lift_fst]
          rfl
        calc (e₁.inv ≫ (IntervalCorrespondence.ofEdge p' e).targetInclusion ≫ totalIso.hom) ≫
              pullback.fst p (e ≫ g)
            = e₁.inv ≫ ((SimplicialCorrespondence.edgeEndpointFiberIso p' e 1).inv ≫
                pullback.fst (pullback.snd p' e) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫
                (totalIso.hom ≫ pullback.fst p (e ≫ g))) := by
                  simp only [IntervalCorrespondence.ofEdge, IntervalCorrespondence.targetInclusion,
                    Category.assoc]
          _ = e₁.inv ≫ (((SimplicialCorrespondence.edgeEndpointFiberIso p' e 1).inv ≫
                pullback.fst (pullback.snd p' e) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫
                pullback.fst p' e) ≫ pullback.fst p g) := by rw [ht]; simp only [Category.assoc]
          _ = e₁.inv ≫ pullback.fst p' _ ≫ pullback.fst p g := by rw [h1]
          _ = pullback.fst p (SSet.const ((e ≫ g).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) := he1
          _ = (SimplicialCorrespondence.edgeEndpointFiberIso p (e ≫ g) 1).inv ≫
                pullback.fst (pullback.snd p (e ≫ g)) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫
                pullback.fst p (e ≫ g) := h2.symm
          _ = _ := by simp only [IntervalCorrespondence.ofEdge,
                IntervalCorrespondence.targetInclusion, Category.assoc]
      · have hsnd1 : (e₁.inv ≫ (SimplicialCorrespondence.edgeEndpointFiberIso p' e 1).inv ≫
            pullback.fst (pullback.snd p' e) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫
            pullback.snd p' e) =
            pullback.snd p _ ≫ SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
          rw [pullback.condition]
          have hterm : (e₁.inv ≫ (SimplicialCorrespondence.edgeEndpointFiberIso p' e 1).inv ≫
              pullback.snd (pullback.snd p' e) (SSet.const (stdSimplex.obj₀Equiv.symm 1))) =
              pullback.snd p _ := stdSimplex.isTerminalObj₀.hom_ext _ _
          simpa only [Category.assoc] using
            congrArg (· ≫ SSet.const (stdSimplex.obj₀Equiv.symm 1)) hterm
        have hsnd2 : ((SimplicialCorrespondence.edgeEndpointFiberIso p (e ≫ g) 1).inv ≫
            pullback.fst (pullback.snd p (e ≫ g)) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫
            pullback.snd p (e ≫ g)) =
            pullback.snd p _ ≫ SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
          rw [pullback.condition]
          have hterm : ((SimplicialCorrespondence.edgeEndpointFiberIso p (e ≫ g) 1).inv ≫
              pullback.snd (pullback.snd p (e ≫ g)) (SSet.const (stdSimplex.obj₀Equiv.symm 1))) =
              pullback.snd p _ := stdSimplex.isTerminalObj₀.hom_ext _ _
          simpa only [Category.assoc] using
            congrArg (· ≫ SSet.const (stdSimplex.obj₀Equiv.symm 1)) hterm
        have ht : totalIso.hom ≫ pullback.snd p (e ≫ g) = pullback.snd p' e :=
          pullback.lift_snd _ _ _
        calc (e₁.inv ≫ (IntervalCorrespondence.ofEdge p' e).targetInclusion ≫ totalIso.hom) ≫
              pullback.snd p (e ≫ g)
            = e₁.inv ≫ (SimplicialCorrespondence.edgeEndpointFiberIso p' e 1).inv ≫
                pullback.fst (pullback.snd p' e) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫
                (totalIso.hom ≫ pullback.snd p (e ≫ g)) := by
                  simp only [IntervalCorrespondence.ofEdge, IntervalCorrespondence.targetInclusion,
                    Category.assoc]
          _ = e₁.inv ≫ (SimplicialCorrespondence.edgeEndpointFiberIso p' e 1).inv ≫
                pullback.fst (pullback.snd p' e) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫
                pullback.snd p' e := by rw [ht]
          _ = pullback.snd p _ ≫ SSet.const (stdSimplex.obj₀Equiv.symm 1) := hsnd1
          _ = (SimplicialCorrespondence.edgeEndpointFiberIso p (e ≫ g) 1).inv ≫
                pullback.fst (pullback.snd p (e ≫ g)) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫
                pullback.snd p (e ≫ g) := hsnd2.symm
          _ = _ := by simp only [IntervalCorrespondence.ofEdge,
                IntervalCorrespondence.targetInclusion, Category.assoc]
    obtain ⟨cyl, hcyl⟩ := hF
    let F' := e₀.inv ≫ F ≫ e₁.hom
    have hF' : (IntervalCorrespondence.ofEdge p (e ≫ g)).IsAssociatedLeft F' := by
      refine ⟨{
        hom := (e₀.inv ▷ (Δ[1] : SSet.{max (u + 1) v})) ≫ cyl.hom ≫ totalIso.hom
        over := by
          dsimp only [IntervalCorrespondence.ofEdge]
          have hov : totalIso.hom ≫ pullback.snd p (e ≫ g) = pullback.snd p' e :=
            pullback.lift_snd _ _ _
          have hcylOver : cyl.hom ≫ pullback.snd p' e = snd _ _ := cyl.over
          rw [Category.assoc, Category.assoc, hov, hcylOver, whiskerRight_snd]
          rfl
        atSource := by
          have hface : IntervalCorrespondence.intervalFace _ 0 ≫
              e₀.inv ▷ (Δ[1] : SSet.{max (u + 1) v}) =
              e₀.inv ≫ IntervalCorrespondence.intervalFace _ 0 := by
            apply CartesianMonoidalCategory.hom_ext <;> simp [IntervalCorrespondence.intervalFace]
          have hcs : IntervalCorrespondence.intervalFace _ 0 ≫ cyl.hom =
              (IntervalCorrespondence.ofEdge p' e).sourceInclusion := cyl.atSource
          calc IntervalCorrespondence.intervalFace _ 0 ≫
                (e₀.inv ▷ (Δ[1] : SSet.{max (u + 1) v})) ≫ cyl.hom ≫ totalIso.hom
              = (IntervalCorrespondence.intervalFace _ 0 ≫
                  e₀.inv ▷ (Δ[1] : SSet.{max (u + 1) v})) ≫ cyl.hom ≫ totalIso.hom :=
                    (Category.assoc _ _ _).symm
            _ = (e₀.inv ≫ IntervalCorrespondence.intervalFace _ 0) ≫ cyl.hom ≫ totalIso.hom := by
                  rw [hface]
            _ = e₀.inv ≫ (IntervalCorrespondence.intervalFace _ 0 ≫ cyl.hom) ≫ totalIso.hom := by
                  simp only [Category.assoc]
            _ = e₀.inv ≫ (IntervalCorrespondence.ofEdge p' e).sourceInclusion ≫ totalIso.hom := by
                  rw [hcs]
            _ = (IntervalCorrespondence.ofEdge p (e ≫ g)).sourceInclusion := hsrc
        atTarget := by
          have hface : IntervalCorrespondence.intervalFace _ 1 ≫
              e₀.inv ▷ (Δ[1] : SSet.{max (u + 1) v}) =
              e₀.inv ≫ IntervalCorrespondence.intervalFace _ 1 := by
            apply CartesianMonoidalCategory.hom_ext <;> simp [IntervalCorrespondence.intervalFace]
          have hct : IntervalCorrespondence.intervalFace _ 1 ≫ cyl.hom =
              F ≫ (IntervalCorrespondence.ofEdge p' e).targetInclusion := cyl.atTarget
          calc IntervalCorrespondence.intervalFace _ 1 ≫
                (e₀.inv ▷ (Δ[1] : SSet.{max (u + 1) v})) ≫ cyl.hom ≫ totalIso.hom
              = (IntervalCorrespondence.intervalFace _ 1 ≫
                  e₀.inv ▷ (Δ[1] : SSet.{max (u + 1) v})) ≫ cyl.hom ≫ totalIso.hom :=
                    (Category.assoc _ _ _).symm
            _ = (e₀.inv ≫ IntervalCorrespondence.intervalFace _ 1) ≫ cyl.hom ≫ totalIso.hom := by
                  rw [hface]
            _ = e₀.inv ≫ (IntervalCorrespondence.intervalFace _ 1 ≫ cyl.hom) ≫ totalIso.hom := by
                  simp only [Category.assoc]
            _ = e₀.inv ≫ (F ≫ (IntervalCorrespondence.ofEdge p' e).targetInclusion) ≫ totalIso.hom := by
                  rw [hct]
            _ = (e₀.inv ≫ F ≫ e₁.hom) ≫ (e₁.inv ≫
                  (IntervalCorrespondence.ofEdge p' e).targetInclusion ≫ totalIso.hom) := by
                    simp only [Category.assoc, Iso.hom_inv_id_assoc]
            _ = F' ≫ (IntervalCorrespondence.ofEdge p (e ≫ g)).targetInclusion := by rw [htgt] },
        fun x ↦ ?_⟩
      have hedge : IntervalCorrespondence.intervalEdge x ≫
          (e₀.inv ▷ (Δ[1] : SSet.{max (u + 1) v})) ≫ cyl.hom ≫ totalIso.hom =
          (IntervalCorrespondence.intervalEdge (e₀.inv.app (op ⦋0⦌) x) ≫ cyl.hom) ≫ totalIso.hom := by
        calc IntervalCorrespondence.intervalEdge x ≫
              (e₀.inv ▷ (Δ[1] : SSet.{max (u + 1) v})) ≫ cyl.hom ≫ totalIso.hom
            = ((IntervalCorrespondence.intervalEdge x ≫
                e₀.inv ▷ (Δ[1] : SSet.{max (u + 1) v})) ≫ cyl.hom) ≫ totalIso.hom := by
                  simp only [Category.assoc]
          _ = (IntervalCorrespondence.intervalEdge (e₀.inv.app (op ⦋0⦌) x) ≫ cyl.hom) ≫
                totalIso.hom := by
                  congr 2
                  apply CartesianMonoidalCategory.hom_ext <;>
                    simp [IntervalCorrespondence.intervalEdge, SSet.const_comp]
      change IsCocartesianEdge (pullback.snd p (e ≫ g))
        (IntervalCorrespondence.intervalEdge x ≫
          (e₀.inv ▷ (Δ[1] : SSet.{max (u + 1) v})) ≫ cyl.hom ≫ totalIso.hom)
      rw [hedge]
      have : IsIso totalIso.inv := Iso.isIso_inv totalIso
      have hpb : IsPullback totalIso.inv (pullback.snd p (e ≫ g)) (pullback.snd p' e) (𝟙 _) :=
        IsPullback.of_horiz_isIso ⟨by simp [totalIso]⟩
      have hc := (isCocartesianEdge_iff_shared _ _).1 (hcyl (e₀.inv.app (op ⦋0⦌) x))
      dsimp only [IntervalCorrespondence.ofEdge, p'] at hc
      apply (isCocartesianEdge_iff_shared _ _).2
      refine LeanFormalizations.Quasicategories.isCocartesianEdge_of_isPullback hpb _ ?_
      simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using hc
    have hLF' : IsLeftExact F' := hp.edgeLeftExact (e ≫ g) F' hF'
    have : (pullback p' (SSet.const (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))).Quasicategory :=
      ((hp.fiberTopos _).of_iso e₀.symm).quasicategory
    have : (pullback p' (SSet.const (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)))).Quasicategory :=
      ((hp.fiberTopos _).of_iso e₁.symm).quasicategory
    have : (pullback p (SSet.const (g.app (op ⦋0⦌) (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))))).Quasicategory :=
      (hp.fiberTopos _).quasicategory
    have : (pullback p (SSet.const (g.app (op ⦋0⦌) (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))))).Quasicategory :=
      (hp.fiberTopos _).quasicategory
    have hF_eq : F = e₀.hom ≫ F' ≫ e₁.inv := by simp [F']
    rw [hF_eq]
    exact (isLeftExact_of_categoricalEquivalences (categoricalEquivalences.of_isIso e₀.hom)).comp
      (hLF'.comp (isLeftExact_of_categoricalEquivalences (categoricalEquivalences.of_isIso e₁.inv)))

/-! ### Limits and colimits in ∞-topoi (at ambient level `u + 1`) -/

/-- `PresheafAmbient.presheaves.{u, u + 1} C` is canonically isomorphic to
`printedPresheaves C`. -/
def presheavesAmbientSelfIso (C : SSet.{u}) :
    PresheafAmbient.presheaves.{u, u + 1} C ≅ printedPresheaves C :=
  uliftFunctorSelfIso.{u + 1} (printedPresheaves C)

set_option backward.isDefEq.respectTransparency false in
/-- An ∞-topos in `SSet.{u + 1}` admits all `u`-small limits. -/
theorem IsInfinityTopos.exists_smallLimitDiagram {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (q : K ⟶ X) :
    ∃ c : simplicialLeftCone K ⟶ X,
      simplicialLeftConeDiagram.app K ≫ c = q ∧ IsLimitDiagram c := by
  let : X.Quasicategory := hX.quasicategory
  obtain ⟨C, _, L, R, hAdj, hR, _, _⟩ := hX
  let e := presheavesAmbientSelfIso C
  let : (PresheafAmbient.presheaves.{u, u + 1} C).Quasicategory := by
    obtain ⟨M, _, _⟩ := hAdj; exact M.sourceQuasicategory
  let : (printedPresheaves C).Quasicategory := quasicategory_of_iso e.symm
  refine ReflectiveTargetLimits.exists_target_limit hAdj hR (fun p ↦ ?_) q
  obtain ⟨c, hc, hlim⟩ := (exists_limitAndColimitDiagrams_presheaves (p ≫ e.hom)).1
  refine ⟨c ≫ e.inv, ?_,
    (isLimitDiagram_comp_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_isIso e.inv) c).2 hlim⟩
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ e.inv) hc).trans (by rw [Category.assoc, e.hom_inv_id, Category.comp_id]))

set_option backward.isDefEq.respectTransparency false in
/-- An ∞-topos in `SSet.{u + 1}` admits all `u`-small colimits. -/
theorem IsInfinityTopos.exists_smallColimitDiagram {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (q : K ⟶ X) :
    ∃ c : simplicialRightCone K ⟶ X,
      simplicialRightConeDiagram.app K ≫ c = q ∧ IsColimitDiagram c := by
  let : X.Quasicategory := hX.quasicategory
  obtain ⟨C, _, L, R, hAdj, hR, _, _⟩ := hX
  let e := presheavesAmbientSelfIso C
  let : (PresheafAmbient.presheaves.{u, u + 1} C).Quasicategory := by
    obtain ⟨M, _, _⟩ := hAdj; exact M.sourceQuasicategory
  let : (printedPresheaves C).Quasicategory := quasicategory_of_iso e.symm
  obtain ⟨c, hc, hcol⟩ := (exists_limitAndColimitDiagrams_presheaves ((q ≫ R) ≫ e.hom)).2
  have hc' : simplicialJoinInl K Δ[0] ≫ (c ≫ e.inv) = q ≫ R :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ e.inv) hc).trans (by rw [Category.assoc, e.hom_inv_id, Category.comp_id]))
  obtain ⟨_, _, _, E, _, _, _, hq, hcolE⟩ := hAdj.localizationColimit hR q (c ≫ e.inv) hc'
    ((isColimitDiagram_comp_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_isIso e.inv) c).2 hcol)
  exact ⟨SSet.ι₁ ≫ E, hq, hcolE⟩

set_option backward.isDefEq.respectTransparency false in
/-- Dual of HTT Remark 5.3.2.3: if `X` admits finite limits, then `F : X ⟶ Y` is
left exact iff it preserves finite limit diagrams. -/
theorem isLeftExact_iff_preservesFiniteLimits {X Y : SSet.{w}}
    [X.Quasicategory] [Y.Quasicategory]
    (hX : ∀ ⦃K : SSet.{w}⦄, K.Finite → ∀ q : K ⟶ X,
      ∃ c : simplicialLeftCone K ⟶ X,
        simplicialLeftConeDiagram.app K ≫ c = q ∧ IsLimitDiagram c)
    (F : X ⟶ Y) :
    IsLeftExact F ↔ ∀ ⦃K : SSet.{w}⦄, K.Finite →
      ∀ ⦃c : simplicialJoin (Δ[0] : SSet.{w}) K ⟶ X⦄, IsLimitDiagram c → IsLimitDiagram (c ≫ F) := by
  let : X.op.Quasicategory := quasicategory_op
  let : Y.op.Quasicategory := quasicategory_op
  have hClosed : IsKappaClosed X.op Cardinal.aleph0.{w} := by
    refine ⟨inferInstance, Cardinal.isRegular_aleph0, fun {K} hK p ↦ ?_⟩
    have : K.Finite := (LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff K).1 hK
    have : K.op.Finite := finite_op
    let p' : K.op ⟶ X := opFunctor.map p ≫ (SSet.opEquivalence.counitIso.app X).hom
    obtain ⟨c, hc, hlim⟩ := hX inferInstance p'
    let eK : K ≅ K.op.op := (SSet.opEquivalence.counitIso.app K).symm
    let c' : simplicialRightCone K ⟶ X.op :=
      simplicialRightConeFunctor.map eK.hom ≫ (simplicialLeftConeOpIso K.op).inv ≫ opFunctor.map c
    have hc'_base : simplicialRightConeDiagram.app K ≫ c' = p := by
      have h1 : simplicialRightConeDiagram.app K ≫ simplicialRightConeFunctor.map eK.hom =
          eK.hom ≫ simplicialRightConeDiagram.app K.op.op :=
        (simplicialRightConeDiagram.naturality eK.hom).symm
      have h2 : simplicialRightConeDiagram.app K.op.op ≫ (simplicialLeftConeOpIso K.op).inv =
          opFunctor.map (simplicialLeftConeDiagram.app K.op) :=
        simplicialLeftConeOpIso_inv_diagram K.op
      calc simplicialRightConeDiagram.app K ≫
            simplicialRightConeFunctor.map eK.hom ≫ (simplicialLeftConeOpIso K.op).inv ≫ opFunctor.map c
          = (simplicialRightConeDiagram.app K ≫ simplicialRightConeFunctor.map eK.hom) ≫
              (simplicialLeftConeOpIso K.op).inv ≫ opFunctor.map c := (Category.assoc _ _ _).symm
        _ = eK.hom ≫ (simplicialRightConeDiagram.app K.op.op ≫
              (simplicialLeftConeOpIso K.op).inv) ≫ opFunctor.map c := by
                rw [h1, Category.assoc, Category.assoc]
        _ = eK.hom ≫ opFunctor.map (simplicialLeftConeDiagram.app K.op ≫ c) := by
              rw [h2, ← Functor.map_comp]
        _ = eK.hom ≫ opFunctor.map (opFunctor.map p ≫ (SSet.opEquivalence.counitIso.app X).hom) := by
              rw [hc]
        _ = p := by
              ext d x
              rfl
    have hc'_col : IsColimitDiagram c' := by
      have hcol0 : IsColimitDiagram (oppositeLimitConeDiagram c) :=
        (isLimitDiagram_iff_isColimitDiagram_opposite c).1 hlim
      exact (isColimitDiagram_restrict_iff (isCofinal_of_isIso eK.hom) _).1 hcol0
    refine ⟨(simplicialUndercategoryVertexEquiv p).symm ⟨c', hc'_base⟩,
      (isInfinityColimit_iff_isColimitDiagram p _).2 ?_⟩
    simpa only [Equiv.apply_symm_apply] using hc'_col
  rw [IsLeftExact, isKappaLeftExact_iff_op]
  change IsRightExact (opFunctor.map F) ↔ _
  rw [isRightExact_iff_preservesFiniteColimits hClosed]
  constructor
  · intro h K hK c hc
    have : K.Finite := hK
    have hKop : K.op.Finite := finite_op
    rw [isLimitDiagram_iff_isColimitDiagram_opposite]
    have hcomp : oppositeLimitConeDiagram (c ≫ F) =
        oppositeLimitConeDiagram c ≫ opFunctor.map F := by
      simp [oppositeLimitConeDiagram, Functor.map_comp, Category.assoc]
    rw [hcomp]
    exact h hKop ((isLimitDiagram_iff_isColimitDiagram_opposite c).1 hc)
  · intro h K hK c hc
    have : K.Finite := hK
    have hKop : K.op.Finite := finite_op
    let eK : K.op.op ≅ K := SSet.opEquivalence.counitIso.app K
    let c₀ : simplicialLeftCone K.op ⟶ X :=
      (SSet.opEquivalence.counitIso.app (simplicialLeftCone K.op)).inv ≫
        opFunctor.map ((simplicialLeftConeOpIso K.op).hom ≫ simplicialRightConeFunctor.map eK.hom ≫ c) ≫
        (SSet.opEquivalence.counitIso.app X).hom
    have hc₀ : oppositeLimitConeDiagram c₀ = simplicialRightConeFunctor.map eK.hom ≫ c := by
      have hinv : opFunctor.map c₀ =
          (simplicialLeftConeOpIso K.op).hom ≫ simplicialRightConeFunctor.map eK.hom ≫ c := by
        ext d x; rfl
      change (simplicialLeftConeOpIso K.op).inv ≫ opFunctor.map c₀ = _
      rw [hinv, Iso.inv_hom_id_assoc]
    have hlim₀ : IsLimitDiagram c₀ := by
      rw [isLimitDiagram_iff_isColimitDiagram_opposite, hc₀]
      exact (isColimitDiagram_restrict_iff (isCofinal_of_isIso eK.hom) c).1 hc
    have hlimF : IsLimitDiagram (c₀ ≫ F) := h hKop hlim₀
    have hcomp : oppositeLimitConeDiagram (c₀ ≫ F) =
        simplicialRightConeFunctor.map eK.hom ≫ (c ≫ opFunctor.map F) := by
      calc oppositeLimitConeDiagram (c₀ ≫ F)
          = oppositeLimitConeDiagram c₀ ≫ opFunctor.map F := by
              simp [oppositeLimitConeDiagram, Functor.map_comp, Category.assoc]
        _ = simplicialRightConeFunctor.map eK.hom ≫ (c ≫ opFunctor.map F) := by
              rw [hc₀, Category.assoc]
    have hcolF := (isLimitDiagram_iff_isColimitDiagram_opposite _).1 hlimF
    rw [hcomp] at hcolF
    exact (isColimitDiagram_restrict_iff (isCofinal_of_isIso eK.hom) (c ≫ opFunctor.map F)).2 hcolF

/-- Every ∞-topos in `SSet.{u + 1}` admits all finite limits. -/
theorem IsInfinityTopos.exists_finiteLimitDiagram {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) ⦃K : SSet.{u + 1}⦄ (hK : K.Finite) (q : K ⟶ X) :
    ∃ c : simplicialLeftCone K ⟶ X,
      simplicialLeftConeDiagram.app K ≫ c = q ∧ IsLimitDiagram c := by
  let : FunctorToTypes.Small.{u} K := small_of_finite.{u, u + 1} K hK
  exact hX.exists_smallLimitDiagram q

/-! ### The terminal ∞-topos `Δ[0]` -/

set_option backward.isDefEq.respectTransparency false in
/-- `Δ[0]` is an ∞-topos, presented by presheaves on the empty simplicial set. -/
theorem isInfinityTopos_stdSimplex_zero :
    IsInfinityTopos.{u, u + 1} (Δ[0] : SSet.{u + 1}) := by
  let B : SSet.{u} := (⊥ : (Δ[0] : SSet.{u}).Subcomplex)
  have hEmpty (d : SimplexCategoryᵒᵖ) : IsEmpty (B.obj d) :=
    ⟨fun x ↦ x.property⟩
  have hB : B.Quasicategory := by
    refine ⟨fun n i σ hi0 hin ↦ ?_⟩
    exact False.elim ((hEmpty (op ⦋0⦌)).false (σ.app (op ⦋0⦌) (hornVertex i hi0 hin 0)))
  have hTermPresheaf : IsTerminal (printedPresheaves B) := by
    refine IsTerminal.ofUniqueHom (fun K ↦ curry
      { app := fun d ↦ TypeCat.ofHom fun x ↦ False.elim ((hEmpty _).false x.1.down)
        naturality := fun _ _ _ ↦ by ext x; exact False.elim ((hEmpty _).false x.1.down) })
      (fun K m ↦ by
        apply uncurry_injective
        ext d x
        exact False.elim ((hEmpty _).false x.1.down))
  let e : PresheafAmbient.presheaves.{u, u + 1} B ≅ (Δ[0] : SSet.{u + 1}) :=
    presheavesAmbientSelfIso B ≪≫ hTermPresheaf.uniqueUpToIso stdSimplex.isTerminalObj₀
  let : (Δ[0] : SSet.{u + 1}).Quasicategory := quasicategory_stdSimplex 0
  let : (PresheafAmbient.presheaves.{u, u + 1} B).Quasicategory := quasicategory_of_iso e
  refine ⟨B, hB, e.hom, e.inv,
    isQuasicategoryLeftAdjoint_of_areHomotopic_id
      (by rw [e.hom_inv_id]; exact AreHomotopic.refl _)
      (by rw [e.inv_hom_id]; exact AreHomotopic.refl _),
    ((SimplicialMap.isGeometricEquivalence_iff e.inv).1
      (SimplicialMap.IsCategoricalEquivalence.of_isIso e.inv)).1,
    isLeftExact_of_categoricalEquivalences (categoricalEquivalences.of_isIso e.hom),
    Cardinal.aleph0.{u}, ?_⟩
  refine ⟨inferInstance, inferInstance, Cardinal.isRegular_aleph0, ?_, ?_⟩
  · intro K _ _ d
    let : (printedPresheaves B).Quasicategory :=
      quasicategory_of_iso (presheavesAmbientSelfIso B).symm
    obtain ⟨c', hc', hcol'⟩ := (exists_limitAndColimitDiagrams_presheaves
      (d ≫ (presheavesAmbientSelfIso B).hom)).2
    refine ⟨c' ≫ (presheavesAmbientSelfIso B).inv, ?_,
      (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
        (SimplicialMap.IsCategoricalEquivalence.of_isIso (presheavesAmbientSelfIso B).inv) c').2
        hcol'⟩
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (presheavesAmbientSelfIso B).inv) hc').trans
        (by rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]))
  · intro K _ _ c hc
    have hcomp : c ≫ e.hom ≫ e.inv = c := by rw [e.hom_inv_id, Category.comp_id]
    exact hcomp.symm ▸ hc

/-! ### Functor ∞-topoi `Fun(K, X)` (HTT 5.4.7.11(b)-(c) for `LTop`) -/

/-- Evaluation at a vertex of `K` on `Fun(K, X)` is an `LTop`-morphism whenever
`X` is an ∞-topos. -/
theorem isLTopMorphism_evalAtVertex {K X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) (k : K _⦋0⦌) :
    IsLTopMorphism.{u, u + 1} (evalAtVertex k X : (ihom K).obj X ⟶ X) := by
  let : X.Quasicategory := hX.quasicategory
  let : ((ihom K).obj X).Quasicategory := functorSimplicialSet_quasicategory K X
  refine ⟨?_, ?_⟩
  · rw [isLeftExact_iff_preservesFiniteLimits (fun J hJ q ↦ by
      obtain ⟨c, hc, hlim, _⟩ := exists_pointwiseLimitDiagram q (fun a ↦
        hX.exists_finiteLimitDiagram hJ (q ≫ evalAtVertex a X))
      exact ⟨c, hc, hlim⟩)]
    intro J hJ c hc
    exact (isLimitDiagram_functor_iff c (fun a ↦
      hX.exists_finiteLimitDiagram hJ ((simplicialLeftConeDiagram.app J ≫ c) ≫ evalAtVertex a X))).1
      hc k
  · intro J hSmall c hc
    have : FunctorToTypes.Small.{u} J := hSmall
    exact (isColimitDiagram_functorSimplicialSet_iff c (fun a ↦
      hX.exists_smallColimitDiagram (K := J)
        ((simplicialRightConeDiagram.app J ≫ c) ≫ evalAtVertex a X))).1 hc k

/-- A functor `G : Z ⟶ Fun(K, X)` from a finitely complete quasicategory into
`Fun(K, X)` for an ∞-topos `X` is an `LTop`-morphism iff every vertex
evaluation `G ≫ evalAtVertex k X` is an `LTop`-morphism. -/
theorem isLTopMorphism_into_functorSimplicialSet_iff {Z K X : SSet.{u + 1}}
    [Z.Quasicategory]
    (hZ : ∀ ⦃J : SSet.{u + 1}⦄, J.Finite → ∀ q : J ⟶ Z,
      ∃ c : simplicialLeftCone J ⟶ Z,
        simplicialLeftConeDiagram.app J ≫ c = q ∧ IsLimitDiagram c)
    (hX : IsInfinityTopos.{u, u + 1} X) (G : Z ⟶ (ihom K).obj X) :
    IsLTopMorphism.{u, u + 1} G ↔
      ∀ k : K _⦋0⦌, IsLTopMorphism.{u, u + 1} (G ≫ evalAtVertex k X) := by
  let : X.Quasicategory := hX.quasicategory
  let : ((ihom K).obj X).Quasicategory := functorSimplicialSet_quasicategory K X
  constructor
  · intro hG k
    exact hG.comp (isLTopMorphism_evalAtVertex hX k)
  · intro h
    refine ⟨?_, ?_⟩
    · rw [isLeftExact_iff_preservesFiniteLimits hZ]
      intro J hJ c hc
      apply isLimitDiagram_functor_of_pointwise
      intro k
      have h1 : (c ≫ G) ≫ evalAtVertex k X = c ≫ (G ≫ evalAtVertex k X) := Category.assoc c G _
      exact h1.symm ▸ (isLeftExact_iff_preservesFiniteLimits hZ _).1 (h k).leftExact hJ hc
    · intro J hSmall c hc
      have : FunctorToTypes.Small.{u} J := hSmall
      refine (isColimitDiagram_functorSimplicialSet_iff (c ≫ G) (fun k ↦
        hX.exists_smallColimitDiagram (K := J) _)).2 (fun k ↦ ?_)
      have h1 : (c ≫ G) ≫ evalAtVertex k X = c ≫ (G ≫ evalAtVertex k X) := Category.assoc c G _
      exact h1.symm ▸ (h k).preservesSmallColimits c hc

/-- Postcomposition by a categorical equivalence on `Fun(K, -)` is a categorical
equivalence of quasicategories. -/
private theorem categoricalEquivalences_ihom_map {K C D : SSet.{w}}
    [C.Quasicategory] [D.Quasicategory] {f : C ⟶ D} (hf : categoricalEquivalences f) :
    categoricalEquivalences ((ihom K).map f) :=
  (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1
    (SimplicialMap.IsCategoricalEquivalence.functorSimplicialSet_postcomp
      ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences f).2 hf) K)

/-- A localization unit on `P` lifts pointwise to `Fun(K, P)`. -/
private def ihomLocalizationUnit {K P : SSet.{w}} {M : P ⟶ P} (η : LocalizationUnit M) :
    LocalizationUnit ((ihom K).map M) :=
  simplicialHomotopyOfCylinder
    (curry ((α_ K ((ihom K).obj P) (Δ[1] : SSet.{w})).inv ≫
      ((ihom.ev K).app P ▷ (Δ[1] : SSet.{w})) ≫ η.h))
    (by
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry]
      have h0' : (K ◁ (SSet.ι₀ : (ihom K).obj P ⟶ (ihom K).obj P ⊗ Δ[1])) ≫
          (α_ K ((ihom K).obj P) Δ[1]).inv ≫ ((ihom.ev K).app P ▷ Δ[1]) =
          (ihom.ev K).app P ≫ SSet.ι₀ := by
        apply CartesianMonoidalCategory.hom_ext
        · have hf : (K ◁ (SSet.ι₀ : (ihom K).obj P ⟶ (ihom K).obj P ⊗ Δ[1])) ≫
              (α_ K ((ihom K).obj P) Δ[1]).inv ≫ fst (K ⊗ (ihom K).obj P) Δ[1] =
              𝟙 (K ⊗ (ihom K).obj P) := by
            apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀]
          calc ((K ◁ SSet.ι₀) ≫ (α_ K ((ihom K).obj P) Δ[1]).inv ≫
                ((ihom.ev K).app P ▷ Δ[1])) ≫ fst P Δ[1]
              = ((K ◁ SSet.ι₀) ≫ (α_ K ((ihom K).obj P) Δ[1]).inv ≫
                  fst (K ⊗ (ihom K).obj P) Δ[1]) ≫ (ihom.ev K).app P := by
                    simp only [Category.assoc, whiskerRight_fst]; rfl
            _ = (ihom.ev K).app P := by rw [hf, Category.id_comp]
            _ = ((ihom.ev K).app P ≫ SSet.ι₀) ≫ fst P Δ[1] := by simp [SSet.ι₀]
        · simp [SSet.ι₀, SSet.comp_const]
      calc (K ◁ SSet.ι₀) ≫ (α_ K ((ihom K).obj P) Δ[1]).inv ≫
            ((ihom.ev K).app P ▷ Δ[1]) ≫ η.h
          = ((K ◁ SSet.ι₀) ≫ (α_ K ((ihom K).obj P) Δ[1]).inv ≫
              ((ihom.ev K).app P ▷ Δ[1])) ≫ η.h := by simp only [Category.assoc]
        _ = (ihom.ev K).app P ≫ SSet.ι₀ ≫ η.h := by rw [h0', Category.assoc]
        _ = (ihom.ev K).app P := by rw [η.h₀]; exact Category.comp_id _
        _ = uncurry (𝟙 ((ihom K).obj P)) := by rw [uncurry_eq, whiskerLeft_id, Category.id_comp])
    (by
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry]
      have h1' : (K ◁ (SSet.ι₁ : (ihom K).obj P ⟶ (ihom K).obj P ⊗ Δ[1])) ≫
          (α_ K ((ihom K).obj P) Δ[1]).inv ≫ ((ihom.ev K).app P ▷ Δ[1]) =
          (ihom.ev K).app P ≫ SSet.ι₁ := by
        apply CartesianMonoidalCategory.hom_ext
        · have hf : (K ◁ (SSet.ι₁ : (ihom K).obj P ⟶ (ihom K).obj P ⊗ Δ[1])) ≫
              (α_ K ((ihom K).obj P) Δ[1]).inv ≫ fst (K ⊗ (ihom K).obj P) Δ[1] =
              𝟙 (K ⊗ (ihom K).obj P) := by
            apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁]
          calc ((K ◁ SSet.ι₁) ≫ (α_ K ((ihom K).obj P) Δ[1]).inv ≫
                ((ihom.ev K).app P ▷ Δ[1])) ≫ fst P Δ[1]
              = ((K ◁ SSet.ι₁) ≫ (α_ K ((ihom K).obj P) Δ[1]).inv ≫
                  fst (K ⊗ (ihom K).obj P) Δ[1]) ≫ (ihom.ev K).app P := by
                    simp only [Category.assoc, whiskerRight_fst]; rfl
            _ = (ihom.ev K).app P := by rw [hf, Category.id_comp]
            _ = ((ihom.ev K).app P ≫ SSet.ι₁) ≫ fst P Δ[1] := by simp [SSet.ι₁]
        · simp [SSet.ι₁, SSet.comp_const]
      calc (K ◁ SSet.ι₁) ≫ (α_ K ((ihom K).obj P) Δ[1]).inv ≫
            ((ihom.ev K).app P ▷ Δ[1]) ≫ η.h
          = ((K ◁ SSet.ι₁) ≫ (α_ K ((ihom K).obj P) Δ[1]).inv ≫
              ((ihom.ev K).app P ▷ Δ[1])) ≫ η.h := by simp only [Category.assoc]
        _ = (ihom.ev K).app P ≫ SSet.ι₁ ≫ η.h := by rw [h1', Category.assoc]
        _ = (ihom.ev K).app P ≫ M := by rw [η.h₁]
        _ = uncurry ((ihom K).map M) := by
              rw [uncurry_eq]
              exact ((ihom.ev K).naturality M).symm)

private theorem ihomLocalizationUnit_eval {K P : SSet.{w}} {M : P ⟶ P} (η : LocalizationUnit M)
    (k : K _⦋0⦌) :
    (ihomLocalizationUnit (K := K) η).h ≫ evalAtVertex k P =
      (evalAtVertex k P ▷ (Δ[1] : SSet.{w})) ≫ η.h := by
  rw [comp_evalAtVertex]
  have hu : uncurry (ihomLocalizationUnit (K := K) η).h =
      (α_ K ((ihom K).obj P) (Δ[1] : SSet.{w})).inv ≫
        ((ihom.ev K).app P ▷ (Δ[1] : SSet.{w})) ≫ η.h :=
    uncurry_curry _
  rw [hu]
  have hev : lift (SSet.const k) (fst ((ihom K).obj P) (Δ[1] : SSet.{w})) ≫ (ihom.ev K).app P =
      fst ((ihom K).obj P) (Δ[1] : SSet.{w}) ≫ evalAtVertex k P := by
    rw [comp_evalAtVertex, uncurry_eq, ← Category.assoc]
    congr 1
  have hl : lift (SSet.const k) (𝟙 ((ihom K).obj P ⊗ (Δ[1] : SSet.{w}))) ≫
      (α_ K ((ihom K).obj P) (Δ[1] : SSet.{w})).inv ≫ ((ihom.ev K).app P ▷ (Δ[1] : SSet.{w})) =
      evalAtVertex k P ▷ (Δ[1] : SSet.{w}) := by
    apply CartesianMonoidalCategory.hom_ext
    · have hl1 : lift (SSet.const k) (𝟙 ((ihom K).obj P ⊗ (Δ[1] : SSet.{w}))) ≫
          (α_ K ((ihom K).obj P) (Δ[1] : SSet.{w})).inv ≫
            ((ihom.ev K).app P ▷ (Δ[1] : SSet.{w})) ≫ fst P (Δ[1] : SSet.{w}) =
          lift (SSet.const k) (fst ((ihom K).obj P) (Δ[1] : SSet.{w})) ≫ (ihom.ev K).app P := by
        rw [whiskerRight_fst, ← Category.assoc, ← Category.assoc]
        congr 1
      calc (lift (SSet.const k) (𝟙 ((ihom K).obj P ⊗ (Δ[1] : SSet.{w}))) ≫
            (α_ K ((ihom K).obj P) (Δ[1] : SSet.{w})).inv ≫
              ((ihom.ev K).app P ▷ (Δ[1] : SSet.{w}))) ≫ fst P (Δ[1] : SSet.{w})
          = lift (SSet.const k) (𝟙 ((ihom K).obj P ⊗ (Δ[1] : SSet.{w}))) ≫
              (α_ K ((ihom K).obj P) (Δ[1] : SSet.{w})).inv ≫
                ((ihom.ev K).app P ▷ (Δ[1] : SSet.{w})) ≫ fst P (Δ[1] : SSet.{w}) := by
                  simp only [Category.assoc]
        _ = lift (SSet.const k) (fst ((ihom K).obj P) (Δ[1] : SSet.{w})) ≫ (ihom.ev K).app P := hl1
        _ = fst ((ihom K).obj P) (Δ[1] : SSet.{w}) ≫ evalAtVertex k P := hev
        _ = (evalAtVertex k P ▷ (Δ[1] : SSet.{w})) ≫ fst P (Δ[1] : SSet.{w}) :=
              (whiskerRight_fst _ _).symm
    · simp
  calc lift (SSet.const k) (𝟙 ((ihom K).obj P ⊗ (Δ[1] : SSet.{w}))) ≫
        (α_ K ((ihom K).obj P) (Δ[1] : SSet.{w})).inv ≫ ((ihom.ev K).app P ▷ (Δ[1] : SSet.{w})) ≫ η.h
      = (lift (SSet.const k) (𝟙 ((ihom K).obj P ⊗ (Δ[1] : SSet.{w}))) ≫
          (α_ K ((ihom K).obj P) (Δ[1] : SSet.{w})).inv ≫
            ((ihom.ev K).app P ▷ (Δ[1] : SSet.{w}))) ≫ η.h := by simp only [Category.assoc]
    _ = (evalAtVertex k P ▷ (Δ[1] : SSet.{w})) ≫ η.h := by rw [hl]

private theorem isEquivalenceEdge_of_edge {C : SSet.{w}} [C.Quasicategory] {x y : C _⦋0⦌}
    (e : SSet.Edge x y) :
    IsEquivalenceEdge (SSet.yonedaEquiv.symm e.edge) ↔ IsIso (SSet.HomotopyCategory.homMk e) := by
  unfold IsEquivalenceEdge
  have h1 : Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm e.edge)) =
      e.ofEq (by simp [e.src_eq]) (by simp [e.tgt_eq]) := by
    apply Edge.ext
    exact Equiv.apply_symm_apply _ _
  rw [h1, isIso_homMk_ofEq_iff]

private theorem ihomLocalizationUnit_hasInvertibleWhiskerings {K P : SSet.{w}} [P.Quasicategory]
    {M : P ⟶ P} (η : LocalizationUnit M) (hη : η.HasInvertibleWhiskerings) :
    (ihomLocalizationUnit (K := K) η).HasInvertibleWhiskerings := by
  let : ((ihom K).obj P).Quasicategory := functorSimplicialSet_quasicategory K P
  intro f
  constructor
  · rw [← isEquivalenceEdge_of_edge, isEquivalenceEdge_iff_pointwise]
    intro k
    have heq : lift (SSet.const k) (𝟙 (Δ[1] : SSet.{w})) ≫
        uncurry (SSet.yonedaEquiv.symm (((ihomLocalizationUnit (K := K) η).app f).map
          ((ihom K).map M)).edge) =
        SSet.yonedaEquiv.symm ((η.app ((evalAtVertex k P).app (op ⦋0⦌) f)).map M).edge := by
      rw [← comp_evalAtVertex]
      rw [Edge.map_edge, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp]
      dsimp only [LocalizationUnit.app]
      rw [simplicialHomotopy_component_yoneda, simplicialHomotopy_component_yoneda]
      calc (IntervalCorrespondence.intervalEdge f ≫ (ihomLocalizationUnit (K := K) η).h ≫
              (ihom K).map M) ≫ evalAtVertex k P
          = IntervalCorrespondence.intervalEdge f ≫ (ihomLocalizationUnit (K := K) η).h ≫
              ((ihom K).map M ≫ evalAtVertex k P) := by simp only [Category.assoc]
        _ = IntervalCorrespondence.intervalEdge f ≫
              ((ihomLocalizationUnit (K := K) η).h ≫ evalAtVertex k P) ≫ M := by
                rw [ihom_map_comp_evalAtVertex]; simp only [Category.assoc]
        _ = (IntervalCorrespondence.intervalEdge f ≫ (evalAtVertex k P ▷ (Δ[1] : SSet.{w}))) ≫
              η.h ≫ M := by rw [ihomLocalizationUnit_eval]; simp only [Category.assoc]
        _ = (IntervalCorrespondence.intervalEdge ((evalAtVertex k P).app (op ⦋0⦌) f) ≫ η.h) ≫ M := by
              rw [← Category.assoc]
              congr 2
              apply CartesianMonoidalCategory.hom_ext <;>
                simp [IntervalCorrespondence.intervalEdge, SSet.const_comp]
    rw [heq, isEquivalenceEdge_of_edge]
    exact (hη ((evalAtVertex k P).app (op ⦋0⦌) f)).1
  · rw [← isEquivalenceEdge_of_edge, isEquivalenceEdge_iff_pointwise]
    intro k
    have heq : lift (SSet.const k) (𝟙 (Δ[1] : SSet.{w})) ≫
        uncurry (SSet.yonedaEquiv.symm ((ihomLocalizationUnit (K := K) η).app
          (((ihom K).map M).app (op ⦋0⦌) f)).edge) =
        SSet.yonedaEquiv.symm (η.app (M.app (op ⦋0⦌) ((evalAtVertex k P).app (op ⦋0⦌) f))).edge := by
      rw [← comp_evalAtVertex]
      dsimp only [LocalizationUnit.app]
      rw [simplicialHomotopy_component_yoneda, simplicialHomotopy_component_yoneda]
      have hv : (evalAtVertex k P).app (op ⦋0⦌) (((ihom K).map M).app (op ⦋0⦌) f) =
          M.app (op ⦋0⦌) ((evalAtVertex k P).app (op ⦋0⦌) f) :=
        ConcreteCategory.congr_hom (congr_app (ihom_map_comp_evalAtVertex k M) (op ⦋0⦌)) f
      rw [← hv]
      calc (IntervalCorrespondence.intervalEdge (((ihom K).map M).app (op ⦋0⦌) f) ≫
              (ihomLocalizationUnit (K := K) η).h) ≫ evalAtVertex k P
          = IntervalCorrespondence.intervalEdge (((ihom K).map M).app (op ⦋0⦌) f) ≫
              ((ihomLocalizationUnit (K := K) η).h ≫ evalAtVertex k P) := Category.assoc _ _ _
        _ = (IntervalCorrespondence.intervalEdge (((ihom K).map M).app (op ⦋0⦌) f) ≫
              (evalAtVertex k P ▷ (Δ[1] : SSet.{w}))) ≫ η.h := by
                rw [ihomLocalizationUnit_eval, Category.assoc]
        _ = IntervalCorrespondence.intervalEdge
              ((evalAtVertex k P).app (op ⦋0⦌) (((ihom K).map M).app (op ⦋0⦌) f)) ≫ η.h := by
                congr 1
                apply CartesianMonoidalCategory.hom_ext <;>
                  simp [IntervalCorrespondence.intervalEdge, SSet.const_comp]
    rw [heq, isEquivalenceEdge_of_edge]
    exact (hη ((evalAtVertex k P).app (op ⦋0⦌) f)).2

/-- A vertex `x` of `P` belongs to `essentialImageProperty M` (for a localization
unit `η` with invertible whiskerings) iff `η.app x` is an isomorphism in `hP`. -/
private theorem mem_essentialImageProperty_iff_isIso_app {P : SSet.{w}} [P.Quasicategory]
    {M : P ⟶ P} (η : LocalizationUnit M) (hη : η.HasInvertibleWhiskerings) (x : P _⦋0⦌) :
    essentialImageProperty M (SSet.HomotopyCategory.mk x) ↔
      IsIso (SSet.HomotopyCategory.homMk (η.app x)) := by
  constructor
  · rintro ⟨y, ⟨e⟩⟩
    obtain ⟨η', hη', hEq⟩ := η.exists_adjunctionUnit_of_hasInvertibleWhiskerings hη
    let a := ordinaryAdjunction η' hη'
    have hff := (isFullyFaithful_fullSubcategory_ι (essentialImageProperty M)).ordinary
    obtain ⟨ff⟩ := hff
    let : (SSet.mapHomotopyCategory (essentialImageSubcategory M).ι).Full := ff.full
    have : (SSet.mapHomotopyCategory (essentialImageSubcategory M).ι).Faithful := ff.faithful
    have : IsIso a.counit := inferInstance
    let z : (essentialImageSubcategory M : SSet.{w}) _⦋0⦌ :=
      ⟨x, (mem_fullSubcategory_obj_zero _ _).2 ⟨y, ⟨e⟩⟩⟩
    have htri := a.right_triangle_components (SSet.HomotopyCategory.mk z)
    have hIsoUnit : IsIso (a.unit.app ((SSet.mapHomotopyCategory (essentialImageSubcategory M).ι).obj
        (SSet.HomotopyCategory.mk z))) := by
      have : IsIso ((SSet.mapHomotopyCategory (essentialImageSubcategory M).ι).map
          (a.counit.app (SSet.HomotopyCategory.mk z))) := inferInstance
      have h1 : IsIso (a.unit.app ((SSet.mapHomotopyCategory (essentialImageSubcategory M).ι).obj
          (SSet.HomotopyCategory.mk z)) ≫
          (SSet.mapHomotopyCategory (essentialImageSubcategory M).ι).map
            (a.counit.app (SSet.HomotopyCategory.mk z))) := by
        rw [htri]; exact IsIso.id _
      exact IsIso.of_isIso_comp_right
        (a.unit.app ((SSet.mapHomotopyCategory (essentialImageSubcategory M).ι).obj
          (SSet.HomotopyCategory.mk z)))
        ((SSet.mapHomotopyCategory (essentialImageSubcategory M).ι).map
          (a.counit.app (SSet.HomotopyCategory.mk z)))
    have hcomp : a.unit.app (SSet.HomotopyCategory.mk x) =
        SSet.HomotopyCategory.homMk (η'.component x) := ordinaryAdjunction_unit_app η' hη' x
    have hM : ((toEssentialImage M ≫ (essentialImageSubcategory M).ι).app (op ⦋0⦌) x) =
        M.app (op ⦋0⦌) x :=
      ConcreteCategory.congr_hom (congr_app (toEssentialImage_ι M) (op ⦋0⦌)) x
    have hEdgeEq : η'.component x = (η.app x).ofEq rfl hM.symm := by
      apply Edge.ext
      apply SSet.yonedaEquiv.symm.injective
      rw [AdjunctionUnitTransformation.component_yoneda]
      change IntervalCorrespondence.intervalEdge x ≫ η'.h = SSet.yonedaEquiv.symm (η.app x).edge
      dsimp only [LocalizationUnit.app]
      rw [simplicialHomotopy_component_yoneda, hEq]
    have hIso' : IsIso (SSet.HomotopyCategory.homMk (η'.component x)) := by
      rw [← hcomp]
      exact hIsoUnit
    rw [hEdgeEq, isIso_homMk_ofEq_iff] at hIso'
    exact hIso'
  · intro hiso
    exact ⟨SSet.HomotopyCategory.mk x, ⟨(asIso (SSet.HomotopyCategory.homMk (η.app x))).symm⟩⟩

/-- For a localization unit `η` on `P`, `Fun(K, essIm M)` is isomorphic to
`essIm (Fun(K, M))` over `Fun(K, P)`. -/
private def ihomEssentialImageIso {K P : SSet.{w}} [P.Quasicategory]
    {M : P ⟶ P} (η : LocalizationUnit M) (hη : η.HasInvertibleWhiskerings) :
    (ihom K).obj (essentialImageSubcategory M : SSet.{w}) ≅
      (essentialImageSubcategory ((ihom K).map M) : SSet.{w}) := by
  let : ((ihom K).obj P).Quasicategory := functorSimplicialSet_quasicategory K P
  have hηK := ihomLocalizationUnit_hasInvertibleWhiskerings (K := K) η hη
  have hmem (f : ((ihom K).obj P) _⦋0⦌) :
      essentialImageProperty ((ihom K).map M) (SSet.HomotopyCategory.mk f) ↔
        ∀ k : K _⦋0⦌, essentialImageProperty M
          (SSet.HomotopyCategory.mk ((evalAtVertex k P).app (op ⦋0⦌) f)) := by
    rw [mem_essentialImageProperty_iff_isIso_app (ihomLocalizationUnit (K := K) η) hηK f,
      ← isEquivalenceEdge_of_edge, isEquivalenceEdge_iff_pointwise]
    refine forall_congr' fun k ↦ ?_
    rw [mem_essentialImageProperty_iff_isIso_app η hη, ← isEquivalenceEdge_of_edge]
    have heq : lift (SSet.const k) (𝟙 (Δ[1] : SSet.{w})) ≫
        uncurry (SSet.yonedaEquiv.symm ((ihomLocalizationUnit (K := K) η).app f).edge) =
        SSet.yonedaEquiv.symm (η.app ((evalAtVertex k P).app (op ⦋0⦌) f)).edge := by
      rw [← comp_evalAtVertex]
      dsimp only [LocalizationUnit.app]
      rw [simplicialHomotopy_component_yoneda, simplicialHomotopy_component_yoneda]
      calc (IntervalCorrespondence.intervalEdge f ≫ (ihomLocalizationUnit (K := K) η).h) ≫
              evalAtVertex k P
          = IntervalCorrespondence.intervalEdge f ≫
              ((ihomLocalizationUnit (K := K) η).h ≫ evalAtVertex k P) := Category.assoc _ _ _
        _ = (IntervalCorrespondence.intervalEdge f ≫ (evalAtVertex k P ▷ (Δ[1] : SSet.{w}))) ≫ η.h := by
              rw [ihomLocalizationUnit_eval, Category.assoc]
        _ = IntervalCorrespondence.intervalEdge ((evalAtVertex k P).app (op ⦋0⦌) f) ≫ η.h := by
              congr 1
              apply CartesianMonoidalCategory.hom_ext <;>
                simp [IntervalCorrespondence.intervalEdge, SSet.const_comp]
    rw [heq]
  have hrange : ∀ {d : SimplexCategoryᵒᵖ} (x : ((ihom K).obj P).obj d),
      (∃ y : ((ihom K).obj (essentialImageSubcategory M : SSet.{w})).obj d,
        ((ihom K).map (essentialImageSubcategory M).ι).app d y = x) ↔
      x ∈ (essentialImageSubcategory ((ihom K).map M)).obj d := by
    intro d x
    obtain ⟨n⟩ := d
    rw [mem_fullSubcategory_obj]
    constructor
    · rintro ⟨y, rfl⟩ i
      have h' : essentialImageProperty ((ihom K).map M)
          (SSet.HomotopyCategory.mk (((ihom K).map (essentialImageSubcategory M).ι).app (op ⦋0⦌)
            (((ihom K).obj (essentialImageSubcategory M : SSet.{w})).map i.op y))) := by
        rw [hmem]
        intro k
        have hv : (evalAtVertex k P).app (op ⦋0⦌)
            (((ihom K).map (essentialImageSubcategory M).ι).app (op ⦋0⦌)
              (((ihom K).obj (essentialImageSubcategory M : SSet.{w})).map i.op y)) =
            (essentialImageSubcategory M).ι.app (op ⦋0⦌)
              ((evalAtVertex k (essentialImageSubcategory M : SSet.{w})).app (op ⦋0⦌)
                (((ihom K).obj (essentialImageSubcategory M : SSet.{w})).map i.op y)) :=
          ConcreteCategory.congr_hom (congr_app (ihom_map_comp_evalAtVertex k
            (essentialImageSubcategory M).ι) (op ⦋0⦌)) _
        rw [hv]
        exact (mem_fullSubcategory_obj_zero _ _).1
          (((evalAtVertex k (essentialImageSubcategory M : SSet.{w})).app (op ⦋0⦌) _).property)
      have hnat := ConcreteCategory.congr_hom
        (((ihom K).map (essentialImageSubcategory M).ι).naturality i.op) y
      exact hnat ▸ h'
    · intro hx
      let f : K ⊗ stdSimplex.obj n ⟶ P := uncurry (SSet.yonedaEquiv.symm x)
      have hf : Subcomplex.range f ≤ essentialImageSubcategory M := by
        intro d' z hz
        obtain ⟨p, rfl⟩ := hz
        obtain ⟨m⟩ := d'
        rw [mem_fullSubcategory_obj]
        intro j
        let p₀ : (K ⊗ stdSimplex.obj n) _⦋0⦌ := (K ⊗ stdSimplex.obj n).map j.op p
        let k₀ : K _⦋0⦌ := (fst K (stdSimplex.obj n)).app (op ⦋0⦌) p₀
        let i₀ : ⦋0⦌ ⟶ n := stdSimplex.objEquiv ((snd K (stdSimplex.obj n)).app (op ⦋0⦌) p₀)
        have hxj := (hmem (((ihom K).obj P).map i₀.op x)).1 (hx i₀) k₀
        have heval : (evalAtVertex k₀ P).app (op ⦋0⦌) (((ihom K).obj P).map i₀.op x) =
            P.map j.op (f.app (op m) p) := by
          have h1 : SSet.yonedaEquiv.symm (((ihom K).obj P).map i₀.op x) =
              stdSimplex.map i₀ ≫ SSet.yonedaEquiv.symm x := by
            apply SSet.yonedaEquiv.injective
            rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
            exact (ConcreteCategory.congr_hom ((SSet.yonedaEquiv.symm x).naturality i₀.op)
              (stdSimplex.objEquiv.symm (𝟙 n))).symm
          have h2 : SSet.yonedaEquiv.symm (P.map j.op (f.app (op m) p)) =
              SSet.yonedaEquiv.symm p₀ ≫ f := by
            apply SSet.yonedaEquiv.injective
            rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
            simpa only [ConcreteCategory.comp_apply] using
              (ConcreteCategory.congr_hom (f.naturality j.op) p).symm
          apply SSet.yonedaEquiv.symm.injective
          rw [h2]
          have hpair : SSet.yonedaEquiv.symm p₀ =
              lift (SSet.const k₀) (stdSimplex.map i₀) := by
            apply CartesianMonoidalCategory.hom_ext
            · apply SSet.yonedaEquiv.injective
              rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, lift_fst, SSet.yonedaEquiv_const]
            · apply SSet.yonedaEquiv.injective
              rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, lift_snd]
              exact (stdSimplex.objEquiv.symm_apply_apply _).symm
          rw [hpair]
          have h3 : lift (SSet.const k₀) (stdSimplex.map i₀) ≫ f =
              (stdSimplex.map i₀ ≫ SSet.yonedaEquiv.symm x) ≫ evalAtVertex k₀ P := by
            rw [comp_evalAtVertex, uncurry_natural_left, ← Category.assoc]
            congr 1
          rw [h3, ← h1]
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        rwa [← heval]
      let g : K ⊗ stdSimplex.obj n ⟶ (essentialImageSubcategory M : SSet.{w}) :=
        Subcomplex.lift f hf
      refine ⟨SSet.yonedaEquiv (curry g), ?_⟩
      apply SSet.yonedaEquiv.symm.injective
      have hcomp : SSet.yonedaEquiv.symm (((ihom K).map (essentialImageSubcategory M).ι).app (op n)
          (SSet.yonedaEquiv (curry g))) = curry g ≫ (ihom K).map (essentialImageSubcategory M).ι := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
      rw [hcomp]
      apply uncurry_injective
      rw [uncurry_natural_right, uncurry_curry]
      exact Subcomplex.lift_ι f hf
  have hmono : Mono ((ihom K).map (essentialImageSubcategory M).ι) := inferInstance
  let toSub : (ihom K).obj (essentialImageSubcategory M : SSet.{w}) ⟶
      (essentialImageSubcategory ((ihom K).map M) : SSet.{w}) :=
    Subcomplex.lift ((ihom K).map (essentialImageSubcategory M).ι) (fun d x ⟨y, hy⟩ ↦
      (hrange x).1 ⟨y, hy⟩)
  have hbij (d : SimplexCategoryᵒᵖ) : Function.Bijective (toSub.app d) := by
    constructor
    · intro a b hab
      have h1 : ((ihom K).map (essentialImageSubcategory M).ι).app d a =
          ((ihom K).map (essentialImageSubcategory M).ι).app d b := by
        dsimp only [toSub] at hab
        exact congrArg Subtype.val hab
      exact (injective_of_mono (((ihom K).map (essentialImageSubcategory M).ι).app d)) h1
    · intro ⟨x, hx⟩
      obtain ⟨y, hy⟩ := (hrange x).2 hx
      exact ⟨y, Subtype.ext hy⟩
  haveI : ∀ d, IsIso (toSub.app d) := fun d ↦ (isIso_iff_bijective _).2 (hbij d)
  haveI : IsIso toSub := NatIso.isIso_of_isIso_app toSub
  exact asIso toSub

set_option backward.isDefEq.respectTransparency false in
/-- **Functor ∞-topoi (HTT 5.4.7.11(b) for `LTop`).** For every degreewise
`u`-small simplicial set `K` and every ∞-topos `X` in `SSet.{u + 1}`, the
functor ∞-category `Fun(K, X)` is an ∞-topos. -/
theorem isInfinityTopos_functorSimplicialSet {K X : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} K] (hX : IsInfinityTopos.{u, u + 1} X) :
    IsInfinityTopos.{u, u + 1} ((ihom K).obj X) := by
  let : X.Quasicategory := hX.quasicategory
  let : ((ihom K).obj X).Quasicategory := functorSimplicialSet_quasicategory K X
  obtain ⟨C, hC, L, R, hAdj, hR, hL, κ, hκ⟩ := hX
  let P := PresheafAmbient.presheaves.{u, u + 1} C
  let : P.Quasicategory := by obtain ⟨M, _, _⟩ := hAdj; exact M.sourceQuasicategory
  let Ksmall : SSet.{u} := FunctorToTypes.shrink.{u} K
  let eK : (SSet.uliftFunctor.{u + 1, u}).obj Ksmall ≅ K :=
    NatIso.ofComponents (fun d ↦ (Equiv.ulift.trans (equivShrink (K.obj d)).symm).toIso) (by
      intro d₁ d₂ f
      ext ⟨x⟩
      exact (equivShrink (K.obj d₂)).symm_apply_apply _)
  -- Replace `Ksmall.op` with a `u`-small quasicategory `Q` via Joyal factorization.
  let := joyalModelCategory.{u}
  let fac := factorizationData (HomotopicalAlgebra.trivialCofibrations SSet.{u})
    (HomotopicalAlgebra.fibrations SSet.{u}) (terminal.from Ksmall.op)
  let Q : SSet.{u} := fac.Z
  let iQ : Ksmall.op ⟶ Q := fac.i
  have hQ : Q.Quasicategory := by
    have hf : HomotopicalAlgebra.fibrations SSet.{u} (terminal.from Q) := by
      rw [terminal.hom_ext (terminal.from Q) fac.p]
      exact fac.hp
    have : HomotopicalAlgebra.IsFibrant Q := ⟨hf⟩
    exact (joyalModelCategory_isFibrant_iff Q).1 inferInstance
  have hiQ : categoricalEquivalences iQ := by
    have hw : HomotopicalAlgebra.WeakEquivalence iQ :=
      ((HomotopicalAlgebra.mem_trivialCofibrations_iff iQ).1 fac.hi).2
    rw [HomotopicalAlgebra.weakEquivalence_iff, joyalModelCategory_classes.{u}.2.1] at hw
    exact hw
  let D : SSet.{u} := Q ⊗ C
  have hD : D.Quasicategory := SSet.quasicategory_of_innerFibration (snd Q C)
  have hKC_eq : categoricalEquivalences (iQ ▷ C) := hiQ.whiskerRight C
  have hDop_eq : categoricalEquivalences (opFunctor.map (iQ ▷ C)) :=
    (categoricalEquivalences_op_iff _).2 hKC_eq
  have hLocEnd : IsLocalizationEndofunctor (L ≫ R) :=
    ⟨X, inferInstance, L, R, hAdj, hR, NaturallyEquivalent.refl _⟩
  obtain ⟨η, hη⟩ := ((localizationUnitCriterion (L ≫ R)).out 1 3).1 hLocEnd
  obtain ⟨qX, _, hqX⟩ := exists_equivalence_to_essentialImage_of_localization hAdj hR
    (NaturallyEquivalent.refl _)
  have hηK := ihomLocalizationUnit_hasInvertibleWhiskerings (K := K) η hη
  let M : (ihom K).obj P ⟶ (ihom K).obj P := (ihom K).map (L ≫ R)
  have hAdjK : IsQuasicategoryLeftAdjoint (toEssentialImage M) (essentialImageSubcategory M).ι :=
    ((localizationUnitCriterion M).out 3 2).1
      (⟨ihomLocalizationUnit (K := K) η, hηK⟩ : ∃ η' : LocalizationUnit M, η'.HasInvertibleWhiskerings)
  let eX : (ihom K).obj X ⟶ (essentialImageSubcategory M : SSet.{u + 1}) :=
    (ihom K).map qX ≫ (ihomEssentialImageIso (K := K) η hη).hom
  have heX : categoricalEquivalences eX :=
    categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences_ihom_map hqX.categoricalEquivalences)
      (categoricalEquivalences.of_isIso _)
  suffices hSub : IsInfinityTopos.{u, u + 1} (essentialImageSubcategory M : SSet.{u + 1}) by
    obtain ⟨eXInv, h1, h2⟩ := (categoricalEquivalences_iff_exists_inverse eX).1 heX
    exact hSub.of_categoricalEquivalences
      ((categoricalEquivalences_iff_exists_inverse eXInv).2 ⟨eX, h2, h1⟩)
  have hP_fin : ∀ ⦃J : SSet.{u + 1}⦄, J.Finite → ∀ q : J ⟶ P,
      ∃ c : simplicialLeftCone J ⟶ P,
        simplicialLeftConeDiagram.app J ≫ c = q ∧ IsLimitDiagram c := by
    intro J hJ q
    let : FunctorToTypes.Small.{u} J := small_of_finite.{u, u + 1} J hJ
    let eP := presheavesAmbientSelfIso C
    let : (printedPresheaves C).Quasicategory := quasicategory_of_iso eP.symm
    obtain ⟨c, hc, hlim⟩ := (exists_limitAndColimitDiagrams_presheaves (q ≫ eP.hom)).1
    refine ⟨c ≫ eP.inv, ?_,
      (isLimitDiagram_comp_iff_of_isCategoricalEquivalence
        (SimplicialMap.IsCategoricalEquivalence.of_isIso eP.inv) c).2 hlim⟩
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ eP.inv) hc).trans (by rw [Category.assoc, eP.hom_inv_id, Category.comp_id]))
  have hPK_fin : ∀ ⦃J : SSet.{u + 1}⦄, J.Finite → ∀ q : J ⟶ (ihom K).obj P,
      ∃ c : simplicialLeftCone J ⟶ (ihom K).obj P,
        simplicialLeftConeDiagram.app J ≫ c = q ∧ IsLimitDiagram c := by
    intro J hJ q
    obtain ⟨c, hc, hlim, _⟩ := exists_pointwiseLimitDiagram q (fun k ↦ hP_fin hJ _)
    exact ⟨c, hc, hlim⟩
  have hLR_lim : ∀ ⦃J : SSet.{u + 1}⦄, J.Finite →
      ∀ ⦃c : simplicialLeftCone J ⟶ P⦄, IsLimitDiagram c → IsLimitDiagram (c ≫ (L ≫ R)) := by
    intro J hJ c hc
    have hcL : IsLimitDiagram (c ≫ L) := (isLeftExact_iff_preservesFiniteLimits hP_fin L).1 hL hJ hc
    rw [← Category.assoc]
    exact hAdj.isLimitDiagram_comp (c ≫ L) hcL
  have hToEss_leftExact : IsLeftExact (toEssentialImage M) := by
    rw [isLeftExact_iff_preservesFiniteLimits hPK_fin]
    intro J hJ c hc
    apply isLimitDiagram_of_fullyFaithful (isFullyFaithful_fullSubcategory_ι _)
    have hcomp : (c ≫ toEssentialImage M) ≫ (essentialImageSubcategory M).ι = c ≫ M := by
      rw [Category.assoc, toEssentialImage_ι]
    rw [hcomp]
    apply isLimitDiagram_functor_of_pointwise
    intro k
    have hck : IsLimitDiagram (c ≫ evalAtVertex k P) :=
      (isLimitDiagram_functor_iff c (fun a ↦ hP_fin hJ _)).1 hc k
    have h1 : (c ≫ M) ≫ evalAtVertex k P = (c ≫ evalAtVertex k P) ≫ (L ≫ R) := by
      simp only [M, Category.assoc, ihom_map_comp_evalAtVertex]
    exact h1.symm ▸ hLR_lim hJ hck
  have hM_cont : IsKappaContinuousOfSize M κ := by
    refine ⟨inferInstance, inferInstance, hκ.isRegular, ?_, ?_⟩
    · intro J hSmall hJ d
      have : FunctorToTypes.Small.{u} J := hSmall
      obtain ⟨c, hc, hcol⟩ := exists_colimitDiagram_functorSimplicialSet d (fun k ↦
        hκ.exists_colimit hJ (d ≫ evalAtVertex k P))
      exact ⟨c, hc, hcol⟩
    · intro J hSmall hJ c hc
      have : FunctorToTypes.Small.{u} J := hSmall
      refine (isColimitDiagram_functorSimplicialSet_iff (c ≫ M) (fun k ↦ by
        obtain ⟨c', hc', hcol'⟩ := hκ.exists_colimit (K := J) hJ
          ((simplicialRightConeDiagram.app J ≫ c) ≫ evalAtVertex k P)
        refine ⟨c' ≫ (L ≫ R), ?_, hκ.preserves_colimit hJ c' hcol'⟩
        exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (L ≫ R)) hc').trans
          (by simp only [M, Category.assoc, ihom_map_comp_evalAtVertex])))).2
        (fun k ↦ ?_)
      have hck : IsColimitDiagram (c ≫ evalAtVertex k P) :=
        (isColimitDiagram_functorSimplicialSet_iff c (fun a ↦
          hκ.exists_colimit (K := J) hJ _)).1 hc k
      have heq : (c ≫ M) ≫ evalAtVertex k P = (c ≫ evalAtVertex k P) ≫ (L ≫ R) := by
        simp only [M, Category.assoc, ihom_map_comp_evalAtVertex]
      exact heq.symm ▸ hκ.preserves_colimit hJ _ hck
  let eD : PresheafAmbient.presheaves.{u, u + 1} D ≅
      (ihom ((SSet.uliftFunctor.{u + 1, u}).obj D.op)).obj spaces.{u} :=
    presheavesAmbientSelfIso D
  let eP : P ≅ (ihom ((SSet.uliftFunctor.{u + 1, u}).obj C.op)).obj spaces.{u} :=
    presheavesAmbientSelfIso C
  let opProdIso (A B : SSet.{u}) : (A ⊗ B).op ≅ A.op ⊗ B.op :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)
  let opOpIso (A : SSet.{u}) : A.op.op ≅ A :=
    SSet.opEquivalence.counitIso.app A
  let uliftProdIso (A B : SSet.{u}) :
      (SSet.uliftFunctor.{u + 1, u}).obj (A ⊗ B) ≅
        (SSet.uliftFunctor.{u + 1, u}).obj A ⊗ (SSet.uliftFunctor.{u + 1, u}).obj B :=
    NatIso.ofComponents (fun d ↦
      { hom := TypeCat.ofHom fun x ↦ (ULift.up x.down.1, ULift.up x.down.2)
        inv := TypeCat.ofHom fun x ↦ ULift.up (x.1.down, x.2.down)
        hom_inv_id := rfl
        inv_hom_id := rfl }) (fun _ ↦ rfl)
  let baseMap : (SSet.uliftFunctor.{u + 1, u}).obj C.op ⊗ K ⟶
      (SSet.uliftFunctor.{u + 1, u}).obj D.op :=
    ((SSet.uliftFunctor.{u + 1, u}).obj C.op ◁ eK.inv) ≫
      (β_ _ _).hom ≫
      ((SSet.uliftFunctor.{u + 1, u}).map (opOpIso Ksmall).inv ▷ _) ≫
      (uliftProdIso Ksmall.op.op C.op).inv ≫
      (SSet.uliftFunctor.{u + 1, u}).map (opProdIso Ksmall.op C).inv ≫
      (SSet.uliftFunctor.{u + 1, u}).map (opFunctor.map (iQ ▷ C))
  have hBaseEq : categoricalEquivalences baseMap := by
    have h1 : categoricalEquivalences ((SSet.uliftFunctor.{u + 1, u}).map (opFunctor.map (iQ ▷ C))) :=
      categoricalEquivalences_uliftFunctor_map hDop_eq
    exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
      (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
        (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
          (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
            (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _) h1))))
  let ePres : PresheafAmbient.presheaves.{u, u + 1} D ⟶ (ihom K).obj P :=
    eD.hom ≫ (pre baseMap).app spaces.{u} ≫
      (ihomCurryIso ((SSet.uliftFunctor.{u + 1, u}).obj C.op) K spaces.{u}).hom ≫
      (ihom K).map eP.inv
  have hePres : categoricalEquivalences ePres := by
    have hPre : categoricalEquivalences ((pre baseMap).app spaces.{u}) :=
      (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1
        (SimplicialMap.IsCategoricalEquivalence.functorSimplicialSet_precomp
          ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences baseMap).2 hBaseEq)
          spaces.{u})
    exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
      (categoricalEquivalences.comp_mem _ _ hPre
        (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
          (categoricalEquivalences.of_isIso _)))
  let : (PresheafAmbient.presheaves.{u, u + 1} D).Quasicategory := quasicategory_of_iso eD
  obtain ⟨ePresInv, hP1, hP2⟩ := (categoricalEquivalences_iff_exists_inverse ePres).1 hePres
  have hAdjPres : IsQuasicategoryLeftAdjoint ePres ePresInv :=
    isQuasicategoryLeftAdjoint_of_areHomotopic_id
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hP1)
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hP2)
  have hePresInvFF : SimplicialMap.IsFullyFaithful ePresInv :=
    ((SimplicialMap.isGeometricEquivalence_iff ePresInv).1
      ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences ePresInv).2
        ((categoricalEquivalences_iff_exists_inverse ePresInv).2 ⟨ePres, hP2, hP1⟩))).1
  refine ⟨D, hD, ePres ≫ toEssentialImage M, (essentialImageSubcategory M).ι ≫ ePresInv,
    isQuasicategoryLeftAdjoint_comp ePres (toEssentialImage M) ePresInv
      (essentialImageSubcategory M).ι hAdjPres hAdjK,
    SimplicialMap.IsFullyFaithful.comp (isFullyFaithful_fullSubcategory_ι _) hePresInvFF,
    (isLeftExact_of_categoricalEquivalences hePres).comp hToEss_leftExact, κ, ?_⟩
  refine ⟨inferInstance, inferInstance, hκ.isRegular, ?_, ?_⟩
  · intro J hSmall hJ d
    have : FunctorToTypes.Small.{u} J := hSmall
    let : (printedPresheaves D).Quasicategory :=
      quasicategory_of_iso (presheavesAmbientSelfIso D).symm
    obtain ⟨c, hc, hcol⟩ := (exists_limitAndColimitDiagrams_presheaves
      (d ≫ (presheavesAmbientSelfIso D).hom)).2
    refine ⟨c ≫ (presheavesAmbientSelfIso D).inv, ?_,
      (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
        (SimplicialMap.IsCategoricalEquivalence.of_isIso (presheavesAmbientSelfIso D).inv) c).2
        hcol⟩
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (presheavesAmbientSelfIso D).inv) hc).trans
        (by rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]))
  · intro J hSmall hJ c hc
    have : FunctorToTypes.Small.{u} J := hSmall
    have hc1 : IsColimitDiagram (c ≫ ePres) :=
      (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
        ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences ePres).2 hePres) c).2 hc
    have hc2 : IsColimitDiagram ((c ≫ ePres) ≫ M) := hM_cont.preserves_colimit hJ _ hc1
    have hcomp : c ≫ (ePres ≫ toEssentialImage M) ≫ (essentialImageSubcategory M).ι ≫ ePresInv =
        ((c ≫ ePres) ≫ M) ≫ ePresInv := by
      simp only [Category.assoc, toEssentialImage_ι_assoc]
    exact hcomp.symm ▸ (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
      ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences ePresInv).2
        ((categoricalEquivalences_iff_exists_inverse ePresInv).2 ⟨ePres, hP2, hP1⟩)) _).2 hc2

/-! ### Small products of ∞-topoi (HTT Proposition 6.3.2.1) -/

/-- Universe-polymorphic product of quasicategories is a quasicategory. -/
theorem quasicategory_pi_of_factors_poly {ι : Type v} {C : ι → SSet.{w}}
    [HasProduct C] (h : ∀ i, (C i).Quasicategory) : (∏ᶜ C).Quasicategory := by
  refine ⟨fun n i σ hi0 hin ↦ ?_⟩
  choose τ hτ using fun j ↦ (h j).hornFilling hi0 hin (σ ≫ Pi.π C j)
  refine ⟨Pi.lift τ, ?_⟩
  apply Limits.Pi.hom_ext; intro j
  rw [Category.assoc, Pi.lift_comp_π, hτ j]

/-- Universe-polymorphic version of `isColimitDiagram_pi_iff` (for `ι : Type u`
indexing quasicategories in `SSet.{u + 1}`). -/
theorem isColimitDiagram_pi_iff_small {ι : Type u} {K : SSet.{u + 1}} {C : ι → SSet.{u + 1}}
    [∀ i, (C i).Quasicategory] (c : simplicialJoin K (Δ[0] : SSet.{u + 1}) ⟶ ∏ᶜ C) :
    IsColimitDiagram c ↔ ∀ i : ι, IsColimitDiagram (c ≫ Pi.π C i) := by
  let : (∏ᶜ C).Quasicategory := quasicategory_pi_of_factors_poly (fun _ ↦ inferInstance)
  let C' : ULift.{u + 1} ι → SSet.{u + 1} := fun i ↦ C i.down
  let : ∀ i, (C' i).Quasicategory := fun i ↦ inferInstance
  let : (∏ᶜ C').Quasicategory := quasicategory_pi_of_factors (fun _ ↦ inferInstance)
  let e : ∏ᶜ C ≅ ∏ᶜ C' :=
    { hom := Pi.lift fun i : ULift.{u + 1} ι ↦ Pi.π C i.down
      inv := Pi.lift fun i : ι ↦ Pi.π C' (ULift.up i)
      hom_inv_id := by
        apply Limits.Pi.hom_ext; intro i
        rw [Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π, Category.id_comp]
      inv_hom_id := by
        apply Limits.Pi.hom_ext; intro ⟨i⟩
        rw [Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π, Category.id_comp] }
  have : IsIso e.hom := Iso.isIso_hom e
  rw [← isColimitDiagram_comp_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_isIso e.hom) c,
    isColimitDiagram_pi_iff]
  constructor
  · intro h i
    have hπ : e.hom ≫ Pi.π C' (ULift.up i) = Pi.π C i := Pi.lift_comp_π _ (ULift.up i)
    simpa only [Category.assoc, hπ] using h (ULift.up i)
  · intro h ⟨i⟩
    have hπ : e.hom ≫ Pi.π C' (ULift.up i) = Pi.π C i := Pi.lift_comp_π _ (ULift.up i)
    simpa only [Category.assoc, hπ] using h i

private theorem yonedaEquiv_symm_δ {X : SSet.{w}} {n : ℕ} (i : Fin (n + 2)) (x : X _⦋n + 1⦌) :
    SSet.yonedaEquiv.symm (X.δ i x) = stdSimplex.δ i ≫ SSet.yonedaEquiv.symm x := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]

private theorem yonedaEquiv_symm_σ_zero {X : SSet.{w}} (x : X _⦋0⦌) :
    SSet.yonedaEquiv.symm (X.σ (0 : Fin 1) x) = stdSimplex.σ (0 : Fin 1) ≫ SSet.yonedaEquiv.symm x := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
  have hx : (SSet.yonedaEquiv.symm x).app (op ⦋0⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) = x :=
    Equiv.apply_symm_apply SSet.yonedaEquiv x
  have hσ : (Δ[0] : SSet.{w}).map (SimplexCategory.σ (0 : Fin 1)).op (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) =
      SSet.yonedaEquiv (stdSimplex.σ (0 : Fin 1)) := rfl
  have hnat : X.map (SimplexCategory.σ (0 : Fin 1)).op
      ((SSet.yonedaEquiv.symm x).app (op ⦋0⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) =
      (SSet.yonedaEquiv.symm x).app (op ⦋0 + 1⦌)
        ((Δ[0] : SSet.{w}).map (SimplexCategory.σ (0 : Fin 1)).op (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) := by
    simpa only [ConcreteCategory.comp_apply] using
      (ConcreteCategory.congr_hom ((SSet.yonedaEquiv.symm x).naturality (SimplexCategory.σ (0 : Fin 1)).op)
        (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))).symm
  rw [hx, hσ] at hnat
  exact hnat

/-- An edge in a product of quasicategories is an equivalence iff each
projection is an equivalence. -/
theorem isEquivalenceEdge_pi_iff {ι : Type v} {C : ι → SSet.{w}} [∀ i, (C i).Quasicategory]
    [HasProduct C] (a : (Δ[1] : SSet.{w}) ⟶ ∏ᶜ C) :
    IsEquivalenceEdge a ↔ ∀ i : ι, IsEquivalenceEdge (a ≫ Pi.π C i) := by
  let : (∏ᶜ C).Quasicategory := quasicategory_pi_of_factors_poly (fun _ ↦ inferInstance)
  constructor
  · intro ha i
    unfold IsEquivalenceEdge at ha ⊢
    have hsrc : (C i).δ (1 : Fin 2) (SSet.yonedaEquiv (a ≫ Pi.π C i)) =
        (Pi.π C i).app (op ⦋0⦌) ((∏ᶜ C).δ (1 : Fin 2) (SSet.yonedaEquiv a)) := by
      rw [SSet.yonedaEquiv_comp]
      exact (ConcreteCategory.congr_hom ((Pi.π C i).naturality (SimplexCategory.δ (1 : Fin 2)).op) _).symm
    have htgt : (C i).δ (0 : Fin 2) (SSet.yonedaEquiv (a ≫ Pi.π C i)) =
        (Pi.π C i).app (op ⦋0⦌) ((∏ᶜ C).δ (0 : Fin 2) (SSet.yonedaEquiv a)) := by
      rw [SSet.yonedaEquiv_comp]
      exact (ConcreteCategory.congr_hom ((Pi.π C i).naturality (SimplexCategory.δ (0 : Fin 2)).op) _).symm
    have heq : Edge.mk' (SSet.yonedaEquiv (a ≫ Pi.π C i)) =
        ((Edge.mk' (SSet.yonedaEquiv a)).map (Pi.π C i)).ofEq hsrc.symm htgt.symm := by
      apply Edge.ext
      exact SSet.yonedaEquiv_comp a (Pi.π C i)
    rw [heq, isIso_homMk_ofEq_iff]
    exact (SSet.mapHomotopyCategory (Pi.π C i)).map_isIso
      (SSet.HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv a)))
  · intro h
    unfold IsEquivalenceEdge
    rw [isIso_homMk_iff_nonempty_invStruct]
    have hinv (i : ι) : Nonempty (Edge.InvStruct (Edge.mk' (SSet.yonedaEquiv (a ≫ Pi.π C i)))) :=
      (isIso_homMk_iff_nonempty_invStruct _).1 (h i)
    let inv (i : ι) := Classical.choice (hinv i)
    let invMap : (Δ[1] : SSet.{w}) ⟶ ∏ᶜ C := Pi.lift fun i ↦ SSet.yonedaEquiv.symm (inv i).inv.edge
    have hinv_src : (∏ᶜ C).δ (1 : Fin 2) (SSet.yonedaEquiv invMap) =
        (∏ᶜ C).δ (0 : Fin 2) (SSet.yonedaEquiv a) := by
      apply SSet.yonedaEquiv.symm.injective
      apply Limits.Pi.hom_ext; intro i
      rw [yonedaEquiv_symm_δ, yonedaEquiv_symm_δ, Equiv.symm_apply_apply,
        Equiv.symm_apply_apply, Category.assoc, Pi.lift_comp_π, ← yonedaEquiv_symm_δ,
        (inv i).inv.src_eq, yonedaEquiv_symm_δ, Equiv.symm_apply_apply, Category.assoc]
    have hinv_tgt : (∏ᶜ C).δ (0 : Fin 2) (SSet.yonedaEquiv invMap) =
        (∏ᶜ C).δ (1 : Fin 2) (SSet.yonedaEquiv a) := by
      apply SSet.yonedaEquiv.symm.injective
      apply Limits.Pi.hom_ext; intro i
      rw [yonedaEquiv_symm_δ, yonedaEquiv_symm_δ, Equiv.symm_apply_apply,
        Equiv.symm_apply_apply, Category.assoc, Pi.lift_comp_π, ← yonedaEquiv_symm_δ,
        (inv i).inv.tgt_eq, yonedaEquiv_symm_δ, Equiv.symm_apply_apply, Category.assoc]
    refine ⟨{
      inv := (Edge.mk' (SSet.yonedaEquiv invMap)).ofEq hinv_src hinv_tgt
      homInvId :=
        { simplex := SSet.yonedaEquiv (Pi.lift fun i ↦ SSet.yonedaEquiv.symm (inv i).homInvId.simplex)
          d₂ := by
            apply SSet.yonedaEquiv.symm.injective
            apply Limits.Pi.hom_ext; intro i
            have h' := congrArg SSet.yonedaEquiv.symm (inv i).homInvId.d₂
            change SSet.yonedaEquiv.symm ((∏ᶜ C).δ 2 _) ≫ Pi.π C i =
              SSet.yonedaEquiv.symm (SSet.yonedaEquiv a) ≫ Pi.π C i
            rw [yonedaEquiv_symm_δ, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
              Category.assoc, Pi.lift_comp_π]
            rw [yonedaEquiv_symm_δ] at h'
            exact h'.trans (Equiv.symm_apply_apply SSet.yonedaEquiv (a ≫ Pi.π C i))
          d₀ := by
            apply SSet.yonedaEquiv.symm.injective
            apply Limits.Pi.hom_ext; intro i
            have h' := congrArg SSet.yonedaEquiv.symm (inv i).homInvId.d₀
            change SSet.yonedaEquiv.symm ((∏ᶜ C).δ 0 _) ≫ Pi.π C i =
              SSet.yonedaEquiv.symm (SSet.yonedaEquiv invMap) ≫ Pi.π C i
            rw [yonedaEquiv_symm_δ, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
              Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π]
            simpa only [yonedaEquiv_symm_δ] using h'
          d₁ := by
            apply SSet.yonedaEquiv.symm.injective
            apply Limits.Pi.hom_ext; intro i
            have h' := congrArg SSet.yonedaEquiv.symm (inv i).homInvId.d₁
            change SSet.yonedaEquiv.symm ((∏ᶜ C).δ 1 _) ≫ Pi.π C i =
              SSet.yonedaEquiv.symm ((∏ᶜ C).σ (0 : Fin 1) ((∏ᶜ C).δ 1 (SSet.yonedaEquiv a))) ≫ Pi.π C i
            rw [yonedaEquiv_symm_δ, Equiv.symm_apply_apply, Category.assoc, Pi.lift_comp_π,
              yonedaEquiv_symm_σ_zero, yonedaEquiv_symm_δ, Equiv.symm_apply_apply,
              Category.assoc, Category.assoc]
            simpa only [yonedaEquiv_symm_δ, Edge.id_edge, yonedaEquiv_symm_σ_zero,
              Equiv.symm_apply_apply] using h' }
      invHomId :=
        { simplex := SSet.yonedaEquiv (Pi.lift fun i ↦ SSet.yonedaEquiv.symm (inv i).invHomId.simplex)
          d₂ := by
            apply SSet.yonedaEquiv.symm.injective
            apply Limits.Pi.hom_ext; intro i
            have h' := congrArg SSet.yonedaEquiv.symm (inv i).invHomId.d₂
            change SSet.yonedaEquiv.symm ((∏ᶜ C).δ 2 _) ≫ Pi.π C i =
              SSet.yonedaEquiv.symm (SSet.yonedaEquiv invMap) ≫ Pi.π C i
            rw [yonedaEquiv_symm_δ, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
              Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π]
            simpa only [yonedaEquiv_symm_δ] using h'
          d₀ := by
            apply SSet.yonedaEquiv.symm.injective
            apply Limits.Pi.hom_ext; intro i
            have h' := congrArg SSet.yonedaEquiv.symm (inv i).invHomId.d₀
            change SSet.yonedaEquiv.symm ((∏ᶜ C).δ 0 _) ≫ Pi.π C i =
              SSet.yonedaEquiv.symm (SSet.yonedaEquiv a) ≫ Pi.π C i
            rw [yonedaEquiv_symm_δ, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
              Category.assoc, Pi.lift_comp_π]
            rw [yonedaEquiv_symm_δ] at h'
            exact h'.trans (Equiv.symm_apply_apply SSet.yonedaEquiv (a ≫ Pi.π C i))
          d₁ := by
            apply SSet.yonedaEquiv.symm.injective
            apply Limits.Pi.hom_ext; intro i
            have h' := congrArg SSet.yonedaEquiv.symm (inv i).invHomId.d₁
            change SSet.yonedaEquiv.symm ((∏ᶜ C).δ 1 _) ≫ Pi.π C i =
              SSet.yonedaEquiv.symm ((∏ᶜ C).σ (0 : Fin 1) ((∏ᶜ C).δ 0 (SSet.yonedaEquiv a))) ≫ Pi.π C i
            rw [yonedaEquiv_symm_δ, Equiv.symm_apply_apply, Category.assoc, Pi.lift_comp_π,
              yonedaEquiv_symm_σ_zero, yonedaEquiv_symm_δ, Equiv.symm_apply_apply,
              Category.assoc, Category.assoc]
            simpa only [yonedaEquiv_symm_δ, Edge.id_edge, yonedaEquiv_symm_σ_zero,
              Equiv.symm_apply_apply] using h' } }⟩

/-- Limits in a `u`-small product of quasicategories in `SSet.{u + 1}` are pointwise. -/
theorem isLimitDiagram_pi_iff {ι : Type u} {K : SSet.{u + 1}} {C : ι → SSet.{u + 1}}
    [∀ i, (C i).Quasicategory] (c : simplicialLeftCone K ⟶ ∏ᶜ C) :
    IsLimitDiagram c ↔ ∀ i : ι, IsLimitDiagram (c ≫ Pi.π C i) := by
  let : (∏ᶜ C).Quasicategory := quasicategory_pi_of_factors_poly (fun _ ↦ inferInstance)
  let : ∀ i, (C i).op.Quasicategory := fun _ ↦ quasicategory_op
  let : (∏ᶜ C).op.Quasicategory := quasicategory_op
  let : (∏ᶜ fun i ↦ (C i).op).Quasicategory := quasicategory_pi_of_factors_poly (fun _ ↦ inferInstance)
  let hLimOp := isLimitOfPreserves SSet.opEquivalence.functor (limit.isLimit (Discrete.functor C))
  let eOp1 : (∏ᶜ C).op ≅ limit (Discrete.functor C ⋙ SSet.opEquivalence.functor) :=
    hLimOp.conePointUniqueUpToIso (limit.isLimit (Discrete.functor C ⋙ SSet.opEquivalence.functor))
  let eOp2 : limit (Discrete.functor C ⋙ SSet.opEquivalence.functor) ≅ ∏ᶜ (fun i ↦ (C i).op) :=
    HasLimit.isoOfNatIso (Discrete.natIso fun _ ↦ Iso.refl _)
  let eOp : (∏ᶜ C).op ≅ ∏ᶜ (fun i ↦ (C i).op) := eOp1 ≪≫ eOp2
  have : IsIso eOp.hom := Iso.isIso_hom eOp
  let d : simplicialJoin K.op (Δ[0] : SSet.{u + 1}) ⟶ (∏ᶜ C).op := oppositeLimitConeDiagram c
  refine (isLimitDiagram_iff_isColimitDiagram_opposite c).trans ?_
  change IsColimitDiagram d ↔ _
  rw [← isColimitDiagram_comp_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_isIso eOp.hom) d,
    isColimitDiagram_pi_iff_small]
  refine forall_congr' fun i ↦ ?_
  have hπ : eOp.hom ≫ Pi.π (fun j ↦ (C j).op) i = opFunctor.map (Pi.π C i) := by
    change (eOp1.hom ≫ eOp2.hom) ≫ limit.π (Discrete.functor fun j ↦ (C j).op) (Discrete.mk i) = _
    rw [Category.assoc, HasLimit.isoOfNatIso_hom_π]
    change eOp1.hom ≫ limit.π (Discrete.functor C ⋙ SSet.opEquivalence.functor) (Discrete.mk i) ≫ 𝟙 _ = _
    rw [Category.comp_id]
    exact IsLimit.conePointUniqueUpToIso_hom_comp hLimOp (limit.isLimit _) (Discrete.mk i)
  have hcomp : (d ≫ eOp.hom) ≫ Pi.π (fun j ↦ (C j).op) i =
      oppositeLimitConeDiagram (c ≫ Pi.π C i) := by
    rw [Category.assoc, hπ]
    dsimp only [d, oppositeLimitConeDiagram]
    rw [Functor.map_comp]
    exact Category.assoc _ _ _
  rw [hcomp]
  exact (isLimitDiagram_iff_isColimitDiagram_opposite (c ≫ Pi.π C i)).symm

/-- Existence of pointwise limits in a `u`-small product of quasicategories. -/
theorem exists_limitDiagram_pi {ι : Type u} {K : SSet.{u + 1}} {C : ι → SSet.{u + 1}}
    [∀ i, (C i).Quasicategory] (q : K ⟶ ∏ᶜ C)
    (h : ∀ i : ι, ∃ c : simplicialLeftCone K ⟶ C i,
      simplicialLeftConeDiagram.app K ≫ c = q ≫ Pi.π C i ∧ IsLimitDiagram c) :
    ∃ c : simplicialLeftCone K ⟶ ∏ᶜ C,
      simplicialLeftConeDiagram.app K ≫ c = q ∧ IsLimitDiagram c := by
  choose c hc hlim using h
  refine ⟨Pi.lift c, ?_, (isLimitDiagram_pi_iff _).2 (fun i ↦ ?_)⟩
  · apply Limits.Pi.hom_ext; intro i
    rw [Category.assoc, Pi.lift_comp_π, hc i]
  · have hπ : (Pi.lift c : simplicialLeftCone K ⟶ ∏ᶜ C) ≫ Pi.π C i = c i := Pi.lift_comp_π c i
    exact hπ.symm ▸ hlim i

/-- Each projection from a product of ∞-topoi is an `LTop`-morphism. -/
theorem isLTopMorphism_pi_proj {ι : Type u} {X : ι → SSet.{u + 1}}
    (hX : ∀ i, IsInfinityTopos.{u, u + 1} (X i)) (i : ι) :
    IsLTopMorphism.{u, u + 1} (Pi.π X i) := by
  let : ∀ j, (X j).Quasicategory := fun j ↦ (hX j).quasicategory
  let : (∏ᶜ X).Quasicategory := quasicategory_pi_of_factors_poly (fun _ ↦ inferInstance)
  refine ⟨?_, ?_⟩
  · rw [isLeftExact_iff_preservesFiniteLimits (fun J hJ q ↦
      exists_limitDiagram_pi q (fun j ↦ (hX j).exists_finiteLimitDiagram hJ _))]
    intro J hJ c hc
    exact (isLimitDiagram_pi_iff c).1 hc i
  · intro J _ c hc
    exact (isColimitDiagram_pi_iff_small c).1 hc i

/-- A functor into a product of ∞-topoi is an `LTop`-morphism iff every
projection is an `LTop`-morphism. -/
theorem isLTopMorphism_into_pi_iff {ι : Type u} {Z : SSet.{u + 1}} {X : ι → SSet.{u + 1}}
    [Z.Quasicategory]
    (hZ : ∀ ⦃J : SSet.{u + 1}⦄, J.Finite → ∀ q : J ⟶ Z,
      ∃ c : simplicialLeftCone J ⟶ Z,
        simplicialLeftConeDiagram.app J ≫ c = q ∧ IsLimitDiagram c)
    (hX : ∀ i, IsInfinityTopos.{u, u + 1} (X i)) (G : Z ⟶ ∏ᶜ X) :
    IsLTopMorphism.{u, u + 1} G ↔ ∀ i : ι, IsLTopMorphism.{u, u + 1} (G ≫ Pi.π X i) := by
  let : ∀ j, (X j).Quasicategory := fun j ↦ (hX j).quasicategory
  let : (∏ᶜ X).Quasicategory := quasicategory_pi_of_factors_poly (fun _ ↦ inferInstance)
  constructor
  · intro hG i
    exact hG.comp (isLTopMorphism_pi_proj hX i)
  · intro h
    refine ⟨?_, ?_⟩
    · rw [isLeftExact_iff_preservesFiniteLimits hZ]
      intro J hJ c hc
      change IsLimitDiagram (c ≫ G : simplicialLeftCone J ⟶ ∏ᶜ X)
      rw [isLimitDiagram_pi_iff]
      intro i
      have h1 : (c ≫ G) ≫ Pi.π X i = c ≫ (G ≫ Pi.π X i) := Category.assoc c G _
      exact h1.symm ▸ (isLeftExact_iff_preservesFiniteLimits hZ _).1 (h i).leftExact hJ hc
    · intro J _ c hc
      rw [isColimitDiagram_pi_iff_small]
      intro i
      rw [Category.assoc]
      exact (h i).preservesSmallColimits c hc

set_option backward.isDefEq.respectTransparency false in
private theorem areHomotopic_pi_of_components {ι : Type v} {A : SSet.{w}} {C : ι → SSet.{w}}
    [∀ i, (C i).Quasicategory] [HasProduct C] {f g : A ⟶ ∏ᶜ C}
    (h : ∀ i : ι, AreHomotopic (f ≫ Pi.π C i) (g ≫ Pi.π C i)) :
    AreHomotopic f g := by
  let : (∏ᶜ C).Quasicategory := quasicategory_pi_of_factors_poly (fun _ ↦ inferInstance)
  choose β hβ using fun i ↦ (h i).exists_homotopy
  let H : A ⊗ (Δ[1] : SSet.{w}) ⟶ ∏ᶜ C := Pi.lift fun i ↦ (β i).h
  have hH0 : SSet.ι₀ ≫ H = f := by
    apply Limits.Pi.hom_ext; intro i
    rw [Category.assoc, Pi.lift_comp_π, (β i).h₀]
  have hH1 : SSet.ι₁ ≫ H = g := by
    apply Limits.Pi.hom_ext; intro i
    rw [Category.assoc, Pi.lift_comp_π, (β i).h₁]
  have hEq : IsEquivalenceEdge (curry H) := by
    rw [isEquivalenceEdge_iff_pointwise]
    intro a
    rw [uncurry_curry, isEquivalenceEdge_pi_iff]
    intro i
    have hcomp : lift (SSet.const a) (𝟙 (Δ[1] : SSet.{w})) ≫ H ≫ Pi.π C i =
        SSet.yonedaEquiv.symm (Edge.ofSimplicialObjectHomotopy (β i).toSimplicialObjectHomotopy a).edge := by
      rw [Pi.lift_comp_π]
      exact (simplicialHomotopy_component_yoneda (β i) a).symm
    have h1 : (lift (SSet.const a) (𝟙 (Δ[1] : SSet.{w})) ≫ H) ≫ Pi.π C i =
        SSet.yonedaEquiv.symm (Edge.ofSimplicialObjectHomotopy (β i).toSimplicialObjectHomotopy a).edge := by
      rw [Category.assoc, hcomp]
    rw [h1, isEquivalenceEdge_of_edge]
    exact hβ i a
  rw [areHomotopic_iff_exists_equivalenceEdge]
  refine ⟨SSet.yonedaEquiv (curry H), ?_, ?_, ?_⟩
  · apply (functorSimplicialSetVertexEquiv A (∏ᶜ C)).injective
    rw [Equiv.apply_symm_apply]
    have hδ : SSet.yonedaEquiv.symm (((ihom A).obj (∏ᶜ C)).δ (1 : Fin 2) (SSet.yonedaEquiv (curry H))) =
        stdSimplex.δ (1 : Fin 2) ≫ curry H := by
      rw [yonedaEquiv_symm_δ, Equiv.symm_apply_apply]
    have hval : SSet.yonedaEquiv.symm (((ihom A).obj (∏ᶜ C)).δ (1 : Fin 2) (SSet.yonedaEquiv (curry H))) =
        functionSpaceDiagramPoint f := by
      apply uncurry_injective
      rw [hδ, uncurry_natural_left, uncurry_curry]
      have h0 : A ◁ stdSimplex.δ (1 : Fin 2) = fst A (Δ[0] : SSet.{w}) ≫ SSet.ι₀ := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [SSet.ι₀]
        · simp [SSet.ι₀, stdSimplex.δ_one_eq_const, SSet.comp_const]
      rw [h0, Category.assoc, hH0]
      have h1 := uncurry_functionSpaceDiagramPoint f (Δ[0] : SSet.{w})
      have hconst : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{w}) ⟶ Δ[0]) = 𝟙 _ :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [hconst, Category.id_comp] at h1
      exact h1.symm
    have hveq : ((ihom A).obj (∏ᶜ C)).δ (1 : Fin 2) (SSet.yonedaEquiv (curry H)) =
        functionSpaceVertexEquiv A (∏ᶜ C) f := by
      have := congrArg SSet.yonedaEquiv hval
      simpa only [functionSpaceDiagramPoint, Equiv.apply_symm_apply] using this
    change (functionSpaceVertexEquiv A (∏ᶜ C)).symm
      (((ihom A).obj (∏ᶜ C)).δ (1 : Fin 2) (SSet.yonedaEquiv (curry H))) = f
    rw [hveq]
    exact (Equiv.symm_apply_apply (functionSpaceVertexEquiv A (∏ᶜ C)) f)
  · apply (functorSimplicialSetVertexEquiv A (∏ᶜ C)).injective
    rw [Equiv.apply_symm_apply]
    have hδ : SSet.yonedaEquiv.symm (((ihom A).obj (∏ᶜ C)).δ (0 : Fin 2) (SSet.yonedaEquiv (curry H))) =
        stdSimplex.δ (0 : Fin 2) ≫ curry H := by
      rw [yonedaEquiv_symm_δ, Equiv.symm_apply_apply]
    have hval : SSet.yonedaEquiv.symm (((ihom A).obj (∏ᶜ C)).δ (0 : Fin 2) (SSet.yonedaEquiv (curry H))) =
        functionSpaceDiagramPoint g := by
      apply uncurry_injective
      rw [hδ, uncurry_natural_left, uncurry_curry]
      have h1 : A ◁ stdSimplex.δ (0 : Fin 2) = fst A (Δ[0] : SSet.{w}) ≫ SSet.ι₁ := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [SSet.ι₁]
        · simp [SSet.ι₁, stdSimplex.δ_zero_eq_const, SSet.comp_const]
      rw [h1, Category.assoc, hH1]
      have h2 := uncurry_functionSpaceDiagramPoint g (Δ[0] : SSet.{w})
      have hconst : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{w}) ⟶ Δ[0]) = 𝟙 _ :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [hconst, Category.id_comp] at h2
      exact h2.symm
    have hveq : ((ihom A).obj (∏ᶜ C)).δ (0 : Fin 2) (SSet.yonedaEquiv (curry H)) =
        functionSpaceVertexEquiv A (∏ᶜ C) g := by
      have := congrArg SSet.yonedaEquiv hval
      simpa only [functionSpaceDiagramPoint, Equiv.apply_symm_apply] using this
    change (functionSpaceVertexEquiv A (∏ᶜ C)).symm
      (((ihom A).obj (∏ᶜ C)).δ (0 : Fin 2) (SSet.yonedaEquiv (curry H))) = g
    rw [hveq]
    exact (Equiv.symm_apply_apply (functionSpaceVertexEquiv A (∏ᶜ C)) g)
  · exact hEq

/-- A product of categorical equivalences between quasicategories is a
categorical equivalence. -/
private theorem categoricalEquivalences_pi_map {ι : Type v} {C D : ι → SSet.{w}}
    [∀ i, (C i).Quasicategory] [∀ i, (D i).Quasicategory] [HasProduct C] [HasProduct D]
    {f : ∀ i, C i ⟶ D i} (hf : ∀ i, categoricalEquivalences (f i)) :
    categoricalEquivalences (Limits.Pi.map f) := by
  let : (∏ᶜ C).Quasicategory := quasicategory_pi_of_factors_poly (fun _ ↦ inferInstance)
  let : (∏ᶜ D).Quasicategory := quasicategory_pi_of_factors_poly (fun _ ↦ inferInstance)
  choose g hg1 hg2 using fun i ↦ (categoricalEquivalences_iff_exists_inverse (f i)).1 (hf i)
  refine (categoricalEquivalences_iff_exists_inverse (Limits.Pi.map f)).2 ⟨Limits.Pi.map g, ?_, ?_⟩
  · apply (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1
    apply areHomotopic_pi_of_components
    intro i
    have h1 : (Limits.Pi.map f ≫ Limits.Pi.map g) ≫ Pi.π C i = Pi.π C i ≫ (f i ≫ g i) := by
      simp only [Category.assoc, Limits.Pi.map_π, Limits.Pi.map_π_assoc]
    have h2 : 𝟙 (∏ᶜ C) ≫ Pi.π C i = Pi.π C i ≫ 𝟙 (C i) := by simp
    rw [h1, h2]
    exact ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 (hg1 i)).comp_left (Pi.π C i)
  · apply (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1
    apply areHomotopic_pi_of_components
    intro i
    have h1 : (Limits.Pi.map g ≫ Limits.Pi.map f) ≫ Pi.π D i = Pi.π D i ≫ (g i ≫ f i) := by
      simp only [Category.assoc, Limits.Pi.map_π, Limits.Pi.map_π_assoc]
    have h2 : 𝟙 (∏ᶜ D) ≫ Pi.π D i = Pi.π D i ≫ 𝟙 (D i) := by simp
    rw [h1, h2]
    exact ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 (hg2 i)).comp_left (Pi.π D i)

/-- Explicit degreewise coproduct of a small family of simplicial sets. -/
private def rawSigma {ι : Type u} (C : ι → SSet.{u}) : SSet.{u} where
  obj d := Σ j : ι, (C j).obj d
  map f := TypeCat.ofHom fun x ↦ ⟨x.1, (C x.1).map f x.2⟩
  map_id d := by
    apply ConcreteCategory.hom_ext; intro ⟨j, y⟩
    exact Sigma.ext rfl (by simp)
  map_comp f g := by
    apply ConcreteCategory.hom_ext; intro ⟨j, y⟩
    exact Sigma.ext rfl (by simp)

private def rawSigmaIso {ι : Type u} (C : ι → SSet.{u}) : (∐ C) ≅ rawSigma C := by
  let inl (j : ι) : C j ⟶ rawSigma C :=
    { app := fun d ↦ TypeCat.ofHom fun y ↦ ⟨j, y⟩, naturality := fun _ _ _ ↦ rfl }
  let c : Cofan C := Cofan.mk (rawSigma C) inl
  let hc : IsColimit c :=
    { desc := fun s ↦
        { app := fun d ↦ TypeCat.ofHom fun x ↦ (s.ι.app ⟨x.1⟩).app d x.2
          naturality := fun d₁ d₂ φ ↦ by
            ext ⟨j, y⟩
            exact ConcreteCategory.congr_hom ((s.ι.app ⟨j⟩).naturality φ) y }
      fac := fun s j ↦ by ext d y; rfl
      uniq := fun s m hm ↦ by
        ext d ⟨j, y⟩
        exact ConcreteCategory.congr_hom (congr_app (hm ⟨j⟩) d) y }
  exact colimit.isoColimitCocone ⟨c, hc⟩

/-- A small coproduct of quasicategories is a quasicategory. -/
theorem quasicategory_sigma {ι : Type u} (C : ι → SSet.{u}) [∀ j, (C j).Quasicategory] :
    (∐ C).Quasicategory := by
  suffices (rawSigma C).Quasicategory from quasicategory_of_iso (rawSigmaIso C)
  refine ⟨fun n i σ hi0 hin ↦ ?_⟩
  let tag {d : SimplexCategoryᵒᵖ} (x : (rawSigma C).obj d) : ι := x.1
  have htag_nat {d₁ d₂ : SimplexCategoryᵒᵖ} (φ : d₁ ⟶ d₂) (x : (horn (n + 2) i : SSet.{u}).obj d₁) :
      tag (σ.app d₂ ((horn (n + 2) i : SSet.{u}).map φ x)) = tag (σ.app d₁ x) := by
    have hnat : σ.app d₂ ((horn (n + 2) i : SSet.{u}).map φ x) = (rawSigma C).map φ (σ.app d₁ x) := by
      simpa only [ConcreteCategory.comp_apply] using ConcreteCategory.congr_hom (σ.naturality φ) x
    rw [hnat]
    rfl
  let j₀ : ι := tag (σ.app (op ⦋0⦌) (hornVertex i hi0 hin i))
  have htag_vertex (v : Fin (n + 3)) : tag (σ.app (op ⦋0⦌) (hornVertex i hi0 hin v)) = j₀ := by
    by_cases hv : v = i
    · subst hv; rfl
    · obtain ⟨k, hk1, hk2⟩ : ∃ k : Fin (n + 3), k ≠ i ∧ k ≠ v := by
        by_cases h0 : (0 : Fin (n + 3)) ≠ v
        · exact ⟨0, Fin.ne_of_val_ne (by omega), h0⟩
        · have hv0 : v = 0 := (not_ne_iff.1 h0).symm
          exact ⟨Fin.last (n + 2), Fin.ne_of_val_ne (Nat.ne_of_gt hin),
            by rw [hv0]; exact Fin.ne_of_val_ne (by simp)⟩
      let a := min v i
      let b := max v i
      let edgeMap : ⦋1⦌ ⟶ ⦋n + 2⦌ :=
        SimplexCategory.Hom.mk ⟨fun t ↦ if t = 0 then a else b, fun t₁ t₂ ht ↦ by
          fin_cases t₁ <;> fin_cases t₂
          · exact le_rfl
          · simpa only [Fin.zero_eta, Fin.mk_one, ↓reduceIte, one_ne_zero] using min_le_max
          · exact absurd ht (by decide)
          · exact le_rfl⟩
      have hedge_mem : stdSimplex.objEquiv.symm edgeMap ∈ (horn (n + 2) i).obj (op ⦋1⦌) := by
        rw [SSet.mem_horn_iff_notMem_range]
        refine ⟨k, hk1, ?_⟩
        rintro ⟨t, ht⟩
        fin_cases t
        · have ha : min v i = k := ht
          rcases min_choice v i with h | h <;> rw [h] at ha
          · exact hk2 ha.symm
          · exact hk1 ha.symm
        · have hb : max v i = k := ht
          rcases max_choice v i with h | h <;> rw [h] at hb
          · exact hk2 hb.symm
          · exact hk1 hb.symm
      let e : (horn (n + 2) i : SSet.{u}) _⦋1⦌ := ⟨stdSimplex.objEquiv.symm edgeMap, hedge_mem⟩
      have h0 : tag (σ.app (op ⦋0⦌) (hornVertex i hi0 hin a)) = tag (σ.app (op ⦋1⦌) e) := by
        have hface : (horn (n + 2) i : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e =
            hornVertex i hi0 hin a := by
          apply Subtype.ext; apply stdSimplex.ext; intro t; fin_cases t; rfl
        rw [← hface]
        exact htag_nat _ e
      have h1 : tag (σ.app (op ⦋0⦌) (hornVertex i hi0 hin b)) = tag (σ.app (op ⦋1⦌) e) := by
        have hface : (horn (n + 2) i : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e =
            hornVertex i hi0 hin b := by
          apply Subtype.ext; apply stdSimplex.ext; intro t; fin_cases t; rfl
        rw [← hface]
        exact htag_nat _ e
      rcases le_total v i with hle | hle
      · have ha : a = v := min_eq_left hle
        have hb : b = i := max_eq_right hle
        rw [← ha, h0, ← h1, hb]
      · have ha : a = i := min_eq_right hle
        have hb : b = v := max_eq_left hle
        rw [← hb, h1, ← h0, ha]
  have htag_all {d : SimplexCategoryᵒᵖ} (x : (horn (n + 2) i : SSet.{u}).obj d) :
      tag (σ.app d x) = j₀ := by
    obtain ⟨m⟩ := d
    let v : Fin (n + 3) := stdSimplex.obj₀Equiv
      (((horn (n + 2) i : SSet.{u}).map (SimplexCategory.const ⦋0⦌ m 0).op x).val)
    have hv : (horn (n + 2) i : SSet.{u}).map (SimplexCategory.const ⦋0⦌ m 0).op x =
        hornVertex i hi0 hin v := by
      apply Subtype.ext
      exact (stdSimplex.obj₀Equiv.symm_apply_apply _).symm
    have h1 := htag_nat (SimplexCategory.const ⦋0⦌ m 0).op x
    rw [hv] at h1
    exact h1.symm.trans (htag_vertex v)
  have hsigma_eq : ∀ {d : SimplexCategoryᵒᵖ} {a : ι} (p : Σ j : ι, (C j).obj d) (hp : p.1 = a),
      (⟨a, hp ▸ p.2⟩ : Σ j, (C j).obj d) = p := by
    rintro d a ⟨j, y⟩ rfl; rfl
  have hsigma_map : ∀ {d₁ d₂ : SimplexCategoryᵒᵖ} {a : ι} (φ : d₁ ⟶ d₂)
      (p : Σ j : ι, (C j).obj d₁) (hp : p.1 = a),
      (⟨a, (C a).map φ (hp ▸ p.2)⟩ : Σ j, (C j).obj d₂) = (rawSigma C).map φ p := by
    rintro d₁ d₂ a φ ⟨j, y⟩ rfl; rfl
  let σ₀ : (horn (n + 2) i : SSet.{u}) ⟶ C j₀ :=
    { app := fun d ↦ TypeCat.ofHom fun x ↦ (htag_all x ▸ (σ.app d x).2 : (C j₀).obj d)
      naturality := fun d₁ d₂ φ ↦ by
        apply ConcreteCategory.hom_ext; intro x
        have hnat : σ.app d₂ ((horn (n + 2) i : SSet.{u}).map φ x) =
            (rawSigma C).map φ (σ.app d₁ x) := by
          simpa only [ConcreteCategory.comp_apply] using ConcreteCategory.congr_hom (σ.naturality φ) x
        change htag_all _ ▸ (σ.app d₂ ((horn (n + 2) i : SSet.{u}).map φ x)).2 =
          (C j₀).map φ (htag_all x ▸ (σ.app d₁ x).2)
        have hEq : (⟨j₀, htag_all _ ▸ (σ.app d₂ ((horn (n + 2) i : SSet.{u}).map φ x)).2⟩ :
              Σ j, (C j).obj d₂) =
            ⟨j₀, (C j₀).map φ (htag_all x ▸ (σ.app d₁ x).2)⟩ :=
          (hsigma_eq _ (htag_all _)).trans (hnat.trans (hsigma_map φ _ (htag_all x)).symm)
        exact eq_of_heq (Sigma.mk.inj hEq).2 }
  let inl₀ : C j₀ ⟶ rawSigma C :=
    { app := fun _ ↦ TypeCat.ofHom fun y ↦ ⟨j₀, y⟩, naturality := fun _ _ _ ↦ rfl }
  have hσ₀ : σ₀ ≫ inl₀ = σ := by
    ext d x
    exact hsigma_eq (σ.app d x) (htag_all x)
  obtain ⟨τ₀, hτ₀⟩ := (inferInstance : (C j₀).Quasicategory).hornFilling hi0 hin σ₀
  exact ⟨τ₀ ≫ inl₀, by rw [← Category.assoc, ← hτ₀, hσ₀]⟩

/-- Presheaves on a small coproduct are isomorphic to the product of presheaves. -/
private def presheavesSigmaIso {ι : Type u} (C : ι → SSet.{u}) :
    PresheafAmbient.presheaves.{u, u + 1} (∐ C) ≅
      ∏ᶜ (fun i : ι ↦ PresheafAmbient.presheaves.{u, u + 1} (C i)) := by
  let L : SSet.{u} ⥤ SSet.{u + 1} := SSet.opFunctor ⋙ SSet.uliftFunctor.{u + 1, u}
  let T := ∏ᶜ (fun i : ι ↦ printedPresheaves (C i))
  let homP : printedPresheaves (∐ C) ⟶ T :=
    Pi.lift fun i ↦ (pre (L.map (Sigma.ι C i))).app spaces.{u}
  let eRaw := rawSigmaIso C
  let Lraw : SSet.{u + 1} := L.obj (rawSigma C)
  let uncurryRaw : Lraw ⊗ T ⟶ spaces.{u} :=
    { app := fun d ↦ TypeCat.ofHom fun x ↦
        (uncurry (Pi.π (fun j ↦ printedPresheaves (C j)) x.1.down.1)).app d
          ((ULift.up x.1.down.2, x.2) : (L.obj (C x.1.down.1) ⊗ T).obj d)
      naturality := fun d₁ d₂ φ ↦ by
        apply ConcreteCategory.hom_ext; intro x
        obtain ⟨⟨⟨j, y⟩⟩, t⟩ := x
        exact ConcreteCategory.congr_hom
          ((uncurry (Pi.π (fun k ↦ printedPresheaves (C k)) j)).naturality φ)
          ((ULift.up y, t) : (L.obj (C j) ⊗ T).obj d₁) }
  let invP : T ⟶ printedPresheaves (∐ C) :=
    curry ((L.map eRaw.hom ▷ T) ≫ uncurryRaw)
  have hrawInl (i : ι) : Sigma.ι C i ≫ eRaw.hom =
      ({ app := fun _ ↦ TypeCat.ofHom fun z ↦ ⟨i, z⟩, naturality := fun _ _ _ ↦ rfl } :
        C i ⟶ rawSigma C) :=
    colimit.isoColimitCocone_ι_hom _ (Discrete.mk i)
  have hinl (i : ι) : (L.map (Sigma.ι C i) ▷ T) ≫ (L.map eRaw.hom ▷ T) ≫ uncurryRaw =
      uncurry (Pi.π (fun j ↦ printedPresheaves (C j)) i) := by
    ext d x
    obtain ⟨⟨y⟩, t⟩ := x
    have hcomp : (Sigma.ι C i ≫ eRaw.hom).app (SimplexCategory.rev.op.obj d) y =
        (⟨i, y⟩ : (rawSigma C).obj (SimplexCategory.rev.op.obj d)) :=
      ConcreteCategory.congr_hom (congr_app (hrawInl i) _) y
    change (uncurry (Pi.π (fun j ↦ printedPresheaves (C j))
        ((Sigma.ι C i ≫ eRaw.hom).app (SimplexCategory.rev.op.obj d) y).1)).app d
        ((ULift.up ((Sigma.ι C i ≫ eRaw.hom).app (SimplexCategory.rev.op.obj d) y).2, t) :
          (L.obj (C ((Sigma.ι C i ≫ eRaw.hom).app (SimplexCategory.rev.op.obj d) y).1) ⊗ T).obj d) = _
    rw [hcomp]
    rfl
  have hhom_inv : homP ≫ invP = 𝟙 (printedPresheaves (∐ C)) := by
    apply uncurry_injective
    rw [uncurry_natural_left]
    have hId : uncurry (𝟙 (printedPresheaves (∐ C))) = (ihom.ev _).app spaces.{u} := by
      rw [uncurry_eq, whiskerLeft_id, Category.id_comp]
    rw [hId]
    change (L.obj (∐ C) ◁ homP) ≫ uncurry (curry ((L.map eRaw.hom ▷ T) ≫ uncurryRaw)) = _
    rw [uncurry_curry]
    ext d x
    obtain ⟨⟨x⟩, f⟩ := x
    cases hx : eRaw.hom.app (SimplexCategory.rev.op.obj d) x with
    | mk j y =>
      have hx' : (Sigma.ι C j).app (SimplexCategory.rev.op.obj d) y = x := by
        have h2 : eRaw.hom.app (SimplexCategory.rev.op.obj d)
            ((Sigma.ι C j).app (SimplexCategory.rev.op.obj d) y) =
            (⟨j, y⟩ : (rawSigma C).obj (SimplexCategory.rev.op.obj d)) :=
          ConcreteCategory.congr_hom (congr_app (hrawInl j) _) y
        exact (ConcreteCategory.bijective_of_isIso
          (eRaw.hom.app (SimplexCategory.rev.op.obj d))).1 (h2.trans hx.symm)
      have hpre : uncurry (homP ≫ Pi.π (fun k ↦ printedPresheaves (C k)) j) =
          (L.map (Sigma.ι C j) ▷ printedPresheaves (∐ C)) ≫ (ihom.ev _).app spaces.{u} := by
        rw [Pi.lift_comp_π, ← Category.id_comp ((pre _).app _), uncurry_pre_app, uncurry_eq]
        exact congrArg (L.map (Sigma.ι C j) ▷ printedPresheaves (∐ C) ≫ ·)
          ((congrArg (· ≫ (ihom.ev (L.obj (∐ C))).app spaces.{u})
            (whiskerLeft_id (L.obj (∐ C)) (printedPresheaves (∐ C)))).trans (Category.id_comp _))
      have hstep2 := ConcreteCategory.congr_hom (congr_app hpre d)
        ((ULift.up y, f) : (L.obj (C j) ⊗ printedPresheaves (∐ C)).obj d)
      have hlhs : ((L.obj (∐ C) ◁ homP) ≫ (L.map eRaw.hom ▷ T) ≫ uncurryRaw).app d
            ((ULift.up x, f) : (L.obj (∐ C) ⊗ printedPresheaves (∐ C)).obj d) =
          (uncurry (Pi.π (fun k ↦ printedPresheaves (C k)) j)).app d
            ((ULift.up y, homP.app d f) : (L.obj (C j) ⊗ T).obj d) := by
        change (uncurry (Pi.π (fun k ↦ printedPresheaves (C k))
            (eRaw.hom.app (SimplexCategory.rev.op.obj d) x).1)).app d
          ((ULift.up (eRaw.hom.app (SimplexCategory.rev.op.obj d) x).2, homP.app d f) :
            (L.obj (C (eRaw.hom.app (SimplexCategory.rev.op.obj d) x).1) ⊗ T).obj d) = _
        rw [hx]
      have hrhs : (uncurry (Pi.π (fun k ↦ printedPresheaves (C k)) j)).app d
            ((ULift.up y, homP.app d f) : (L.obj (C j) ⊗ T).obj d) =
          ((ihom.ev _).app spaces.{u}).app d
            ((ULift.up x, f) : (L.obj (∐ C) ⊗ printedPresheaves (∐ C)).obj d) := by
        have h3 : (uncurry (Pi.π (fun k ↦ printedPresheaves (C k)) j)).app d
              ((ULift.up y, homP.app d f) : (L.obj (C j) ⊗ T).obj d) =
            (uncurry (homP ≫ Pi.π (fun k ↦ printedPresheaves (C k)) j)).app d
              ((ULift.up y, f) : (L.obj (C j) ⊗ printedPresheaves (∐ C)).obj d) :=
          ConcreteCategory.congr_hom (congr_app (uncurry_natural_left homP
            (Pi.π (fun k ↦ printedPresheaves (C k)) j)).symm d)
            ((ULift.up y, f) : (L.obj (C j) ⊗ printedPresheaves (∐ C)).obj d)
        rw [h3, hstep2]
        change ((ihom.ev _).app spaces.{u}).app d
          ((ULift.up ((Sigma.ι C j).app (SimplexCategory.rev.op.obj d) y), f) :
            (L.obj (∐ C) ⊗ printedPresheaves (∐ C)).obj d) = _
        rw [hx']
      exact hlhs.trans hrhs
  have hinv_hom : invP ≫ homP = 𝟙 T := by
    apply Limits.Pi.hom_ext; intro i
    rw [Category.assoc]
    have hπ : homP ≫ Pi.π (fun j ↦ printedPresheaves (C j)) i =
        (pre (L.map (Sigma.ι C i))).app spaces.{u} := Pi.lift_comp_π _ i
    rw [hπ, Category.id_comp]
    apply uncurry_injective
    rw [uncurry_natural_left, ← Category.id_comp ((pre _).app _), uncurry_pre_app, uncurry_eq]
    have hpreI : (L.map (Sigma.ι C i) ▷ printedPresheaves (∐ C)) ≫
        (L.obj (∐ C) ◁ 𝟙 ((ihom (L.obj (∐ C))).obj spaces.{u})) ≫
          (ihom.ev (L.obj (∐ C))).app spaces.{u} =
        (L.map (Sigma.ι C i) ▷ printedPresheaves (∐ C)) ≫ (ihom.ev _).app spaces.{u} :=
      congrArg (L.map (Sigma.ι C i) ▷ printedPresheaves (∐ C) ≫ ·)
        ((congrArg (· ≫ (ihom.ev (L.obj (∐ C))).app spaces.{u})
          (whiskerLeft_id (L.obj (∐ C)) (printedPresheaves (∐ C)))).trans (Category.id_comp _))
    rw [hpreI]
    have hcomm : (L.obj (C i) ◁ invP) ≫ (L.map (Sigma.ι C i) ▷ printedPresheaves (∐ C)) =
        (L.map (Sigma.ι C i) ▷ T) ≫ (L.obj (∐ C) ◁ invP) := by simp [whisker_exchange]
    calc (L.obj (C i) ◁ invP) ≫ (L.map (Sigma.ι C i) ▷ printedPresheaves (∐ C)) ≫
          (ihom.ev _).app spaces.{u}
        = ((L.obj (C i) ◁ invP) ≫ (L.map (Sigma.ι C i) ▷ printedPresheaves (∐ C))) ≫
            (ihom.ev _).app spaces.{u} := (Category.assoc _ _ _).symm
      _ = ((L.map (Sigma.ι C i) ▷ T) ≫ (L.obj (∐ C) ◁ invP)) ≫
            (ihom.ev _).app spaces.{u} := by rw [hcomm]
      _ = (L.map (Sigma.ι C i) ▷ T) ≫ uncurry invP := by rw [Category.assoc]; rfl
      _ = (L.map (Sigma.ι C i) ▷ T) ≫ (L.map eRaw.hom ▷ T) ≫ uncurryRaw := by rw [uncurry_curry]
      _ = uncurry (Pi.π (fun j ↦ printedPresheaves (C j)) i) := hinl i
  let ePrint : printedPresheaves (∐ C) ≅ T :=
    { hom := homP, inv := invP, hom_inv_id := hhom_inv, inv_hom_id := hinv_hom }
  exact presheavesAmbientSelfIso (∐ C) ≪≫ ePrint ≪≫
    Pi.mapIso (fun i ↦ (presheavesAmbientSelfIso (C i)).symm)

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Proposition 6.3.2.1 (object part).** A `u`-small product of ∞-topoi in
`SSet.{u + 1}` is an ∞-topos. -/
theorem isInfinityTopos_pi {ι : Type u} {X : ι → SSet.{u + 1}}
    (hX : ∀ i, IsInfinityTopos.{u, u + 1} (X i)) :
    IsInfinityTopos.{u, u + 1} (∏ᶜ X) := by
  have hXQ : ∀ i, (X i).Quasicategory := fun i ↦ (hX i).quasicategory
  choose C hC L R hAdj hR hL κ hκ using hX
  let : ∀ i, (X i).Quasicategory := hXQ
  let : (∏ᶜ X).Quasicategory := quasicategory_pi_of_factors_poly (fun _ ↦ inferInstance)
  let P : ι → SSet.{u + 1} := fun i ↦ PresheafAmbient.presheaves.{u, u + 1} (C i)
  let : ∀ i, (P i).Quasicategory := fun i ↦ by
    obtain ⟨M, _, _⟩ := hAdj i; exact M.sourceQuasicategory
  let : (∏ᶜ P).Quasicategory := quasicategory_pi_of_factors_poly (fun _ ↦ inferInstance)
  have hLocEnd (i : ι) : IsLocalizationEndofunctor (L i ≫ R i) :=
    ⟨X i, inferInstance, L i, R i, hAdj i, hR i, NaturallyEquivalent.refl _⟩
  choose η hη using fun i ↦ ((localizationUnitCriterion (L i ≫ R i)).out 1 3).1 (hLocEnd i)
  choose qX hqX_ι hqX using fun i ↦
    exists_equivalence_to_essentialImage_of_localization (hAdj i) (hR i) (NaturallyEquivalent.refl _)
  let M : ∏ᶜ P ⟶ ∏ᶜ P := Limits.Pi.map fun i ↦ L i ≫ R i
  let ηPi : LocalizationUnit M :=
    simplicialHomotopyOfCylinder
      (Pi.lift fun i ↦ (Pi.π P i ▷ (Δ[1] : SSet.{u + 1})) ≫ (η i).h)
      (by
        apply Limits.Pi.hom_ext; intro i
        rw [Category.assoc, Pi.lift_comp_π, ← Category.assoc]
        have h0 : SSet.ι₀ ≫ (Pi.π P i ▷ (Δ[1] : SSet.{u + 1})) = Pi.π P i ≫ SSet.ι₀ := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀]
        rw [h0, Category.assoc, (η i).h₀, Category.comp_id, Category.id_comp])
      (by
        apply Limits.Pi.hom_ext; intro i
        rw [Category.assoc, Pi.lift_comp_π, ← Category.assoc]
        have h1 : SSet.ι₁ ≫ (Pi.π P i ▷ (Δ[1] : SSet.{u + 1})) = Pi.π P i ≫ SSet.ι₁ := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁]
        rw [h1, Category.assoc, (η i).h₁, Limits.Pi.map_π])
  have hηPi_h : ηPi.h = Pi.lift fun i ↦ (Pi.π P i ▷ (Δ[1] : SSet.{u + 1})) ≫ (η i).h := rfl
  have hηPi : ηPi.HasInvertibleWhiskerings := by
    intro x
    constructor
    · rw [← isEquivalenceEdge_of_edge, isEquivalenceEdge_pi_iff]
      intro i
      have heq : SSet.yonedaEquiv.symm ((ηPi.app x).map M).edge ≫ Pi.π P i =
          SSet.yonedaEquiv.symm (((η i).app ((Pi.π P i).app (op ⦋0⦌) x)).map (L i ≫ R i)).edge := by
        rw [Edge.map_edge, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp]
        dsimp only [LocalizationUnit.app]
        rw [simplicialHomotopy_component_yoneda, simplicialHomotopy_component_yoneda]
        have hIE : IntervalCorrespondence.intervalEdge x ≫ (Pi.π P i ▷ (Δ[1] : SSet.{u + 1})) =
            IntervalCorrespondence.intervalEdge ((Pi.π P i).app (op ⦋0⦌) x) := by
          apply CartesianMonoidalCategory.hom_ext <;>
            simp [IntervalCorrespondence.intervalEdge, SSet.const_comp]
        calc (IntervalCorrespondence.intervalEdge x ≫ ηPi.h ≫ M) ≫ Pi.π P i
            = IntervalCorrespondence.intervalEdge x ≫ (ηPi.h ≫ Pi.π P i) ≫ (L i ≫ R i) := by
                simp only [M, Category.assoc, Limits.Pi.map_π]
          _ = (IntervalCorrespondence.intervalEdge x ≫ (Pi.π P i ▷ (Δ[1] : SSet.{u + 1}))) ≫
                (η i).h ≫ (L i ≫ R i) := by
                rw [hηPi_h, Pi.lift_comp_π, Category.assoc, Category.assoc]
          _ = IntervalCorrespondence.intervalEdge ((Pi.π P i).app (op ⦋0⦌) x) ≫
                (η i).h ≫ (L i ≫ R i) := by rw [hIE]
      rw [heq, isEquivalenceEdge_of_edge]
      exact (hη i ((Pi.π P i).app (op ⦋0⦌) x)).1
    · rw [← isEquivalenceEdge_of_edge, isEquivalenceEdge_pi_iff]
      intro i
      have heq : SSet.yonedaEquiv.symm (ηPi.app (M.app (op ⦋0⦌) x)).edge ≫ Pi.π P i =
          SSet.yonedaEquiv.symm ((η i).app ((L i ≫ R i).app (op ⦋0⦌)
            ((Pi.π P i).app (op ⦋0⦌) x))).edge := by
        dsimp only [LocalizationUnit.app]
        rw [simplicialHomotopy_component_yoneda, simplicialHomotopy_component_yoneda]
        have hv : (Pi.π P i).app (op ⦋0⦌) (M.app (op ⦋0⦌) x) =
            (L i ≫ R i).app (op ⦋0⦌) ((Pi.π P i).app (op ⦋0⦌) x) :=
          ConcreteCategory.congr_hom (congr_app (Limits.Pi.map_π (fun j ↦ L j ≫ R j) i) (op ⦋0⦌)) x
        have hIE : IntervalCorrespondence.intervalEdge (M.app (op ⦋0⦌) x) ≫
              (Pi.π P i ▷ (Δ[1] : SSet.{u + 1})) =
            IntervalCorrespondence.intervalEdge
              ((L i ≫ R i).app (op ⦋0⦌) ((Pi.π P i).app (op ⦋0⦌) x)) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp [IntervalCorrespondence.intervalEdge, SSet.const_comp, hv]
          · dsimp only [IntervalCorrespondence.intervalEdge]
            rw [Category.assoc, whiskerRight_snd, lift_snd, lift_snd]
        calc (IntervalCorrespondence.intervalEdge (M.app (op ⦋0⦌) x) ≫ ηPi.h) ≫ Pi.π P i
            = (IntervalCorrespondence.intervalEdge (M.app (op ⦋0⦌) x) ≫
                (Pi.π P i ▷ (Δ[1] : SSet.{u + 1}))) ≫ (η i).h := by
                rw [Category.assoc, hηPi_h, Pi.lift_comp_π, Category.assoc]
          _ = _ := by rw [hIE]
      rw [heq, isEquivalenceEdge_of_edge]
      exact (hη i ((Pi.π P i).app (op ⦋0⦌) x)).2
  have hAdjPi : IsQuasicategoryLeftAdjoint (toEssentialImage M) (essentialImageSubcategory M).ι :=
    ((localizationUnitCriterion M).out 3 2).1
      (⟨ηPi, hηPi⟩ : ∃ η' : LocalizationUnit M, η'.HasInvertibleWhiskerings)
  have hmem (x : (∏ᶜ P) _⦋0⦌) :
      essentialImageProperty M (SSet.HomotopyCategory.mk x) ↔
        ∀ i : ι, essentialImageProperty (L i ≫ R i)
          (SSet.HomotopyCategory.mk ((Pi.π P i).app (op ⦋0⦌) x)) := by
    rw [mem_essentialImageProperty_iff_isIso_app ηPi hηPi x,
      ← isEquivalenceEdge_of_edge, isEquivalenceEdge_pi_iff]
    refine forall_congr' fun i ↦ ?_
    rw [mem_essentialImageProperty_iff_isIso_app (η i) (hη i),
      ← isEquivalenceEdge_of_edge]
    have heq : SSet.yonedaEquiv.symm (ηPi.app x).edge ≫ Pi.π P i =
        SSet.yonedaEquiv.symm ((η i).app ((Pi.π P i).app (op ⦋0⦌) x)).edge := by
      dsimp only [LocalizationUnit.app]
      rw [simplicialHomotopy_component_yoneda, simplicialHomotopy_component_yoneda]
      have hIE : IntervalCorrespondence.intervalEdge x ≫ (Pi.π P i ▷ (Δ[1] : SSet.{u + 1})) =
          IntervalCorrespondence.intervalEdge ((Pi.π P i).app (op ⦋0⦌) x) := by
        apply CartesianMonoidalCategory.hom_ext <;>
          simp [IntervalCorrespondence.intervalEdge, SSet.const_comp]
      calc (IntervalCorrespondence.intervalEdge x ≫ ηPi.h) ≫ Pi.π P i
          = (IntervalCorrespondence.intervalEdge x ≫ (Pi.π P i ▷ (Δ[1] : SSet.{u + 1}))) ≫
              (η i).h := by rw [Category.assoc, hηPi_h, Pi.lift_comp_π, Category.assoc]
        _ = _ := by rw [hIE]
    rw [heq]
  let toSub : (∏ᶜ fun i ↦ (essentialImageSubcategory (L i ≫ R i) : SSet.{u + 1})) ⟶
      (essentialImageSubcategory M : SSet.{u + 1}) :=
    Subcomplex.lift (Limits.Pi.map fun i ↦ (essentialImageSubcategory (L i ≫ R i)).ι) (by
      intro d x ⟨y, hy⟩
      subst hy
      obtain ⟨n⟩ := d
      rw [mem_fullSubcategory_obj]
      intro j
      have hv : ((∏ᶜ P).map j.op
          ((Limits.Pi.map fun i ↦ (essentialImageSubcategory (L i ≫ R i)).ι).app (op n) y)) =
          (Limits.Pi.map fun i ↦ (essentialImageSubcategory (L i ≫ R i)).ι).app (op ⦋0⦌)
            ((∏ᶜ fun i ↦ (essentialImageSubcategory (L i ≫ R i) : SSet.{u + 1})).map j.op y) :=
        (ConcreteCategory.congr_hom
          ((Limits.Pi.map fun i ↦ (essentialImageSubcategory (L i ≫ R i)).ι).naturality j.op) y).symm
      rw [hv, hmem]
      intro i
      have hπ : (Pi.π P i).app (op ⦋0⦌)
          ((Limits.Pi.map fun i ↦ (essentialImageSubcategory (L i ≫ R i)).ι).app (op ⦋0⦌)
            ((∏ᶜ fun i ↦ (essentialImageSubcategory (L i ≫ R i) : SSet.{u + 1})).map j.op y)) =
          (essentialImageSubcategory (L i ≫ R i)).ι.app (op ⦋0⦌)
            ((Pi.π (fun i ↦ (essentialImageSubcategory (L i ≫ R i) : SSet.{u + 1})) i).app (op ⦋0⦌)
              ((∏ᶜ fun i ↦ (essentialImageSubcategory (L i ≫ R i) : SSet.{u + 1})).map j.op y)) := by
        simpa only [NatTrans.comp_app, ConcreteCategory.comp_apply] using ConcreteCategory.congr_hom
          (congr_app (Limits.Pi.map_π (fun i ↦ (essentialImageSubcategory (L i ≫ R i)).ι) i) (op ⦋0⦌))
          ((∏ᶜ fun i ↦ (essentialImageSubcategory (L i ≫ R i) : SSet.{u + 1})).map j.op y)
      rw [hπ]
      exact (mem_fullSubcategory_obj_zero _ _).1
        (((Pi.π (fun i ↦ (essentialImageSubcategory (L i ≫ R i) : SSet.{u + 1})) i).app
          (op ⦋0⦌) _).property))
  have htoSub_iso : IsIso toSub := by
    let invSub : (essentialImageSubcategory M : SSet.{u + 1}) ⟶
        (∏ᶜ fun i ↦ (essentialImageSubcategory (L i ≫ R i) : SSet.{u + 1})) :=
      Pi.lift fun i ↦ Subcomplex.lift ((essentialImageSubcategory M).ι ≫ Pi.π P i) (by
        intro d x ⟨y, hy⟩
        subst hy
        obtain ⟨n⟩ := d
        rw [mem_fullSubcategory_obj]
        intro j
        have h1 := ((mem_fullSubcategory_obj _ _).1 y.property) j
        have h2 := (hmem _).1 h1 i
        have hnat := ConcreteCategory.congr_hom
          ((Pi.π P i).naturality j.op) y.val
        exact hnat ▸ h2)
    refine ⟨invSub, ?_, ?_⟩
    · apply Limits.Pi.hom_ext; intro i
      apply (cancel_mono (essentialImageSubcategory (L i ≫ R i)).ι).1
      dsimp only [toSub, invSub]
      simp only [Category.assoc, Category.id_comp, Pi.lift_comp_π_assoc, Subcomplex.lift_ι]
      rw [← Category.assoc, Subcomplex.lift_ι, Limits.Pi.map_π]
    · apply (cancel_mono (essentialImageSubcategory M).ι).1
      apply Limits.Pi.hom_ext; intro i
      dsimp only [toSub, invSub]
      simp only [Category.assoc, Category.id_comp, Subcomplex.lift_ι_assoc]
      rw [Limits.Pi.map_π, ← Category.assoc, Pi.lift_comp_π, Subcomplex.lift_ι]
  let eX : (∏ᶜ X) ⟶ (essentialImageSubcategory M : SSet.{u + 1}) :=
    Limits.Pi.map qX ≫ toSub
  have heX : categoricalEquivalences eX :=
    categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences_pi_map (fun i ↦ (hqX i).categoricalEquivalences))
      (categoricalEquivalences.of_isIso toSub)
  suffices hSub : IsInfinityTopos.{u, u + 1} (essentialImageSubcategory M : SSet.{u + 1}) by
    obtain ⟨eXInv, h1, h2⟩ := (categoricalEquivalences_iff_exists_inverse eX).1 heX
    exact hSub.of_categoricalEquivalences
      ((categoricalEquivalences_iff_exists_inverse eXInv).2 ⟨eX, h2, h1⟩)
  let D : SSet.{u} := ∐ C
  have hD : D.Quasicategory := quasicategory_sigma C
  let ePres : PresheafAmbient.presheaves.{u, u + 1} D ≅ ∏ᶜ P := presheavesSigmaIso C
  let : (PresheafAmbient.presheaves.{u, u + 1} D).Quasicategory := quasicategory_of_iso ePres
  have hP_fin (i : ι) : ∀ ⦃J : SSet.{u + 1}⦄, J.Finite → ∀ q : J ⟶ P i,
      ∃ c : simplicialLeftCone J ⟶ P i,
        simplicialLeftConeDiagram.app J ≫ c = q ∧ IsLimitDiagram c := by
    intro J hJ q
    let : FunctorToTypes.Small.{u} J := small_of_finite.{u, u + 1} J hJ
    let ePi := presheavesAmbientSelfIso (C i)
    let : (printedPresheaves (C i)).Quasicategory := quasicategory_of_iso ePi.symm
    obtain ⟨c, hc, hlim⟩ := (exists_limitAndColimitDiagrams_presheaves (q ≫ ePi.hom)).1
    refine ⟨c ≫ ePi.inv, ?_,
      (isLimitDiagram_comp_iff_of_isCategoricalEquivalence
        (SimplicialMap.IsCategoricalEquivalence.of_isIso ePi.inv) c).2 hlim⟩
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ ePi.inv) hc).trans (by rw [Category.assoc, ePi.hom_inv_id, Category.comp_id]))
  have hPi_fin : ∀ ⦃J : SSet.{u + 1}⦄, J.Finite → ∀ q : J ⟶ ∏ᶜ P,
      ∃ c : simplicialLeftCone J ⟶ ∏ᶜ P,
        simplicialLeftConeDiagram.app J ≫ c = q ∧ IsLimitDiagram c :=
    fun J hJ q ↦ exists_limitDiagram_pi q (fun i ↦ hP_fin i hJ _)
  have hToEss_leftExact : IsLeftExact (toEssentialImage M) := by
    rw [isLeftExact_iff_preservesFiniteLimits hPi_fin]
    intro J hJ c hc
    apply isLimitDiagram_of_fullyFaithful (isFullyFaithful_fullSubcategory_ι _)
    have hcomp : (c ≫ toEssentialImage M) ≫ (essentialImageSubcategory M).ι = c ≫ M := by
      rw [Category.assoc, toEssentialImage_ι]
    rw [hcomp, isLimitDiagram_pi_iff]
    intro i
    have hci : IsLimitDiagram (c ≫ Pi.π P i) := (isLimitDiagram_pi_iff c).1 hc i
    have hciL : IsLimitDiagram ((c ≫ Pi.π P i) ≫ L i) :=
      (isLeftExact_iff_preservesFiniteLimits (hP_fin i) (L i)).1 (hL i) hJ hci
    have heq : (c ≫ M) ≫ Pi.π P i = ((c ≫ Pi.π P i) ≫ L i) ≫ R i := by
      simp only [M, Category.assoc, Limits.Pi.map_π]
    exact heq.symm ▸ (hAdj i).isLimitDiagram_comp _ hciL
  let τ : Cardinal.{u} := Order.succ (max Cardinal.aleph0.{u} (⨆ i : ι, κ i))
  have hτ_reg : τ.IsRegular := Cardinal.isRegular_succ (le_max_left _ _)
  have hκ_le (i : ι) : κ i ≤ τ :=
    (le_ciSup (Cardinal.bddAbove_of_small (s := Set.range κ)) i).trans
      ((le_max_right _ _).trans (Order.le_succ _))
  have hAdjPres : IsQuasicategoryLeftAdjoint ePres.hom ePres.inv :=
    isQuasicategoryLeftAdjoint_of_areHomotopic_id
      (by rw [ePres.hom_inv_id]; exact AreHomotopic.refl _)
      (by rw [ePres.inv_hom_id]; exact AreHomotopic.refl _)
  have hePresInvFF : SimplicialMap.IsFullyFaithful ePres.inv :=
    ((SimplicialMap.isGeometricEquivalence_iff ePres.inv).1
      (SimplicialMap.IsCategoricalEquivalence.of_isIso ePres.inv)).1
  refine ⟨D, hD, ePres.hom ≫ toEssentialImage M, (essentialImageSubcategory M).ι ≫ ePres.inv,
    isQuasicategoryLeftAdjoint_comp ePres.hom (toEssentialImage M) ePres.inv
      (essentialImageSubcategory M).ι hAdjPres hAdjPi,
    SimplicialMap.IsFullyFaithful.comp (isFullyFaithful_fullSubcategory_ι _) hePresInvFF,
    (isLeftExact_of_categoricalEquivalences (categoricalEquivalences.of_isIso ePres.hom)).comp
      hToEss_leftExact, τ, ?_⟩
  refine ⟨inferInstance, inferInstance, hτ_reg, ?_, ?_⟩
  · intro J hSmall hJ d
    have : FunctorToTypes.Small.{u} J := hSmall
    let : (printedPresheaves D).Quasicategory :=
      quasicategory_of_iso (presheavesAmbientSelfIso D).symm
    obtain ⟨c, hc, hcol⟩ := (exists_limitAndColimitDiagrams_presheaves
      (d ≫ (presheavesAmbientSelfIso D).hom)).2
    refine ⟨c ≫ (presheavesAmbientSelfIso D).inv, ?_,
      (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
        (SimplicialMap.IsCategoricalEquivalence.of_isIso (presheavesAmbientSelfIso D).inv) c).2
        hcol⟩
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (presheavesAmbientSelfIso D).inv) hc).trans
        (by rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]))
  · intro J hSmall hJ c hc
    have : FunctorToTypes.Small.{u} J := hSmall
    have hc1 : IsColimitDiagram (c ≫ ePres.hom) :=
      (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
        (SimplicialMap.IsCategoricalEquivalence.of_isIso ePres.hom) c).2 hc
    have hc2 : IsColimitDiagram ((c ≫ ePres.hom) ≫ M) := by
      rw [isColimitDiagram_pi_iff_small]
      intro i
      have hci : IsColimitDiagram ((c ≫ ePres.hom) ≫ Pi.π P i) :=
        (isColimitDiagram_pi_iff_small (c ≫ ePres.hom)).1 hc1 i
      have hJ_i : IsKappaFiltered J (κ i) := hJ.of_le (hκ i).isRegular (hκ_le i)
      have heq : ((c ≫ ePres.hom) ≫ M) ≫ Pi.π P i = ((c ≫ ePres.hom) ≫ Pi.π P i) ≫ (L i ≫ R i) := by
        simp only [M, Category.assoc, Limits.Pi.map_π]
      exact heq.symm ▸ (hκ i).preserves_colimit hJ_i _ hci
    have hcomp : c ≫ (ePres.hom ≫ toEssentialImage M) ≫ (essentialImageSubcategory M).ι ≫ ePres.inv =
        ((c ≫ ePres.hom) ≫ M) ≫ ePres.inv := by
      simp only [Category.assoc, toEssentialImage_ι_assoc]
    exact hcomp.symm ▸ (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_isIso ePres.inv) _).2 hc2

end

end HigherToposTheory
