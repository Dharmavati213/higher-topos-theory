module

public import HigherToposTheory.Chapter3.UniversalRightFibrationAmbient
public import HigherToposTheory.Chapter3.MarkedStraighteningAnodyne
public import HigherToposTheory.Chapter3.MarkedPointStraighteningQuillen
public import HigherToposTheory.Chapter3.CartesianEquivalenceCharacterization
public import HigherToposTheory.Chapter2.RepresentableCoherentUnstraightening
public import HigherToposTheory.Chapter2.RightFibrationPointwiseEquivalences
import all HigherToposTheory.Chapter3.AmbientMarkedEvaluation
import all HigherToposTheory.Chapter3.MarkedPointStraighteningQuillen
import all HigherToposTheory.Chapter3.MarkedStraighteningFormalProperties
import all HigherToposTheory.Chapter3.MarkedCoherentUnstraightening
import all HigherToposTheory.Chapter3.MarkedModelTransport
import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
import HigherToposTheory.Chapter3.MarkedStrongHomotopy
import HigherToposTheory.Chapter3.CartesianStrongInverse
import HigherToposTheory.Chapter3.SharpRightAnodyne
import LeanFormalizations.Quasicategories.TriangleSectionFamilies

/-!
# Fibrewise sharp mapping spaces into the universal Cartesian fibration

Preparatory material for
[HTT Corollary 3.3.3.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=234)
(April 2017, printed p. 216).

The ambient universal projection `ambientMarkedUniversalProjection` of HTT §3.3.2 over
`ambientOppositeCatInfinity` lifts against all marked anodyne maps: its defining
evaluation diagram is objectwise a naturally marked quasicategory, so marked
straightening carries marked anodyne maps to projective trivial cofibrations. Hence
it is a Cartesian fibration carrying exactly its natural marking.

For any marked simplicial set `A` and any marked Cartesian fibration `E ⟶ S♯`,
the fibrewise sharp mapping space `fibrewiseSharpMap A E ⟶ S` is a right
fibration whose sections over `b : B ⟶ S` identify naturally with the sharp
mapping space `Map♯(A, Map♭_S(B♯, E))`; restriction of sections along `D ⟶ B`
corresponds to postcomposition with marked restriction.

Finally, for every fibrant marked simplicial set `M`, the point-base comparison unit
`M ⟶ Un⁺_*(St⁺_*(M))` is an absolute Cartesian equivalence
([HTT Lemma 3.2.3.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=206)).
-/

public section

open CategoryTheory CartesianMonoidalCategory EnrichedCategory HomotopicalAlgebra
  Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial MonoidalCategory SSet.modelCategoryQuillen

universe u v

namespace HigherToposTheory

noncomputable section

/-! ### Fibrancy of the ambient universal Cartesian projection -/

private def terminalMarkedDiagram (B : SmallSimplicialCategory.{v}) :
    MarkedSimplicialPresheafDiagram B where
  diagram := ⟨SimplicialPresheaf.const B (Δ[0] : SSet.{v})⟩
  marked _ := Set.univ
  const_mem _ _ := trivial
  action_mem _ _ _ := Set.mem_univ _

private def toTerminalMarkedDiagram {B : SmallSimplicialCategory.{v}}
    (F : MarkedSimplicialPresheafDiagram B) : F ⟶ terminalMarkedDiagram B where
  hom := SimplicialPresheaf.Transformation.ofAction
    (fun _ ↦ SSet.stdSimplex.isTerminalObj₀.from _)
    (fun _ _ ↦ SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  map_mem _ _ _ := trivial

private theorem projectiveFibrations_toTerminalMarkedDiagram {B : SmallSimplicialCategory.{v}}
    (F : MarkedSimplicialPresheafDiagram B)
    (hF : ∀ b : B, (F.value b).obj.Quasicategory ∧
      ∀ e : (Δ[1] : SSet.{v}) ⟶ (F.value b).obj,
        e ∈ (F.value b).marked ↔ Nonempty (Edge.mk' (SSet.yonedaEquiv e)).InvStruct) :
    MarkedSimplicialPresheafDiagram.projectiveFibrations B (toTerminalMarkedDiagram F) := by
  obtain ⟨M, _, _, hFib, hObj, _⟩ := MarkedSSet.exists_absoluteMarkedModelCategory.{v}
  let := M
  intro b A C i hi
  have hFibrant : IsFibrant (F.value b) := (hObj (F.value b)).2 (hF b)
  have hTerm : fibrations MarkedSSet.{v} (terminal.from (F.value b)) :=
    (fibration_iff _).1 inferInstance
  have : IsIso (terminal.from (MarkedSSet.sharp.obj (Δ[0] : SSet.{v}))) :=
    isIso_of_isTerminal MarkedSSet.isTerminalSharpPoint terminalIsTerminal _
  have hEq : MarkedSimplicialPresheafDiagram.component (toTerminalMarkedDiagram F) b ≫
      terminal.from (MarkedSSet.sharp.obj (Δ[0] : SSet.{v})) = terminal.from (F.value b) :=
    terminalIsTerminal.hom_ext _ _
  have hMapFib : fibrations MarkedSSet.{v}
      (MarkedSimplicialPresheafDiagram.component (toTerminalMarkedDiagram F) b) := by
    have h' : fibrations MarkedSSet.{v}
        (MarkedSimplicialPresheafDiagram.component (toTerminalMarkedDiagram F) b ≫
          terminal.from (MarkedSSet.sharp.obj (Δ[0] : SSet.{v}))) := hEq.symm ▸ hTerm
    exact (@MorphismProperty.cancel_right_of_respectsIso _ _ (fibrations MarkedSSet.{v}) _ _
      (MarkedSSet.sharp.obj (Δ[0] : SSet.{v})) _ _ _ this).1 h'
  rw [hFib] at hMapFib
  exact hMapFib i ⟨hi.2, hi.1⟩

private def unstraighteningTerminalIso {S : SSet.{v}} {B : SmallSimplicialCategory.{v}}
    (φ : coherentRealization.obj S ⟶ B) :
    (coherentMarkedUnstraighteningFunctor φ).obj (terminalMarkedDiagram B) ≅
      Over.mk (𝟙 (MarkedSSet.sharp.obj S)) := by
  letI := (coherentMarkedStraighteningAdjunction φ).rightAdjoint_preservesLimits
  have hTermD : IsTerminal (terminalMarkedDiagram B) :=
    IsTerminal.ofUniqueHom toTerminalMarkedDiagram fun F f ↦ by
      apply MarkedSimplicialPresheafDiagram.Hom.ext
      apply SimplicialPresheafDiagram.hom_ext
      intro b
      exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have hTermO : IsTerminal (Over.mk (𝟙 (MarkedSSet.sharp.obj S))) :=
    Over.mkIdTerminal
  have hR : IsTerminal ((coherentMarkedUnstraighteningFunctor φ).obj (terminalMarkedDiagram B)) :=
    hTermD.isTerminalObj (coherentMarkedUnstraighteningFunctor φ) _
  exact hR.uniqueUpToIso hTermO

/-- Marked coherent unstraightening of an objectwise naturally marked quasicategory diagram
has the right lifting property against all marked anodyne maps. -/
theorem rlp_markedAnodyne_coherentMarkedUnstraightening_of_naturalValues
    {S : SSet.{v}} {B : SmallSimplicialCategory.{v}}
    (φ : coherentRealization.obj S ⟶ B) (F : MarkedSimplicialPresheafDiagram B)
    (hF : ∀ b : B, (F.value b).obj.Quasicategory ∧
      ∀ e : (Δ[1] : SSet.{v}) ⟶ (F.value b).obj,
        e ∈ (F.value b).marked ↔ Nonempty (Edge.mk' (SSet.yonedaEquiv e)).InvStruct) :
    MarkedSSet.markedAnodyne.rlp ((coherentMarkedUnstraighteningFunctor φ).obj F).hom := by
  have hp := projectiveFibrations_toTerminalMarkedDiagram F hF
  let p := (coherentMarkedUnstraighteningFunctor φ).map (toTerminalMarkedDiagram F)
  let e := unstraighteningTerminalIso φ
  have heq : (p ≫ e.hom).left = ((coherentMarkedUnstraighteningFunctor φ).obj F).hom := by
    have hw := Over.w (p ≫ e.hom)
    exact (Category.comp_id _).symm.trans hw
  rw [← heq]
  intro A C j hj
  refine ⟨fun {t b} sq ↦ ?_⟩
  let d : C.obj ⟶ S := b.hom
  let jOver : MarkedSSetOver.mk A (j.hom ≫ d) ⟶ MarkedSSetOver.mk C d :=
    Over.homMk j (MarkedSSet.hom_ext rfl)
  have hproj := coherentMarkedStraightening_map_projectiveTrivialCofibration φ jOver hj
  have hOver : HasLiftingProperty jOver p :=
    ((coherentMarkedStraighteningAdjunction φ).hasLiftingProperty_iff jOver _).1 (hproj _ hp)
  have hw : t ≫ ((coherentMarkedUnstraighteningFunctor φ).obj F).hom = j ≫ b := by
    have h := sq.w
    rwa [heq] at h
  let tOver : MarkedSSetOver.mk A (j.hom ≫ d) ⟶ (coherentMarkedUnstraighteningFunctor φ).obj F :=
    Over.homMk t hw
  let bOver : MarkedSSetOver.mk C d ⟶
      (coherentMarkedUnstraighteningFunctor φ).obj (terminalMarkedDiagram B) :=
    Over.homMk (b ≫ e.inv.left) (by
      rw [Category.assoc, Over.w e.inv]
      exact MarkedSSet.hom_ext rfl)
  have hsq : CommSq tOver jOver p bOver := ⟨Over.OverMorphism.ext (by
    change t ≫ p.left = j ≫ b ≫ e.inv.left
    rw [← Category.assoc, ← sq.w]
    change t ≫ p.left = (t ≫ p.left ≫ e.hom.left) ≫ e.inv.left
    rw [Category.assoc, Category.assoc, show e.hom.left ≫ e.inv.left = 𝟙 _ from
      congrArg Over.Hom.left e.hom_inv_id, Category.comp_id])⟩
  obtain ⟨l⟩ := (hOver.sq_hasLift hsq).exists_lift
  refine ⟨⟨{ l := l.l.left, fac_left := congrArg Over.Hom.left l.fac_left, fac_right := ?_ }⟩⟩
  change l.l.left ≫ p.left ≫ e.hom.left = b
  rw [← Category.assoc, show l.l.left ≫ p.left = b ≫ e.inv.left from
    congrArg Over.Hom.left l.fac_right]
  rw [Category.assoc, show e.inv.left ≫ e.hom.left = 𝟙 _ from
    congrArg Over.Hom.left e.inv_hom_id]
  exact Category.comp_id b

/-- The ambient universal marked projection lifts against all marked anodyne maps. -/
theorem rlp_markedAnodyne_ambientMarkedUniversalProjection_classifier :
    MarkedSSet.markedAnodyne.rlp ambientMarkedUniversalProjection.{u}.hom := by
  apply rlp_markedAnodyne_coherentMarkedUnstraightening_of_naturalValues
  intro b
  let C := (show SmallQuasicategory.{u}ᵒᵖ from b).unop
  let K := (SSet.uliftFunctor.{u + 1, u}).obj C.1
  let : K.Quasicategory := (quasicategory_ulift_iff C.1).2 C.2
  have key : ∀ e' : (Δ[1] : SSet.{u + 1}) ⟶ K,
      IsCartesianEdge (SSet.stdSimplex.isTerminalObj₀.from K) e' ↔
        Nonempty (Edge.mk' (SSet.yonedaEquiv e')).InvStruct := by
    intro e'
    have h := isCartesianEdge_iff_isIso_homMk_of_isTerminal
      (SSet.stdSimplex.isTerminalObj₀.from K) SSet.stdSimplex.isTerminalObj₀
      (Edge.mk' (SSet.yonedaEquiv e'))
    rw [isIso_homMk_iff_nonempty_invStruct] at h
    rwa [show SSet.yonedaEquiv.symm (Edge.mk' (SSet.yonedaEquiv e')).edge = e' from
      Equiv.symm_apply_apply _ _] at h
  refine ⟨(inferInstance : K.Quasicategory), fun e ↦ ?_⟩
  change IsCartesianEdge (SSet.stdSimplex.isTerminalObj₀.from K) e ↔ _
  exact key e

/-- The ambient universal projection is a Cartesian fibration over `ambientOppositeCatInfinity`. -/
theorem isCartesianFibration_ambientUniversalProjection_classifier :
    IsCartesianFibration ambientUniversalProjection.{u}.hom :=
  ((MarkedSSet.rlp_markedAnodyne_toSharp_iff _ _).1
    rlp_markedAnodyne_ambientMarkedUniversalProjection_classifier.{u}).1

/-- The ambient marked universal projection carries precisely the natural Cartesian marking. -/
theorem ambientMarkedUniversalProjection_eq_natural_classifier :
    ambientMarkedUniversalProjection.{u}.left =
      MarkedSSet.natural ambientUniversalProjection.{u}.hom
        isCartesianFibration_ambientUniversalProjection_classifier.{u} := by
  obtain ⟨hp, hEq⟩ := (MarkedSSet.rlp_markedAnodyne_toSharp_iff_eq_natural _ _).1
    rlp_markedAnodyne_ambientMarkedUniversalProjection_classifier.{u}
  exact hEq

/-! ### Fibrewise sharp mapping spaces `fibrewiseSharpMap` -/

namespace MarkedSSet

/-- The marked core of `sharp.obj S` is all of `S`. -/
theorem markedCore_sharp (S : SSet.{v}) : markedCore (sharp.obj S) = ⊤ :=
  top_unique fun _ _ _ _ ↦ trivial

/-- The canonical isomorphism `(markedCore (sharp.obj S) : SSet) ≅ S`. -/
def markedCoreSharpIso (S : SSet.{v}) : (markedCore (sharp.obj S) : SSet.{v}) ≅ S :=
  Subcomplex.eqToIso (markedCore_sharp S) ≪≫ Subcomplex.topIso S

theorem markedCoreSharpIso_hom_eq (S : SSet.{v}) :
    (markedCoreSharpIso S).hom = (markedCore (sharp.obj S)).ι := by
  simp [markedCoreSharpIso]

/-- Fibrewise marked cotensor of `E : MarkedSSetOver S` by `A : MarkedSSet`. -/
abbrev fibrewiseMarkedMap {S : SSet.{v}} (A : MarkedSSet.{v}) (E : MarkedSSetOver S) :
    MarkedSSetOver S :=
  Over.mk (pullback.snd ((ihom A).map E.hom) (curry (snd A (sharp.obj S))))

/-- Fibrewise sharp mapping space of `A` into `E : MarkedSSetOver S`, as an object over `S`. -/
abbrev fibrewiseSharpMap {S : SSet.{v}} (A : MarkedSSet.{v}) (E : MarkedSSetOver S) : Over S :=
  Over.mk (markedCoreMap (fibrewiseMarkedMap A E).hom ≫ (markedCoreSharpIso S).hom)

/-- The fibrewise marked cotensor of a marked Cartesian fibration lifts against marked anodyne maps. -/
theorem rlp_markedAnodyne_fibrewiseMarkedMap {S : SSet.{v}} (A : MarkedSSet.{v})
    {E : MarkedSSetOver S} (hE : markedAnodyne.rlp E.hom) :
    markedAnodyne.rlp (fibrewiseMarkedMap A E).hom :=
  markedAnodyne.rlp.pullback_snd _ _ (rlp_markedAnodyne_ihom_map A hE)

/-- The fibrewise sharp mapping space of `A` into a marked Cartesian fibration is a right fibration. -/
theorem rightFibrations_fibrewiseSharpMap {S : SSet.{v}} (A : MarkedSSet.{v})
    {E : MarkedSSetOver S} (hE : markedAnodyne.rlp E.hom) :
    rightFibrations (fibrewiseSharpMap A E).hom := by
  rw [fibrewiseSharpMap]
  exact rightFibrations.comp_mem _ _
    (rightFibrations_markedCoreMap (rlp_markedAnodyne_fibrewiseMarkedMap A hE))
    (rightFibrations.of_isIso _)

/-- Universal property of `fibrewiseMarkedMap A E` in `MarkedSSetOver S`. -/
def fibrewiseMarkedMapHomEquiv {S : SSet.{v}} (A : MarkedSSet.{v}) (E : MarkedSSetOver S)
    {W : MarkedSSet.{v}} (a : W ⟶ sharp.obj S) :
    {φ : W ⟶ (fibrewiseMarkedMap A E).left // φ ≫ (fibrewiseMarkedMap A E).hom = a} ≃
      {φ : A ⊗ W ⟶ E.left // φ ≫ E.hom = snd A W ≫ a} where
  toFun φ := ⟨uncurry (φ.1 ≫ pullback.fst _ _), by
    rw [← uncurry_natural_right, Category.assoc, pullback.condition, ← Category.assoc,
      show φ.1 ≫ pullback.snd _ _ = a from φ.2, uncurry_natural_left, uncurry_curry,
      whiskerLeft_snd]⟩
  invFun φ := ⟨pullback.lift (curry φ.1) a (by
    rw [← curry_natural_right, φ.2, ← curry_natural_left, whiskerLeft_snd]),
    pullback.lift_snd _ _ _⟩
  left_inv φ := by
    apply Subtype.ext
    apply pullback.hom_ext
    · rw [pullback.lift_fst, curry_uncurry]
    · rw [pullback.lift_snd]
      exact φ.2.symm
  right_inv φ := by
    apply Subtype.ext
    change uncurry (pullback.lift _ _ _ ≫ pullback.fst _ _) = _
    rw [pullback.lift_fst, uncurry_curry]

/-- Universal property of `fibrewiseSharpMap A E` in `Over S`. -/
def fibrewiseSharpMapHomEquiv {S : SSet.{v}} (A : MarkedSSet.{v}) (E : MarkedSSetOver S)
    (T : Over S) :
    (T ⟶ fibrewiseSharpMap A E) ≃
      {φ : A ⊗ sharp.obj T.left ⟶ E.left // φ ≫ E.hom = snd A (sharp.obj T.left) ≫ sharp.map T.hom} where
  toFun f := fibrewiseMarkedMapHomEquiv A E (sharp.map T.hom)
    ⟨(sharpHomEquivMarkedCore T.left _).symm f.left, by
      apply hom_ext
      have hw : f.left ≫ markedCoreMap (fibrewiseMarkedMap A E).hom ≫ (markedCoreSharpIso S).hom =
          T.hom := Over.w f
      rw [markedCoreSharpIso_hom_eq, markedCoreMap_ι] at hw
      exact hw⟩
  invFun φ := by
    let ψ := (fibrewiseMarkedMapHomEquiv A E (sharp.map T.hom)).symm φ
    refine Over.homMk (sharpHomEquivMarkedCore T.left _ ψ.1) ?_
    change sharpHomEquivMarkedCore T.left _ ψ.1 ≫ markedCoreMap (fibrewiseMarkedMap A E).hom ≫
        (markedCoreSharpIso S).hom = T.hom
    rw [markedCoreSharpIso_hom_eq, markedCoreMap_ι]
    exact congrArg Hom.hom ψ.2
  left_inv f := by
    apply Over.OverMorphism.ext
    dsimp only
    rw [Equiv.symm_apply_apply]
    exact (sharpHomEquivMarkedCore T.left _).apply_symm_apply f.left
  right_inv φ := by
    apply Subtype.ext
    dsimp only
    have h : (sharpHomEquivMarkedCore T.left _).symm
        (sharpHomEquivMarkedCore T.left _ ((fibrewiseMarkedMapHomEquiv A E (sharp.map T.hom)).symm φ).1) =
        ((fibrewiseMarkedMapHomEquiv A E (sharp.map T.hom)).symm φ).1 :=
      (sharpHomEquivMarkedCore T.left _).symm_apply_apply _
    exact congrArg Subtype.val ((congrArg (fibrewiseMarkedMapHomEquiv A E (sharp.map T.hom))
      (Subtype.ext h)).trans ((fibrewiseMarkedMapHomEquiv A E (sharp.map T.hom)).apply_symm_apply φ))

theorem fibrewiseSharpMapHomEquiv_natural {S : SSet.{v}} (A : MarkedSSet.{v})
    (E : MarkedSSetOver S) {T U : Over S} (g : T ⟶ U) (f : U ⟶ fibrewiseSharpMap A E) :
    (fibrewiseSharpMapHomEquiv A E T (g ≫ f)).1 =
      (A ◁ sharp.map g.left) ≫ (fibrewiseSharpMapHomEquiv A E U f).1 := by
  change uncurry (((sharpHomEquivMarkedCore T.left _).symm (g.left ≫ f.left)) ≫ _) =
    (A ◁ sharp.map g.left) ≫ uncurry (((sharpHomEquivMarkedCore U.left _).symm f.left) ≫ _)
  have h : (sharpHomEquivMarkedCore T.left _).symm (g.left ≫ f.left) =
      sharp.map g.left ≫ (sharpHomEquivMarkedCore U.left _).symm f.left := by
    apply hom_ext
    change (g.left ≫ f.left) ≫ _ = g.left ≫ f.left ≫ _
    exact Category.assoc _ _ _
  rw [h, Category.assoc, uncurry_natural_left]

/-- `sharp` preserves finite products. -/
def sharpTensorIso (X Y : SSet.{v}) : sharp.obj (X ⊗ Y) ≅ sharp.obj X ⊗ sharp.obj Y where
  hom := lift (sharp.map (fst X Y)) (sharp.map (snd X Y))
  inv := ⟨𝟙 (X ⊗ Y), fun _ ↦ trivial⟩
  hom_inv_id := hom_ext (by
    apply CartesianMonoidalCategory.hom_ext <;> rfl)
  inv_hom_id := hom_ext (by
    apply CartesianMonoidalCategory.hom_ext <;> rfl)

/-- The rearrangement `A ⊗ (B × T)♯ ≅ B♯ ⊗ (T♯ ⊗ A)`. -/
def sharpSectionAssoc (A : MarkedSSet.{v}) (B T : SSet.{v}) :
    A ⊗ sharp.obj (B ⊗ T) ≅ sharp.obj B ⊗ (sharp.obj T ⊗ A) :=
  whiskerLeftIso A (sharpTensorIso B T) ≪≫ (α_ A (sharp.obj B) (sharp.obj T)).symm ≪≫
    whiskerRightIso (β_ A (sharp.obj B)) (sharp.obj T) ≪≫ α_ (sharp.obj B) A (sharp.obj T) ≪≫
    whiskerLeftIso (sharp.obj B) (β_ A (sharp.obj T))

theorem sharpSectionAssoc_hom_fst (A : MarkedSSet.{v}) (B T : SSet.{v}) :
    (sharpSectionAssoc A B T).hom ≫ fst (sharp.obj B) (sharp.obj T ⊗ A) =
      snd A (sharp.obj (B ⊗ T)) ≫ sharp.map (fst B T) := by
  simp only [sharpSectionAssoc, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc, whiskerLeft_fst]
  simp [sharpTensorIso]

theorem sharpTensorIso_naturality (B : SSet.{v}) {T U : SSet.{v}} (g : T ⟶ U) :
    sharp.map (B ◁ g) ≫ (sharpTensorIso B U).hom =
      (sharpTensorIso B T).hom ≫ (sharp.obj B ◁ sharp.map g) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [sharpTensorIso, Category.assoc, lift_fst, whiskerLeft_fst]
    exact hom_ext (whiskerLeft_fst _ _)
  · simp only [sharpTensorIso, Category.assoc, lift_snd, whiskerLeft_snd, lift_snd_assoc]
    exact hom_ext (whiskerLeft_snd _ _)

theorem sharpSectionAssoc_naturality (A : MarkedSSet.{v}) (B : SSet.{v}) {T U : SSet.{v}}
    (g : T ⟶ U) :
    (sharp.obj B ◁ (sharp.map g ▷ A)) ≫ (sharpSectionAssoc A B U).inv =
      (sharpSectionAssoc A B T).inv ≫ (A ◁ sharp.map (B ◁ g)) := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  symm
  simp only [sharpSectionAssoc, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc]
  rw [← whiskerLeft_comp_assoc, sharpTensorIso_naturality, whiskerLeft_comp_assoc,
    associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_right_assoc, ← whiskerLeft_comp, BraidedCategory.braiding_naturality_right,
    whiskerLeft_comp]

/-- Transport of compatible families along `sharpSectionAssoc`. -/
private def sharpSectionCompatEquiv {S B : SSet.{v}} (A : MarkedSSet.{v})
    (E : MarkedSSetOver S) (b : B ⟶ S) (T : SSet.{v}) :
    {φ : A ⊗ sharp.obj (B ⊗ T) ⟶ E.left //
        φ ≫ E.hom = snd A (sharp.obj (B ⊗ T)) ≫ sharp.map (fst B T ≫ b)} ≃
      {φ : sharp.obj B ⊗ (sharp.obj T ⊗ A) ⟶ E.left //
        φ ≫ E.hom = fst (sharp.obj B) (sharp.obj T ⊗ A) ≫ (MarkedSSetOver.mk (sharp.obj B) b).hom} :=
  have key : (sharpSectionAssoc A B T).inv ≫ snd A (sharp.obj (B ⊗ T)) ≫ sharp.map (fst B T ≫ b) =
      fst (sharp.obj B) (sharp.obj T ⊗ A) ≫ (MarkedSSetOver.mk (sharp.obj B) b).hom := by
    rw [Functor.map_comp, ← Category.assoc (snd _ _), ← sharpSectionAssoc_hom_fst]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rfl
  { toFun := fun φ ↦ ⟨(sharpSectionAssoc A B T).inv ≫ φ.1, by rw [Category.assoc, φ.2, key]⟩
    invFun := fun φ ↦ ⟨(sharpSectionAssoc A B T).hom ≫ φ.1, by
      rw [← cancel_epi (sharpSectionAssoc A B T).inv, Category.assoc, Iso.inv_hom_id_assoc, φ.2, key]⟩
    left_inv := fun φ ↦ Subtype.ext (Iso.hom_inv_id_assoc _ _)
    right_inv := fun φ ↦ Subtype.ext (Iso.inv_hom_id_assoc _ _) }

/-- Maps into the section space as maps over `S` out of the product. -/
private def sectionOverEquiv {S B : SSet.{v}} (A : MarkedSSet.{v})
    (E : MarkedSSetOver S) (b : B ⟶ S) (T : SSet.{v}) :
    (T ⟶ sectionSpace (fibrewiseSharpMap A E).hom b) ≃
      (Over.mk (fst B T ≫ b) ⟶ fibrewiseSharpMap A E) :=
  (sectionSpaceHomEquiv (fibrewiseSharpMap A E).hom b T).trans
    { toFun := fun φ ↦ Over.homMk φ.1 φ.2
      invFun := fun f ↦ ⟨f.left, Over.w f⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private theorem sectionOverEquiv_comp {S B : SSet.{v}} (A : MarkedSSet.{v})
    (E : MarkedSSetOver S) (b : B ⟶ S) {T U : SSet.{v}} (g : T ⟶ U)
    (f : U ⟶ sectionSpace (fibrewiseSharpMap A E).hom b) :
    sectionOverEquiv A E b T (g ≫ f) =
      (Over.homMk (B ◁ g) (by simp) : Over.mk (fst B T ≫ b) ⟶ Over.mk (fst B U ≫ b)) ≫
        sectionOverEquiv A E b U f := by
  apply Over.OverMorphism.ext
  exact sectionSpaceHomEquiv_comp_parameter _ _ f g

private def fibrewiseSharpMapSectionEquiv {S B : SSet.{v}} (A : MarkedSSet.{v})
    (E : MarkedSSetOver S) (b : B ⟶ S) (T : SSet.{v}) :
    (T ⟶ sectionSpace (fibrewiseSharpMap A E).hom b) ≃
      (T ⟶ (MarkedSSet.sharpMap A (markedMapOver (MarkedSSetOver.mk (sharp.obj B) b) E) : SSet.{v})) :=
  (sectionOverEquiv A E b T).trans ((fibrewiseSharpMapHomEquiv A E _).trans
    ((sharpSectionCompatEquiv A E b T).trans
      ((markedMapOverEquiv (MarkedSSetOver.mk (sharp.obj B) b) E (sharp.obj T ⊗ A)).symm.trans
        (sharpMapEquiv T A (markedMapOver (MarkedSSetOver.mk (sharp.obj B) b) E)).symm)))

private theorem fibrewiseSharpMapSectionEquiv_coe {S B : SSet.{v}} (A : MarkedSSet.{v})
    (E : MarkedSSetOver S) (b : B ⟶ S) {T : SSet.{v}}
    (f : T ⟶ sectionSpace (fibrewiseSharpMap A E).hom b) :
    (markedMapOverEquiv (MarkedSSetOver.mk (sharp.obj B) b) E (sharp.obj T ⊗ A)
      (sharpMapEquiv T A _ (fibrewiseSharpMapSectionEquiv A E b T f))).1 =
      (sharpSectionAssoc A B T).inv ≫
        (fibrewiseSharpMapHomEquiv A E _ (sectionOverEquiv A E b T f)).1 := by
  change (markedMapOverEquiv (MarkedSSetOver.mk (sharp.obj B) b) E (sharp.obj T ⊗ A)
      (sharpMapEquiv T A _ ((sharpMapEquiv T A _).symm
        ((markedMapOverEquiv (MarkedSSetOver.mk (sharp.obj B) b) E (sharp.obj T ⊗ A)).symm
          (sharpSectionCompatEquiv A E b T
            (fibrewiseSharpMapHomEquiv A E _ (sectionOverEquiv A E b T f))))))).1 = _
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rfl

private theorem fibrewiseSharpMapSectionEquiv_natural {S B : SSet.{v}} (A : MarkedSSet.{v})
    (E : MarkedSSetOver S) (b : B ⟶ S) {T U : SSet.{v}} (g : T ⟶ U)
    (f : U ⟶ sectionSpace (fibrewiseSharpMap A E).hom b) :
    fibrewiseSharpMapSectionEquiv A E b T (g ≫ f) = g ≫ fibrewiseSharpMapSectionEquiv A E b U f := by
  let X := MarkedSSetOver.mk (sharp.obj B) b
  apply (sharpMapEquiv T A (markedMapOver X E)).injective
  apply (markedMapOverEquiv X E (sharp.obj T ⊗ A)).injective
  apply Subtype.ext
  have hcomp : sharpMapEquiv T A (markedMapOver X E) (g ≫ fibrewiseSharpMapSectionEquiv A E b U f) =
      (sharp.map g ▷ A) ≫ sharpMapEquiv U A (markedMapOver X E)
        (fibrewiseSharpMapSectionEquiv A E b U f) := by
    simp only [sharpMapEquiv, Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_hom, Category.comp_id]
    have hs : (sharpHomEquivMarkedCore T _).symm (g ≫ fibrewiseSharpMapSectionEquiv A E b U f) =
        sharp.map g ≫ (sharpHomEquivMarkedCore U _).symm (fibrewiseSharpMapSectionEquiv A E b U f) :=
      hom_ext (Category.assoc _ _ _)
    rw [hs]
    change (β_ A (sharp.obj T)).inv ≫ uncurryHom (sharp.map g ≫ _) =
      (sharp.map g ▷ A) ≫ (β_ A (sharp.obj U)).inv ≫ uncurryHom _
    rw [uncurryHom_comp, BraidedCategory.braiding_inv_naturality_left_assoc]
  rw [hcomp, markedMapOverEquiv_comp, fibrewiseSharpMapSectionEquiv_coe, fibrewiseSharpMapSectionEquiv_coe,
    sectionOverEquiv_comp, fibrewiseSharpMapHomEquiv_natural, ← Category.assoc,
    ← Category.assoc]
  simp only [Over.homMk_left]
  rw [← sharpSectionAssoc_naturality]
  rfl

/-- Sections of `fibrewiseSharpMap A E` over `b : B ⟶ S` are naturally isomorphic to the sharp
mapping space `Map♯(A, Map♭_S(B♯, E))`. -/
def fibrewiseSharpMapSectionsIso {S B : SSet.{v}} (A : MarkedSSet.{v})
    (E : MarkedSSetOver S) (b : B ⟶ S) :
    sectionSpace (fibrewiseSharpMap A E).hom b ≅
      (MarkedSSet.sharpMap A (markedMapOver (MarkedSSetOver.mk (sharp.obj B) b) E) : SSet.{v}) where
  hom := fibrewiseSharpMapSectionEquiv A E b _ (𝟙 _)
  inv := (fibrewiseSharpMapSectionEquiv A E b _).symm (𝟙 _)
  hom_inv_id := by
    apply (fibrewiseSharpMapSectionEquiv A E b _).injective
    rw [fibrewiseSharpMapSectionEquiv_natural, Equiv.apply_symm_apply, Category.comp_id]
  inv_hom_id := by
    rw [← fibrewiseSharpMapSectionEquiv_natural, Category.comp_id, Equiv.apply_symm_apply]

/-- Postcomposition on `MarkedSSet.sharpMap A -` induced by a marked map `f : M ⟶ N`. -/
def sharpMapPostcomp (A : MarkedSSet.{v}) {M N : MarkedSSet.{v}} (f : M ⟶ N) :
    (MarkedSSet.sharpMap A M : SSet.{v}) ⟶ (MarkedSSet.sharpMap A N : SSet.{v}) :=
  markedCoreMap ((ihom A).map f)

@[simp]
theorem sharpMapPostcomp_id (A M : MarkedSSet.{v}) :
    sharpMapPostcomp A (𝟙 M) = 𝟙 (MarkedSSet.sharpMap A M : SSet.{v}) := by
  exact (congrArg markedCoreFunctor.map ((ihom A).map_id M)).trans (markedCoreFunctor.map_id _)

theorem sharpMapPostcomp_comp (A : MarkedSSet.{v}) {M N P : MarkedSSet.{v}}
    (f : M ⟶ N) (g : N ⟶ P) :
    sharpMapPostcomp A (f ≫ g) = sharpMapPostcomp A f ≫ sharpMapPostcomp A g := by
  exact (congrArg markedCoreFunctor.map ((ihom A).map_comp f g)).trans
    (markedCoreFunctor.map_comp _ _)

theorem sharpMapEquiv_comp_postcomp (A : MarkedSSet.{v}) {M N : MarkedSSet.{v}}
    (f : M ⟶ N) (T : SSet.{v}) (h : T ⟶ (MarkedSSet.sharpMap A M : SSet.{v})) :
    sharpMapEquiv T A N (h ≫ sharpMapPostcomp A f) = sharpMapEquiv T A M h ≫ f := by
  apply hom_ext
  simp only [sharpMapEquiv, Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_hom, Category.comp_id]
  change (β_ A.obj T).inv ≫ uncurry (((sharpHomEquivMarkedCore T _).symm (h ≫ sharpMapPostcomp A f)).hom ≫ _) =
    ((β_ A.obj T).inv ≫ uncurry (((sharpHomEquivMarkedCore T _).symm h).hom ≫ _)) ≫ f.hom
  rw [Category.assoc]
  have hmap : ((sharpHomEquivMarkedCore T _).symm (h ≫ sharpMapPostcomp A f)).hom ≫
      (ihomSubcomplex A N).ι =
      ((sharpHomEquivMarkedCore T _).symm h).hom ≫ (ihomSubcomplex A M).ι ≫ (ihom A.obj).map f.hom := by
    change (h ≫ markedCoreMap ((ihom A).map f)) ≫ (markedCore (ihomObj A N)).ι ≫ (ihomSubcomplex A N).ι = _
    rw [Category.assoc]
    erw [markedCoreMap_ι_assoc]
    change h ≫ (markedCore (ihomObj A M)).ι ≫ ((ihom A).map f).hom ≫ (ihomSubcomplex A N).ι = _
    have hi : (show (ihomObj A M).obj ⟶ (ihomObj A N).obj from ((ihom A).map f).hom) ≫
        (ihomSubcomplex A N).ι = (ihomSubcomplex A M).ι ≫ (ihom A.obj).map f.hom := by
      apply uncurry_injective
      erw [uncurry_natural_left]
    erw [hi]
    rfl
  rw [hmap, ← Category.assoc, uncurry_natural_right]

theorem sharpTensorIso_naturality_left {B D : SSet.{v}} (i : D ⟶ B) (T : SSet.{v}) :
    sharp.map (i ▷ T) ≫ (sharpTensorIso B T).hom =
      (sharpTensorIso D T).hom ≫ (sharp.map i ▷ sharp.obj T) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [sharpTensorIso, Category.assoc, lift_fst, whiskerRight_fst, lift_fst_assoc]
    exact hom_ext (whiskerRight_fst _ _)
  · simp only [sharpTensorIso, Category.assoc, lift_snd, whiskerRight_snd]
    exact hom_ext (whiskerRight_snd _ _)

theorem sharpSectionAssoc_naturality_left (A : MarkedSSet.{v}) {B D : SSet.{v}} (i : D ⟶ B)
    (T : SSet.{v}) :
    (sharpSectionAssoc A D T).inv ≫ (A ◁ sharp.map (i ▷ T)) =
      (sharp.map i ▷ (sharp.obj T ⊗ A)) ≫ (sharpSectionAssoc A B T).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  simp only [sharpSectionAssoc, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc]
  rw [← whiskerLeft_comp_assoc, sharpTensorIso_naturality_left, whiskerLeft_comp_assoc,
    associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
    BraidedCategory.braiding_naturality_right, comp_whiskerRight_assoc,
    associator_naturality_left_assoc, ← whisker_exchange]

private theorem sectionOverEquiv_restriction {S B D : SSet.{v}} (A : MarkedSSet.{v})
    (E : MarkedSSetOver S) (b : B ⟶ S) (i : D ⟶ B) {K : SSet.{v}}
    (h : K ⟶ sectionSpace (fibrewiseSharpMap A E).hom b) :
    sectionOverEquiv A E (i ≫ b) K (h ≫ sectionSpaceRestriction i (fibrewiseSharpMap A E).hom b) =
      (Over.homMk (i ▷ K) (by simp) : Over.mk (fst D K ≫ i ≫ b) ⟶ Over.mk (fst B K ≫ b)) ≫
        sectionOverEquiv A E b K h := by
  apply Over.OverMorphism.ext
  exact sectionSpaceHomEquiv_comp_restriction _ _ i h

/-- Restricting sections of `fibrewiseSharpMap A E` along `i : D ⟶ B` corresponds to
postcomposition on `Map♯(A, -)` with marked restriction `markedMapOverPrecomp`. -/
theorem fibrewiseSharpMapSectionsIso_restriction {S B D : SSet.{v}} (A : MarkedSSet.{v})
    (E : MarkedSSetOver S) (b : B ⟶ S) (i : D ⟶ B) :
    sectionSpaceRestriction i (fibrewiseSharpMap A E).hom b ≫
        (fibrewiseSharpMapSectionsIso A E (i ≫ b)).hom =
      (fibrewiseSharpMapSectionsIso A E b).hom ≫
        sharpMapPostcomp A (markedMapOverPrecomp
          (Over.homMk (sharp.map i) (MarkedSSet.hom_ext rfl) :
            MarkedSSetOver.mk (sharp.obj D) (i ≫ b) ⟶ MarkedSSetOver.mk (sharp.obj B) b) E) := by
  let Y := MarkedSSetOver.mk (sharp.obj D) (i ≫ b)
  let T := sectionSpace (fibrewiseSharpMap A E).hom b
  apply (sharpMapEquiv T A (markedMapOver Y E)).injective
  apply (markedMapOverEquiv Y E (sharp.obj T ⊗ A)).injective
  apply Subtype.ext
  have hL : (fibrewiseSharpMapSectionsIso A E (i ≫ b)).hom =
      fibrewiseSharpMapSectionEquiv A E (i ≫ b) _ (𝟙 _) := rfl
  have hR : (fibrewiseSharpMapSectionsIso A E b).hom =
      fibrewiseSharpMapSectionEquiv A E b _ (𝟙 _) := rfl
  rw [hL, ← fibrewiseSharpMapSectionEquiv_natural, Category.comp_id, sharpMapEquiv_comp_postcomp,
    markedMapOverEquiv_comp_precomp, hR, fibrewiseSharpMapSectionEquiv_coe,
    fibrewiseSharpMapSectionEquiv_coe, ← Category.id_comp (sectionSpaceRestriction i _ b),
    sectionOverEquiv_restriction, fibrewiseSharpMapHomEquiv_natural, ← Category.assoc]
  exact (congrArg (· ≫ _) (sharpSectionAssoc_naturality_left A i T)).trans (Category.assoc _ _ _)

end MarkedSSet

/-! ### The point-base comparison unit and its equivalence property -/

/-- The canonical marked map `M ⟶ Un^+_*(M)` adjoint to `markedPointStraighteningComparisonNat.app M`. -/
def markedPointComparisonUnit (M : MarkedSSet.{v}) :
    M ⟶ markedPointUnstraighteningFunctor.obj M :=
  markedPointStraighteningAdjunction.homEquiv M M (markedPointStraighteningComparisonNat.app M)

/-- For every fibrant marked simplicial set `M`, the point-base comparison unit
`M ⟶ Un^+_*(M)` is an absolute Cartesian equivalence (by HTT Lemma 3.2.3.1). -/
theorem absoluteCartesianEquivalences_markedPointComparisonUnit {M : MarkedSSet.{v}}
    (hM : M.obj.Quasicategory ∧ ∀ e : (Δ[1] : SSet.{v}) ⟶ M.obj,
      e ∈ M.marked ↔ Nonempty (Edge.mk' (SSet.yonedaEquiv e)).InvStruct) :
    MarkedSSet.absoluteCartesianEquivalences (markedPointComparisonUnit M) := by
  obtain ⟨MC, hC, hW, _, hObj, _⟩ := MarkedSSet.exists_absoluteMarkedModelCategory.{v}
  let := MC
  have hQ := isQuillenAdjunction_markedPointStraightening hC hW
  have hEquiv : hQ.leftDerived.IsEquivalence :=
    Functor.isEquivalence_of_iso (markedPointStraightening_leftDerivedIso hC hW).symm
  have hCrit := (hQ.left_isEquivalence_iff_criterion).1 hEquiv
  let : IsCofibrant M := by
    rw [isCofibrant_iff, cofibration_iff, hC]
    apply (MarkedSSet.cofibrations_iff _).2
    let F : MarkedSSet.{v} ⥤ SSet.{v} := MarkedSSet.forget
    change Mono (F.map (initial.to M))
    let e := PreservesInitial.iso F
    have h : F.map (initial.to M) = e.hom ≫ initial.to (F.obj M) :=
      (isColimitOfHasInitialOfPreservesColimit F).hom_ext _ _
    rw [h]
    infer_instance
  let : IsFibrant M := (hObj M).2 hM
  have hWcomp : WeakEquivalence ((markedPointStraighteningAdjunction.homEquiv M M).symm
      (markedPointComparisonUnit M)) := by
    rw [markedPointComparisonUnit, Equiv.symm_apply_apply, weakEquivalence_iff, hW]
    exact markedPointStraighteningComparison_cartesianEquivalence M
  have hWunit : WeakEquivalence (markedPointComparisonUnit M) := (hCrit M M _).2 hWcomp
  exact hW ▸ (weakEquivalence_iff _).1 hWunit

end

end HigherToposTheory
