module

public import HigherToposTheory.Chapter2.CoherentDiagramKanReplacement
public import HigherToposTheory.Chapter2.OrdinalFirstFiberMate
public import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
public import HigherToposTheory.Chapter5.RealizationSingularYoneda
import HigherToposTheory.Chapter4.FirstFiberWeakEquivalence
import LeanFormalizations.Quasicategories.KappaRightExactUniverse
import all LeanFormalizations.Quasicategories.CartesianEdgeAmbientChange
import Mathlib.CategoryTheory.Limits.Preserves.Ulift
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import HigherToposTheory.Chapter4.GeometricUniverseLift
public import HigherToposTheory.Chapter2.CoherentPresheafCorrespondence

/-!
# The comparison for a small left fibration and its pointed classifier

[HTT Corollary 3.3.2.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=231)
(April 9, 2017, printed p. 213, PDF p. 231). Straighten the opposite of the
original map, replace its coherent diagram by a pointwise Kan diagram in
the small universe, and take the nerve of its opposite Kan label. The
comparison is a covariant equivalence over the universe lift of the original
base by the first-fiber comparison of HTT Proposition 2.2.3.15 applied to
the opposite right fibration.
-/

public section

open CategoryTheory EnrichedCategory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.RelativeNerve (pointedSpacesSliceOppositeIso
  pointedSpacesSliceOppositeIso_projection)
open scoped Simplicial

universe u

namespace HigherToposTheory

open SimplicialPresheaf.Correspondence (asSCat inclusion apex apexHomIsTerminal)

noncomputable section

private abbrev L := SSet.uliftFunctor.{u + 1, u}
private abbrev O := SSet.opFunctor
private abbrev N := simplicialNerveFunctor

private instance : PreservesFiniteLimits (SSet.uliftFunctor.{u + 1, u}) := by
  unfold SSet.uliftFunctor SimplicialObject.whiskering
  infer_instance

section KanReplacement

variable {R Y : SSet.{u}} {B : SmallSimplicialCategory.{u}}

/-- The actual unit to the right unstraightening of pointwise Kan
straightening, over the original simplicial base. -/
def coherentKanStraighteningUnit (φ : coherentRealization.obj R ⟶ B) (p : Y ⟶ R) :
    Over.mk p ⟶ (coherentUnstraighteningFunctor φ).obj
      (((coherentStraighteningFunctor φ).obj (Over.mk p)).kanReplacement) :=
  (coherentStraighteningAdjunction φ).homEquiv _ _ (SimplicialPresheafDiagram.kanReplacementUnit _)

set_option backward.isDefEq.respectTransparency false in
private theorem kanStraighteningUnit_fiber_iff (φ : coherentRealization.obj R ⟶ B)
    (p : Y ⟶ R) (s : R _⦋0⦌) :
    simplicialGeometricWeakEquivalences (coherentFirstFiberMap s (coherentKanStraighteningUnit φ p)) ↔
      simplicialGeometricWeakEquivalences (coherentFirstFiberComparison p φ s) := by
  let F := (coherentStraighteningFunctor φ).obj (Over.mk p)
  let z := coherentUnstraighteningLabel φ s
  let m := coherentFirstFiberMap s (coherentKanStraighteningUnit φ p)
  let j := (coherentUnstraighteningFunctorFiberIso φ F.kanReplacement s).hom
  let e := SimplicialPresheafDiagram.component F.kanReplacementUnit z
  let : (F.kanReplacement.presheaf.value z).KanComplex := F.kanReplacement_value_kanComplex z
  have he : IsWeakHomotopyEquivalence (toTop.map e).hom :=
    F.kanReplacementUnit_component_weakEquivalence z
  have hj := isWeakHomotopyEquivalence_of_isIso (toTop.map j)
  have hmate : (coherentRightMappingAdjunction.homEquiv _ _).symm (m ≫ j) =
      coherentFirstFiberComparison p φ s ≫ e :=
    coherentFirstFiberComparison_comp p φ s F.kanReplacement F.kanReplacementUnit
  calc
    simplicialGeometricWeakEquivalences m ↔ simplicialGeometricWeakEquivalences (m ≫ j) := by
      change IsWeakHomotopyEquivalence (toTop.map m).hom ↔
        IsWeakHomotopyEquivalence (toTop.map (m ≫ j)).hom
      rw [Functor.map_comp, TopCat.hom_comp, hj.comp_left_iff]
    _ ↔ simplicialGeometricWeakEquivalences (coherentFirstFiberComparison p φ s ≫ e) := by
      rw [← hmate]
      exact (coherentRightMappingAdjunction_geometricWeakEquivalence_iff _).symm
    _ ↔ _ := by
      change IsWeakHomotopyEquivalence (toTop.map (coherentFirstFiberComparison p φ s ≫ e)).hom ↔ _
      rw [Functor.map_comp, TopCat.hom_comp, he.comp_left_iff]
      rfl

/-- The actual unit has a homotopy inverse over the original base exactly
when the original Q-to-straightening maps are geometric weak equivalences. -/
theorem coherentKanStraighteningUnit_homotopyInverse_iff (φ : coherentRealization.obj R ⟶ B)
    (p : Y ⟶ R) (hp : rightFibrations p) :
    HasSimplicialHomotopyInverseOver (coherentKanStraighteningUnit φ p) ↔
      ∀ s : R _⦋0⦌, simplicialGeometricWeakEquivalences (coherentFirstFiberComparison p φ s) := by
  let F := ((coherentStraighteningFunctor φ).obj (Over.mk p)).kanReplacement
  let f := coherentKanStraighteningUnit φ p
  let q := ((coherentUnstraighteningFunctor φ).obj F).hom
  let : ∀ b, (F.presheaf.value b).KanComplex := SimplicialPresheafDiagram.kanReplacement_value_kanComplex _
  have hq : rightFibrations q := (isRightFibration_iff_rightFibrations q).1
    (coherentUnstraighteningFunctor_isRightFibration φ F)
  have h v : vertexFiberMap p q f.left f.w v = ((Over.pullback v).map f).left := by
    rfl
  refine ((rightFibrationPointwiseEquivalence_tfae f hp hq).out 2 1).trans ?_
  constructor
  · intro hf s
    apply (kanStraighteningUnit_fiber_iff φ p s).mp
    change simplicialGeometricWeakEquivalences ((Over.pullback (SSet.const s)).map f).left
    rw [← h (SSet.const s)]
    exact simplicialGeometricWeakEquivalences_of_homotopyInverse (hf _)
  · intro hf v
    have hv : (SSet.const (SSet.yonedaEquiv v) : Δ[0] ⟶ R) = v :=
      SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _)
    change HasSimplicialHomotopyInverse (vertexFiberMap p q f.left f.w v)
    rw [← hv, h]
    have : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
    have : (pullback p (SSet.const (SSet.yonedaEquiv v) : Δ[0] ⟶ R)).KanComplex :=
      kanComplex_pullback_of_rightFibrations p hp _
    have : (pullback q (SSet.const (SSet.yonedaEquiv v) : Δ[0] ⟶ R)).KanComplex :=
      kanComplex_pullback_of_rightFibrations q hq _
    exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).mp
      (isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
        ((kanStraighteningUnit_fiber_iff φ p _).mpr (hf _)))

end KanReplacement

section Lift

variable {R : SSet.{u}} {D : SmallSimplicialCategory.{u}}

private abbrev liftedPoint (a : D) : (Δ[0] : SSet.{u + 1}) ⟶ L.obj (N.obj D) :=
  SSet.const (ULift.up ((coherentNerveVertexEquiv D).symm a))

private def liftedSliceIso (a : D) :
    L.obj (simplicialOvercategory (coherentUnstraighteningNervePoint a)) ≅
      simplicialOvercategory (liftedPoint a) :=
  L.mapIso (simplicialOvercategoryIsoShared _) ≪≫
    uliftPointOvercategoryIso.{u, u + 1} _ ≪≫ (simplicialOvercategoryIsoShared _).symm

set_option backward.isDefEq.respectTransparency false in
private theorem liftedSliceIso_projection (a : D) :
    (liftedSliceIso a).hom ≫ simplicialOvercategoryProjection (liftedPoint a) =
      L.map (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a)) := by
  have h := (simplicialOvercategoryIsoShared (liftedPoint a)).inv_comp_eq.2
    (simplicialOvercategoryIsoShared_projection (liftedPoint a)).symm
  rw [liftedSliceIso, Iso.trans_hom, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    Category.assoc, Category.assoc, h, uliftPointOvercategoryIso_projection,
    ← Functor.map_comp, simplicialOvercategoryIsoShared_projection]

private abbrev liftLabel (φ : coherentRealization.obj R ⟶ D) :
    coherentRealization.obj (L.obj R) ⟶ coherentYonedaLift D :=
  (coherentRealizationAdjunction.homEquiv _ _).symm
    (L.map (coherentRealizationAdjunction.homEquiv _ _ φ) ≫ (coherentYonedaLiftNerveIso D).hom)

set_option backward.isDefEq.respectTransparency false in
private def liftCoherentUnstraighteningIso (φ : coherentRealization.obj R ⟶ D) (a : D) :
    (Over.post L).obj (coherentUnstraightening φ a) ≅
      coherentUnstraightening (liftLabel φ) (coherentYonedaLiftObject a) := by
  let e := coherentYonedaLiftNerveIso D
  let p := coherentUnstraighteningNervePoint a
  let p' := coherentUnstraighteningNervePoint (coherentYonedaLiftObject a)
  have ha : liftedPoint a ≫ e.hom = p' := by
    rw [SSet.const_comp]
    exact congrArg SSet.const ((coherentNerveVertexEquiv _).eq_symm_apply.mpr (by
      rw [coherentYonedaLiftNerveIso_vertex, Equiv.apply_symm_apply]))
  let k := simplicialOvercategoryIsoShared _ ≪≫ ambientOvercategoryIso e _ _ ha ≪≫
    (simplicialOvercategoryIsoShared _).symm
  have hk : k.hom ≫ simplicialOvercategoryProjection p' =
      simplicialOvercategoryProjection (liftedPoint a) ≫ e.hom := by
    have h := (simplicialOvercategoryIsoShared p').inv_comp_eq.2
      (simplicialOvercategoryIsoShared_projection p').symm
    dsimp only [k, Iso.trans_hom, Iso.symm_hom]
    rw [Category.assoc, Category.assoc, h, ambientOvercategoryIso_hom _ _ _ ha,
      Category.assoc, leftJoinExtensions_transport_projection, leftJoinExtensionsPostcomp_projection,
      ← Category.assoc, simplicialOvercategoryIsoShared_projection]
    exact ha
  let j := liftedSliceIso a ≪≫ k
  have hj : j.hom ≫ simplicialOvercategoryProjection p' =
      L.map (simplicialOvercategoryProjection p) ≫ e.hom := by
    rw [Iso.trans_hom, Category.assoc, hk, ← Category.assoc, liftedSliceIso_projection]
  let g := (coherentRealizationAdjunction.homEquiv R D) φ
  let g' := (coherentRealizationAdjunction.homEquiv _ _) (liftLabel φ)
  have hg : L.map g ≫ e.hom = g' := (Equiv.apply_symm_apply _ _).symm
  let sq := ((IsPullback.of_hasPullback (simplicialOvercategoryProjection p) g).map L).of_iso
    (Iso.refl _) j (Iso.refl _) e (Category.id_comp _).symm (Category.id_comp _).symm
    hj.symm (hg.trans (Category.id_comp _).symm)
  exact Over.isoMk sq.isoPullback sq.isoPullback_hom_snd

end Lift

section PointedDiagram

variable {R : SSet.{u}} {B : SmallSimplicialCategory.{u}}

private abbrev collageLabel (φ : coherentRealization.obj R ⟶ B) (F : SimplicialPresheafDiagram B) :=
  liftLabel (φ ≫ inclusion F.presheaf)

/-- The actual opposite-spaces diagram of a small coherent Kan presheaf.
Its shape is the lift of the original simplicial base and its values are
Kan complexes in the original universe. -/
def coherentKanOppositeSpacesDiagram (φ : coherentRealization.obj R ⟶ B)
    (F : SimplicialPresheafDiagram B) (hF : ∀ x, (F.presheaf.value x).KanComplex) :
    (SSet.uliftFunctor.{u + 1, u}).obj R ⟶ spaces.{u}.op :=
  coherentRepresentableOppositeSpacesDiagram (collageLabel φ F) (apex F.presheaf) fun x ↦ by
    change Option B at x
    cases x with
    | none =>
      change (apex F.presheaf ⟶[SSet.{u}] apex F.presheaf).KanComplex
      exact (rightFibrations_terminal_iff_kanComplex _).1 (by
        let h := apexHomIsTerminal F.presheaf
        have : IsIso (terminal.from (apex F.presheaf ⟶[SSet.{u}] apex F.presheaf)) :=
          isIso_of_isTerminal h terminalIsTerminal _
        exact rightFibrations.of_isIso _)
    | some x => exact hF x

set_option backward.isDefEq.respectTransparency false in
/-- The original small coherent unstraightening, lifted as a map in the
slice, is the actual pointed pullback of its opposite-spaces diagram. -/
def coherentKanOppositeSpacesDiagramIso (φ : coherentRealization.obj R ⟶ B)
    (F : SimplicialPresheafDiagram B) (hF : ∀ x, (F.presheaf.value x).KanComplex) :
    (Over.post (SSet.uliftFunctor.{u + 1, u})).obj ((coherentUnstraighteningFunctor φ).obj F) ≅
      Over.mk (pullback.snd (SSet.opFunctor.map pointedSpacesProjection) (coherentKanOppositeSpacesDiagram φ F hF)) :=
  liftCoherentUnstraighteningIso (φ ≫ inclusion F.presheaf) (apex F.presheaf) ≪≫
    coherentRepresentableOppositeSpacesDiagramIso (collageLabel φ F) (apex F.presheaf) _

end PointedDiagram

section OriginalMap

variable {X S : SSet.{u}}

/-- The small diagram used for the original map. Its values are obtained by
enriched Kan replacement before any change of universe. -/
abbrev smallLeftFibrationKanDiagram (p : X ⟶ S) :
    SimplicialPresheafDiagram (coherentRealization.obj S.op) :=
  ((coherentStraighteningFunctor (𝟙 (coherentRealization.obj S.op))).obj
    (Over.mk (SSet.opFunctor.map p))).kanReplacement

private abbrev rightDiagram (p : X ⟶ S) : L.obj S.op ⟶ spaces.{u}.op :=
  coherentKanOppositeSpacesDiagram (𝟙 _) (smallLeftFibrationKanDiagram p)
    (SimplicialPresheafDiagram.kanReplacement_value_kanComplex _)

/-- The classifying diagram of the original left fibration in the actual
quasicategory of small spaces. Only the indexing simplicial set is lifted. -/
def smallLeftFibrationDiagram (p : X ⟶ S) :
    (SSet.uliftFunctor.{u + 1, u}).obj S ⟶ spaces.{u} :=
  letI : O.{u + 1}.IsEquivalence := opEquivalence.isEquivalence_functor
  O.{u + 1}.preimage (rightDiagram p)

/-- Reversal of the diagram is the nerve of the pointwise Kan replacement
of the original opposite straightening. -/
theorem smallLeftFibrationDiagram_op (p : X ⟶ S) :
    SSet.opFunctor.map (smallLeftFibrationDiagram p) =
      coherentKanOppositeSpacesDiagram (𝟙 _) (smallLeftFibrationKanDiagram p)
        (SimplicialPresheafDiagram.kanReplacement_value_kanComplex _) := by
  let : O.{u + 1}.IsEquivalence := opEquivalence.isEquivalence_functor
  exact O.map_preimage (show (L.obj S).op ⟶ spaces.{u}.op from rightDiagram p)

private abbrev reverseLift (S : SSet.{u}) : Over S.op ⥤ Over (L.obj S) :=
  Over.post (O.{u} ⋙ L) ⋙ Over.map (L.map (opFunctorCompOpFunctorIso.app S).hom)

private abbrev reverseLarge (S : SSet.{u}) : Over ((L.obj S).op) ⥤ Over (L.obj S) :=
  Over.post O ⋙ Over.map (opFunctorCompOpFunctorIso.app (L.obj S)).hom

private def liftDoubleOpIso (S : SSet.{u}) : (L.obj S).op.op ≅ L.obj S :=
  L.mapIso (opFunctorCompOpFunctorIso.app S)

private def originalMapIso (p : X ⟶ S) :
    Over.mk (L.map p) ≅ (reverseLift S).obj (Over.mk (O.map p)) :=
  (Over.isoMk (liftDoubleOpIso X) (by
    change L.map (opFunctorCompOpFunctorIso.app X).hom ≫ L.map p =
      L.map (O.map (O.map p)) ≫ L.map (opFunctorCompOpFunctorIso.app S).hom
    rw [← L.map_comp, ← L.map_comp]
    exact L.congr_map (opFunctorCompOpFunctorIso.hom.naturality p).symm)).symm

set_option backward.isDefEq.respectTransparency false in
private def reverseCoherentPointedIso (b : L.obj S ⟶ spaces.{u}) :
    (reverseLarge S).obj (Over.mk (pullback.snd (O.map pointedSpacesProjection) (O.map b))) ≅
      coherentPointedLeftUnstraightening b :=
  (reverseLarge S).mapIso (coherentPointedRightUnstraighteningIso (O.map b)).symm

set_option backward.isDefEq.respectTransparency false in
private def originalTargetIso (p : X ⟶ S) :
    (reverseLift S).obj
        ((coherentUnstraighteningFunctor (𝟙 _)).obj (smallLeftFibrationKanDiagram p)) ≅
      Over.mk (pullback.snd pointedSpacesProjection (smallLeftFibrationDiagram p)) := by
  let b := smallLeftFibrationDiagram p
  let e := coherentKanOppositeSpacesDiagramIso (𝟙 _) (smallLeftFibrationKanDiagram p)
    (SimplicialPresheafDiagram.kanReplacement_value_kanComplex _)
  rw [← smallLeftFibrationDiagram_op p] at e
  exact (reverseLarge S).mapIso e ≪≫ reverseCoherentPointedIso b ≪≫
    coherentPointedLeftUnstraighteningIso b

/-- The canonical comparison from the original map to the actual pointed
pullback. It is a morphism over the universe lift of the original base. -/
def smallLeftFibrationComparison (p : X ⟶ S) :
    Over.mk ((SSet.uliftFunctor.{u + 1, u}).map p) ⟶
      Over.mk (pullback.snd pointedSpacesProjection (smallLeftFibrationDiagram p)) :=
  (originalMapIso p).hom ≫ (reverseLift S).map (coherentKanStraighteningUnit (𝟙 _) (O.map p)) ≫
    (originalTargetIso p).hom

/-- The map to the pointed pullback has the original projection, lifted
degreewise, as its composite to the base. -/
theorem smallLeftFibrationComparison_over (p : X ⟶ S) :
    (smallLeftFibrationComparison p).left ≫
      pullback.snd pointedSpacesProjection (smallLeftFibrationDiagram p) =
    (SSet.uliftFunctor.{u + 1, u}).map p :=
  Over.w (smallLeftFibrationComparison p)

private abbrev reversedLift := O.{u} ⋙ L.{u}

private abbrev reverseLiftPointIso : (Δ[0] : SSet.{u + 1}) ≅ reversedLift.obj (Δ[0] : SSet.{u}) :=
  (uliftStdIso.{u, u + 1} ⦋0⦌).symm ≪≫ L.mapIso (stdSimplex.opIso.{u} ⦋0⦌).symm

private abbrev reverseLiftVertex (v : (Δ[0] : SSet.{u}) ⟶ S.op) : (Δ[0] : SSet.{u + 1}) ⟶ L.obj S :=
  reverseLiftPointIso.hom ≫ reversedLift.map v ≫ (liftDoubleOpIso S).hom

set_option backward.isDefEq.respectTransparency false in
private theorem reverseLiftFiberSquare (P : Over S.op) (v : (Δ[0] : SSet.{u}) ⟶ S.op) :
    IsPullback (reversedLift.map (pullback.fst P.hom v))
      (reversedLift.map (pullback.snd P.hom v) ≫ reverseLiftPointIso.inv)
      ((reverseLift S).obj P).hom (reverseLiftVertex v) := by
  let : O.{u}.IsEquivalence := opEquivalence.isEquivalence_functor
  refine ((IsPullback.of_hasPullback P.hom v).map reversedLift).of_iso
    (Iso.refl _) (Iso.refl _) reverseLiftPointIso.symm (liftDoubleOpIso S)
    (Category.id_comp _).symm (Category.id_comp _).symm (Category.id_comp _).symm ?_
  change reversedLift.map v ≫ (liftDoubleOpIso S).hom =
      reverseLiftPointIso.inv ≫ reverseLiftPointIso.hom ≫ reversedLift.map v ≫ (liftDoubleOpIso S).hom
  rw [Iso.inv_hom_id_assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem reverseLiftFiberMap_iff {P Q : Over S.op} (f : P ⟶ Q)
    (v : (Δ[0] : SSet.{u}) ⟶ S.op) :
    simplicialGeometricWeakEquivalences ((Over.pullback (reverseLiftVertex v)).map ((reverseLift S).map f)).left ↔
      simplicialGeometricWeakEquivalences ((Over.pullback v).map f).left := by
  let A := reverseLiftFiberSquare P v
  let B := reverseLiftFiberSquare Q v
  let m := ((Over.pullback v).map f).left
  let n := ((Over.pullback (reverseLiftVertex v)).map ((reverseLift S).map f)).left
  have h : A.isoPullback.hom ≫ n = reversedLift.map m ≫ B.isoPullback.hom := by
    apply pullback.hom_ext
    · change A.isoPullback.hom ≫ n ≫ pullback.fst _ _ =
        (reversedLift.map m ≫ B.isoPullback.hom) ≫ pullback.fst _ _
      simp only [n, Over.pullback_map_left, pullback.lift_fst, Category.assoc,
        IsPullback.isoPullback_hom_fst_assoc, IsPullback.isoPullback_hom_fst]
      change reversedLift.map (pullback.fst P.hom v) ≫ reversedLift.map f.left =
        reversedLift.map (m ≫ pullback.fst Q.hom v)
      rw [← reversedLift.map_comp]
      simp [m, Over.pullback_map_left]
    · change A.isoPullback.hom ≫ n ≫ pullback.snd _ _ =
        (reversedLift.map m ≫ B.isoPullback.hom) ≫ pullback.snd _ _
      simp only [n, Over.pullback_map_left, pullback.lift_snd, Category.assoc,
        IsPullback.isoPullback_hom_snd]
      rw [← reversedLift.map_comp_assoc]
      simp [m, Over.pullback_map_left]
  have hA := isWeakHomotopyEquivalence_of_isIso (toTop.map A.isoPullback.hom)
  have hB := isWeakHomotopyEquivalence_of_isIso (toTop.map B.isoPullback.hom)
  have he : simplicialGeometricWeakEquivalences n ↔
      simplicialGeometricWeakEquivalences (reversedLift.map m) := by
    change IsWeakHomotopyEquivalence (toTop.map n).hom ↔
      IsWeakHomotopyEquivalence (toTop.map (reversedLift.map m)).hom
    rw [← hA.comp_right_iff, ← TopCat.hom_comp, ← Functor.map_comp, h,
      Functor.map_comp, TopCat.hom_comp, hB.comp_left_iff]
  exact he.trans ((simplicialGeometricWeakEquivalences_uliftFunctor_map_iff (O.map m)).trans
    (simplicialGeometricWeakEquivalences_opFunctor_map_iff m))

set_option backward.isDefEq.respectTransparency false in
private theorem reverseLiftVertex_surjective :
    Function.Surjective (reverseLiftVertex (S := S)) := by
  intro v
  let : O.{u}.IsEquivalence := opEquivalence.isEquivalence_functor
  let m : (Δ[0] : SSet.{u}).op ⟶ S.op.op := fullyFaithfulSSetULift.{u, u + 1}.preimage
    (reverseLiftPointIso.inv ≫ v ≫ (liftDoubleOpIso S).inv)
  refine ⟨O.preimage m, ?_⟩
  change reverseLiftPointIso.hom ≫ L.map (O.map (O.preimage m)) ≫ (liftDoubleOpIso S).hom = v
  rw [O.map_preimage, Functor.FullyFaithful.map_preimage]
  let δ := reverseLiftPointIso.{u}
  let ε := liftDoubleOpIso S
  change δ.hom ≫ (δ.inv ≫ v ≫ ε.inv) ≫ ε.hom = v
  rw [← Category.assoc, δ.hom_inv_id_assoc, Category.assoc, ε.inv_hom_id, Category.comp_id]

/-- The classifier comparison is a covariant equivalence over the
original lifted base precisely when the first-fiber comparison for the
opposite fibration is a geometric weak equivalence at every vertex. -/
theorem smallLeftFibrationComparison_covariantHEquivalence_iff (p : X ⟶ S) (hp : leftFibrations p) :
    covariantHEquivalences ((SSet.uliftFunctor.{u + 1, u}).obj S) (smallLeftFibrationComparison p) ↔
      ∀ s : S.op _⦋0⦌, simplicialGeometricWeakEquivalences
        (coherentFirstFiberComparison (SSet.opFunctor.map p) (𝟙 (coherentRealization.obj S.op)) s) := by
  let q := O.map p
  let f := coherentKanStraighteningUnit (𝟙 (coherentRealization.obj S.op)) q
  have hl : leftFibrations (L.map p) :=
    (leftFibrations_iff_op_rightFibrations _).2
      (rightFibrations_ulift ((leftFibrations_iff_op_rightFibrations p).1 hp))
  have hr := leftFibrations.of_isPullback
    (IsPullback.of_hasPullback pointedSpacesProjection (smallLeftFibrationDiagram p))
    leftFibrations_pointedSpacesProjection
  rw [covariantHEquivalences_iff_geometric_vertexFibres _ hl hr]
  have h v :
      simplicialGeometricWeakEquivalences ((Over.pullback (reverseLiftVertex v)).map
        (smallLeftFibrationComparison p)).left ↔
      simplicialGeometricWeakEquivalences ((Over.pullback v).map f).left := by
    let T := Over.pullback (reverseLiftVertex v)
    have h₁ := isWeakHomotopyEquivalence_of_isIso (toTop.map (T.map (originalMapIso p).hom).left)
    have h₂ := isWeakHomotopyEquivalence_of_isIso (toTop.map (T.map (originalTargetIso p).hom).left)
    change IsWeakHomotopyEquivalence (toTop.map (T.map (smallLeftFibrationComparison p)).left).hom ↔ _
    rw [smallLeftFibrationComparison, T.map_comp, T.map_comp, Over.comp_left, Over.comp_left,
      Functor.map_comp, Functor.map_comp, TopCat.hom_comp, TopCat.hom_comp,
      h₁.comp_right_iff, h₂.comp_left_iff]
    exact reverseLiftFiberMap_iff f v
  constructor
  · intro hf s
    exact (kanStraighteningUnit_fiber_iff _ q s).mp ((h (SSet.const s)).mp (hf _))
  · intro hf v
    obtain ⟨w, rfl⟩ := reverseLiftVertex_surjective v
    have hw : (SSet.const (SSet.yonedaEquiv w) : Δ[0] ⟶ S.op) = w :=
      SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _)
    apply (h w).mpr
    rw [← hw]
    exact (kanStraighteningUnit_fiber_iff _ q _).mpr (hf _)

/-- A checked first-fiber comparison for the opposite of the original left
fibration supplies the comparison used by the Book's section theorems. -/
theorem smallLeftFibrationComparison_classified (p : X ⟶ S) (hp : leftFibrations p)
    (h : ∀ s : S.op _⦋0⦌, simplicialGeometricWeakEquivalences
      (coherentFirstFiberComparison (SSet.opFunctor.map p) (𝟙 (coherentRealization.obj S.op)) s)) :
    LeftFibrationCovariantZigzag (Over.mk ((SSet.uliftFunctor.{u + 1, u}).map p))
      (Over.mk (pullback.snd pointedSpacesProjection (smallLeftFibrationDiagram p))) := by
  have hl : leftFibrations (L.map p) :=
    (leftFibrations_iff_op_rightFibrations _).2
      (rightFibrations_ulift ((leftFibrations_iff_op_rightFibrations p).1 hp))
  have hr := leftFibrations.of_isPullback
    (IsPullback.of_hasPullback pointedSpacesProjection (smallLeftFibrationDiagram p))
    leftFibrations_pointedSpacesProjection
  exact Relation.EqvGen.rel _ _ ⟨hl, hr, smallLeftFibrationComparison p,
    (smallLeftFibrationComparison_covariantHEquivalence_iff p hp).mpr h⟩

private theorem smallLeftFibration_op_firstFiber (p : X ⟶ S) (hp : leftFibrations p)
    (s : S.op _⦋0⦌) :
    simplicialGeometricWeakEquivalences
      (coherentFirstFiberComparison (O.map p) (𝟙 (coherentRealization.obj S.op)) s) :=
  simplicialGeometricWeakEquivalences_coherentFirstFiberComparison (O.map p)
    ((leftFibrations_iff_op_rightFibrations p).mp hp) s

/-- The original comparison with the pointed pullback is a printed
covariant equivalence over the lifted base. -/
theorem smallLeftFibrationComparison_covariantHEquivalence (p : X ⟶ S) (hp : leftFibrations p) :
    covariantHEquivalences ((SSet.uliftFunctor.{u + 1, u}).obj S) (smallLeftFibrationComparison p) :=
  (smallLeftFibrationComparison_covariantHEquivalence_iff p hp).2
    (smallLeftFibration_op_firstFiber p hp)

/-- HTT Corollary 3.3.2.8. The classifying map is `smallLeftFibrationDiagram p`.
Its actual pointed pullback is equivalent to the original left fibration
over the universe lift of the same simplicial base. -/
theorem smallLeftFibration_classification (p : X ⟶ S) (hp : leftFibrations p) :
    LeftFibrationCovariantZigzag (Over.mk ((SSet.uliftFunctor.{u + 1, u}).map p))
      (Over.mk (pullback.snd pointedSpacesProjection (smallLeftFibrationDiagram p))) :=
  smallLeftFibrationComparison_classified p hp (smallLeftFibration_op_firstFiber p hp)

end OriginalMap

set_option backward.isDefEq.respectTransparency false in
/-- The pointed pullback on any opposite-spaces diagram is the pullback of
the original ambient universal map. This is base change of the
representability isomorphism of HTT Corollary 3.3.2.7. -/
def ambientUniversalPointedPullbackIso {T : SSet.{u + 1}} (b : T ⟶ spaces.{u}.op) :
    Over.mk (pullback.snd ambientUniversalProjection.{u}.hom (b ≫ spacesOppositeToAmbient)) ≅
      Over.mk (pullback.snd (SSet.opFunctor.map pointedSpacesProjection) b) := by
  let p := ambientUniversalProjection.{u}.hom
  let i := spacesOppositeToAmbient.{u}
  let q := SSet.opFunctor.map pointedSpacesProjection.{u}
  let e := pointedSpacesSliceOppositeIso.{u}
  have he : e.hom ≫ universalRightFibrationSliceProjection = q := by
    rw [universalRightFibrationSliceProjection, ← Category.assoc,
      pointedSpacesSliceOppositeIso_projection, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  let a : Over.mk q ≅ Over.mk universalRightFibrationSliceProjection := Over.isoMk e he
  let h : Over.mk (pullback.snd p (b ≫ i)) ≅ (Over.pullback b).obj ambientUniversalRestriction.{u} :=
    (Over.pullbackComp b i).app (Over.mk p)
  exact h ≪≫ (Over.pullback b).mapIso (ambientUniversalRestrictionSliceIso ≪≫ a.symm)

set_option backward.isDefEq.respectTransparency false in
/-- The same small straightening unit gives a map from the original opposite
projection to the original marked ambient classifier pulled back along
the Kan inclusion. Both projections have the lifted opposite base. -/
def smallLeftFibrationOppositeAmbientComparison {X S : SSet.{u}} (p : X ⟶ S) :
    Over.mk ((SSet.uliftFunctor.{u + 1, u}).map (SSet.opFunctor.map p)) ⟶
      Over.mk (pullback.snd ambientUniversalProjection.{u}.hom
        (SSet.opFunctor.map (smallLeftFibrationDiagram p) ≫ spacesOppositeToAmbient)) := by
  let e := coherentKanOppositeSpacesDiagramIso (𝟙 _) (smallLeftFibrationKanDiagram p)
    (SimplicialPresheafDiagram.kanReplacement_value_kanComplex _)
  rw [← smallLeftFibrationDiagram_op p] at e
  exact (Over.post L).map (coherentKanStraighteningUnit (𝟙 _) (O.map p)) ≫ e.hom ≫
    (ambientUniversalPointedPullbackIso (O.map (smallLeftFibrationDiagram p))).inv

end

end HigherToposTheory
