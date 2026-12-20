module

import HigherToposTheory.Chapter3.CartesianEquivalenceSaturation
import HigherToposTheory.Chapter3.CartesianEquivalenceClosure
import HigherToposTheory.Chapter4.CategoricalEquivalenceApplications
import HigherToposTheory.Chapter3.MarkedHornSliceGenerators
import HigherToposTheory.Chapter3.FiniteEquivalenceDetector
import HigherToposTheory.Chapter3.FiniteMarkedPresentability
import HigherToposTheory.Chapter3.MarkedCartesianRecognition
import HigherToposTheory.Chapter3.MarkingEquivalenceEdges
import HigherToposTheory.Chapter3.CartesianFibrantCharacterization
import LeanFormalizations.CategoryTheory.FilteredColimitTerminalCellReplacement

open CategoryTheory Limits MorphismProperty SSet
open LeanFormalizations.CategoryTheory LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable (S : SSet.{u})

/-- The three marked horn families together with the finite marking detector
over each vertex of the original base. -/
def finiteCartesianCells (g : Sum (MarkedHornSliceGenerator S) ((Δ[0] : SSet.{u}) ⟶ S)) :
    Arrow (MarkedSSetOver S) :=
  match g with
  | Sum.inl g => g.arrow
  | Sum.inr s => Arrow.mk (markEdgeOverVertex s FiniteEquivalenceDetector.edge)

private instance (g : MarkedHornSliceGenerator S ⊕ ((Δ[0] : SSet.{u}) ⟶ S)) :
    IsFinitelyPresentable.{u} (finiteCartesianCells S g).left := by
  refine @isFinitelyPresentableOver_of_left S _ ?_
  cases g with
  | inl g =>
    let : (finiteCartesianCells S (.inl g)).left.left.obj.Finite := g.finite_domain
    exact isFinitelyPresentable_of_finite _
  | inr s =>
    let : (finiteCartesianCells S (.inr s)).left.left.obj.Finite :=
      inferInstanceAs FiniteEquivalenceDetector.shape.{u}.Finite
    exact isFinitelyPresentable_of_finite _

/-- Cartesian replacement by the source's countable iteration of finite cells. -/
def finiteCartesianReplacement : MarkedSSetOver S ⥤ MarkedSSetOver S :=
  terminalCellReplacement (fun g ↦ (finiteCartesianCells S g).hom)

/-- The canonical inclusion of the original marked object into its replacement. -/
def finiteCartesianReplacementUnit : 𝟭 (MarkedSSetOver S) ⟶ finiteCartesianReplacement S :=
  terminalCellReplacementUnit (fun g ↦ (finiteCartesianCells S g).hom)

/-- This replacement commutes with filtered colimits over the fixed base. -/
theorem preservesColimitsOfShape_finiteCartesianReplacement
    {J : Type u} [SmallCategory J] [CategoryTheory.IsFiltered J] :
    PreservesColimitsOfShape J (finiteCartesianReplacement S) :=
  preservesColimitsOfShape_terminalCellReplacement (fun g ↦ (finiteCartesianCells S g).hom)

private theorem lifts_finiteCartesianCells (X : MarkedSSetOver S)
    (g : MarkedHornSliceGenerator S ⊕ ((Δ[0] : SSet.{u}) ⟶ S)) :
    HasLiftingProperty (finiteCartesianCells S g).hom
      (terminal.from ((finiteCartesianReplacement S).obj X)) :=
  hasLiftingProperty_terminalCellReplacement (fun g ↦ (finiteCartesianCells S g).hom) X g

private theorem hasLiftingProperty_of_forall_sliceCell {A B : MarkedSSet.{u}} (i : A ⟶ B)
    (X : MarkedSSetOver S)
    (hi : ∀ b : B.obj ⟶ S, HasLiftingProperty (sliceCell i b) (terminal.from X)) :
    HasLiftingProperty i X.hom := by
  constructor
  intro a b sq
  let b₀ : B.obj ⟶ S := b.hom
  have hb : (sharpHomEquiv B S).symm b₀ = b := (sharpHomEquiv B S).symm_apply_apply b
  have ha : a ≫ X.hom = (sharpHomEquiv A S).symm (i.hom ≫ b₀) :=
    sq.w.trans (hom_ext rfl)
  let a' : MarkedSSetOver.mk A (i.hom ≫ b₀) ⟶ X := Over.homMk a ha
  have sq' : CommSq a' (sliceCell i b₀) (terminal.from X)
      (terminal.from (MarkedSSetOver.mk B b₀)) := ⟨terminal.hom_ext _ _⟩
  obtain ⟨l⟩ := ((hi b₀).sq_hasLift sq').exists_lift
  refine ⟨⟨l.l.left, congrArg Over.Hom.left l.fac_left, ?_⟩⟩
  exact (Over.w l.l).trans hb

private theorem marks_fiber_equivalences_of_detector (X : MarkedSSetOver S)
    (h : ∀ s : (Δ[0] : SSet.{u}) ⟶ S,
      HasLiftingProperty (markEdgeOverVertex s FiniteEquivalenceDetector.edge) (terminal.from X))
    (s : (Δ[0] : SSet.{u}) ⟶ S)
    [Quasicategory (pullback X.hom.hom s)]
    (e : (Δ[1] : SSet.{u}) ⟶ pullback X.hom.hom s)
    (he : Nonempty (Edge.mk' (SSet.yonedaEquiv e)).InvStruct) :
    e ≫ pullback.fst X.hom.hom s ∈ X.left.marked := by
  let A := FiniteEquivalenceDetector.shape.{u}
  let k := FiniteEquivalenceDetector.edge.{u}
  let p := stdSimplex.isTerminalObj₀.from A ≫ s
  obtain ⟨g, hg⟩ := (FiniteEquivalenceDetector.isIso_homMk_iff_extends e).1
    ((isIso_homMk_iff_nonempty_invStruct _).2 he)
  let a : flat.obj A ⟶ X.left := (flatHomEquiv _ _).symm (g ≫ pullback.fst X.hom.hom s)
  have ha : a ≫ X.hom = (sharpHomEquiv _ S).symm p := by
    apply hom_ext
    change (g ≫ pullback.fst X.hom.hom s) ≫ X.hom.hom = _
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact congrArg (· ≫ s) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  let a' : MarkedSSetOver.mk (flat.obj A) p ⟶ X := Over.homMk a ha
  let i := markEdgeOverVertex s k
  have sq : CommSq a' i (terminal.from X) (terminal.from _) :=
    ⟨terminal.hom_ext _ _⟩
  obtain ⟨l⟩ := ((h s).sq_hasLift sq).exists_lift
  have hl : l.l.left.hom = a.hom := by
    have h' := congrArg (fun f ↦ f.left.hom) l.fac_left
    change (𝟙 A) ≫ l.l.left.hom = a.hom at h'
    rwa [Category.id_comp] at h'
  have hk : k ∈ (ofEdges A (Set.singleton k)).marked := Or.inl rfl
  have hm := l.l.left.map_mem hk
  rw [hl] at hm
  change k ≫ g ≫ pullback.fst X.hom.hom s ∈ X.left.marked at hm
  rwa [← Category.assoc, hg] at hm

/-- The replacement over the original base has the natural Cartesian marking
on its actual structure map. -/
theorem finiteCartesianReplacement_exists_eq_natural (X : MarkedSSetOver S) :
    let Y := (finiteCartesianReplacement S).obj X
    ∃ hp : IsCartesianFibration Y.hom.hom, Y.left = natural Y.hom.hom hp := by
  let Y := (finiteCartesianReplacement S).obj X
  have hi (n : ℕ) (i : Fin (n + 1)) (h₀ : 0 < i) (hn : i < Fin.last n) :
      HasLiftingProperty (flat.map Λ[n, i].ι) Y.hom :=
    hasLiftingProperty_of_forall_sliceCell S _ Y fun b ↦
      lifts_finiteCartesianCells S X (.inl (.inner n i h₀ hn b))
  have hl (n : ℕ) : HasLiftingProperty (lastHornInclusion n) Y.hom :=
    hasLiftingProperty_of_forall_sliceCell S _ Y fun b ↦
      lifts_finiteCartesianCells S X (.inl (.last n b))
  have hc : HasLiftingProperty (markSubcomplexToSharp Λ[2, 1]) Y.hom :=
    hasLiftingProperty_of_forall_sliceCell S _ Y fun b ↦
      lifts_finiteCartesianCells S X (.inl (.composition b))
  obtain ⟨hp, hn⟩ :=
    cartesianConditions_of_horn_lifts_of_marks_fiber_equivalences Y.hom hi hl hc
      (fun s e he ↦ by
        let : InnerFibration Y.hom.hom := (innerFibration_iff_hasLiftingProperty_innerHorn _).2 hi
        let : InnerFibration (pullback.snd Y.hom.hom s) :=
          (innerFibration_iff _).2 (innerFibrations.of_isPullback
            (IsPullback.of_hasPullback Y.hom.hom s) ((innerFibration_iff _).1 inferInstance))
        let : Quasicategory (pullback Y.hom.hom s) :=
          SSet.quasicategory_of_innerFibration (pullback.snd Y.hom.hom s)
        exact marks_fiber_equivalences_of_detector S Y
          (fun t ↦ lifts_finiteCartesianCells S X (.inr t)) s e he)
  exact (rlp_markedAnodyne_toSharp_iff_eq_natural Y.left Y.hom.hom).1
    ((rlp_markedAnodyne_iff Y.hom).2 hn)

private theorem cartesianEquivalences_cofibrations_finiteCartesianCells
    (g : MarkedHornSliceGenerator S ⊕ ((Δ[0] : SSet.{u}) ⟶ S)) :
    (cartesianEquivalences S ⊓ cofibrationsOver S) (finiteCartesianCells S g).hom := by
  have h {X Y : MarkedSSetOver S} (i : X ⟶ Y) (hi : markedAnodyne i.left) :
      (cartesianEquivalences S ⊓ cofibrationsOver S) i :=
    ⟨isCartesianEquivalence_of_markedAnodyne i hi, markedAnodyne_le_cofibrations i.left hi⟩
  rcases g with g | s
  · cases g with
    | inner n i h₀ hn b =>
      exact h _ (markedAnodyne_flat_map (SSet.innerAnodyneExtensions.horn_ι h₀ hn))
    | last n b => exact h _ (markedAnodyne_lastHornInclusion n)
    | composition b => exact h _ markedAnodyne_markSubcomplexToSharp_horn_two_one
  · exact ⟨isCartesianEquivalence_markEdgeOverVertex s _ ⟨FiniteEquivalenceDetector.edgeInvStruct⟩,
      (cofibrations_iff _).2 (inferInstanceAs (Mono (𝟙 FiniteEquivalenceDetector.shape.{u})))⟩

/-- The unit of the source's filtered-colimit-preserving replacement is a
Cartesian equivalence and a marked cofibration on the actual slice. -/
theorem cartesianEquivalences_cofibrations_finiteCartesianReplacementUnit (X : MarkedSSetOver S) :
    (cartesianEquivalences S ⊓ cofibrationsOver S) ((finiteCartesianReplacementUnit S).app X) := by
  let W := cartesianEquivalences S ⊓ cofibrationsOver S
  let : IsWeaklySaturated.{u} W := isWeaklySaturated_cartesianEquivalences_cofibrations S
  let : IsStableUnderTransfiniteComposition.{0} W := IsStableUnderTransfiniteComposition.shrink₀ W
  let f := fun g ↦ (finiteCartesianCells S g).hom
  have h : ofHoms f ≤ W := by
    rintro _ _ _ ⟨g⟩
    exact cartesianEquivalences_cofibrations_finiteCartesianCells S g
  have h' : (coproducts.{u} (ofHoms f)).pushouts ≤ W :=
    pushouts_le_iff.2 (coproducts_le_iff.2 h)
  exact W.transfiniteCompositionsOfShape_le ℕ _
    (transfiniteCompositionsOfShape_monotone ℕ h' _
      ⟨(terminalCellReplacementUnitCells f X).transfiniteCompositionOfShape f⟩)

end

end HigherToposTheory.MarkedSSet
