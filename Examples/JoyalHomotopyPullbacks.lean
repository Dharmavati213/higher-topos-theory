module

import HigherToposTheory.Chapter5.JoyalHomotopyPullbacks
import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
import LeanFormalizations.Quasicategories.CartesianCoherentSlicePath
import LeanFormalizations.Quasicategories.JoyalEquivalenceCriterion
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

open CategoryTheory Limits HomotopicalAlgebra HigherToposTheory MorphismProperty Opposite SSet
open HigherToposTheory.SimplicialMap
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace JoyalHomotopyPullbacksExamples

noncomputable section

private abbrev Point := (Δ[0] : SSet.{0})
private abbrev Interval := coherentIso.{0}
private abbrev source : Point ⟶ Interval := coherentIso.sourceInclusion
private abbrev target : Point ⟶ Interval := SSet.const coherentIso.x₁
private abbrev collapse : Interval ⟶ Point := stdSimplex.isTerminalObj₀.from _

attribute [local instance] joyalModelCategory

local instance : Interval.Quasicategory := inferInstanceAs ((nerve WalkingIso).Quasicategory)
local instance : Point.Quasicategory :=
  (quasicategory_iff_of_isTerminal (𝟙 Point) stdSimplex.isTerminalObj₀).2
    ⟨innerFibrations.of_isIso _⟩

private theorem weakEquivalence_source : WeakEquivalence source :=
  (weakEquivalence_iff _).2 (by
    rw [joyalModelCategory_classes.{0}.2.1]
    exact coherentIso.categoricalEquivalence_sourceInclusion)

private theorem weakEquivalence_target : WeakEquivalence target := by
  change WeakEquivalence (SSet.const coherentIso.x₁ : Point ⟶ Interval)
  rw [← sourceInclusion_comp_coherentEndpointSwap]
  let : WeakEquivalence source := weakEquivalence_source
  infer_instance

/-- Resolve the two endpoint maps by the identity of the walking isomorphism. -/
private abbrev resolveEndpoints (q : Point ⟶ Interval) (hq : WeakEquivalence q) :
    FibrantCospanResolution source q where
  base := Interval
  left := Interval
  right := Interval
  f := 𝟙 _
  g := 𝟙 _
  k := 𝟙 _
  i := source
  j := q
  i_f := rfl
  j_g := rfl
  fibrant_base := (joyalModelCategory_isFibrant_iff _).2 inferInstance
  fibration_f := inferInstance
  fibration_g := inferInstance
  weakEquivalence_k := inferInstance
  weakEquivalence_i := weakEquivalence_source
  weakEquivalence_j := hq

private theorem sameEndpointSquare : CommSq collapse collapse source source := ⟨rfl⟩

/-- The walking isomorphism itself is a homotopy pullback of two copies of the source
endpoint map. Its two projections to the point identify its distinct vertices. -/
example : IsJoyalHomotopyPullback sameEndpointSquare ∧
    ¬ IsPullback collapse collapse source source := by
  let R := resolveEndpoints source weakEquivalence_source
  refine ⟨(isHomotopyPullback_iff sameEndpointSquare R).2 ?_, ?_⟩
  · let : WeakEquivalence source := weakEquivalence_source
    let : WeakEquivalence collapse :=
      weakEquivalence_of_precomp_of_fac (stdSimplex.isTerminalObj₀.hom_ext (source ≫ collapse) (𝟙 _))
    let : IsIso (pullback.fst R.f R.g) :=
      (IsPullback.of_hasPullback (𝟙 Interval) (𝟙 Interval)).isIso_fst_of_isIso
    exact weakEquivalence_of_postcomp_of_fac (R.comparison_fst sameEndpointSquare)
  · intro h
    have he : (𝟙 Interval) = SSet.const coherentIso.x₁ :=
      h.hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    have hVertex : source = target := by
      simpa only [Category.comp_id, SSet.comp_const] using congrArg (source ≫ ·) he
    exact coherentIso_sourceInclusion_app_ne_target (stdSimplex.obj₀Equiv.symm 0)
      (congrArg (fun m : Point ⟶ Interval ↦ m.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) hVertex)

/-- The strict pullback of the two distinct endpoint inclusions has no vertices,
while its fibrant resolution has a vertex. -/
example :
    let sq := IsPullback.of_hasPullback source target
    IsEmpty ((pullback source target) _⦋0⦌) ∧ ¬ IsJoyalHomotopyPullback sq.toCommSq := by
  intro sq
  have empty : IsEmpty ((pullback source target) _⦋0⦌) := ⟨fun v ↦
    coherentIso_sourceInclusion_app_ne_target ((pullback.fst source target).app _ v)
      (congrArg (fun m ↦ m.app (op ⦋0⦌) v) sq.w)⟩
  refine ⟨empty, fun h ↦ ?_⟩
  let R := resolveEndpoints target weakEquivalence_target
  have hw := (isHomotopyPullback_iff sq.toCommSq R).1 h
  let : InnerFibration source := innerFibration_coherentIso_sourceInclusion
  let : InnerFibration (pullback.snd source target) :=
    ⟨innerFibrations.of_isPullback sq (mem_innerFibrations source)⟩
  let : (pullback source target).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd source target)
  let : (pullback R.f R.g).Quasicategory := by
    let : IsIso (pullback.fst R.f R.g) :=
      (IsPullback.of_hasPullback (𝟙 Interval) (𝟙 Interval)).isIso_fst_of_isIso
    let : Fibration (pullback.fst R.f R.g) := inferInstance
    let : IsFibrant R.left := (joyalModelCategory_isFibrant_iff Interval).2 inferInstance
    exact (joyalModelCategory_isFibrant_iff _).1 (isFibrant_of_fibration (pullback.fst R.f R.g))
  have he := (weakEquivalence_iff _).1 hw
  rw [joyalModelCategory_classes.{0}.2.1] at he
  let : (mapHomotopyCategory (R.comparison sq.toCommSq)).EssSurj :=
    ((categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse _).1 he).1
  let v : (pullback R.f R.g) _⦋0⦌ :=
    SSet.yonedaEquiv (pullback.lift source source (show source ≫ R.f = source ≫ R.g from rfl))
  obtain ⟨x, -⟩ := Functor.EssSurj.mem_essImage
    (F := mapHomotopyCategory (R.comparison sq.toCommSq)) (HomotopyCategory.mk v)
  exact empty.false (HomotopyCategory.objEquiv x)

end

end JoyalHomotopyPullbacksExamples
