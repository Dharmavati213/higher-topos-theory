import HigherToposTheory.Chapter4.EquivalenceCoreAdjunction
import Examples.GeometricKanComparison

/-! The counit at the standard interval is a proper inclusion. The
source vertex of the walking isomorphism induces a homotopy equivalence
on cores and has no strict inverse. -/

open CategoryTheory HomotopicalAlgebra SSet
open HigherToposTheory LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

namespace EquivalenceCoreAdjunctionExamples

private abbrev interval : QCat.{0} := ⟨Δ[1], inferInstance⟩

example : ¬ IsIso (kanInclusionEquivalenceCoreAdjunction.counit.app interval) := by
  intro h
  have hι : IsIso (equivalenceCore (Δ[1] : SSet.{0})).ι := by
    rw [← kanInclusionEquivalenceCoreAdjunction_counit_hom interval]
    exact (ObjectProperty.isIso_hom_iff (kanInclusionEquivalenceCoreAdjunction.counit.app interval)).mpr h
  let _ := equivalenceCore_kanComplex (Δ[1] : SSet.{0})
  exact GeometricKanComparisonTests.not_kanComplex_stdSimplex_one
    (isFibrant_of_fibration (inv (equivalenceCore (Δ[1] : SSet.{0})).ι))

private theorem not_isIso_sourceInclusion : ¬ IsIso coherentIso.sourceInclusion.{0} := by
  intro h
  let other : (Δ[0] : SSet.{0}) ⟶ coherentIso := yonedaEquiv.symm coherentIso.x₁
  have he : coherentIso.sourceInclusion.{0} = other :=
    (cancel_mono (inv coherentIso.sourceInclusion.{0})).mp
      (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hv : coherentIso.x₀.{0} = coherentIso.x₁.{0} :=
    yonedaEquiv.symm.injective he
  exact Bool.false_ne_true
    (congrArg (fun x : coherentIso.{0} _⦋0⦌ ↦ WalkingIso.equivBool (x.obj 0)) hv)

example : ¬ IsIso coherentIso.sourceInclusion.{0} ∧
    HasSimplicialHomotopyInverse (equivalenceCoreMap coherentIso.sourceInclusion.{0}) := by
  have h : SimplicialMap.IsCategoricalEquivalence coherentIso.sourceInclusion.{0} :=
    .of_categoricalEquivalences _ coherentIso.categoricalEquivalence_sourceInclusion
  exact ⟨not_isIso_sourceInclusion, h.hasSimplicialHomotopyInverse_equivalenceCoreMap⟩

end EquivalenceCoreAdjunctionExamples
