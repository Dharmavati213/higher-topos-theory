module

import HigherToposTheory.Chapter1.SingularKanComplex
import HigherToposTheory.Chapter3.CountableKanGenerators
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.Analysis.Real.Cardinality

/-! HTT Remark 3.1.1.3.

The witnesses are the point `Δ[0]`, a Kan complex with countably many simplices, and the singular
complex of the real line, a Kan complex whose vertices are the uncountably many points of `ℝ`. Its
map `K♭ ⟶ K♯` is not one of the restricted generators, but it is in the class they generate, and
each of its vertices lies in a countable Kan subcomplex. -/

open CategoryTheory Limits MorphismProperty HigherToposTheory HigherToposTheory.MarkedSSet SSet
open scoped Simplicial
open LeanFormalizations.Quasicategories (kanComplex_standardPoint)

universe u

namespace CountableKanGeneratorsTests

noncomputable section

/-! Countable simplicial sets and countable Kan subcomplexes. -/

theorem countable_stdSimplex_S (n : ℕ) : Countable (Δ[n] : SSet.{u}).S :=
  (countable_S_iff _).2 fun _ ↦ inferInstance

-- The point is a countable Kan complex, so `Δ[0]♭ ⟶ Δ[0]♯` is a restricted generator.
example : countableKanGenerators.{u} (flatToSharp.app (Δ[0] : SSet.{u})) := by
  have := kanComplex_standardPoint.{u}
  have := countable_stdSimplex_S.{u} 0
  exact ⟨_⟩

example (x : (Δ[0] : SSet.{u}) _⦋0⦌) :
    ∃ A : (Δ[0] : SSet.{u}).Subcomplex, x ∈ A.obj _ ∧ (A : SSet.{u}).KanComplex ∧
      Countable (A : SSet.{u}).S := by
  have := kanComplex_standardPoint.{u}
  exact exists_countable_kanComplex_subcomplex_of_mem _ x

-- The closure under chosen horn fillers of a countable simplicial subset.
example (K : SSet.{u}) [K.KanComplex] (L : K.Subcomplex)
    (hL : ∀ n : ℕ, (L.obj (Opposite.op ⦋n⦌)).Countable) :
    L ≤ kanFillerClosure L ∧ (kanFillerClosure L : SSet.{u}).KanComplex ∧
      Countable (kanFillerClosure L : SSet.{u}).S :=
  ⟨le_kanFillerClosure L, inferInstance,
    (countable_S_subcomplex_iff _).2 (countable_kanFillerClosure L hL)⟩

/-! The singular complex of the real line. -/

/-- The singular complex of `ℝ`. -/
abbrev singularReal : SSet.{0} := TopCat.toSSet.obj (TopCat.of ℝ)

instance : singularReal.KanComplex := singularSet_kanComplex _

-- Its vertices are the points of `ℝ`, so it has uncountably many simplices.
theorem not_countable_singularReal : ¬ Countable singularReal.S := by
  intro h
  have : Countable ℝ := TopCat.toSSetObj₀Equiv.countable_iff.1 ((countable_S_iff _).1 h 0)
  exact not_countable this

theorem countable_of_countableKanGenerators {X Y : MarkedSSet.{u}} {f : X ⟶ Y}
    (h : countableKanGenerators f) : Countable X.obj.S := by
  cases h
  assumption

example : ¬ countableKanGenerators (flatToSharp.app singularReal) :=
  fun h ↦ not_countable_singularReal (countable_of_countableKanGenerators h)

-- A countable Kan subcomplex through the vertex `0`.
example : ∃ A : singularReal.Subcomplex, TopCat.toSSetObj₀Equiv.symm (0 : ℝ) ∈ A.obj _ ∧
    (A : SSet).KanComplex ∧ Countable (A : SSet).S :=
  exists_countable_kanComplex_subcomplex_of_mem _ _

-- The reduction applied to the singular complex of `ℝ`.
example : weakSaturation.{0} markedAnodyneCountableGenerators (flatToSharp.app singularReal) :=
  weakSaturation_markedAnodyneCountableGenerators_flatToSharp singularReal

/-! The reduction and small generation. -/

example : weakSaturation.{u} markedAnodyneCountableGenerators.{u} = markedAnodyne :=
  weakSaturation_markedAnodyneCountableGenerators

-- One simplicial subset containing every edge: the whole simplicial set.
example (X : SSet.{u}) (W : MorphismProperty MarkedSSet.{u}) [IsWeaklySaturated.{u} W]
    (hW : W (flatToSharp.app ((⊤ : X.Subcomplex) : SSet.{u}))) : W (flatToSharp.app X) :=
  flatToSharp_mem_of_forall_edge (fun _ : PUnit ↦ ⊤) (fun _ ↦ hW)
    fun e ↦ ⟨⟨⟩, Subcomplex.lift e le_top, Subcomplex.lift_ι _ _⟩

example : ObjectProperty.EssentiallySmall.{u} countableSimplices.{u} := inferInstance

example : ObjectProperty.EssentiallySmall.{u} countableKanComplexes.{u} := inferInstance

-- Generators (1)–(3) are indexed by types in `Type`, so they are small in every universe.
example : IsSmall.{0} innerHornGenerators.{u} ∧ IsSmall.{0} lastHornGenerators.{u} ∧
    IsSmall.{0} compositionGenerators.{u} :=
  ⟨inferInstance, inferInstance, inferInstance⟩

-- A family of representatives of the countable Kan complexes, with its generators.
example : ∃ (ι : Type u) (K : ι → SSet.{u}) (_ : ∀ i, (K i).KanComplex),
    (∀ i, Countable (K i).S) ∧
      weakSaturation.{u} (innerHornGenerators ⊔ lastHornGenerators ⊔ compositionGenerators ⊔
        ofHoms fun i ↦ flatToSharp.app (K i)) = markedAnodyne := by
  obtain ⟨ι, K, hK, hK'⟩ := exists_countableKanComplexes_representatives.{u}
  have := fun i ↦ (hK i).1
  exact ⟨ι, K, this, fun i ↦ (hK i).2, weakSaturation_ofHoms_eq_markedAnodyne K hK'⟩

example : ∃ G : MorphismProperty MarkedSSet.{u}, IsSmall.{u} G ∧
    weakSaturation.{u} G = markedAnodyne :=
  exists_isSmall_weakSaturation_eq_markedAnodyne

end

end CountableKanGeneratorsTests
