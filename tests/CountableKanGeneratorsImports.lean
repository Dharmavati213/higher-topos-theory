import HigherToposTheory.Chapter3.CountableKanGenerators

/-!
Narrow-import regressions for HTT Remark 3.1.1.3: countable Kan subcomplexes, the reduction of
generator (4) of Definition 3.1.1.1 to countable Kan complexes, and small generation. Run with
`lake env lean -DwarningAsError=true tests/CountableKanGeneratorsImports.lean` after building the
Book.
-/

open CategoryTheory Limits MorphismProperty HigherToposTheory HigherToposTheory.MarkedSSet SSet
open scoped Simplicial

universe u

namespace CountableKanGeneratorsImportTests

noncomputable section

example (X : SSet.{u}) : Countable X.S ↔ ∀ n : ℕ, Countable (X _⦋n⦌) := countable_S_iff X

example (K : SSet.{u}) [K.KanComplex] (s : Set K.S) (hs : s.Countable) :
    ∃ A : K.Subcomplex, (∀ x ∈ s, x.simplex ∈ A.obj (Opposite.op ⦋x.dim⦌)) ∧
      (A : SSet.{u}).KanComplex ∧ Countable (A : SSet.{u}).S :=
  exists_countable_kanComplex_subcomplex K s hs

example (K : SSet.{u}) [K.KanComplex] {n : ℕ} (x : K _⦋n⦌) :
    ∃ A : K.Subcomplex, x ∈ A.obj (Opposite.op ⦋n⦌) ∧ (A : SSet.{u}).KanComplex ∧
      Countable (A : SSet.{u}).S :=
  exists_countable_kanComplex_subcomplex_of_mem K x

example (K : SSet.{u}) [K.KanComplex] [Countable K.S] :
    countableKanGenerators.{u} (flatToSharp.app K) :=
  ⟨K⟩

example : markedAnodyneCountableGenerators.{u} =
    innerHornGenerators ⊔ lastHornGenerators ⊔ compositionGenerators ⊔ countableKanGenerators :=
  rfl

example (K : SSet.{u}) [K.KanComplex] :
    weakSaturation.{u} markedAnodyneCountableGenerators (flatToSharp.app K) :=
  weakSaturation_markedAnodyneCountableGenerators_flatToSharp K

example : weakSaturation.{u} markedAnodyneCountableGenerators.{u} = markedAnodyne :=
  weakSaturation_markedAnodyneCountableGenerators

example : ObjectProperty.EssentiallySmall.{u} countableKanComplexes.{u} := inferInstance

example : ∃ G : MorphismProperty MarkedSSet.{u}, IsSmall.{u} G ∧
    weakSaturation.{u} G = markedAnodyne :=
  exists_isSmall_weakSaturation_eq_markedAnodyne

end

end CountableKanGeneratorsImportTests
