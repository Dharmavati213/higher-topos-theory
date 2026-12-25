module

import HigherToposTheory.Chapter3.EnrichedModel.LocalizedChunkLimits
import HigherToposTheory.Chapter3.EnrichedModel.KanExcellentModelCategory
import HigherToposTheory.Chapter1.KanModelStructure

/-!
# Cofibrant replacement of an index diagram

Step (1) of the proof of HTT Corollary A.3.6.18 (printed p. 905) for the Kan–Quillen model
structure on simplicial sets. The diagram `Δ[0] ⟶ Δ[1]` indexed by the poset `Fin 2`, with
largest element `1`, has a projectively cofibrant replacement: a diagram of cofibrant simplicial
sets with a componentwise weak equivalence to it, which exhibits its value at `1` as a homotopy
colimit exactly when `Δ[0] ⟶ Δ[1]` does.
-/

open CategoryTheory Limits HomotopicalAlgebra SSet
open scoped Simplicial
open HigherToposTheory.WeakExponentialLimit HigherToposTheory.EnrichedModel

namespace HigherToposTheory.Examples.LocalizedChunkLimits

noncomputable section

attribute [local instance] kanQuillenModelCategory

/-- The diagram `Δ[0] ⟶ Δ[1]` including the vertex `1`. -/
abbrev vertexInclusion : Fin 2 ⥤ SSet.{0} :=
  ComposableArrows.mk₁ (stdSimplex.map (SimplexCategory.δ (n := 0) 0))

/-- A projectively cofibrant replacement of `Δ[0] ⟶ Δ[1]`. -/
example : ∃ (C' : Fin 2 ⥤ SSet.{0}) (f : C' ⟶ vertexInclusion),
    (∀ a, IsCofibrant (C'.obj a)) ∧ (∀ a, WeakEquivalence (f.app a)) ∧
    (IsHomotopyColimit (topCocone C') ↔ IsHomotopyColimit (topCocone vertexInclusion)) := by
  obtain ⟨I, A, B, i, J, _, -, hI, -, hJ⟩ := isExcellentModelCategory_kan.{0}.exists_generators
  have := isExcellentModelCategory_kan.{0}.isLocallyPresentable
  exact exists_cofibrantReplacement_indexDiagram hI hJ vertexInclusion

end

end HigherToposTheory.Examples.LocalizedChunkLimits
