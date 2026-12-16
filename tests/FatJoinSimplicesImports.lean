module

import HigherToposTheory.Chapter4.FatJoinSimplices

/-!
Narrow-import witnesses for HTT Proposition 4.2.1.2 on two standard simplices. Run with
`lake env lean -DwarningAsError=true tests/FatJoinSimplicesImports.lean` after building the Book.

The module alone supplies the comparison on the cylinder of two standard simplices as an ordinal
map, its section, and the categorical equivalence. The fat-join API it uses is witnessed in
`tests/FatJoinImports.lean`, and the comparison of the two ends of a cylinder on isomorphism
classes in `tests/MinimalModelsImports.lean`. This file is itself a module, so it sees only what
the module exports.
-/

open CategoryTheory MonoidalCategory SSet HigherToposTheory
open scoped Simplicial

universe u

namespace FatJoinSimplicesImportTests

noncomputable section

example {k : ℕ} (m n : ℕ) (z : ((Δ[m] ⊗ Δ[n]) ⊗ Δ[1] : SSet.{u}) _⦋k⦌) (i : Fin (k + 1)) :
    (((fatJoinStdCylinderOrdinal m n).app _ z) i : ℕ) =
      if z.2 i = 0 then (z.1.1 i : ℕ) else m + 1 + z.1.2 i :=
  fatJoinStdCylinderOrdinal_apply m n z i

example (m n : ℕ) :
    fatJoinCylinderComparison (Δ[m] : SSet.{u}) Δ[n] ≫ (simplicialJoinStdIso m n).hom =
      fatJoinStdCylinderOrdinal m n :=
  fatJoinCylinderComparison_stdSimplex m n

example (m n : ℕ) : fatJoinStdSection.{u} m n ≫ fatJoinComparison Δ[m] Δ[n] = 𝟙 _ :=
  fatJoinStdSection_comp m n

example (m n : ℕ) : categoricalEquivalences (fatJoinComparison (Δ[m] : SSet.{u}) Δ[n]) :=
  categoricalEquivalences_fatJoinComparison_stdSimplex m n

example (m n : ℕ) :
    SimplicialMap.IsCategoricalEquivalence (fatJoinComparison (Δ[m] : SSet.{u}) Δ[n]) :=
  isCategoricalEquivalence_fatJoinComparison_stdSimplex m n

end

end FatJoinSimplicesImportTests

/-! Resolve these names explicitly to keep the name checks that `#print axioms` used to
perform. -/
example : List Lean.Name := [
  ``HigherToposTheory.fatJoinCylinderComparison_stdSimplex,
  ``HigherToposTheory.fatJoinStdSection_comp,
  ``HigherToposTheory.categoricalEquivalences_fatJoinComparison_stdSimplex,
  ``HigherToposTheory.isCategoricalEquivalence_fatJoinComparison_stdSimplex]
