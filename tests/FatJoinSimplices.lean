import HigherToposTheory

/-!
Root-import regressions for HTT Proposition 4.2.1.2 on two standard simplices (hub issue #2015).
Run with `lake env lean -DwarningAsError=true tests/FatJoinSimplices.lean` after building the
Book.

* At `m = 0` the theorem agrees with the point case
  `categoricalEquivalences_fatJoinComparison_point`, and the section, moved along
  `fatJoinPointIso`, is a section of the shared `pointFatJoinComparison`.
* `Δ¹ ⋄ Δ¹`: the comparison sends the cylinder triangle with `a = (0, 1, 1)`, `b = (0, 0, 1)` and
  `t = (0, 1, 1)` to the face `{0, 2, 3}` of `Δ¹ ⋆ Δ¹ ≅ Δ³`. The section is a section, and the
  comparison is a categorical equivalence in both senses.
-/

open CategoryTheory MonoidalCategory SSet HigherToposTheory Opposite
open scoped Simplicial

universe u

namespace FatJoinSimplicesTests

noncomputable section

-- At `m = 0`, the theorem and the point case give the same statement.
example (n : ℕ) : categoricalEquivalences (fatJoinComparison (Δ[0] : SSet.{u}) Δ[n]) :=
  categoricalEquivalences_fatJoinComparison_stdSimplex 0 n

example (n : ℕ) : categoricalEquivalences (fatJoinComparison (Δ[0] : SSet.{u}) Δ[n]) :=
  categoricalEquivalences_fatJoinComparison_point Δ[n]

-- At `m = 0`, the section followed by `fatJoinPointIso` is a section of the shared comparison.
example (n : ℕ) : fatJoinStdSection.{u} 0 n ≫ (fatJoinPointIso Δ[n]).hom ≫
    LeanFormalizations.Quasicategories.pointFatJoinComparison Δ[n] = 𝟙 _ := by
  rw [fatJoinPointIso_hom_comp_pointFatJoinComparison]
  exact fatJoinStdSection_comp 0 n

/-- The triangle `((0, 1, 1), (0, 0, 1), (0, 1, 1))` of the cylinder `Δ¹ × Δ¹ × Δ¹`. -/
abbrev triangle : ((Δ[1] ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u}) _⦋2⦌ :=
  ((stdSimplex.objMk ⟨![0, 1, 1], by decide⟩, stdSimplex.objMk ⟨![0, 0, 1], by decide⟩),
    stdSimplex.objMk ⟨![0, 1, 1], by decide⟩)

-- Its vertex `0` lies over `t = 0` and comes from `a`; vertices `1, 2` come from `b`, shifted.
example : (fatJoinCylinderComparison (Δ[1] : SSet.{u}) Δ[1] ≫
    (simplicialJoinStdIso 1 1).hom).app _ triangle =
      stdSimplex.objMk ⟨![0, 2, 3], by decide⟩ := by
  rw [fatJoinCylinderComparison_stdSimplex]
  refine stdSimplex.ext _ _ fun i ↦ Fin.ext ?_
  rw [fatJoinStdCylinderOrdinal_apply]
  fin_cases i <;> rfl

example : fatJoinStdSection.{u} 1 1 ≫ fatJoinComparison Δ[1] Δ[1] = 𝟙 _ :=
  fatJoinStdSection_comp 1 1

example : categoricalEquivalences (fatJoinComparison (Δ[1] : SSet.{u}) Δ[1]) :=
  categoricalEquivalences_fatJoinComparison_stdSimplex 1 1

example : SimplicialMap.IsCategoricalEquivalence (fatJoinComparison (Δ[1] : SSet.{u}) Δ[1]) :=
  isCategoricalEquivalence_fatJoinComparison_stdSimplex 1 1

end

end FatJoinSimplicesTests
