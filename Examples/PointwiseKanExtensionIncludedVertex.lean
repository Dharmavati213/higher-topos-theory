module

import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter4.PointwiseKanExtensionIncludedVertex
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation

/-!
The cone on an interval that repeats its final vertex is relatively colimiting
over the terminal simplicial set. Restriction to the final vertex gives a
constant edge, while the cone's left leg is the actual interval.
-/

open CategoryTheory Limits SSet
open HigherToposTheory HigherToposTheory.PointwiseKanExtension
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.PointwiseKanExtension.Examples

noncomputable section

private abbrev Interval : SSet.{1} := Δ[1]
private abbrev Point : SSet.{1} := Δ[0]
private abbrev k : Point ⟶ Interval := stdSimplex.δ (0 : Fin 2)
private def c : simplicialJoin Interval Point ⟶ Interval :=
  (simplicialJoinStdIso 1 0).hom ≫ stdSimplex.σ (1 : Fin 2)

theorem relativeColimit_intervalCone :
    IsRelativeColimitDiagram (terminal.from Interval) c ∧
      simplicialJoinInl Interval Point ≫ c = 𝟙 Interval := by
  let : Interval.Quasicategory := quasicategory_stdSimplex 1
  let : (⊤_ SSet.{1}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 (⊤_ SSet.{1})) terminalIsTerminal).2
      ⟨innerFibrations.id_mem _⟩
  let : InnerFibration (terminal.from Interval) :=
    (quasicategory_iff_of_isTerminal (terminal.from Interval) terminalIsTerminal).1 inferInstance
  have hk : LeanFormalizations.Quasicategories.rightAnodyneExtensions k :=
    LeanFormalizations.Quasicategories.rightAnodyneExtensions_terminalEndpoint
  have hcollapses : stdSimplex.δ.{1} (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
      (SSet.const (stdSimplex.obj₀Equiv.symm 1) : Interval ⟶ Interval) := by
    have he : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
        stdSimplex.σ (0 : Fin 1) ≫ k := by
      change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
      rw [← Functor.map_comp, ← Functor.map_comp]
      congr 1
      ext i
      fin_cases i <;> rfl
    rw [he, show k = SSet.const (stdSimplex.obj₀Equiv.symm 1) from stdSimplex.δ_zero_eq_const,
      SSet.comp_const]
  have hrestrict : simplicialJoinBifunctor.map (k ×ₘ 𝟙 Point) ≫ c =
      SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
    have h := simplicialJoinStdIso_naturality.{1} (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌)
    rw [stdSimplex.{1}.map_id ⦋0⦌] at h
    have hface : AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌) =
        SimplexCategory.δ (0 : Fin 3) := by
      ext i
      fin_cases i <;> rfl
    rw [hface] at h
    have h' : simplicialJoinBifunctor.map (k ×ₘ 𝟙 Point) ≫ (simplicialJoinStdIso 1 0).hom =
        (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.δ (0 : Fin 3) := h
    rw [c, ← Category.assoc, h', Category.assoc, hcollapses, SSet.comp_const]
  constructor
  · apply isRelativeColimitDiagram_of_rightAnodyne_restrict k hk
    change IsRelativeColimitDiagram _ (simplicialJoinBifunctor.map (k ×ₘ 𝟙 Point) ≫ c)
    rw [hrestrict]
    exact isRelativeColimitDiagram_constantPoint _ _
  · have hleft : simplicialJoinInl Interval Point ≫ (simplicialJoinStdIso 1 0).hom =
        stdSimplex.δ (2 : Fin 3) := by
      rw [simplicialJoinStdIso_inl]
      congr 1
      ext i
      fin_cases i <;> rfl
    rw [c, ← Category.assoc, hleft]
    change stdSimplex.map _ ≫ stdSimplex.map _ = _
    rw [← Functor.map_comp, ← stdSimplex.{1}.map_id ⦋1⦌]
    congr 1
    ext i
    fin_cases i <;> rfl

end

end HigherToposTheory.PointwiseKanExtension.Examples
