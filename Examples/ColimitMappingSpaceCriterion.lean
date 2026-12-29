module

import HigherToposTheory.Chapter4.ColimitMappingSpaceCriterion
import HigherToposTheory.Chapter4.InfinityColimitComparison
import LeanFormalizations.Quasicategories.FilteredDiagrams
import all LeanFormalizations.Quasicategories.JoinExtensions

/-!
The two cones on the empty diagram in the interval have distinct apexes. The
cone at vertex zero passes the mapping-space criterion. The cone at vertex one
does not. For the identity edge as a cone on a one-point diagram, the
comparison already fails at vertex zero.
-/

open CategoryTheory Limits Opposite HigherToposTheory SSet
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse)
open scoped Simplicial

namespace ColimitMappingSpaceCriterionExamples

noncomputable section

private abbrev Interval : SSet.{1} := Δ[1]
private abbrev EmptyShape : SSet.{1} := ⊥_ SSet.{1}
private abbrev vertex (i : Fin 2) : Interval _⦋0⦌ := stdSimplex.obj₀Equiv.symm i

local instance : Interval.Quasicategory :=
  (LeanFormalizations.Quasicategories.isKappaFiltered_stdSimplexOne
    Cardinal.isRegular_aleph0.{2}).quasicategory

private def emptyCone (i : Fin 2) : simplicialJoin EmptyShape (Δ[0] : SSet.{1}) ⟶ Interval :=
  (simplicialJoinLeftUnitIso (E := EmptyShape) initialIsInitial Δ[0]).inv ≫ SSet.const (vertex i)

private theorem apex (i : Fin 2) : colimitConeApex (emptyCone i) = vertex i := by
  change SSet.yonedaEquiv (simplicialJoinInr EmptyShape Δ[0] ≫
    (simplicialJoinLeftUnitIso (E := EmptyShape) initialIsInitial Δ[0]).inv ≫ SSet.const (vertex i)) = vertex i
  rw [← simplicialJoinLeftUnitIso_hom (E := EmptyShape) initialIsInitial, Iso.hom_inv_id_assoc, SSet.yonedaEquiv_const]

private theorem isColimit_emptyCone_iff (i : Fin 2) :
    IsColimitDiagram (emptyCone i) ↔ SimplicialMap.IsHInitial (vertex i) := by
  let q := emptyCone i
  let p := colimitConeDiagram q
  let π := simplicialUndercategoryProjection p
  let : IsIso π := isIso_simplicialUndercategoryProjection_of_isInitial (K := EmptyShape) initialIsInitial p
  have hq : π.app (op ⦋0⦌) (colimitConeVertex q) = vertex i := by
    rw [colimitConeVertex, simplicialUndercategoryVertexEquiv_symm_apply, ← SSet.yonedaEquiv_comp,
      simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply]
    exact apex i
  change IsInfinityColimit p (colimitConeVertex q) ↔ _
  rw [isInfinityColimit_iff_isHInitial]
  have h := (SimplicialMap.isHInitial_iff_of_iso (asIso π) (colimitConeVertex q)).symm
  change SimplicialMap.IsHInitial (colimitConeVertex q) ↔
    SimplicialMap.IsHInitial (π.app (op ⦋0⦌) (colimitConeVertex q)) at h
  rwa [hq] at h

example (y : Interval _⦋0⦌) :
    HasSimplicialHomotopyInverse (colimitMappingSpaceComposition (emptyCone 0) y) :=
  (isColimitDiagram_iff_hasSimplicialHomotopyInverse_colimitMappingSpaceComposition _).1
    ((isColimit_emptyCone_iff 0).2 isHInitial_stdSimplex_zero) y

example : ¬ ∀ y : Interval _⦋0⦌,
    HasSimplicialHomotopyInverse (colimitMappingSpaceComposition (emptyCone 1) y) :=
  fun h ↦ not_isHInitial_stdSimplex_one ((isColimit_emptyCone_iff 1).1
    ((isColimitDiagram_iff_hasSimplicialHomotopyInverse_colimitMappingSpaceComposition _).2 h))

private abbrev Point : SSet.{1} := Δ[0]
private def edgeCone : simplicialJoin Point Point ⟶ Interval := (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{1} 0 0).hom

private theorem edgeConeSource : colimitConeDiagram edgeCone = SSet.const (vertex 0) := by
  calc
    colimitConeDiagram edgeCone = SSet.stdSimplex.δ (1 : Fin 2) :=
      LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inl
    _ = _ := SSet.stdSimplex.δ_one_eq_const

private theorem edgeConeApex : colimitConeApex edgeCone = vertex 1 := by
  have h : simplicialJoinInr Point Point ≫ edgeCone = SSet.const (vertex 1) :=
    LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inr.trans
      SSet.stdSimplex.δ_zero_eq_const
  rw [colimitConeApex, h, SSet.yonedaEquiv_const]

/-- A map from the point at vertex zero to the constant diagram at zero
exists. A map from the specified apex at one to zero would reverse the edge. -/
example : ¬ HasSimplicialHomotopyInverse (colimitMappingSpaceComposition edgeCone (vertex 0)) := by
  rintro ⟨g, _, _⟩
  let z := SSet.functionSpaceVertexEquiv Point Interval (SSet.const (vertex 0))
  have d : Point ⟶ diagramMappingSpaceToConstant (colimitConeDiagram edgeCone) (vertex 0) := by
    rw [edgeConeSource]
    exact (LeanFormalizations.Quasicategories.cylinderMappingFiberHomEquiv z z).symm
      ⟨SSet.const z, SSet.comp_const _ _, SSet.comp_const _ _⟩
  have f := d ≫ g
  change Point ⟶ LeanFormalizations.Quasicategories.leftMappingSpace (colimitConeApex edgeCone)
    (vertex 0) at f
  rw [edgeConeApex] at f
  let e := LeanFormalizations.Quasicategories.leftMappingSpaceHomEquiv Point (vertex 1) (vertex 0) f
  let I := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{1} 0 0
  apply LeanFormalizations.Quasicategories.not_reversesWalkingArrow (I.inv ≫ e.val)
  · have hi : SSet.stdSimplex.δ (1 : Fin 2) ≫ I.inv = LeanFormalizations.Quasicategories.simplicialJoinInl Point Point := by
      rw [Iso.comp_inv_eq]
      exact LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inl.symm
    rw [← Category.assoc, hi, e.property.1, SSet.stdSimplex.δ_zero_eq_const]
  · have hi : SSet.stdSimplex.δ (0 : Fin 2) ≫ I.inv = LeanFormalizations.Quasicategories.simplicialJoinInr Point Point := by
      rw [Iso.comp_inv_eq]
      exact LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inr.symm
    rw [← Category.assoc, hi, e.property.2, SSet.stdSimplex.δ_one_eq_const]

end

end ColimitMappingSpaceCriterionExamples
