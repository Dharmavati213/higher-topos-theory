module

import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter5.DiagramSliceConeFiberComparison

open CategoryTheory Limits MonoidalCategory Opposite SSet HigherToposTheory
open HigherToposTheory.DiagramSliceAdjunction
open LeanFormalizations.Quasicategories (simplicialHomotopyOfCylinder vertexFiberMap)
open LeanFormalizations.Quasicategories.KanHomotopyCategory (classOf)
open scoped Simplicial

namespace Examples.DiagramSliceConeFibers

noncomputable section

private abbrev P : SSet.{0} := Δ[0]
private abbrev I : SSet.{0} := Δ[1]
private abbrev point (i : Fin 2) : I _⦋0⦌ := stdSimplex.obj₀Equiv.symm i
private abbrev endpoint (i : Fin 2) : P ⟶ I := SSet.const (point i)

private instance : I.Quasicategory := quasicategory_stdSimplex 1

private def cylinder : SSet.Homotopy (endpoint 0 ≫ 𝟙 I) (endpoint 1) :=
  simplicialHomotopyOfCylinder (CartesianMonoidalCategory.snd P I)
    ((SSet.ι₀_snd P).trans (Category.comp_id _).symm) (SSet.ι₁_snd P)

/-- The actual cone map has the stated fixed-apex comparison when the base of
the cone moves from the initial to the final vertex of the walking arrow. -/
theorem cone_fiber_walking_arrow :
    endpoint 0 ≠ endpoint 1 ∧ ∃ t : Postcomposition cylinder,
      vertexFiberMap _ _ (t.coneComparison (𝟙 I)).left (t.coneComparison (𝟙 I)).w (endpoint 0) ≫
        (coneComparisonTargetFiberIso (d := endpoint 1) (𝟙 I) (point 0)).hom =
      overcategoryApexFiberChange (endpoint 0) (point 0) (𝟙 P) (𝟙 I) (Category.id_comp _) ≫
        vertexFiberMap _ _ t.functor t.functor_projection (endpoint 0) := by
  obtain ⟨t⟩ := exists_postcomposition cylinder
  refine ⟨?_, t, t.coneComparison_fiber (𝟙 I) (point 0)⟩
  intro h
  exact (by decide : (0 : Fin 2) ≠ 1) (stdSimplex.obj₀Equiv.symm.injective (by
    simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv h))

/-- The source restriction for the walking-arrow cylinder is already invertible
on the Kan homotopy type of the cones with apex at the initial vertex. -/
theorem isIso_walking_arrow_source_restriction :
    IsIso (classOf (X := kanOvercategoryApexFiber cylinder.h (point 0))
      (Y := kanOvercategoryApexFiber (endpoint 0 ≫ 𝟙 I) (point 0))
      (simplicialOvercategoryFiberRestrict SSet.ι₀ cylinder.h₀ (endpoint 0))) := by
  obtain ⟨t⟩ := exists_postcomposition cylinder
  exact (t.fixedApex_cylinderSpan (point 0)).choose

end

end Examples.DiagramSliceConeFibers
