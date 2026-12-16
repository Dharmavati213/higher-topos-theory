import HigherToposTheory

/-!
Root-import regressions for the fat undercategory and HTT Proposition 4.2.1.6 (hub issue
#2021). Run with `lake env lean -DwarningAsError=true tests/FatUndercategory.lean` after
building the Book.

* The vertex case agrees with the shared library. For a vertex of a quasicategory, Keima
  Akasaka's shared theorem that the target projection of the arrows with that source is a left
  fibration follows from Proposition 4.2.1.6, through `fatUndercategoryPointIso` and the
  compatibility of the projections.
* Over a quasicategory, the fibers of `C^{p/} ⟶ C` over a vertex are Kan complexes.
* Proposition 4.2.1.6 needs no ∞-category hypothesis: the identity of any simplicial set is a
  categorical fibration.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (fixedSourceArrowsTarget leftFibrations)
open scoped Simplicial

universe u

namespace FatUndercategoryTests

-- The vertex case recovers the shared left fibration of arrows with a fixed source
-- (`LeanFormalizations.Quasicategories.leftFibrations_fixedSourceArrowsTarget`) from
-- Proposition 4.2.1.6.
example {C : SSet.{u}} [C.Quasicategory] (p : (Δ[0] : SSet.{u}) ⟶ C) :
    leftFibrations (fixedSourceArrowsTarget (yonedaEquiv p)) := by
  have h := (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_fatUndercategoryProjection p)
  rw [← fatUndercategoryPointIso_hom_target] at h
  have he : fixedSourceArrowsTarget (yonedaEquiv p) = (fatUndercategoryPointIso p).inv ≫
      (fatUndercategoryPointIso p).hom ≫ fixedSourceArrowsTarget (yonedaEquiv p) := by
    rw [Iso.inv_hom_id_assoc]
  rw [he]
  exact MorphismProperty.comp_mem _ _ _ (MorphismProperty.of_isIso _ _) h

-- Over a quasicategory, the fiber of `C^{p/} ⟶ C` over a vertex is a Kan complex.
example {K C : SSet.{u}} [C.Quasicategory] (p : K ⟶ C) (c : (Δ[0] : SSet.{u}) ⟶ C) :
    (pullback (fatUndercategoryProjection p) c).KanComplex :=
  have : (Δ[0] : SSet.{u}).KanComplex :=
    LeanFormalizations.Quasicategories.kanComplex_standardPoint
  LeanFormalizations.Quasicategories.kanComplex_pullback_of_leftFibrations _
    ((isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_fatUndercategoryProjection p)) c

-- Proposition 4.2.1.6 needs no ∞-category hypothesis: the identity of `∂Δ²` is a categorical
-- fibration, so restriction along `∂Δ¹ ⊆ Δ¹` gives a left fibration.
example (p : (Δ[1] : SSet.{u}) ⟶ ∂Δ[2]) :
    IsLeftFibration (fatUndercategoryRelativeComparison (boundary.{u} 1).ι p (𝟙 _)) :=
  isLeftFibration_fatUndercategoryRelativeComparison _ p _ (categoricalFibrations.id_mem _)

end FatUndercategoryTests
