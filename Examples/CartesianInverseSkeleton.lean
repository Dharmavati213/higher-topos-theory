module

import HigherToposTheory.Chapter3.CartesianInverseSkeleton
import HigherToposTheory.Chapter2.CartesianFibrations

open CategoryTheory Limits MonoidalCategory SSet
open CartesianMonoidalCategory (fst lift)
open HigherToposTheory LeanFormalizations.Quasicategories
open scoped Simplicial

namespace CartesianInverseSkeletonExamples

private abbrev interval := (Δ[1] : SSet.{0})
private abbrev vertex := (Δ[0] : SSet.{0})
private abbrev firstEndpoint : interval _⦋0⦌ := stdSimplex.obj₀Equiv.symm (0 : Fin 2)
private abbrev lastEndpoint : interval _⦋0⦌ := stdSimplex.obj₀Equiv.symm (1 : Fin 2)
private abbrev p := 𝟙 interval
private theorem comm : p ≫ p = p := Category.id_comp _
private abbrev Data (T : Over interval) :=
  CartesianLeftInverseCylinder p comm firstEndpoint lastEndpoint (𝟙 interval) T

private noncomputable def identityData (T : Over interval) : Data T where
  val :=
    { inverse := pullback.snd T.hom p
      cylinder := fst _ _ ≫ pullback.snd T.hom p
      inverse_over := rfl
      cylinder_over := Category.assoc _ _ _
      start := by
        rw [CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp,
          simplicialPullbackComparisonNatTrans_app_snd, Category.comp_id]
      finish := by rw [CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp] }
  property _ := isCartesianEdge_of_isIso p _

private theorem identityData_unique {T : Over interval} (d : Data T) : d = identityData T := by
  apply Subtype.ext
  apply SliceLeftInverseCylinder.ext
  · change d.val.inverse = pullback.snd T.hom p
    simpa only [p, Category.comp_id] using d.val.inverse_over
  · change d.val.cylinder = fst _ _ ≫ pullback.snd T.hom p
    simpa only [p, Category.comp_id] using d.val.cylinder_over

private abbrev firstVertex : vertex ⟶ interval := stdSimplex.δ (1 : Fin 2)
private abbrev vertexIn : Over.mk firstVertex ⟶ Over.mk p :=
  Over.homMk firstVertex (Category.comp_id _)

-- Assemble inverse data over the interval and compare both maps of its actual
-- restriction to the first vertex with the prescribed projection maps there.
example : ∃ d : Data (Over.mk p),
    (d.restrict vertexIn).val.inverse = pullback.snd firstVertex p ∧
    (d.restrict vertexIn).val.cylinder = fst _ _ ≫ pullback.snd firstVertex p := by
  obtain ⟨d⟩ := CartesianLeftInverseCylinder.nonempty_of_boundaryExtensions
    (f := p) (hf := comm) (a := firstEndpoint) (b := lastEndpoint) (e := 𝟙 interval)
    (fun _ s prescribed ↦ ⟨identityData (Over.mk s),
      (identityData_unique _).trans (identityData_unique prescribed).symm⟩)
    (Over.mk p)
  refine ⟨d, ?_⟩
  rw [identityData_unique (d.restrict vertexIn)]
  exact ⟨rfl, rfl⟩

end CartesianInverseSkeletonExamples
