module

import HigherToposTheory.Chapter3.CartesianInverseSimplexTests
import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure

open CategoryTheory Limits MonoidalCategory SSet
open CartesianMonoidalCategory (fst lift)
open HigherToposTheory LeanFormalizations.Quasicategories
open scoped Simplicial

namespace CartesianInverseSimplexTestExamples

private abbrev base := (Δ[2] : SSet.{0})
private abbrev point := (Δ[0] : SSet.{0})
private abbrev edge := (Δ[1] : SSet.{0})

private noncomputable def projectionIso : base ⊗ point ≅ base where
  hom := fst _ _
  inv := lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _)
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  inv_hom_id := CartesianMonoidalCategory.lift_fst _ _

private noncomputable abbrev f := projectionIso.hom
private abbrev q := 𝟙 base
private noncomputable abbrev p := f ≫ q

private abbrev Data (U : Over base) := SliceLeftInverseCylinder (q := q) f rfl
  (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) U

private noncomputable def dataOn (U : Over base) : Data U where
  inverse := pullback.snd U.hom q ≫ projectionIso.inv
  cylinder := fst _ _ ≫ pullback.snd U.hom p
  inverse_over := by
    change (pullback.snd U.hom q ≫ projectionIso.inv) ≫ projectionIso.hom ≫ q = _
    rw [Category.assoc, Iso.inv_hom_id_assoc]
  cylinder_over := Category.assoc _ _ _
  start := by
    change SSet.ι₀ ≫ fst _ _ ≫ pullback.snd U.hom p =
      (simplicialPullbackComparisonNatTrans (p := p) f rfl).app U ≫
        pullback.snd U.hom q ≫ projectionIso.inv
    rw [SSet.ι₀_fst_assoc, ← Category.assoc, simplicialPullbackComparisonNatTrans_app_snd,
      Category.assoc]
    change _ = pullback.snd U.hom p ≫ projectionIso.hom ≫ projectionIso.inv
    rw [Iso.hom_inv_id, Category.comp_id]
  finish := SSet.ι₁_fst_assoc _ _

private theorem strictFibers (z : base _⦋0⦌) :
    SimplicialMap.IsCategoricalEquivalence
      (baseChangeMap (r := f) (q := q) rfl (SSet.const z : point ⟶ base)) := by
  have := (isPullback_baseChangeMap (r := f) (q := q) rfl (SSet.const z : point ⟶ base)).isIso_snd_of_isIso
  exact SimplicialMap.IsCategoricalEquivalence.of_isIso _

private theorem extend {n : ℕ} (s : (Δ[n] : SSet.{0}) ⟶ base) :
    let k : Over.mk ((∂Δ[n]).ι ≫ s) ⟶ Over.mk s := Over.homMk (∂Δ[n]).ι rfl
    ∃ d : Data (Over.mk s),
      ((Over.pullback q).map k).left ≫ d.inverse =
        pullback.snd ((∂Δ[n]).ι ≫ s) q ≫ projectionIso.inv ∧
      (((Over.pullback p).map k).left ▷ edge) ≫ d.cylinder =
        fst _ _ ≫ pullback.snd ((∂Δ[n]).ι ≫ s) p := by
  obtain ⟨d, hr, hH, _⟩ := exists_sliceLeftInverseCylinder_extension_of_vertexFibers
    (f := f) (q := q) (isCartesianFibration_of_isIso p) (isCartesianFibration_of_isIso q)
    (fun e _ ↦ isCartesianEdge_of_isIso q (e ≫ f)) strictFibers s (dataOn (Over.mk ((∂Δ[n]).ι ≫ s)))
    (fun _ ↦ isCartesianEdge_of_isIso p _)
  exact ⟨d, hr, hH⟩

private abbrev face : edge ⟶ base := stdSimplex.δ (2 : Fin 3)

-- A proper edge of the triangle has an extension with the original two maps
-- on the pulled-back boundary.
example :
    let k : Over.mk ((∂Δ[1]).ι ≫ face) ⟶ Over.mk face := Over.homMk (∂Δ[1]).ι rfl
    ∃ d : Data (Over.mk face),
      ((Over.pullback q).map k).left ≫ d.inverse =
        pullback.snd ((∂Δ[1]).ι ≫ face) q ≫ projectionIso.inv ∧
      (((Over.pullback p).map k).left ▷ edge) ≫ d.cylinder =
        fst _ _ ≫ pullback.snd ((∂Δ[1]).ι ≫ face) p :=
  extend face

-- The degree-zero case exercises extension from the empty boundary at a vertex
-- of the same nonterminal base.
example : Nonempty (Data (Over.mk (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 3)) :
    point ⟶ base))) := by
  obtain ⟨d, _, _⟩ := extend (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 3)) : point ⟶ base)
  exact ⟨d⟩

end CartesianInverseSimplexTestExamples
