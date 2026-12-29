module

import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter3.CartesianInnerAnodyneBaseChange

open CategoryTheory CartesianMonoidalCategory HigherToposTheory Limits MonoidalCategory Opposite SSet
open scoped Simplicial

noncomputable section

private abbrev I : SSet.{0} := Δ[1]
private abbrev B : SSet.{0} := Λ[2, 1]

private def productProjection (Z : SSet.{0}) : I ⊗ Z ⟶ Z := snd I Z

private theorem productProjection_cartesian (Z : SSet.{0}) :
    IsCartesianFibration (productProjection Z) := by
  let : I.Quasicategory := quasicategory_stdSimplex 1
  exact isCartesianFibration_of_isPullback
    (IsPullback.of_is_product' (tensorProductIsBinaryProduct I Z) stdSimplex.isTerminalObj₀)
    (MarkedSSet.isCartesianFibration_toPoint I)

private def firstEdge : I ⟶ B :=
  Subcomplex.lift (stdSimplex.δ (2 : Fin 3))
    (by simpa only [stdSimplex.range_δ] using face_le_horn (2 : Fin 3) 1 (by decide))

private def degenerateTriangle : (Δ[2] : SSet.{0}) ⟶ B :=
  stdSimplex.σ (0 : Fin 2) ≫ firstEdge

private def triangleVertex (i : Fin 3) : (Δ[0] : SSet.{0}) ⟶ Δ[2] :=
  SSet.const (stdSimplex.obj₀Equiv.symm i)

private theorem degenerateTriangle_endpoints_ne :
    triangleVertex 0 ≫ degenerateTriangle ≠
    triangleVertex 2 ≫ degenerateTriangle := by
  intro h
  have h' := congrArg (fun f : (Δ[0] : SSet.{0}) ⟶ B ↦ SSet.yonedaEquiv (f ≫ (horn 2 1).ι)) h
  change (stdSimplex.obj₀Equiv.symm (0 : Fin 3) : (Δ[2] : SSet.{0}) _⦋0⦌) =
    stdSimplex.obj₀Equiv.symm 1 at h'
  exact (by decide : (0 : Fin 3) ≠ 1) (stdSimplex.obj₀Equiv.symm.injective h')

-- This is a nonconstant attaching simplex over a base that is itself an inner horn.
example :
    let j := (horn.{0} 2 1).ι
    let f : Over.mk (j ≫ degenerateTriangle) ⟶ Over.mk degenerateTriangle := Over.homMk j
    ¬ B.Quasicategory ∧
      (triangleVertex 0 ≫ degenerateTriangle ≠
        triangleVertex 2 ≫ degenerateTriangle) ∧
      categoricalEquivalences ((Over.pullback (productProjection B)).map f).left := by
  dsimp only
  exact ⟨not_quasicategory_horn_two_one, degenerateTriangle_endpoints_ne,
    categoricalEquivalences_cartesianSlicePullback_of_innerAnodyne (productProjection_cartesian B)
      _ (innerAnodyneExtensions.horn_ι (by decide) (by decide))⟩

-- The original pullback projection for the product over the full triangle is a
-- categorical equivalence even though its source projects onto a non-fibrant horn.
example :
    let j := (horn.{0} 2 1).ι
    ¬ B.Quasicategory ∧
      SimplicialMap.IsCategoricalEquivalence (pullback.fst (productProjection Δ[2]) j) := by
  dsimp only
  exact ⟨not_quasicategory_horn_two_one,
    isCategoricalEquivalence_pullback_fst_of_isCartesianFibration_of_innerAnodyne
      (productProjection_cartesian _) (innerAnodyneExtensions.horn_ι (by decide) (by decide))⟩

end
