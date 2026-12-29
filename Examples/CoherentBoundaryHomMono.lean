module

import HigherToposTheory.Chapter4.NecklaceNormalForm

open CategoryTheory Opposite SSet HigherToposTheory LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison
open scoped Simplicial

namespace CoherentBoundaryHomMonoExamples

noncomputable section

private abbrev edge := NecklaceShape.bead.{0} 1 (by decide)
private abbrev triangleBoundary := (∂Δ[2] : SSet.{0})
private abbrev boundaryInclusion : triangleBoundary ⟶ Δ[2] := (boundary 2).ι

private def mapEdge : (necklaceShape edge).toSSet ⟶ triangleBoundary :=
  (necklaceInclusion edge).hom ≫ boundary.ι (1 : Fin 3)

private def x : triangleBoundary _⦋0⦌ := mapEdge.app _ (necklaceShape edge).src
private def y : triangleBoundary _⦋0⦌ := mapEdge.app _ (necklaceShape edge).tgt

private theorem distinctEndpoints : x ≠ y := by
  intro h
  have hδ : Mono (boundary.ι.{0} (1 : Fin 3)) := mono_of_mono _ boundaryInclusion
  have hx : x = (boundary.ι.{0} (1 : Fin 3)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) :=
    congrArg ((boundary.ι.{0} (1 : Fin 3)).app (op ⦋0⦌)) (ι_app_necklaceShape_src edge)
  have hy : y = (boundary.ι.{0} (1 : Fin 3)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (Fin.last 1)) :=
    congrArg ((boundary.ι.{0} (1 : Fin 3)).app (op ⦋0⦌)) (ι_app_necklaceShape_tgt edge)
  have eq :
      (boundary.ι.{0} (1 : Fin 3)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      (boundary.ι.{0} (1 : Fin 3)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (Fin.last 1)) :=
    hx.symm.trans (h.trans hy)
  exact (by decide : (0 : Fin 2) ≠ Fin.last 1)
    (stdSimplex.obj₀Equiv.symm.injective (injective_of_mono _ eq))

private def edgeFlag :
    (realizedHom coherentRealization coherentRealizationObjectsIso
      (necklaceShape edge).src (necklaceShape edge).tgt) _⦋1⦌ :=
  (necklaceJointSetsIso edge).inv.app _
    (ComposableArrows.mk₁ (𝟙 (⊥ : JointSets edge)))

private def boundaryFlag :
    (realizedHom coherentRealization coherentRealizationObjectsIso x y) _⦋1⦌ :=
  (realizedHomMap coherentRealization coherentRealizationObjectsIso mapEdge rfl rfl).app _ edgeFlag

-- The face joining 0 to 2 supplies an actual Hom 1-simplex in the boundary.
-- Its image in the triangle determines it uniquely among the Hom 1-simplices
-- with the same distinct endpoints.
example :
    x ≠ y ∧
    ∃! z : (realizedHom coherentRealization coherentRealizationObjectsIso x y) _⦋1⦌,
      (realizedHomMap coherentRealization coherentRealizationObjectsIso boundaryInclusion
        (x := x) (y := y) rfl rfl).app _ z =
      (realizedHomMap coherentRealization coherentRealizationObjectsIso boundaryInclusion
        (x := x) (y := y) rfl rfl).app _ boundaryFlag := by
  have := mono_realizedHomMap_of_mono boundaryInclusion x y
  exact ⟨distinctEndpoints, boundaryFlag, rfl, fun z hz ↦ injective_of_mono _ hz⟩

end

end CoherentBoundaryHomMonoExamples
