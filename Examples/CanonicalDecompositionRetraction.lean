module

import HigherToposTheory.Chapter4.CanonicalDecompositionRetraction

open CategoryTheory Opposite SimplexCategory HigherToposTheory
open HigherToposTheory.DiagramDecompositionRetraction.Assembly (kfEvaluation)
open scoped Simplicial

universe u

namespace HigherToposTheory.DiagramDecomposition.Tests

noncomputable section

private abbrev triangle := (Δ[2] : SSet.{u})

private def face : ⦋1⦌ ⟶ ⦋2⦌ := δ 0

private def prefixVertex : ⦋0⦌ ⟶ ⦋1⦌ := δ 1

private def faceObj : CategoryOfSimplices triangle.{u} :=
  CategoryOfSimplices.mk (SSet.stdSimplex.map face)

private def triangleObj : CategoryOfSimplices triangle.{u} :=
  CategoryOfSimplices.mk (𝟙 triangle.{u})

private def faceHom : faceObj.{u} ⟶ triangleObj.{u} :=
  CategoryOfSimplices.homMk (SSet.stdSimplex.map face) (Category.comp_id _)

private def faceChain : ComposableArrows (CategoryOfSimplices triangle.{u}) 1 :=
  ComposableArrows.mk₁ faceHom

private def mixed : MixedData (simplexDiagram triangle.{u}) 0 1 :=
  ⟨faceChain, SSet.stdSimplex.objEquiv.symm prefixVertex⟩

private def mixedTriangle : (decompositionSSet (simplexDiagram triangle.{u})) _⦋2⦌ :=
  ⟨.mixed 0 1, rfl, mixed⟩

/-- The prefix lift selects vertex 0 of the face 12. The nonidentity suffix
arrow carries it to vertex 1 of the triangle. The two suffix maxima are
both vertex 2. -/
example : ∀ i : Fin 3,
    (simplexDecompositionRetraction triangle.{u}).app (op ⦋2⦌) mixedTriangle i =
      Fin.succ (if i = 0 then 0 else 1) := by
  rw [simplexDecompositionRetraction]
  change ∀ i : Fin 3, (kfEvaluation triangle.{u}).app (op ⦋2⦌)
    ((canonicalDecompositionIso triangle.{u}).hom.app (op ⦋2⦌)
      ⟨.mixed 0 1, rfl, mixed⟩) i = _
  rw [canonicalDecompositionIso_hom_mixed, canonicalMixedEquiv_apply]
  intro i
  fin_cases i <;> rfl

/-- The proper face 12 passes unchanged through the prefix inclusion and
retraction. -/
example :
    (simplexDecompositionRetraction triangle.{u}).app (op ⦋1⦌)
      ((prefixInclusion (simplexDiagram triangle.{u})).app (op ⦋1⦌)
        (SSet.stdSimplex.objEquiv.symm face)) = SSet.stdSimplex.objEquiv.symm face := by
  change ((prefixInclusion (simplexDiagram triangle.{u}) ≫
    simplexDecompositionRetraction triangle.{u}).app (op ⦋1⦌)) _ = _
  rw [prefixInclusion_simplexDecompositionRetraction]
  rfl

/-- The same changing chain, now with an empty prefix, gives the edge
constant at vertex 2 under the literal suffix inclusion. -/
example :
    (simplexDecompositionRetraction triangle.{u}).app (op ⦋1⦌)
      ((nerveInclusion (simplexDiagram triangle.{u})).app (op ⦋1⦌) faceChain) =
        SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋2⦌ 2) := by
  change ((nerveInclusion (simplexDiagram triangle.{u}) ≫
    simplexDecompositionRetraction triangle.{u}).app (op ⦋1⦌)) _ = _
  rw [nerveInclusion_simplexDecompositionRetraction, categoryOfSimplicesLastVertex_app]
  let g : ⦋1⦌ ⟶ ⦋2⦌ := mkHom (CategoryOfSimplices.chainLastVertices faceChain)
  change SSet.yonedaEquiv (SSet.stdSimplex.map g ≫ 𝟙 triangle.{u}) = _
  rw [Category.comp_id, SSet.yonedaEquiv_map]
  apply congrArg ((SSet.stdSimplex.objEquiv (m := op ⦋1⦌) (n := ⦋2⦌)).symm)
  apply SimplexCategory.Hom.ext
  ext i
  fin_cases i <;> rfl

end

end HigherToposTheory.DiagramDecomposition.Tests
