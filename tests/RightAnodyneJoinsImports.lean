module

import HigherToposTheory.Chapter4.RightAnodyneJoins
import LeanFormalizations.CompleteSegalSpaces.OrdinalGroupoidHorns

/-!
Narrow-import regressions for HTT Lemmas 4.2.3.5 and 4.2.3.6 with an anodyne hypothesis (hub
issue #2052). Run with `lake env lean -DwarningAsError=true tests/RightAnodyneJoinsImports.lean`
after building the Book.

The module supplies the five results used below together with the Book join, the relative
undercategory comparison and the right anodyne and weak contractibility predicates. The shared
`OrdinalGroupoidHorns` module supplies only the anodyne initial vertex `{0} ⊆ Δ¹`. This file is
itself a module, so it sees only what these modules export.

* Lemma 4.2.3.5 for `∂Δ¹ ⊆ Δ¹` on the left and the anodyne vertex `{0} ⊆ Δ¹` on the right. The
  comparison from the actual pushout is right anodyne.
* The point case of Lemma 4.2.3.6 for `∂Δ¹ ⊆ Δ¹`, that is `∂Δ¹ ⋆ Δ⁰ ⊆ Δ¹ ⋆ Δ⁰`.
* Lemma 4.2.3.6 for `∂Δ¹ ⊆ Δ¹` and `B = Δ¹`, using the same vertex `{0} ⊆ Δ¹`. That vertex
  also shows that `Δ¹` is weakly contractible.
* The relative undercategory comparison along `∂Δ¹ ⊆ Δ¹` over the identity of `Δ¹`.
-/

open CategoryTheory Limits SSet HigherToposTheory HomotopicalAlgebra
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace RightAnodyneJoinsImportTests

noncomputable section

/-- The left factor `∂Δ¹ ⋆ {0} ⟶ Δ¹ ⋆ {0}` of the pushout of Lemma 4.2.3.5. -/
private abbrev pointMap :
    simplicialJoin (∂Δ[1] : SSet.{u}) Δ[0] ⟶ simplicialJoin (Δ[1] : SSet.{u}) Δ[0] :=
  simplicialJoinBifunctor.map ((boundary.{u} 1).ι ×ₘ 𝟙 _)

/-- The right factor `∂Δ¹ ⋆ {0} ⟶ ∂Δ¹ ⋆ Δ¹` of the pushout of Lemma 4.2.3.5. -/
private abbrev vertexMap :
    simplicialJoin (∂Δ[1] : SSet.{u}) Δ[0] ⟶ simplicialJoin (∂Δ[1] : SSet.{u}) Δ[1] :=
  simplicialJoinBifunctor.map (𝟙 _ ×ₘ stdSimplex.{u}.δ (1 : Fin 2))

private theorem comm : pointMap.{u} ≫ simplicialJoinBifunctor.map (𝟙 _ ×ₘ stdSimplex.δ 1) =
    vertexMap ≫ simplicialJoinBifunctor.map ((boundary 1).ι ×ₘ 𝟙 _) := by
  simp only [pointMap, vertexMap, ← Functor.map_comp, prod_comp, Category.id_comp,
    Category.comp_id]

-- Lemma 4.2.3.5: `(Δ¹ ⋆ {0}) ⊔_{∂Δ¹ ⋆ {0}} (∂Δ¹ ⋆ Δ¹) ⟶ Δ¹ ⋆ Δ¹` is right anodyne.
example : IsRightAnodyne (pushout.desc _ _ comm.{u}) :=
  isRightAnodyne_of_isPushout_join_anodyne (boundary.{u} 1).ι _
    LeanFormalizations.CompleteSegalSpaces.anodyneExtensions_initialVertexStdSimplexOne
    (IsPushout.of_hasPushout _ _) (pushout.inl_desc _ _ comm.{u}) (pushout.inr_desc _ _ comm.{u})

-- The point case of Lemma 4.2.3.6: `∂Δ¹ ⋆ Δ⁰ ⊆ Δ¹ ⋆ Δ⁰` is right anodyne.
example : IsRightAnodyne pointMap.{u} :=
  isRightAnodyne_simplicialJoin_map_point _

-- Lemma 4.2.3.6 for `B = Δ¹` through the initial vertex: `∂Δ¹ ⋆ Δ¹ ⊆ Δ¹ ⋆ Δ¹`.
example : IsRightAnodyne
    (simplicialJoinBifunctor.map ((boundary.{u} 1).ι ×ₘ 𝟙 (Δ[1] : SSet.{u}))) :=
  isRightAnodyne_simplicialJoin_map_of_anodyne_vertex _ (stdSimplex.δ 1)
    LeanFormalizations.CompleteSegalSpaces.anodyneExtensions_initialVertexStdSimplexOne

-- The same vertex shows that `Δ¹` meets HTT's hypothesis: it is weakly contractible.
example : IsWeaklyContractible (Δ[1] : SSet.{u}) :=
  isWeaklyContractible_of_anodyne_vertex (stdSimplex.δ 1)
    LeanFormalizations.CompleteSegalSpaces.anodyneExtensions_initialVertexStdSimplexOne

-- The relative undercategory comparison along `∂Δ¹ ⊆ Δ¹` over the identity of `Δ¹`.
example : Fibration
    (simplicialUndercategoryRelativeComparison (boundary.{u} 1).ι (𝟙 Δ[1]) (𝟙 Δ[1])) :=
  fibration_simplicialUndercategoryRelativeComparison_of_isRightFibration _ _ _
    fun _ _ _ ↦ inferInstance

end

/-! Resolve these names explicitly, so that renaming or removing one fails the build. -/
example : List Lean.Name := [
  ``HigherToposTheory.fibration_simplicialUndercategoryRelativeComparison_of_isRightFibration,
  ``HigherToposTheory.isRightAnodyne_of_isPushout_join_anodyne,
  ``HigherToposTheory.isRightAnodyne_simplicialJoin_map_point,
  ``HigherToposTheory.isRightAnodyne_simplicialJoin_map_of_anodyne_vertex,
  ``HigherToposTheory.isWeaklyContractible_of_anodyne_vertex]

end RightAnodyneJoinsImportTests
