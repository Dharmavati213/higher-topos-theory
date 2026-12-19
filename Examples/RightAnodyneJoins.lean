module

import HigherToposTheory.Chapter1.SimplicialLocalizedVertices
import HigherToposTheory.Chapter4.RightAnodyneJoins
import LeanFormalizations.CompleteSegalSpaces.OrdinalGroupoidHorns

/-!
Examples for HTT Lemma 4.2.3.5 and the verified cases of Lemma 4.2.3.6.

* Lemma 4.2.3.5 for `∂Δ¹ ⊆ Δ¹` on the left and the anodyne vertex `{0} ⊆ Δ¹` on the right. The
  comparison from the actual pushout is right anodyne.
* The geometric form of Lemma 4.2.3.5 with the same left factor and the face `Δ¹ ⊆ Δ²` omitting
  the middle vertex. The weak homotopy equivalence is obtained from the realizations of the two
  standard simplices.
* The point case of Lemma 4.2.3.6 for `∂Δ¹ ⊆ Δ¹`, that is `∂Δ¹ ⋆ Δ⁰ ⊆ Δ¹ ⋆ Δ⁰`.
* Lemma 4.2.3.6 for `∂Δ¹ ⊆ Δ¹` and `B = Δ¹`, using the same vertex `{0} ⊆ Δ¹`. That vertex
  also shows that `Δ¹` is weakly contractible.
* The relative undercategory comparison along `∂Δ¹ ⊆ Δ¹` over the identity of `Δ¹`.
-/

open CategoryTheory Limits SSet HigherToposTheory HomotopicalAlgebra
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace RightAnodyneJoinsTests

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

private abbrev skippedEdge : (Δ[1] : SSet.{u}) ⟶ Δ[2] := stdSimplex.δ (1 : Fin 3)

private abbrev boundaryJoinEdge :
    simplicialJoin (∂Δ[1] : SSet.{u}) Δ[1] ⟶ simplicialJoin (Δ[1] : SSet.{u}) Δ[1] :=
  simplicialJoinBifunctor.map ((boundary.{u} 1).ι ×ₘ 𝟙 _)

private abbrev boundaryJoinFace :
    simplicialJoin (∂Δ[1] : SSet.{u}) Δ[1] ⟶ simplicialJoin (∂Δ[1] : SSet.{u}) Δ[2] :=
  simplicialJoinBifunctor.map (𝟙 _ ×ₘ skippedEdge.{u})

private theorem geometricComm :
    boundaryJoinEdge.{u} ≫ simplicialJoinBifunctor.map (𝟙 _ ×ₘ skippedEdge.{u}) =
      boundaryJoinFace ≫ simplicialJoinBifunctor.map ((boundary 1).ι ×ₘ 𝟙 _) := by
  simp only [boundaryJoinEdge, boundaryJoinFace, ← Functor.map_comp, prod_comp,
    Category.id_comp, Category.comp_id]

-- The comparison uses the geometric equivalence of the skipped edge and the triangle.
example : IsRightAnodyne (pushout.desc _ _ geometricComm.{u}) :=
  isRightAnodyne_of_isPushout_join_weakEquivalence (boundary.{u} 1).ι skippedEdge
    (simplicialGeometricWeakEquivalences_stdSimplex skippedEdge) (IsPushout.of_hasPushout _ _)
    (pushout.inl_desc _ _ geometricComm.{u}) (pushout.inr_desc _ _ geometricComm.{u})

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
end RightAnodyneJoinsTests
