import HigherToposTheory

/-!
Root-import regressions for HTT Lemmas 4.2.3.5 and 4.2.3.6 with an anodyne hypothesis (hub
issue #2052). The printed hypotheses, a weak homotopy equivalence and a weakly contractible
simplicial set, wait for hub #2053. Run with
`lake env lean -DwarningAsError=true tests/RightAnodyneJoins.lean` after building the Book.

* Lemma 4.2.3.5 for `∂Δ¹ ⊆ Δ¹` on the left and `{1} ⊆ Δ¹` on the right. The map `{1} ⊆ Δ¹` is
  anodyne because it is right anodyne. The comparison from the actual pushout is right anodyne.
* The point case of Lemma 4.2.3.6 for `∂Δ¹ ⊆ Δ¹`, that is `∂Δ¹ ⋆ Δ⁰ ⊆ Δ¹ ⋆ Δ⁰`.
* Lemma 4.2.3.6 for `∂Δ¹ ⊆ Δ¹` and `B = Δ¹`, using the anodyne vertex `{0} ⊆ Δ¹`.
* The relative undercategory comparison along `∂Δ¹ ⊆ Δ¹` over the identity of `Δ¹`.
-/

open CategoryTheory Limits SSet HigherToposTheory HomotopicalAlgebra
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace RightAnodyneJoinsTests

noncomputable section

private instance (X : SSet.{u}) (f : (Δ[0] : SSet.{u}) ⟶ X) : Mono f :=
  ⟨fun _ _ _ ↦ stdSimplex.isTerminalObj₀.hom_ext _ _⟩

/-- The terminal vertex `{1} ⊆ Δ¹` is anodyne: it is cofinal, hence right anodyne. -/
private theorem anodyne_terminalVertex : SSet.anodyneExtensions (stdSimplex.{u}.δ (0 : Fin 2)) :=
  LeanFormalizations.Quasicategories.rightAnodyneExtensions_le_anodyneExtensions _
    ((isRightAnodyne_iff_rightAnodyneExtensions _).1
      ((isCofinal_iff_isRightAnodyne_of_mono _).1 isCofinal_terminalEndpoint))

/-- The left factor `∂Δ¹ ⋆ {1} ⟶ Δ¹ ⋆ {1}` of the pushout of Lemma 4.2.3.5. -/
private abbrev pointMap :
    simplicialJoin (∂Δ[1] : SSet.{u}) Δ[0] ⟶ simplicialJoin (Δ[1] : SSet.{u}) Δ[0] :=
  simplicialJoinBifunctor.map ((boundary.{u} 1).ι ×ₘ 𝟙 _)

/-- The right factor `∂Δ¹ ⋆ {1} ⟶ ∂Δ¹ ⋆ Δ¹` of the pushout of Lemma 4.2.3.5. -/
private abbrev vertexMap :
    simplicialJoin (∂Δ[1] : SSet.{u}) Δ[0] ⟶ simplicialJoin (∂Δ[1] : SSet.{u}) Δ[1] :=
  simplicialJoinBifunctor.map (𝟙 _ ×ₘ stdSimplex.{u}.δ (0 : Fin 2))

private theorem comm : pointMap.{u} ≫ simplicialJoinBifunctor.map (𝟙 _ ×ₘ stdSimplex.δ 0) =
    vertexMap ≫ simplicialJoinBifunctor.map ((boundary 1).ι ×ₘ 𝟙 _) := by
  simp only [pointMap, vertexMap, ← Functor.map_comp, prod_comp, Category.id_comp,
    Category.comp_id]

-- Lemma 4.2.3.5: `(Δ¹ ⋆ {1}) ⊔_{∂Δ¹ ⋆ {1}} (∂Δ¹ ⋆ Δ¹) ⟶ Δ¹ ⋆ Δ¹` is right anodyne.
example : IsRightAnodyne (pushout.desc _ _ comm.{u}) :=
  isRightAnodyne_of_isPushout_join_anodyne (boundary.{u} 1).ι _ anodyne_terminalVertex
    (IsPushout.of_hasPushout _ _) (pushout.inl_desc _ _ comm.{u}) (pushout.inr_desc _ _ comm.{u})

-- The point case of Lemma 4.2.3.6: `∂Δ¹ ⋆ Δ⁰ ⊆ Δ¹ ⋆ Δ⁰` is right anodyne.
example : IsRightAnodyne pointMap.{u} :=
  isRightAnodyne_simplicialJoin_map_point _

-- Lemma 4.2.3.6 for `B = Δ¹` through the initial vertex: `∂Δ¹ ⋆ Δ¹ ⊆ Δ¹ ⋆ Δ¹`.
example : IsRightAnodyne
    (simplicialJoinBifunctor.map ((boundary.{u} 1).ι ×ₘ 𝟙 (Δ[1] : SSet.{u}))) :=
  isRightAnodyne_simplicialJoin_map_of_anodyne_vertex _ (stdSimplex.δ 1)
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
  ``HigherToposTheory.isRightAnodyne_simplicialJoin_map_of_anodyne_vertex]

end RightAnodyneJoinsTests
