import HigherToposTheory.Chapter4.InjectiveSimplexNerve

open CategoryTheory HigherToposTheory Opposite SSet
open scoped Simplicial

namespace InjectiveSimplexNerveExamples

noncomputable section

private abbrev target : SSet.{0} := Δ[2]
private abbrev top : InjectiveSimplexCategory target :=
  ⟨CategoryOfSimplices.mk (𝟙 target)⟩

private abbrev edgeMap : ⦋1⦌ ⟶ ⦋2⦌ := SimplexCategory.δ 2
private abbrev vertexMap : ⦋0⦌ ⟶ ⦋1⦌ := SimplexCategory.δ 1

private abbrev edge : InjectiveSimplexCategory target :=
  ⟨CategoryOfSimplices.mk (stdSimplex.{0}.map edgeMap)⟩

private abbrev vertex : InjectiveSimplexCategory target :=
  ⟨CategoryOfSimplices.mk (stdSimplex.{0}.map vertexMap ≫ stdSimplex.{0}.map edgeMap)⟩

private def vertexFace : vertex ⟶ edge :=
  ⟨CategoryOfSimplices.homMk (stdSimplex.{0}.map vertexMap) rfl,
    by
      change Mono (stdSimplex.fullyFaithful.{0}.preimage (stdSimplex.{0}.map vertexMap))
      rw [CategoryTheory.Functor.FullyFaithful.preimage_map]
      infer_instance⟩

private def edgeFace : edge ⟶ top :=
  ⟨CategoryOfSimplices.homMk (stdSimplex.{0}.map edgeMap) (Category.comp_id _),
    by
      change Mono (stdSimplex.fullyFaithful.{0}.preimage (stdSimplex.{0}.map edgeMap))
      rw [CategoryTheory.Functor.FullyFaithful.preimage_map]
      infer_instance⟩

-- The actual edge face retains its injective ordinal map through both projections.
example :
    SemiSimplexCategory.toSimplexCategory.map
      ((InjectiveSimplexCategory.toSemiSimplexCategory target).map edgeFace) = edgeMap := by
  rw [InjectiveSimplexCategory.toSimplexCategory_map, CategoryOfSimplices.toComma_map_left]
  exact stdSimplex.fullyFaithful.{0}.preimage_map _

private abbrev degenerateVertex : CategoryOfSimplices target :=
  CategoryOfSimplices.mk (stdSimplex.{0}.map (SimplexCategory.σ 0) ≫ vertex.obj.simplex)

-- The actual ordinal collapse from the degenerate 1-simplex to the vertex is excluded.
example :
    ¬ injectiveSimplexMaps target
      (CategoryOfSimplices.homMk (x := degenerateVertex) (y := vertex.obj)
        (stdSimplex.{0}.map (SimplexCategory.σ 0)) rfl) := by
  intro h
  change Mono (stdSimplex.fullyFaithful.{0}.preimage (stdSimplex.{0}.map (SimplexCategory.σ (0 : Fin 1))))
    at h
  rw [CategoryTheory.Functor.FullyFaithful.preimage_map] at h
  have hlen := SimplexCategory.le_of_mono (SimplexCategory.σ (0 : Fin 1))
  omega

private abbrev faceChain : (nerve (InjectiveSimplexCategory target)) _⦋2⦌ :=
  ComposableArrows.mk₂ vertexFace edgeFace

-- The chain of the two literal faces is nondegenerate.
private theorem faceChain_nonDegenerate :
    faceChain ∈ (nerve (InjectiveSimplexCategory target)).nonDegenerate 2 := by
  by_contra h
  have hd := (SSet.mem_degenerate_iff_notMem_nonDegenerate _ _).mpr h
  rw [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion] at hd
  obtain ⟨i, c, hc⟩ := hd
  have hdim := congrArg (fun s : (nerve (InjectiveSimplexCategory target)) _⦋2⦌ ↦
    (s.obj i.castSucc).dim = (s.obj i.succ).dim) hc
  have hr : ((nerve (InjectiveSimplexCategory target)).σ i c).obj i.castSucc =
      ((nerve (InjectiveSimplexCategory target)).σ i c).obj i.succ :=
    congrArg c.obj ((Fin.predAbove_castSucc_self i).trans (Fin.predAbove_succ_self i).symm)
  have hne (j : Fin 2) : (faceChain.obj j.castSucc).dim ≠ (faceChain.obj j.succ).dim := by
    fin_cases j <;> decide
  exact hne i (hdim.mp (congrArg InjectiveSimplexCategory.dim hr))

example : Mono (SSet.yonedaEquiv.symm faceChain) := Nonsingular.mono' _ faceChain_nonDegenerate

end

end InjectiveSimplexNerveExamples
