module

public import HigherToposTheory.Chapter4.DiagramDecompositionRightAnodyneAssembly
public import HigherToposTheory.Chapter4.DiagramDecompositionNondegenerateAttachment
public import HigherToposTheory.Chapter4.DiagramDecompositionDegenerateAttachment

/-!
# Right anodyneness of the nerve in a diagram decomposition

The two literal attachment pushouts of [HTT Proposition 4.2.3.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=270)
give right-anodyne successor maps under the hypotheses printed on p. 252. The
prefix assembly glues their lifts and proves right anodyneness of the actual
indexing nerve inclusion.
-/

public section

open CategoryTheory
open scoped Simplicial

universe u

namespace HigherToposTheory.DiagramDecomposition

/-- **HTT Proposition 4.2.3.8.** The nerve of the indexing category sits
right anodynely in the decomposition if nondegenerate simplex lifts have
weakly contractible nerves and the degenerate-lift nerves map by weak
homotopy equivalences for all degenerate base simplices. -/
theorem isRightAnodyne_nerveInclusion {K : SSet.{u}} {I : Type u} [SmallCategory I]
    (F : I ⥤ Over K)
    (hnd : ∀ (n : ℕ) (σ : K _⦋n⦌), σ ∈ K.nonDegenerate n →
      IsWeaklyContractible (nerve (SimplexLiftCategory F σ)))
    (hdeg : ∀ (n : ℕ) (σ : K _⦋n⦌), σ ∈ K.degenerate n →
      simplicialGeometricWeakEquivalences (nerveMap (degenerateLift F σ).ι)) :
    IsRightAnodyne (nerveInclusion F) := by
  apply isRightAnodyne_nerveInclusion_of_prefixSuccessors (F := F)
  constructor
  · intro L hL n σ hfresh hfaces _ hσ
    refine ⟨insertPrefix σ L, subset_insertPrefix σ L, fun _ _ ↦ Iff.rfl, ?_⟩
    exact (isRightAnodyne_iff_rightAnodyneExtensions _).1
      (isRightAnodyne_prefixFiltration_insert_nondegenerate F σ hL hfaces hσ hfresh (hnd n σ hσ))
  · intro L hL n σ hfresh hfaces _ hσ
    refine ⟨insertPrefix σ L, subset_insertPrefix σ L, fun _ _ ↦ Iff.rfl, ?_⟩
    exact (isRightAnodyne_iff_rightAnodyneExtensions _).1
      (isRightAnodyne_prefixFiltration_insert_degenerate F σ hL hfaces hσ hfresh (hdeg n σ hσ))

end HigherToposTheory.DiagramDecomposition
