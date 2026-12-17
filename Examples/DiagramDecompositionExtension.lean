import HigherToposTheory.Chapter4.DiagramDecompositionExtension

/-!
Examples for the first assertion of HTT Proposition 4.2.3.4
(`HigherToposTheory.Chapter4.DiagramDecompositionExtension`). Run with
`lake env lean -DwarningAsError=true Examples/DiagramDecompositionExtension.lean` after building the
Book.

* **Adjoining a vertex.** For any diagram `F` and object `I`, the hypotheses of the pushout step
  hold for the vertex `X_I` and `X = ∅`: `K ⊆ K_{X_I}` is a pushout of `K_I ⊆ K_I ⋆ Δ⁰`.
* **Terminal index category.** For `K` over itself indexed by the terminal category, `K_F` is the
  right cone `K^▷`. A colimit diagram `q : K^▷ → C` then has exactly one extension over `K_F`
  along `π'`: the proposition gives one, and `π'` is an isomorphism.
-/

open CategoryTheory Opposite HigherToposTheory HigherToposTheory.DiagramDecomposition
open scoped Simplicial

universe u

namespace DiagramDecompositionExtensionTests

noncomputable section

/-! ### Adjoining a vertex -/

/-- Every simplex operator into `⦋0⦌` is surjective, so a vertex has no proper faces. -/
theorem facesIn_bot {I : Type u} [SmallCategory I] (i : I) :
    FacesIn (⊥ : (nerve I).Subcomplex) (ComposableArrows.mk₀ i) := fun _ _ hf ↦
  (hf fun _ ↦ ⟨0, @Subsingleton.elim _ (inferInstanceAs (Subsingleton (Fin 1))) _ _⟩).elim

example {K : SSet.{u}} {I : Type u} [SmallCategory I] (F : I ⥤ Over K) (i : I) :
    IsPushout (cellBoundaryLift F (ComposableArrows.mk₀ i) (facesIn_bot i))
      (concreteJoinMapRight (SSet.boundary 0).ι)
      (SSet.Subcomplex.homOfLE (decompositionSubcomplex_mono (F := F) le_sup_left))
      (cellLift F (ComposableArrows.mk₀ i)) :=
  isPushout_cell _ (fun h ↦ h) (fun h ↦ by rwa [SSet.degenerate_zero] at h) (facesIn_bot i)

/-! ### Terminal index category -/

/-- A colimit diagram `K^▷ → C` extends uniquely over `K_F` for the one-object diagram. -/
example {K C : SSet.{u}} (q : simplicialRightCone K ⟶ C) (hc : IsColimitDiagram q) :
    ∃! r : decompositionSSet (pointDiagram K) ⟶ C, coneMap (pointDiagram K) ⟨⟨⟩⟩ ≫ r = q := by
  obtain ⟨r, -, hr⟩ := exists_decomposition_extension (pointDiagram K)
    (simplicialRightConeDiagram.app K ≫ q) (fun _ ↦ q) (fun _ ↦ (Category.id_comp _).symm)
    (fun _ ↦ hc)
  have : IsIso (coneMap (pointDiagram K) ⟨⟨⟩⟩) := by
    rw [coneMap_pointDiagram]
    infer_instance
  exact ⟨r, hr _, fun r' hr' ↦ (cancel_epi (coneMap (pointDiagram K) ⟨⟨⟩⟩)).1
    (hr'.trans (hr _).symm)⟩

end

end DiagramDecompositionExtensionTests
