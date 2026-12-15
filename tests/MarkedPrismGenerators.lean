import HigherToposTheory

/-!
Witnesses for HTT Proposition 3.1.1.5 through the public import. Run with
`lake env lean -DwarningAsError=true tests/MarkedPrismGenerators.lean` after building the Book.

* The last horn inclusion `{1} ⊆ (Δ¹)♯` is a retract of the map of type (2″) for `Λ¹₁ ⊆ Δ¹`.
* The last horn inclusion `(Λ²₂, E ∩ (Λ²₂)₁) ⊆ (Δ², E)` is a retract of its prism, which is a
  pushout of the map of type (2″) for `Λ²₂ ⊆ Δ²`.
* The section `Δ² ≅ Δ² × {0}` carries the final edge to an edge whose image in `Δ²` is not
  degenerate. So it is not a marked map into `(Δ²)♭ × (Δ¹)♯`, and the prism is formed in
  `(Δ², E) × (Δ¹)♯`.
* The map of type (2′) for `n = 1` is marked anodyne, and every map of type (2″) is a
  cofibration.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MorphismProperty SSet
  HigherToposTheory HigherToposTheory.MarkedSSet
open scoped Simplicial

universe u

namespace MarkedPrismGeneratorsTests

noncomputable section

/-! ### A last horn as a retract of a map of type (2″) -/

example :
    RetractArrow (lastHornInclusion.{u} 0)
      (markedPrismInclusion (flat.obj Δ[0 + 1]) Λ[0 + 1, Fin.last (0 + 1)]) :=
  lastHornInclusionZeroRetract

example : relativeMarkedPrismInclusions.{u}
    (markedPrismInclusion (flat.obj Δ[0 + 1]) Λ[0 + 1, Fin.last (0 + 1)]) :=
  markedPrismInclusion_mem_relativeMarkedPrismInclusions _ _

-- The generator for `n = 1` therefore lies in the weak saturation of (2″).
example : weakSaturation.{u} relativeMarkedPrismInclusions (lastHornInclusion.{u} 0) :=
  (weakSaturation.{u} _).of_retract lastHornInclusionZeroRetract
    (le_weakSaturation _ _ (markedPrismInclusion_mem_relativeMarkedPrismInclusions _ _))

/-! ### The last horn `Λ²₂` -/

example :
    RetractArrow (lastHornInclusion.{u} 1)
      (markedPrismInclusion (stdSimplexFinalEdgeMarked 1) Λ[1 + 1, Fin.last (1 + 1)]) :=
  lastHornPrismRetract 1

-- The final edge of `Δ²` lies in `Λ²₂`, so the prism on `(Λ²₂, E ∩ (Λ²₂)₁) ⊆ (Δ², E)` is a pushout
-- of the map of type (2″) for `Λ²₂ ⊆ Δ²`.
theorem finalEdge_one_mem_horn :
    SSet.yonedaEquiv (finalEdge.{u} 1) ∈ Λ[1 + 1, Fin.last (1 + 1)].obj (Opposite.op ⦋1⦌) := by
  refine (mem_horn_iff_notMem_range _ _).2 ⟨0, by decide, ?_⟩
  rintro ⟨j, hj⟩
  fin_cases j
  · change (Fin.last 1).castSucc = 0 at hj
    exact absurd hj (by decide)
  · change Fin.last (1 + 1) = 0 at hj
    exact absurd hj (by decide)

example : weakSaturation.{u} relativeMarkedPrismInclusions (lastHornInclusion.{u} 1) := by
  refine (weakSaturation.{u} _).of_retract (lastHornPrismRetract 1) ?_
  refine (weakSaturation.{u} _).of_isPushout (isPushout_markedPrism_flat _ _ ?_)
    (le_weakSaturation _ _ (markedPrismInclusion_mem_relativeMarkedPrismInclusions _ _))
  rintro e (rfl | ⟨x, rfl⟩)
  · exact Or.inr finalEdge_one_mem_horn
  · exact Or.inl ⟨x, rfl⟩

/-! ### Why the prism is formed in `(Δ², E) × (Δ¹)♯` -/

-- The section carries the final edge of `Δ²` to the edge from `(1, 0)` to `(2, 0)`, which is not
-- marked in `(Δ²)♭ × (Δ¹)♯`.
example : finalEdge.{u} 1 ≫ (lastHornSection 1).hom ∉
    (flat.obj Δ[1 + 1] ⊗ sharp.obj Δ[1]).marked := by
  rintro ⟨⟨x, hx⟩, -⟩
  have h₀ := congrArg (fun f : (Δ[1] : SSet.{u}) ⟶ Δ[1 + 1] ↦ SSet.yonedaEquiv f 0) hx
  have h₁ := congrArg (fun f : (Δ[1] : SSet.{u}) ⟶ Δ[1 + 1] ↦ SSet.yonedaEquiv f 1) hx
  change x 0 = (Fin.last 1).castSucc at h₀
  change x 0 = Fin.last (1 + 1) at h₁
  exact absurd (h₀.symm.trans h₁) (by decide)

-- In `(Δ², E) × (Δ¹)♯` it is marked.
example : finalEdge.{u} 1 ≫ (lastHornSection 1).hom ∈
    (stdSimplexFinalEdgeMarked 1 ⊗ sharp.obj Δ[1]).marked :=
  (lastHornSection 1).map_mem (Or.inl rfl)

/-! ### Maps of type (2′) and (2″) -/

-- The prism inclusion `((∂Δ¹)♭ × (Δ¹)♯) ∪ ((Δ¹)♭ × {1}♯) ⊆ (Δ¹)♭ × (Δ¹)♯` is marked anodyne.
example : markedAnodyne.{u} (markedPrismInclusion (flat.obj Δ[1]) (boundary 1)) :=
  markedPrismInclusions_le_markedAnodyne _ ⟨1⟩

-- So is the prism on `Λ²₁ ⊆ Δ²`, a map of type (2″).
example : markedAnodyne.{u} (markedPrismInclusion (flat.obj Δ[2]) Λ[2, 1]) :=
  relativeMarkedPrismInclusions_le_markedAnodyne _
    (markedPrismInclusion_mem_relativeMarkedPrismInclusions _ _)

-- Every map of type (2″) is a cofibration.
example {B : SSet.{u}} (A : B.Subcomplex) :
    cofibrations.{u} (markedPrismInclusion (flat.obj B) A) :=
  markedAnodyne_le_cofibrations _ (relativeMarkedPrismInclusions_le_markedAnodyne _
    (markedPrismInclusion_mem_relativeMarkedPrismInclusions _ _))

end

end MarkedPrismGeneratorsTests

#print axioms MarkedPrismGeneratorsTests.finalEdge_one_mem_horn
#print axioms HigherToposTheory.MarkedSSet.markedPrismInclusions_le_markedAnodyne
