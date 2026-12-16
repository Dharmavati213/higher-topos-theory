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
* For `n = 1` the prism on `Λ¹₁ ⊆ (Δ¹, E)` is not a pushout of the flat prism on `Λ¹₁ ⊆ Δ¹`:
  the pushout does not mark the edge from `(0, 0)` to `(1, 0)`.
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

/-! ### For `n = 1` the prism is not a pushout of the flat prism -/

/-- The map from the prism on `A♭ ⊆ X♭` to the prism on `A ⊆ X` in
`isPushout_markedPrism_flat`. Its underlying map is the identity. -/
def flatPrismTop (X : MarkedSSet.{u}) (A : X.obj.Subcomplex) :
    markedPrism (flat.obj X.obj) A ⟶ markedPrism X A :=
  ⟨𝟙 _, fun {e} he ↦ ⟨by
    obtain ⟨x, hx⟩ := he.1
    exact (congrArg (· ∈ X.marked) (Category.comp_id e ▸ hx)).mp (X.const_mem x), trivial⟩⟩

/-- The map `X♭ × (Δ¹)♯ ⟶ X × (Δ¹)♯` in `isPushout_markedPrism_flat`. Its underlying map is the
identity. -/
def flatPrismBot (X : MarkedSSet.{u}) : flat.obj X.obj ⊗ sharp.obj Δ[1] ⟶ X ⊗ sharp.obj Δ[1] :=
  ⟨𝟙 _, fun {e} he ↦ ⟨by
    obtain ⟨x, hx⟩ := he.1
    exact (congrArg (· ∈ X.marked) (Category.comp_id e ▸ hx)).mp (X.const_mem x), trivial⟩⟩

-- These are the maps of the square in `isPushout_markedPrism_flat`.
example (X : MarkedSSet.{u}) (A : X.obj.Subcomplex)
    (hX : ∀ e ∈ X.marked, (∃ x, SSet.const x = e) ∨
      SSet.yonedaEquiv e ∈ A.obj (Opposite.op ⦋1⦌)) :
    IsPushout (flatPrismTop X A) (markedPrismInclusion (flat.obj X.obj) A)
      (markedPrismInclusion X A) (flatPrismBot X) :=
  isPushout_markedPrism_flat X A hX

-- For `Λ¹₁ ⊆ (Δ¹, E) = (Δ¹)♯` the square is not a pushout. The edge from `(0, 0)` to `(1, 0)` is
-- marked in `(Δ¹)♯ × (Δ¹)♯`, but it is not degenerate and it is not the image of a marked edge of
-- the prism on `Λ¹₁ ⊆ (Δ¹)♯` or of `(Δ¹)♭ × (Δ¹)♯`.
theorem not_isPushout_markedPrism_flat_zero :
    ¬ IsPushout (flatPrismTop (stdSimplexFinalEdgeMarked.{u} 0) Λ[0 + 1, Fin.last (0 + 1)])
      (markedPrismInclusion (flat.obj (stdSimplexFinalEdgeMarked.{u} 0).obj)
        Λ[0 + 1, Fin.last (0 + 1)])
      (markedPrismInclusion (stdSimplexFinalEdgeMarked 0) Λ[0 + 1, Fin.last (0 + 1)])
      (flatPrismBot (stdSimplexFinalEdgeMarked 0)) := by
  intro h
  let v : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let e₀ : (Δ[1] : SSet.{u}) ⟶ (stdSimplexFinalEdgeMarked.{u} 0 ⊗ sharp.obj Δ[1]).obj :=
    lift (𝟙 _) (SSet.const v)
  have hfst : e₀ ≫ fst _ _ = 𝟙 _ := lift_fst _ _
  have hnd (x : (Δ[0 + 1] : SSet.{u}) _⦋0⦌) : SSet.const x ≠ 𝟙 _ := by
    intro hx
    have h₀ := congrArg (fun f : (Δ[1] : SSet.{u}) ⟶ Δ[0 + 1] ↦ SSet.yonedaEquiv f 0) hx
    have h₁ := congrArg (fun f : (Δ[1] : SSet.{u}) ⟶ Δ[0 + 1] ↦ SSet.yonedaEquiv f 1) hx
    change x 0 = 0 at h₀
    change x 0 = 1 at h₁
    exact absurd (h₀.symm.trans h₁) (by decide)
  have he₀ : e₀ ∈ (stdSimplexFinalEdgeMarked.{u} 0 ⊗ sharp.obj Δ[1]).marked :=
    ⟨mem_stdSimplexFinalEdgeMarked_zero _, trivial⟩
  rcases (mem_marked_iff_of_isPushout h e₀).1 he₀ with
    ⟨e', -, he'⟩ | ⟨e', ⟨⟨x, hx⟩, -⟩, he'⟩ | ⟨x, hx⟩
  · -- `e₀` would lie in `(Λ¹₁ × Δ¹) ∪ (Δ¹ × {1})`.
    have hmem : SSet.yonedaEquiv e₀ ∈
        (Λ[0 + 1, Fin.last (0 + 1)].unionProd terminalEndpoint).obj (Opposite.op ⦋1⦌) := by
      rw [← he']
      change SSet.yonedaEquiv (e' ≫ Subcomplex.ι _) ∈ _
      rw [SSet.yonedaEquiv_comp]
      exact (SSet.yonedaEquiv e').2
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hmem with hT | hA
    · have h₀ := (mem_terminalEndpoint _).1 hT 0
      change (0 : Fin 2) = 1 at h₀
      exact absurd h₀ (by decide)
    · obtain ⟨j, -, hj⟩ := (mem_horn_iff_notMem_range _ _).1 hA
      exact hj ⟨j, rfl⟩
  · -- `e₀` would come from `(Δ¹)♭ × (Δ¹)♯`, where its first projection is degenerate.
    have he'' : e' = e₀ := (Category.comp_id e').symm.trans he'
    apply hnd x
    rw [hx, he'']
    exact hfst
  · -- `e₀` would be degenerate.
    have hx' : SSet.const x ≫ fst (Δ[0 + 1] : SSet.{u}) Δ[1] = 𝟙 _ := by
      rw [hx]
      exact hfst
    exact hnd _ ((SSet.const_comp _ _).symm.trans hx')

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

/-! The tests above do not name these declarations directly. Resolving their names
checks that they stay available through this file's imports. -/
example : List Lean.Name := [
  ``MarkedPrismGeneratorsTests.finalEdge_one_mem_horn,
  ``MarkedPrismGeneratorsTests.not_isPushout_markedPrism_flat_zero,
  ``HigherToposTheory.MarkedSSet.markedPrismInclusions_le_markedAnodyne]
