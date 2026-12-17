import HigherToposTheory

/-!
Witnesses for HTT Lemma 4.2.2.3 through the public import. Run with
`lake env lean -DwarningAsError=true tests/CartesianPrismExtension.lean` after building the Book.

* Every edge of a right fibration is Cartesian, so the lemma fills every square from
  `A × B ⊆ A × Δⁿ × Δ¹` to a right fibration.
* For `n = 1` the marked edge `Δ^{0,1} × {1}` runs from `(0, 1)` to `(1, 1)`.
* The edge `Δ^{0,1} × {0}` is not marked in `(Δ¹ × Δ¹, E)`. So `E` is not the marking of the
  pushout-product of the generator `(Λ¹₁, E) ⊆ (Δ¹, E)` with `∂Δ¹ ⊆ Δ¹`, which marks it.
* For `n = 2` the face `(0, 0), (1, 0), (1, 1)` of `σ₁` lies neither in `B` nor in `σ₂`. So the
  preimage of `B ∪ σ₂` under `σ₁` is not the horn `Λ³₁`, contrary to the printed filtration
  (hub issue #2033).
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet HigherToposTheory
  HigherToposTheory.MarkedSSet HigherToposTheory.LastHornPrism
open scoped Simplicial

universe u

namespace CartesianPrismExtensionTests

noncomputable section

/-! ### Right fibrations -/

/-- For a right fibration the edge condition of HTT Lemma 4.2.2.3 is automatic. -/
theorem exists_lift_of_isRightFibration {A Y S : SSet.{u}} {q : Y ⟶ S}
    (hq : IsRightFibration q) (n : ℕ) (f₀ : A ⊗ (lastHornBoundaryPrism (n + 1) : SSet.{u}) ⟶ Y)
    (g : A ⊗ (Δ[n + 1] ⊗ Δ[1]) ⟶ S) (w : f₀ ≫ q = A ◁ (lastHornBoundaryPrism (n + 1)).ι ≫ g) :
    ∃ f, A ◁ (lastHornBoundaryPrism (n + 1)).ι ≫ f = f₀ ∧ f ≫ q = g := by
  obtain ⟨hc, he⟩ := (isRightFibration_iff_isCartesianFibration_and_isCartesianEdge q).1 hq
  exact exists_lift_lastHornBoundaryPrism hc n f₀ g w fun _ ↦ he _

/-! ### The marked edge for `n = 1` -/

example : prodStdSimplex.objEquiv (SSet.yonedaEquiv (lastHornPrismEdge.{u} 0)) 0 = (0, 1) := by
  rfl

example : prodStdSimplex.objEquiv (SSet.yonedaEquiv (lastHornPrismEdge.{u} 0)) 1 = (1, 1) := by
  rfl

/-- The edge `Δ^{0,1} × {0}` of `Δ¹ × Δ¹`. -/
def lowerEdge : (Δ[1] : SSet.{u}) ⟶ Δ[0 + 1] ⊗ Δ[1] :=
  lift (finalEdge 0) (SSet.const (stdSimplex.obj₀Equiv.symm 0))

theorem lowerEdge_notMem : lowerEdge.{u} ∉ (lastHornPrismMarked.{u} 0).marked := by
  rintro (h | ⟨x, hx⟩)
  · have := congrArg (fun e ↦ prodStdSimplex.objEquiv (SSet.yonedaEquiv e) 0) h
    exact absurd (congrArg Prod.snd this) (by decide)
  · have := congrArg (fun e ↦ prodStdSimplex.objEquiv (SSet.yonedaEquiv e)) hx
    have h₀ := congrArg (fun φ ↦ (φ 0).1) this
    have h₁ := congrArg (fun φ ↦ (φ 1).1) this
    exact absurd (h₀.symm.trans h₁) (by decide)

/-- The product of `(Δ¹, E)` with `(Δ¹)♭` marks `Δ^{0,1} × {0}`. -/
example : lowerEdge.{u} ∈ (stdSimplexFinalEdgeMarked 0 ⊗ flat.obj Δ[1]).marked :=
  ⟨Or.inl rfl, ⟨_, rfl⟩⟩

/-! ### The printed filtration for `n = 2` -/

/-- The face of `σ₁` without its last vertex `(2, 1)`, the triangle `(0, 0), (1, 0), (1, 1)`, lies
neither in `B = (Λ²₂ × Δ¹) ∪ (Δ² × ∂Δ¹)` nor in `σ₂`. -/
theorem δ_last_prismSimplex_one_notMem :
    SSet.yonedaEquiv (stdSimplex.δ (Fin.last 3) ≫ prismSimplex.{u} (1 : Fin 3)) ∉
      (lastHornBoundaryPrism (1 + 1) ⊔ Subcomplex.range (prismSimplex (2 : Fin 3))).obj _ := by
  rw [show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl, δ_last_comp_prismSimplex]
  rintro (h | h)
  · rcases (mem_lastHornBoundaryPrism_iff _).1 h with ⟨e, he⟩ | ⟨a, ha, hmiss⟩
    · fin_cases e
      · exact he ⟨0, rfl⟩
      · exact he ⟨2, rfl⟩
    · fin_cases a
      · exact hmiss ⟨0, rfl⟩
      · exact hmiss ⟨1, rfl⟩
      · exact ha rfl
  · have := (mem_range_prismSimplex (2 : Fin 3) _).1 h 2
    rw [show prodStdSimplex.objEquiv
        (SSet.yonedaEquiv (prismSimplex.{u} (1 : Fin 2) ≫ lastFacePrism 1)) 2 =
        ((1 : Fin 3), (1 : Fin 2)) from rfl, mem_range_prismWalk] at this
    exact absurd (this.2 rfl) (by decide)

/-- Hence `σ₁` does not meet `B ∪ σ₂` in the inner horn `Λ³₁`: the step of the printed filtration
that attaches `σ₁` is not a pushout of `Λ³₁ ⊆ Δ³`. -/
theorem preimage_prismSimplex_one_ne_horn :
    (lastHornBoundaryPrism (1 + 1) ⊔ Subcomplex.range (prismSimplex (2 : Fin 3))).preimage
      (prismSimplex.{u} (1 : Fin 3)) ≠ Λ[3, 1] := by
  intro h
  have hx : SSet.yonedaEquiv (stdSimplex.δ (Fin.last 3)) ∈
      (Λ[3, 1] : (Δ[3] : SSet.{u}).Subcomplex).obj _ :=
    face_le_horn (Fin.last 3) 1 (by decide) _
      (by rw [← stdSimplex.ofSimplex_yonedaEquiv_δ]; exact Subcomplex.mem_ofSimplex_obj _)
  rw [← h] at hx
  exact δ_last_prismSimplex_one_notMem (by rw [SSet.yonedaEquiv_comp]; exact hx)

/-! Resolve these names explicitly. -/
example : List Lean.Name := [
  ``HigherToposTheory.exists_lift_lastHornBoundaryPrism,
  ``HigherToposTheory.lastHornBoundaryPrism,
  ``HigherToposTheory.lastHornBoundaryPrismEdge,
  ``HigherToposTheory.lastHornPrismEdge,
  ``HigherToposTheory.MarkedSSet.lastHornPrismMarked,
  ``HigherToposTheory.MarkedSSet.markedAnodyne_lastHornPrismMarked,
  ``HigherToposTheory.LastHornPrism.innerStage_eq_collapseHorn]

end

end CartesianPrismExtensionTests
