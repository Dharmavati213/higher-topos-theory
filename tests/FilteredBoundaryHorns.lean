import HigherToposTheory

/-! Root-import regressions for HTT Lemma 5.3.1.14. -/

open CategoryTheory Limits Opposite HigherToposTheory SSet
open LeanFormalizations.Quasicategories (boundaryOneOfVertices boundaryOneOfVertices_face
  boundaryToLastHorn boundaryToLastHorn_comp_ι posetNerveConeRetraction
  simplicialJoinInl_posetNerveConeRetraction)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace FilteredBoundaryHornsTests

-- HTT Lemma 5.3.1.14 for every quasicategory in every universe.
example (C : SSet.{u}) [C.Quasicategory] :
    IsFiltered C ↔ ∀ (n : ℕ) (f : (∂Δ[n] : SSet.{u}) ⟶ C),
      ∃ g : (Λ[n + 1, Fin.last (n + 1)] : SSet.{u}) ⟶ C, boundaryToLastHorn n ≫ g = f :=
  isFiltered_iff_extend_boundaryToLastHorn C

-- The inclusion `∂Δⁿ ⊆ Λⁿ⁺¹ₙ₊₁` is the boundary of the face opposite the last vertex.
example (n : ℕ) : boundaryToLastHorn.{u} n ≫ (horn (n + 1) (Fin.last (n + 1))).ι =
    (boundary n).ι ≫ stdSimplex.δ (Fin.last (n + 1)) :=
  boundaryToLastHorn_comp_ι n

-- The reduction to boundaries at the start of the printed proof.
example (C : SSet.{u}) [C.Quasicategory] :
    IsFiltered C ↔ ∀ (n : ℕ) (f : (∂Δ[n] : SSet.{u}) ⟶ C),
      ∃ g : simplicialRightCone (∂Δ[n] : SSet.{u}) ⟶ C,
        simplicialRightConeDiagram.app (∂Δ[n] : SSet.{u}) ≫ g = f :=
  isFiltered_iff_rightCone_boundary C

/-! A positive instance of the converse: the nerve of a poset with a greatest element. Only
diagrams on boundaries are coned off, by the retraction of the right cone onto the nerve. -/

theorem rightCone_boundary_nerve_of_orderTop (P : Type u) [PartialOrder P] [OrderTop P]
    (n : ℕ) (f : (∂Δ[n] : SSet.{u}) ⟶ nerve P) :
    ∃ g : LeanFormalizations.Quasicategories.simplicialJoin (∂Δ[n] : SSet.{u}) Δ[0] ⟶ nerve P,
      LeanFormalizations.Quasicategories.simplicialJoinInl _ Δ[0] ≫ g = f :=
  ⟨LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (f ×ₘ 𝟙 Δ[0]) ≫
      posetNerveConeRetraction P, by
    rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInl_naturality,
      Category.assoc, simplicialJoinInl_posetNerveConeRetraction, Category.comp_id]⟩

theorem isFiltered_nerve_of_orderTop (P : Type u) [PartialOrder P] [OrderTop P] :
    IsFiltered (nerve P) :=
  (isFiltered_iff_rightCone_boundary _).2 (rightCone_boundary_nerve_of_orderTop P)

example : IsFiltered (nerve (Fin 3)) := isFiltered_nerve_of_orderTop (Fin 3)

-- Its boundary diagrams extend over the last outer horns.
example (n : ℕ) (f : (∂Δ[n] : SSet.{0}) ⟶ nerve (Fin 3)) :
    ∃ g : (Λ[n + 1, Fin.last (n + 1)] : SSet.{0}) ⟶ nerve (Fin 3), boundaryToLastHorn n ≫ g = f :=
  (isFiltered_iff_extend_boundaryToLastHorn _).1 (isFiltered_nerve_of_orderTop (Fin 3)) n f

-- The nerve of `ℕ` has no greatest element. Its horn extensions come from Example 5.3.1.8
-- and the forward implication, and give back filteredness through the converse.
theorem isFiltered_nerve_nat : IsFiltered (nerve (ULift.{u} ℕ)) :=
  (isKappaFiltered_nerve_iff Cardinal.isRegular_aleph0).2 fun S hS ↦
    have : Finite S := (hasCardinalLT_aleph0_iff S).1 hS
    S.toFinite.bddAbove

theorem extend_boundaryToLastHorn_nerve_nat (n : ℕ)
    (f : (∂Δ[n] : SSet.{u}) ⟶ nerve (ULift.{u} ℕ)) :
    ∃ g : (Λ[n + 1, Fin.last (n + 1)] : SSet.{u}) ⟶ nerve (ULift.{u} ℕ),
      boundaryToLastHorn n ≫ g = f :=
  isFiltered_nerve_nat.extend_boundaryToLastHorn n f

example : IsFiltered (nerve (ULift.{u} ℕ)) :=
  isFiltered_of_extend_boundaryToLastHorn extend_boundaryToLastHorn_nerve_nat

/-! A negative control: the nerve of a two-element antichain is a quasicategory that is not
filtered, so some boundary diagram does not extend over the last outer horn. -/

abbrev TwoPoints := ULift.{u} (Unit ⊕ Unit)

theorem not_isFiltered_nerve_twoPoints : ¬ IsFiltered (nerve TwoPoints.{u}) := by
  rw [HigherToposTheory.IsFiltered, isKappaFiltered_nerve_iff Cardinal.isRegular_aleph0]
  intro h
  obtain ⟨⟨b⟩, hb⟩ := h Set.univ (hasCardinalLT_of_finite _ _ le_rfl)
  have h₁ := ULift.up_le.1 (hb ⟨.inl ()⟩ trivial)
  have h₂ := ULift.up_le.1 (hb ⟨.inr ()⟩ trivial)
  cases b <;> simp_all

example : ∃ (n : ℕ) (f : (∂Δ[n] : SSet.{u}) ⟶ nerve TwoPoints.{u}),
    ∀ g : (Λ[n + 1, Fin.last (n + 1)] : SSet.{u}) ⟶ nerve TwoPoints.{u},
      boundaryToLastHorn n ≫ g ≠ f := by
  by_contra h
  apply not_isFiltered_nerve_twoPoints
  refine (isFiltered_iff_extend_boundaryToLastHorn _).2 fun n f ↦ ?_
  by_contra hg
  exact h ⟨n, f, fun g hg' ↦ hg ⟨g, hg'⟩⟩

example : ¬ ∀ (n : ℕ) (f : (∂Δ[n] : SSet.{u}) ⟶ nerve TwoPoints.{u}),
    ∃ g : simplicialRightCone (∂Δ[n] : SSet.{u}) ⟶ nerve TwoPoints.{u},
      simplicialRightConeDiagram.app (∂Δ[n] : SSet.{u}) ≫ g = f := fun h ↦
  not_isFiltered_nerve_twoPoints ((isFiltered_iff_rightCone_boundary _).2 h)

/-! An explicit failing boundary diagram, for `n = 1`: the two points of the antichain on
`∂Δ¹`. An extension over `Λ²₂` would send the third vertex to a common upper bound. -/

/-- The vertex of the nerve of a preorder at a point. -/
noncomputable def pt {P : Type u} [Preorder P] (p : P) : (Δ[0] : SSet.{u}) ⟶ nerve P :=
  yonedaEquiv.symm (nerveEquiv.symm p)

theorem nerveEquiv_yonedaEquiv_pt {P : Type u} [Preorder P] (p : P) :
    nerveEquiv (yonedaEquiv (pt p)) = p :=
  rfl

-- In the nerve of a preorder, the source of an edge lies below its target.
theorem le_of_edge {P : Type u} [Preorder P] (e : (Δ[1] : SSet.{u}) ⟶ nerve P) :
    nerveEquiv (yonedaEquiv (stdSimplex.δ 1 ≫ e)) ≤
      nerveEquiv (yonedaEquiv (stdSimplex.δ 0 ≫ e)) := by
  rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp]
  exact leOfHom ((yonedaEquiv e).map' 0 1)

/-- The boundary diagram on the two incomparable points. -/
noncomputable def twoPointsBoundary : (∂Δ[1] : SSet.{u}) ⟶ nerve TwoPoints.{u} :=
  boundaryOneOfVertices (yonedaEquiv (pt ⟨.inl ()⟩)) (yonedaEquiv (pt ⟨.inr ()⟩))

/-- No map `Λ²₂ ⟶ N(TwoPoints)` extends it. This is checked directly, not through the
equivalence of HTT Lemma 5.3.1.14. -/
theorem not_extend_twoPointsBoundary
    (g : (Λ[2, Fin.last 2] : SSet.{u}) ⟶ nerve TwoPoints.{u}) :
    boundaryToLastHorn 1 ≫ g ≠ twoPointsBoundary := by
  intro hg
  -- The edges `0 ⟶ 2` and `1 ⟶ 2` of the horn.
  let ι₁ := horn.ι (Fin.last 2) 1 (by decide)
  let ι₀ := horn.ι (Fin.last 2) 0 (by decide)
  have hv₀ : stdSimplex.δ 1 ≫ ι₁ = boundary.ι 1 ≫ boundaryToLastHorn 1 := by
    rw [← cancel_mono (horn 2 (Fin.last 2)).ι, Category.assoc, horn.ι_ι, Category.assoc,
      boundaryToLastHorn_comp_ι, boundary.ι_ι_assoc]
    exact CosimplicialObject.δ_comp_δ_self stdSimplex (i := 1)
  have hv₁ : stdSimplex.δ 1 ≫ ι₀ = boundary.ι 0 ≫ boundaryToLastHorn 1 := by
    rw [← cancel_mono (horn 2 (Fin.last 2)).ι, Category.assoc, horn.ι_ι, Category.assoc,
      boundaryToLastHorn_comp_ι, boundary.ι_ι_assoc]
    exact (CosimplicialObject.δ_comp_δ stdSimplex (i := 0) (j := 1) (by decide)).symm
  have hv₂ : stdSimplex.δ 0 ≫ ι₁ = stdSimplex.δ 0 ≫ ι₀ := by
    rw [← cancel_mono (horn 2 (Fin.last 2)).ι, Category.assoc, horn.ι_ι, Category.assoc,
      horn.ι_ι]
    exact (CosimplicialObject.δ_comp_δ_self stdSimplex (i := 0)).symm
  have hs₀ : stdSimplex.δ 1 ≫ ι₁ ≫ g = pt ⟨.inl ()⟩ := by
    rw [reassoc_of% hv₀, hg, twoPointsBoundary, boundaryOneOfVertices_face]
    rfl
  have hs₁ : stdSimplex.δ 1 ≫ ι₀ ≫ g = pt ⟨.inr ()⟩ := by
    rw [reassoc_of% hv₁, hg, twoPointsBoundary, boundaryOneOfVertices_face]
    rfl
  have h₁ := le_of_edge (ι₁ ≫ g)
  have h₀ := le_of_edge (ι₀ ≫ g)
  rw [hs₀, reassoc_of% hv₂, nerveEquiv_yonedaEquiv_pt] at h₁
  rw [hs₁, nerveEquiv_yonedaEquiv_pt] at h₀
  -- The image `t` of the third vertex lies above both points.
  generalize nerveEquiv (yonedaEquiv (stdSimplex.δ 0 ≫ ι₀ ≫ g)) = t at h₁ h₀
  obtain ⟨t | t⟩ := t
  · exact Sum.not_inr_le_inl (ULift.up_le.1 h₀)
  · exact Sum.not_inl_le_inr (ULift.up_le.1 h₁)

example : ∃ (n : ℕ) (f : (∂Δ[n] : SSet.{u}) ⟶ nerve TwoPoints.{u}),
    ∀ g : (Λ[n + 1, Fin.last (n + 1)] : SSet.{u}) ⟶ nerve TwoPoints.{u},
      boundaryToLastHorn n ≫ g ≠ f :=
  ⟨1, twoPointsBoundary, not_extend_twoPointsBoundary⟩

end FilteredBoundaryHornsTests
