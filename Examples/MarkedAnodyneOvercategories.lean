import HigherToposTheory.Chapter3.MarkedAnodyneOvercategories

/-! HTT Remark 3.1.1.10 and Proposition 3.1.1.11. Run with
`lake env lean -DwarningAsError=true Examples/MarkedAnodyneOvercategories.lean` after building the
Book.

For the identity of `Δ¹` every edge is Cartesian, so `(Δ¹)♭ ⟶ (Δ¹)♯` fails Remark 3.1.1.10 while
`(Δ¹)♮ ⟶ (Δ¹)♯` satisfies it. Proposition 3.1.1.11 is applied to the generators `{1}♭ ⟶ (Δ¹)♯`
and `(Λ²₁)♭ ⟶ (Δ²)♭` of Definition 3.1.1.1. -/

open CategoryTheory Limits MorphismProperty HigherToposTheory HigherToposTheory.MarkedSSet SSet
open scoped Simplicial

universe u

namespace MarkedAnodyneOvercategoriesTests

noncomputable section

-- The nondegenerate edge `𝟙 Δ[1]` of `Δ¹` is not degenerate.
private theorem const_ne_id (x : (Δ[1] : SSet.{u}) _⦋0⦌) :
    (SSet.const x : (Δ[1] : SSet.{u}) ⟶ Δ[1]) ≠ 𝟙 _ := by
  intro h
  have h₀ := congrArg (fun f : (Δ[1] : SSet.{u}) ⟶ Δ[1] ↦ SSet.yonedaEquiv f 0) h
  have h₁ := congrArg (fun f : (Δ[1] : SSet.{u}) ⟶ Δ[1] ↦ SSet.yonedaEquiv f 1) h
  have h₀₁ : SSet.yonedaEquiv (SSet.const x : (Δ[1] : SSet.{u}) ⟶ Δ[1]) 0 =
      SSet.yonedaEquiv (SSet.const x : (Δ[1] : SSet.{u}) ⟶ Δ[1]) 1 := rfl
  have : (0 : Fin 2) = 1 := h₀.symm.trans (h₀₁.trans h₁)
  exact absurd this (by decide)

/-! ### Remark 3.1.1.10 -/

example (Y : MarkedSSet.{u}) {S : SSet.{u}} (p : Y.obj ⟶ S) :
    markedAnodyne.rlp ((sharpHomEquiv Y S).symm p) ↔
      IsCartesianFibration p ∧ ∀ e, e ∈ Y.marked ↔ IsCartesianEdge p e :=
  rlp_markedAnodyne_toSharp_iff Y p

-- `(Δ¹)♮ ⟶ (Δ¹)♯` for the identity of `Δ¹`.
example : markedAnodyne.rlp ((sharpHomEquiv
    (natural (𝟙 (Δ[1] : SSet.{u})) (isCartesianFibration_of_isIso _)) Δ[1]).symm (𝟙 _)) :=
  (rlp_markedAnodyne_toSharp_iff_eq_natural _ _).2 ⟨_, rfl⟩

-- `(Δ¹)♭ ⟶ (Δ¹)♯` fails: the nondegenerate edge is Cartesian for the identity but not marked.
example : ¬ markedAnodyne.rlp ((sharpHomEquiv (flat.obj (Δ[1] : SSet.{u})) Δ[1]).symm (𝟙 _)) := by
  rw [rlp_markedAnodyne_toSharp_iff]
  rintro ⟨-, h⟩
  obtain ⟨x, hx⟩ := (h (𝟙 _)).2 (isCartesianEdge_of_isIso _ _)
  exact const_ne_id x hx

/-! ### Joined lifting problems -/

example {K L A B X S : SSet.{u}} {j : K ⟶ L} {k : A ⟶ B} {p : X ⟶ S}
    (P : JoinLiftingProblem j k p) (h : P.underCommSq.HasLift) : P.HasLift :=
  P.hasLift_of_underCommSq h

example {K L A B X S : SSet.{u}} {j : K ⟶ L} {k : A ⟶ B} {p : X ⟶ S}
    (P : JoinLiftingProblem j k p) :
    P.underBottom ≫ pullback.fst _ _ ≫ simplicialUndercategoryProjection (j ≫ P.leftVertex) =
      simplicialJoinInr K B ≫ P.left :=
  P.underBottom_fst_projection

example {K L A B X S : SSet.{u}} {j : K ⟶ L} {k : A ⟶ B} {q : B ⟶ X} {p : X ⟶ S}
    {x : K ⟶ simplicialOvercategory q} {y : L ⟶ relativeSimplicialOvercategory k q p}
    (sq : CommSq x j (simplicialOvercategoryRelativeComparison k q p) y)
    (h : (JoinLiftingProblem.ofOvercategory sq).HasLift) : sq.HasLift :=
  JoinLiftingProblem.hasLift_of_ofOvercategory sq h

-- The last outer horn case.
example {m n : ℕ} {X S : SSet.{u}} {p : X ⟶ S}
    (P : JoinLiftingProblem (∂Δ[m]).ι (Λ[n + 1, Fin.last (n + 1)]).ι p)
    (h : IsCartesianEdge p (finalEdge n ≫ simplicialJoinInr _ _ ≫ P.left)) : P.HasLift :=
  P.hasLift_of_isCartesianEdge h

/-! ### Proposition 3.1.1.11 -/

example : markedAnodyne.{u} ≤ cartesianUndercategoryMaps.llp :=
  markedAnodyne_le_llp_cartesianUndercategoryMaps

-- Generator (2) for `n = 1`, over the identity of `Δ¹`.
example : trivialKanFibrations (simplicialOvercategoryRelativeComparison
    (lastHornInclusion.{u} 0).hom (𝟙 (Δ[1] : SSet.{u})) (𝟙 Δ[1])) := by
  have : InnerFibration (𝟙 (Δ[1] : SSet.{u})) := ⟨innerFibrations.id_mem _⟩
  exact trivialKanFibrations_simplicialOvercategoryRelativeComparison_of_markedAnodyne
    (markedAnodyne_lastHornInclusion 0) (𝟙 _) (𝟙 _) (fun e _ ↦ isCartesianEdge_of_isIso _ _)

-- An inner horn generator, for the map from `Δ²` to the point. Degenerate edges are Cartesian
-- over a quasicategory (Corollary 2.4.1.6).
example : trivialKanFibrations (simplicialOvercategoryRelativeComparison
    (flat.map Λ[2, 1].ι).hom (𝟙 (Δ[2] : SSet.{u}))
    (stdSimplex.isTerminalObj₀.from (Δ[2] : SSet.{u}))) := by
  have : InnerFibration (stdSimplex.isTerminalObj₀.from (Δ[2] : SSet.{u})) :=
    (quasicategory_iff_of_isTerminal _ stdSimplex.isTerminalObj₀).1 inferInstance
  refine trivialKanFibrations_simplicialOvercategoryRelativeComparison_of_markedAnodyne
    (markedAnodyne_flat_map_horn_ι (by decide) (by decide)) _ (𝟙 _) ?_
  rintro _ ⟨x, rfl⟩
  rw [Category.comp_id]
  exact isPCartesianEdge_const _ x

end

end MarkedAnodyneOvercategoriesTests
