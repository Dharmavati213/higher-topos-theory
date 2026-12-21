module

import HigherToposTheory.Chapter7.SimplicialPresheafCellularModel

/-!
# Worked Examples and Negative Controls for HTT Lemma 7.1.4.1 (`SimplicialPresheafCellularModel`)

Concrete instantiations of **HTT Lemma 7.1.4.1**:
1. Positive witness on the 2-element lattice `Bool` (`⊥ = false`, `⊤ = true`) with the constant
   terminal simplicial presheaf `F = const(Δ[0])`, exercising `exists_cellularOrderedSimplexModel`,
   `exists_cellularOrderedSimplexModel_of_orderTop`, `.isCofibrant`, `.homotopyIso`, and the cellular
   trivial-fibration replacement (`cellularPresheaf`, `trivialKanFibration_cellularPresheafTo`,
   `diagramWeakEquivalence_cellularPresheafTo`).
2. Direct positive witness of `(2) ⇒ (3)` (`projectiveCofibrant_of_subConstantOrderedSimplex`)
   on the constant subcomplex `G = const(Δ^{Fin 2})` over `Bool`.
3. Sharp negative control on the 3-element poset `TriPoset = {bot, left, right}` (which has a least
   element `⊥ = bot` but NO greatest element `⊤`), proving that property (2) for `V₀ = ∅` has NO
   upper bound `U : TriPoset` — confirming that restricting property (2) to nonempty finite subsets
   `V₀.Nonempty` (or assuming `[OrderTop B]`) is mathematically sharp.
-/

open CategoryTheory HomotopicalAlgebra Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples

section PositiveWitness

/-- The constant simplicial presheaf `const(Δ[0])` over `Boolᵒᵖ`. -/
private noncomputable def constPointPresheaf : Boolᵒᵖ ⥤ SSet.{0} :=
  (Functor.const Boolᵒᵖ).obj (Δ[0] : SSet.{0})

private theorem isWeaklyContractible_constPoint_bot :
    IsWeaklyContractible (constPointPresheaf.obj (op (⊥ : Bool))) := by
  rw [isWeaklyContractible_iff_isIso_toKanHomotopyCategory_map]
  have hId : stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{0}) = 𝟙 (Δ[0] : SSet.{0}) :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  change IsIso (toKanHomotopyCategory.map (stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{0})))
  rw [hId, toKanHomotopyCategory.map_id]
  infer_instance

/-- **HTT Lemma 7.1.4.1** instantiated on `const(Δ[0]) : Boolᵒᵖ ⥤ SSet.{0}`: there exists a
`CellularOrderedSimplexModel` which is projectively cofibrant in `projectiveKanQuillenModelCategory`
and isomorphic to `const(Δ[0])` in any localization inverting `diagramWeakEquivalences`. -/
example {D : Type _} [Category D] (L : (Boolᵒᵖ ⥤ SSet.{0}) ⥤ D)
    [letI := kanQuillenModelCategory.{0}; L.IsLocalization (diagramWeakEquivalences Boolᵒᵖ SSet.{0})] :
    ∃ M : CellularOrderedSimplexModel constPointPresheaf,
      (letI := projectiveKanQuillenModelCategory.{0} Boolᵒᵖ; IsCofibrant M.F') ∧
      Nonempty (L.obj M.F' ≅ L.obj constPointPresheaf) := by
  obtain ⟨M⟩ := exists_cellularOrderedSimplexModel constPointPresheaf
    isWeaklyContractible_constPoint_bot
  exact ⟨M, M.isCofibrant, ⟨M.homotopyIso L⟩⟩

/-- **HTT Lemma 7.1.4.1 (`[OrderTop B]` variant)** on `Bool`: property (2) holds for EVERY finite
subset `V₀ : Finset M.V`, including `V₀ = ∅` (with `U = true = ⊤`). -/
example :
    ∃ M : CellularOrderedSimplexModel constPointPresheaf,
      ∀ V₀ : Finset M.V,
        ∃ U : Bool, ∀ U' : Bool,
          U' ≤ U ↔ orderedSubSimplex V₀ ≤ Subcomplex.range (M.ι.app (op U')) :=
  exists_cellularOrderedSimplexModel_of_orderTop constPointPresheaf
    isWeaklyContractible_constPoint_bot

/-- Direct witness of the `ℕ`-step cellular trivial-fibration replacement on `const(Δ[0])`. -/
example (U : Bool) :
    SSet.modelCategoryQuillen.I.{0}.rlp ((cellularPresheafTo constPointPresheaf).app (op U)) ∧
    (letI := kanQuillenModelCategory.{0}
     diagramWeakEquivalences Boolᵒᵖ SSet.{0} (cellularPresheafTo constPointPresheaf)) :=
  ⟨trivialKanFibration_cellularPresheafTo constPointPresheaf U,
   diagramWeakEquivalence_cellularPresheafTo constPointPresheaf⟩

/-- Direct witness of `(2) ⇒ (3)` (`projectiveCofibrant_of_subConstantOrderedSimplex`) on the
constant simplicial presheaf `G = const(orderedSimplex (Fin 2))` over `Boolᵒᵖ`. -/
example {I₀ : Boolᵒᵖ ⥤ SSet.{0}} (hI : IsInitial I₀) :
    letI := kanQuillenModelCategory.{0}
    projectiveCofibrations Boolᵒᵖ SSet.{0}
      (hI.to ((Functor.const Boolᵒᵖ).obj (orderedSimplex (Fin 2)))) := by
  let ι : (Functor.const Boolᵒᵖ).obj (orderedSimplex (Fin 2)) ⟶
      (Functor.const Boolᵒᵖ).obj (orderedSimplex (Fin 2)) := 𝟙 _
  refine projectiveCofibrant_of_subConstantOrderedSimplex ι (fun V₀ _ ↦ ⟨⊤, fun U' ↦ ?_⟩) hI
  have hRange : Subcomplex.range (ι.app (op U')) = ⊤ := by
    ext n x
    simp [ι]
  simp [hRange]

end PositiveWitness

section NegativeControl

/-- Three-element poset `{bot, left, right}` with `bot ≤ left`, `bot ≤ right`, and `left`, `right`
incomparable: it has a least element `⊥ = bot`, but NO greatest element `⊤`. -/
private inductive TriPoset : Type where
  | bot
  | left
  | right

private instance : PartialOrder TriPoset where
  le a b := a = TriPoset.bot ∨ a = b
  le_refl _ := Or.inr rfl
  le_trans a b c hab hbc := by
    rcases hab with rfl | rfl
    · exact Or.inl rfl
    · exact hbc
  le_antisymm a b hab hba := by
    rcases hab with rfl | rfl
    · rcases hba with rfl | h
      · rfl
      · exact h.symm
    · rfl

private instance : OrderBot TriPoset where
  bot := TriPoset.bot
  bot_le _ := Or.inl rfl

/-- **Negative control for `V₀ = ∅`**: on `TriPoset` (which satisfies `[PartialOrder TriPoset]`
and `[OrderBot TriPoset]` as assumed in HTT Lemma 7.1.4.1, but lacks a greatest element), NO
`U : TriPoset` can satisfy `∀ U', U' ≤ U ↔ orderedSubSimplex ∅ ≤ Subcomplex.range (ι.app (op U'))`,
for ANY linearly ordered `V` and ANY sub-presheaf `ι : G ⟶ const(orderedSimplex V)`.
Thus restricting property (2) to `V₀.Nonempty` (or assuming `[OrderTop B]`) is sharp. -/
example {V : Type} [LinearOrder V] {G : TriPosetᵒᵖ ⥤ SSet.{0}}
    (ι : G ⟶ (Functor.const TriPosetᵒᵖ).obj (orderedSimplex V)) :
    ¬ ∃ U : TriPoset, ∀ U' : TriPoset,
        U' ≤ U ↔ orderedSubSimplex (∅ : Finset V) ≤ Subcomplex.range (ι.app (op U')) := by
  rintro ⟨U, hU⟩
  have hLeft : TriPoset.left ≤ U := (hU TriPoset.left).2 (by rw [orderedSubSimplex_empty]; exact bot_le)
  have hRight : TriPoset.right ≤ U := (hU TriPoset.right).2 (by rw [orderedSubSimplex_empty]; exact bot_le)
  rcases hLeft with h | rfl
  · cases h
  · rcases hRight with h | h <;> cases h

end NegativeControl

end HigherToposTheory.Examples
