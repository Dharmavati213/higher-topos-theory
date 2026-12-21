module

import HigherToposTheory.Chapter7.CoveringNervePresheaf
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
3. Sharp negative controls on topless posets:
   - The 3-element poset `TriPoset = {bot, left, right}` (`⊥ = bot`, no `⊤`), proving property (2)
     for `V₀ = ∅` has no upper bound.
   - The non-constant principal presheaf `χ₁ = representableSimplicialPresheaf (1 : ℕ)` on `ℕ`
     (no greatest element, Hub erratum `#3103`), instantiating `exists_cellularOrderedSimplexModel`,
     showing `Subcomplex.range (M.ι.app (op (⊥ : ℕ))) = ⊤` follows from nonempty supports alone,
     and proving `V₀ = ∅` has no support in `ℕ`.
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

section NonConstantToplessWitness

/-- The Hub `#3103` non-constant input on the topless poset `ℕ`: the principal representable
simplicial presheaf `χ₁` at `1 : ℕ`. -/
private noncomputable abbrev chi1Nat : ℕᵒᵖ ⥤ SSet.{0} :=
  representableSimplicialPresheaf (1 : ℕ)

private theorem isWeaklyContractible_chi1Nat_bot :
    IsWeaklyContractible (chi1Nat.obj (op (⊥ : ℕ))) := by
  rw [isWeaklyContractible_iff_isIso_toKanHomotopyCategory_map]
  have : IsIso (stdSimplex.isTerminalObj₀.from (chi1Nat.obj (op (⊥ : ℕ)))) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro n
    rw [isIso_iff_bijective]
    refine ⟨fun a b _ ↦ ?_, fun y ↦ ?_⟩
    · rcases a with ⟨⟨_⟩⟩; rcases b with ⟨⟨_⟩⟩; rfl
    · refine ⟨ULift.up (PLift.up (Nat.zero_le 1)), ?_⟩
      apply stdSimplex.objEquiv.injective
      ext i
      exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
  infer_instance

/-- Consumer check on the non-constant topless input `χ₁` over `ℕ`: `exists_cellularOrderedSimplexModel`
produces a model whose nonempty supports already force `Subcomplex.range (M.ι.app (op ⊥)) = ⊤`
(the property used in HTT Lemma `7.1.4.2`), while `V₀ = ∅` admits no support in `ℕ`. -/
example :
    ∃ M : CellularOrderedSimplexModel chi1Nat,
      Subcomplex.range (M.ι.app (op (⊥ : ℕ))) = ⊤ ∧
      ¬ ∃ U : ℕ, ∀ U' : ℕ,
          U' ≤ U ↔ orderedSubSimplex (∅ : Finset M.V) ≤ Subcomplex.range (M.ι.app (op U')) := by
  classical
  obtain ⟨M⟩ := exists_cellularOrderedSimplexModel chi1Nat isWeaklyContractible_chi1Nat_bot
  refine ⟨M, ?_, ?_⟩
  · ext n x
    simp only [Subfunctor.top_obj, Set.mem_univ, iff_true]
    let V₀ : Finset M.V := Finset.univ.image (orderedSimplexEquiv n.unop x)
    have hne : V₀.Nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
    obtain ⟨U, hU⟩ := M.hasSupport V₀ hne
    have hle := (hU ⊥).1 bot_le
    exact hle n (fun i ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i))
  · rintro ⟨U, hU⟩
    have := (hU (U + 1)).2 (by rw [orderedSubSimplex_empty]; exact bot_le)
    omega

end NonConstantToplessWitness

end HigherToposTheory.Examples
