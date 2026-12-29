module

public import HigherToposTheory.Chapter1.ProjectiveDiagramModel
public import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
public import HigherToposTheory.Chapter1.RealizedWhitehead
public import HigherToposTheory.Chapter2.JoyalModelCategory

import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory.Chapter1.SimplicialLocalizedVertices
import HigherToposTheory.Chapter4.SingularGroupoidCompletion
import LeanFormalizations.Quasicategories.CategoricalAnodyneRestriction
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# The Kan and Joyal model structures

[HTT Remark A.2.7.4, printed p. 829](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=847).
The two model structures on simplicial sets share their cofibrations. The
identity is left Quillen from the Joyal model to the Kan model. The collapse
of the standard 2-simplex distinguishes both of the other morphism classes.
-/

public section

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory

universe u

set_option quotPrecheck false in
local notation "Cof[" M "]" => @cofibrations SSet _ (M).categoryWithCofibrations
set_option quotPrecheck false in
local notation "W[" M "]" => @weakEquivalences SSet _ (M).categoryWithWeakEquivalences
set_option quotPrecheck false in
local notation "Fib[" M "]" => @fibrations SSet _ (M).categoryWithFibrations
set_option quotPrecheck false in
local notation "TrivCof[" M "]" =>
  @trivialCofibrations SSet _ (M).categoryWithCofibrations (M).categoryWithWeakEquivalences

/-- The Kan model uses the source's test on the actual geometric realization map. -/
theorem kanQuillen_weakEquivalence_iff_realization_homotopyEquiv {X Y : SSet.{u}}
    (f : X ⟶ Y) :
    W[kanQuillenModelCategory.{u}] f ↔ ∃ e : ContinuousMap.HomotopyEquiv (toTop.obj X) (toTop.obj Y),
      e.toFun = (toTop.map f).hom := by
  change IsWeakHomotopyEquivalence (toTop.map f).hom ↔ _
  constructor
  · intro h
    exact ⟨realizedWhitehead _ h, realizedWhitehead_toFun _ h⟩
  · rintro ⟨e, he⟩
    rw [← he]
    exact isWeakHomotopyEquivalence_of_homotopyInverse e.toFun e.invFun
      e.left_inv.some e.right_inv.some

/-- Both models have the same cofibrations. -/
theorem joyal_kanQuillen_cofibrations : Cof[joyalModelCategory.{u}] = Cof[kanQuillenModelCategory.{u}] :=
  joyalModelCategory_classes.{u}.1.trans SSet.modelCategoryQuillen.cofibrations_eq.symm

/-- The identity preserves weak equivalences from the Joyal model to the Kan model. -/
theorem joyal_weakEquivalences_le_kanQuillen :
    W[joyalModelCategory.{u}] ≤ W[kanQuillenModelCategory.{u}] := by
  rw [joyalModelCategory_classes.{u}.2.1]
  intro X Y f hf
  exact (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f).2
    (isIso_toKanHomotopyCategory_map_of_categoricalEquivalences hf)

/-- The actual identity adjunction is Quillen from Joyal to Kan–Quillen. -/
theorem joyal_kanQuillen_identity_isQuillen :
    @IsQuillenAdjunction SSet.{u} SSet.{u} _ _
      joyalModelCategory.{u} kanQuillenModelCategory.{u} _ _ Adjunction.id := by
  refine @IsQuillenAdjunction.mk _ _ _ _ joyalModelCategory.{u} kanQuillenModelCategory.{u}
    _ _ Adjunction.id ?_ ?_
  · intro X Y f hf
    exact joyal_kanQuillen_cofibrations ▸ hf
  · intro X Y f hf
    exact ⟨joyal_kanQuillen_cofibrations ▸ hf.1, joyal_weakEquivalences_le_kanQuillen _ hf.2⟩

/-- The right adjoint preserves fibrations from the Kan model to the Joyal model. -/
theorem kanQuillen_fibrations_le_joyal :
    Fib[kanQuillenModelCategory.{u}] ≤ Fib[joyalModelCategory.{u}] := by
  have h : TrivCof[joyalModelCategory.{u}] ≤ TrivCof[kanQuillenModelCategory.{u}] :=
    fun _ _ f hf ↦ @IsQuillenAdjunction.map_trivialCofibration SSet.{u} SSet.{u} _ _
      joyalModelCategory.{u} kanQuillenModelCategory.{u} _ _ Adjunction.id
      joyal_kanQuillen_identity_isQuillen _ _ f hf
  have hJ : TrivCof[joyalModelCategory.{u}].rlp = Fib[joyalModelCategory.{u}] := by
    let := joyalModelCategory.{u}
    exact trivialCofibrations_rlp _
  have hK : TrivCof[kanQuillenModelCategory.{u}].rlp = Fib[kanQuillenModelCategory.{u}] := by
    let := kanQuillenModelCategory.{u}
    exact trivialCofibrations_rlp _
  rw [← hJ, ← hK]
  exact antitone_rlp h

/-- The map to the point from the standard 2-simplex is a Kan weak equivalence
and a Joyal fibration. It separates the two models in both classes. -/
theorem kanJoyalModelComparison_collapse :
    let p : (Δ[2] : SSet.{u}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _
    W[kanQuillenModelCategory.{u}] p ∧ ¬ W[joyalModelCategory.{u}] p ∧
      Fib[joyalModelCategory.{u}] p ∧ ¬ Fib[kanQuillenModelCategory.{u}] p := by
  dsimp only
  let p : (Δ[2] : SSet.{u}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _
  have hTerminal : categoricalFibrations (terminal.from (Δ[2] : SSet.{u})) := by
    let e := stdSimplex.isoNerve.{u} 2
    rw [show terminal.from (Δ[2] : SSet.{u}) = e.hom ≫ terminal.from _ from
      terminalIsTerminal.hom_ext _ _]
    exact categoricalFibrations.comp_mem _ _ (categoricalFibrations.of_isIso e.hom)
      ((quasicategory_iff_categoricalFibrations_terminal_from _).1 inferInstance)
  let : (Δ[2] : SSet.{u}).Quasicategory :=
    (quasicategory_iff_categoricalFibrations_terminal_from _).2 hTerminal
  have hKan : ¬ (Δ[2] : SSet.{u}).KanComplex := by
    intro h
    let s : (Δ[1] : SSet.{u}) ⟶ Δ[2] := stdSimplex.δ (1 : Fin 3)
    let r : (Δ[2] : SSet.{u}) ⟶ Δ[1] := stdSimplex.σ (1 : Fin 2)
    have hsr : s ≫ r = 𝟙 _ := stdSimplex.δ_comp_σ_self' (by decide)
    let := kanQuillenModelCategory.{u}
    let q : (Δ[1] : SSet.{u}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _
    have hp : Fibration p := (isFibrant_iff_of_isTerminal _ stdSimplex.isTerminalObj₀).1 h
    let ret : RetractArrow q p :=
      { i := Arrow.homMk s (𝟙 _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
        r := Arrow.homMk r (𝟙 _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
        retract := by ext <;> simp [hsr] }
    exact not_kanComplex_stdSimplex_one
      ((isFibrant_iff_of_isTerminal _ stdSimplex.isTerminalObj₀).2
        ((fibration_iff q).2 (of_retract ret (mem_fibrations p))))
  refine ⟨simplicialGeometricWeakEquivalences_stdSimplex p, ?_, ?_, ?_⟩
  · rw [joyalModelCategory_classes.{u}.2.1]
    let := kanComplex_standardPoint.{u}
    exact fun hf ↦ hKan ((categoricalEquivalences_iff_kanComplex_and_isIso p).1 hf).1
  · rw [joyalModelCategory_classes.{u}.2.2]
    let e := stdSimplex.isTerminalObj₀.uniqueUpToIso terminalIsTerminal
    have hp : p ≫ e.hom = terminal.from _ := terminalIsTerminal.hom_ext _ _
    exact (categoricalFibrations.cancel_right_of_respectsIso _ _).1
      (hp.symm ▸ hTerminal)
  · intro hp
    let := kanQuillenModelCategory.{u}
    exact hKan ((isFibrant_iff_of_isTerminal _ stdSimplex.isTerminalObj₀).2
      ((fibration_iff p).2 hp))

/-- HTT A.2.7.4 for the two actual model structures. -/
theorem kanJoyalModelComparison :
    Cof[joyalModelCategory.{u}] = Cof[kanQuillenModelCategory.{u}] ∧
      W[joyalModelCategory.{u}] < W[kanQuillenModelCategory.{u}] ∧
      Fib[kanQuillenModelCategory.{u}] < Fib[joyalModelCategory.{u}] := by
  obtain ⟨hwK, hwJ, hfJ, hfK⟩ := kanJoyalModelComparison_collapse.{u}
  exact ⟨joyal_kanQuillen_cofibrations,
    lt_of_le_not_ge joyal_weakEquivalences_le_kanQuillen (fun h ↦ hwJ (h _ hwK)),
    lt_of_le_not_ge kanQuillen_fibrations_le_joyal (fun h ↦ hfK (h _ hfJ))⟩

end HigherToposTheory
