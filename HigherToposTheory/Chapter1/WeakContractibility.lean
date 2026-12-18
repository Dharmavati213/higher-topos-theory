module

public import HigherToposTheory.Chapter1.GeometricKanComparison
public import LeanFormalizations.Quasicategories.WeakContractibility

/-!
# Weak contractibility

The geometric weak contractibility convention from
[HTT p. 19](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=37).
-/

public section

open CategoryTheory Limits SSet
open LeanFormalizations.Quasicategories (toKanHomotopyCategory)
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- A simplicial set `X` is weakly contractible if the map `X ⟶ Δ[0]` is a weak
homotopy equivalence, that is, if its geometric realization is a weak homotopy
equivalence of topological spaces (HTT p. 19). -/
@[expose] def IsWeaklyContractible (X : SSet.{u}) : Prop :=
  simplicialGeometricWeakEquivalences (stdSimplex.isTerminalObj₀.from X)

/-- A map is a geometric weak homotopy equivalence exactly when Kan replacement
inverts it, so weak contractibility can be tested in the simplicial homotopy
category of Kan complexes. -/
theorem isWeaklyContractible_iff_isIso_toKanHomotopyCategory_map (X : SSet.{u}) :
    IsWeaklyContractible X ↔
      IsIso (toKanHomotopyCategory.map (stdSimplex.isTerminalObj₀.from X)) :=
  simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _

/-- Weak contractibility agrees with the shared notion, which uses Kan
replacement and the terminal object of the category of simplicial sets. -/
theorem isWeaklyContractible_iff_shared (X : SSet.{u}) :
    IsWeaklyContractible X ↔ LeanFormalizations.Quasicategories.IsWeaklyContractible X := by
  let e : (Δ[0] : SSet.{u}) ≅ ⊤_ SSet.{u} :=
    stdSimplex.isTerminalObj₀.uniqueUpToIso terminalIsTerminal
  have h : terminal.from X = stdSimplex.isTerminalObj₀.from X ≫ e.hom := terminal.hom_ext _ _
  rw [isWeaklyContractible_iff_isIso_toKanHomotopyCategory_map,
    LeanFormalizations.Quasicategories.IsWeaklyContractible, h, Functor.map_comp]
  exact ⟨fun _ ↦ inferInstance, fun _ ↦ IsIso.of_isIso_comp_right _ (toKanHomotopyCategory.map e.hom)⟩

/-- Weak contractibility is invariant under weak homotopy equivalences. -/
theorem isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences {X Y : SSet.{u}}
    {f : X ⟶ Y} (hf : simplicialGeometricWeakEquivalences f) :
    IsWeaklyContractible X ↔ IsWeaklyContractible Y := by
  have : IsIso (toKanHomotopyCategory.map f) :=
    isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences f hf
  rw [isWeaklyContractible_iff_isIso_toKanHomotopyCategory_map,
    isWeaklyContractible_iff_isIso_toKanHomotopyCategory_map,
    show stdSimplex.isTerminalObj₀.from X = f ≫ stdSimplex.isTerminalObj₀.from Y from
      stdSimplex.isTerminalObj₀.hom_ext _ _, Functor.map_comp]
  exact ⟨fun _ ↦ IsIso.of_isIso_comp_left (toKanHomotopyCategory.map f) _, fun _ ↦ inferInstance⟩

end HigherToposTheory
