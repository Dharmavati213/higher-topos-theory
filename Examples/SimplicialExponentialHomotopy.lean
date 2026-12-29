module

import HigherToposTheory.Chapter1.SimplicialExponentialHomotopy
import LeanFormalizations.Quasicategories.Isofibrations

/-! The walking isomorphism tests the Kan-target result. The inclusion
of an endpoint into the walking arrow tests restriction with a non-Kan
simplicial source of maps. -/

open CategoryTheory MonoidalClosed MorphismProperty HomotopicalAlgebra
open HigherToposTheory LeanFormalizations.Quasicategories SSet
open CategoryTheory.Limits
open scoped Simplicial SSet.modelCategoryQuillen

namespace SimplicialExponentialHomotopyExamples

private abbrev walkingIso : SSet.{0} := coherentIso

private theorem rlp_collapse :
    (monomorphisms SSet.{0}).rlp (terminal.from walkingIso) :=
  coherentIso.rlp_terminal_from

local instance : walkingIso.KanComplex :=
  (isFibrant_iff_of_isTerminal _ terminalIsTerminal).2
    ((SSet.modelCategoryQuillen.fibration_iff _).2
      (antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ rlp_collapse))

local instance : (⊤_ SSet.{0}).KanComplex := by
  apply (isFibrant_iff_of_isTerminal (terminal.from (⊤_ SSet.{0})) terminalIsTerminal).2
  have h : terminal.from (⊤_ SSet.{0}) = 𝟙 _ := terminalIsTerminal.hom_ext _ _
  rw [h]
  infer_instance

example : simplicialGeometricWeakEquivalences
    ((ihom (Δ[1] : SSet.{0})).map (terminal.from walkingIso)) :=
  simplicialGeometricWeakEquivalences_ihom_map _
    (simplicialGeometricWeakEquivalences_of_homotopyInverse
      (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ rlp_collapse))

example :
    ∃ s : (⊤_ SSet.{0}) ⟶ walkingIso,
      ∃ H : SSet.Homotopy ((ihom (Δ[1] : SSet.{0})).map (terminal.from walkingIso ≫ s))
          ((ihom (Δ[1] : SSet.{0})).map (𝟙 walkingIso)),
        SSet.ι₀ ≫ H.h = (ihom (Δ[1] : SSet.{0})).map (terminal.from walkingIso ≫ s) ∧
        SSet.ι₁ ≫ H.h = (ihom (Δ[1] : SSet.{0})).map (𝟙 walkingIso) := by
  obtain ⟨s, ⟨h⟩, _⟩ := hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ rlp_collapse
  let H := simplicialHomotopyPostcompose (Δ[1] : SSet.{0}) h
  exact ⟨s, H, H.h₀, H.h₁⟩

example : simplicialGeometricWeakEquivalences
    ((pre (Λ[1, (0 : Fin 2)] : (Δ[1] : SSet.{0}).Subcomplex).ι).app walkingIso) :=
  simplicialGeometricWeakEquivalences_pre_app walkingIso
    (simplicialGeometricWeakEquivalences_of_anodyneExtensions (anodyneExtensions.horn_ι 0))

example : simplicialGeometricWeakEquivalences
    ((ihom (Δ[1] : SSet.{0})).map (cgGeometricRealizationAdjunction.unit.app walkingIso)) :=
  simplicialGeometricWeakEquivalences_ihom_map_cgRealizationUnit _ _

end SimplicialExponentialHomotopyExamples
