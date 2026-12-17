import HigherToposTheory.Chapter2.LeftFibrationContractibleFibers

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty
open HigherToposTheory
open LeanFormalizations.Quasicategories
open SSet (Edge yonedaEquiv)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeftFibrationContractibleFibersTests

noncomputable section

/-! ### The identity of `Δ[1]` -/

theorem isLeftFibration_id : IsLeftFibration (𝟙 (Δ[1] : SSet.{u})) :=
  (isLeftFibration_iff_leftFibrations _).2 (leftFibrations.id_mem _)

private theorem hasSimplicialHomotopyInverse_of_isIso {A B : SSet.{u}} (f : A ⟶ B) [IsIso f] :
    HasSimplicialHomotopyInverse f :=
  ⟨inv f, ⟨by rw [IsIso.hom_inv_id]; exact SSet.RelativeMorphism.Homotopy.refl _⟩,
    ⟨by rw [IsIso.inv_hom_id]; exact SSet.RelativeMorphism.Homotopy.refl _⟩⟩

-- Each strict fiber of the identity is a point, hence contractible. This does not use
-- that the identity is a trivial Kan fibration.
theorem contractibleFibers_id (t : (Δ[0] : SSet.{u}) ⟶ Δ[1]) :
    HasSimplicialHomotopyInverse (terminal.from (pullback (𝟙 (Δ[1] : SSet.{u})) t)) := by
  have : IsIso (terminal.from (Δ[0] : SSet.{u})) :=
    isIso_of_isTerminal SSet.stdSimplex.isTerminalObj₀ terminalIsTerminal _
  rw [show terminal.from (pullback (𝟙 (Δ[1] : SSet.{u})) t) =
    pullback.snd (𝟙 _) t ≫ terminal.from (Δ[0] : SSet.{u}) from terminal.hom_ext _ _]
  exact hasSimplicialHomotopyInverse_of_isIso _

/-- The nondegenerate edge `0 ⟶ 1` of `Δ[1]`. -/
def walkingEdge : Edge ((Δ[1] : SSet.{u}).δ 1 (yonedaEquiv (𝟙 Δ[1])))
    ((Δ[1] : SSet.{u}).δ 0 (yonedaEquiv (𝟙 Δ[1]))) :=
  Edge.mk' _

-- Transport along `0 ⟶ 1` is invertible because both fibers are contractible.
example : IsIso ((leftFibrationTransport (𝟙 (Δ[1] : SSet.{u})) isLeftFibration_id).map
    (homMk walkingEdge)) :=
  isIso_leftFibrationTransport_map_homMk_of_contractibleFibers _ isLeftFibration_id
    contractibleFibers_id walkingEdge

-- The second proof of Lemma 2.1.3.4 makes the identity a trivial Kan fibration.
example : trivialKanFibrations (𝟙 (Δ[1] : SSet.{u})) :=
  trivialKanFibrations_of_isLeftFibration_of_contractibleFibers_viaTransport _ isLeftFibration_id
    contractibleFibers_id

end

end LeftFibrationContractibleFibersTests
