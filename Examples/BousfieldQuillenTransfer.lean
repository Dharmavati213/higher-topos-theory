module

import HigherToposTheory.Chapter1.AllCofibrantLeftProper
import HigherToposTheory.Chapter1.BousfieldQuillenTransfer
import HigherToposTheory.Chapter1.TrivialModelStructure
import Mathlib.CategoryTheory.Limits.Types.Limits

/-!
# A map inverted by a left Bousfield localization

The inclusion of one element into a two-element set is inverted by the
identity adjunction from the trivial model structure into the one in which
all maps are weak equivalences. The same inclusion is a trivial cofibration
after transferring that adjunction to the localized source, and the original
right adjoint sends the target terminal object to a fibrant object.
-/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty HigherToposTheory

namespace BousfieldQuillenTransferExample

private abbrev SetCat := Type

private abbrev original : ModelCategory SetCat := trivialModelStructure SetCat

@[instance_reducible] private def allWeak : ModelCategory SetCat := by
  letI : CategoryWithCofibrations SetCat := ⟨⊤⟩
  letI : CategoryWithWeakEquivalences SetCat := ⟨⊤⟩
  letI : CategoryWithFibrations SetCat := ⟨isomorphisms SetCat⟩
  exact {
    cm2 := by
      change (⊤ : MorphismProperty SetCat).HasTwoOutOfThreeProperty
      infer_instance
    cm3a := ⟨by intros; trivial⟩
    cm3b := by
      change (isomorphisms SetCat).IsStableUnderRetracts
      infer_instance
    cm3c := ⟨by intros; trivial⟩
    cm4a _ p _ _ hp := by
      have : IsIso p := hp.mem
      infer_instance
    cm4b _ p _ hp _ := by
      have : IsIso p := hp.mem
      infer_instance
    cm5a := ⟨fun {_ Y} f ↦ ⟨{
      Z := Y
      i := f
      p := 𝟙 Y
      hi := by
        change (⊤ : MorphismProperty SetCat) f ∧ (⊤ : MorphismProperty SetCat) f
        trivial
      hp := by change IsIso (𝟙 Y); infer_instance }⟩⟩
    cm5b := ⟨fun {_ Y} f ↦ ⟨{
      Z := Y
      i := f
      p := 𝟙 Y
      hi := by change (⊤ : MorphismProperty SetCat) f; trivial
      hp := ⟨by change IsIso (𝟙 Y); infer_instance,
        by change (⊤ : MorphismProperty SetCat) (𝟙 Y); trivial⟩ }⟩⟩ }

local instance : ModelCategory SetCat := original

private def loc : @LeftBousfieldLocalization SetCat _ original :=
  @LeftBousfieldLocalization.mk SetCat _ original allWeak rfl
    (by change modelWeakEquivalences original ≤ ⊤; exact le_top)

private theorem proper : @IsLeftProper SetCat _ original := by
  let := original
  apply isLeftProper_of_all_cofibrant
  intro X
  exact (isCofibrant_iff _).2 (trivialModelStructure_cofibration SetCat _)

private def oneToTwo : Fin 1 ⟶ Fin 2 := TypeCat.ofHom (fun _ ↦ 0)

private theorem oneToTwo_not_original : ¬ modelWeakEquivalences original oneToTwo := by
  change ¬ IsIso oneToTwo
  intro hi
  obtain ⟨x, hx⟩ := (CategoryTheory.isIso_iff_bijective oneToTwo).1 hi |>.2 (1 : Fin 2)
  have h : (0 : Fin 2) = 1 := hx
  exact (by decide : (0 : Fin 2) ≠ 1) h

example :
    ¬ modelWeakEquivalences original oneToTwo ∧
      modelWeakEquivalences loc.model oneToTwo ∧
      IsIso ((@IsQuillenAdjunction.leftDerived SetCat SetCat _ _ original loc.model
        _ _ _ loc.identityQuillen).map ((modelWeakEquivalences original).Q.map oneToTwo)) ∧
      (letI := loc.model; trivialCofibrations SetCat oneToTwo) ∧
      modelIsFibrant loc.model ((𝟭 SetCat).obj (⊤_ SetCat)) := by
  have selfQuillen : @IsQuillenAdjunction SetCat SetCat _ _ loc.model loc.model
      (𝟭 SetCat) (𝟭 SetCat) Adjunction.id :=
    @IsQuillenAdjunction.mk SetCat SetCat _ _ loc.model loc.model _ _ _
      (fun {_ _} _ hf ↦ hf) (fun {_ _} _ hf ↦ hf)
  have transfer := @bousfieldQuillenTransfer SetCat _ original SetCat _ loc.model
    _ _ _ loc.identityQuillen loc proper
  have hInverts := transfer.1.1 selfQuillen
  have hLocal : modelWeakEquivalences loc.model oneToTwo := trivial
  have hSource : (letI := loc.model; trivialCofibrations SetCat oneToTwo) := ⟨trivial, hLocal⟩
  have hPulls := transfer.2.1 hInverts
  have localQuillen := transfer.1.2 (transfer.2.2 hPulls)
  refine ⟨oneToTwo_not_original, hLocal, hInverts oneToTwo hLocal, ?_, ?_⟩
  · exact @IsQuillenAdjunction.map_trivialCofibration SetCat SetCat _ _ loc.model loc.model
      _ _ _ localQuillen _ _ oneToTwo hSource
  · apply hPulls
    let := loc.model
    apply (isFibrant_iff _).2
    refine ⟨?_⟩
    change IsIso (terminal.from (⊤_ SetCat))
    rw [show terminal.from (⊤_ SetCat) = 𝟙 _ from terminalIsTerminal.hom_ext _ _]
    infer_instance

end BousfieldQuillenTransferExample
