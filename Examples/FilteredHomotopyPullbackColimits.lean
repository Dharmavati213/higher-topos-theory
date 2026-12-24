module

import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
import HigherToposTheory.Chapter5.FilteredHomotopyPullbackColimits

open CategoryTheory HigherToposTheory HomotopicalAlgebra Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped SSet.modelCategoryQuillen

namespace FilteredHomotopyPullbackColimitsExamples

noncomputable section

private def middleTerminal : IsTerminal WalkingCospan.one :=
  IsTerminal.ofUniqueHom (fun
    | .left => WalkingCospan.Hom.inl
    | .right => WalkingCospan.Hom.inr
    | .one => 𝟙 _) (fun _ _ ↦ Subsingleton.elim _ _)

local instance : IsFiltered WalkingCospan := IsFiltered.of_isTerminal _ middleTerminal

private abbrev Point : SSet.{0} := (SimplicialObject.const (Type 0)).obj PUnit
private abbrev Bits : SSet.{0} := (SimplicialObject.const (Type 0)).obj Bool

private def bit (b : Bool) : Point ⟶ Bits :=
  (SimplicialObject.const (Type 0)).map (↾fun _ ↦ b)

private def stage : WalkingCospan ⥤ SSet.{0} := cospan (bit false) (bit true)

private def leftCone : WithTerminal WalkingCospan ⥤ SSet.{0} :=
  WithTerminal.lift stage (coconeOfDiagramTerminal middleTerminal stage).ι.app
    (fun _ _ f ↦ (coconeOfDiagramTerminal middleTerminal stage).w f)

private abbrev rightCone : WithTerminal WalkingCospan ⥤ SSet.{0} :=
  (Functor.const _).obj Bits

private abbrev baseCone : WithTerminal WalkingCospan ⥤ SSet.{0} :=
  (Functor.const _).obj (⊤_ SSet.{0})

private def collapse (F : WithTerminal WalkingCospan ⥤ SSet.{0}) : F ⟶ baseCone where
  app j := terminal.from (F.obj j)
  naturality _ _ _ := terminal.hom_ext _ _

private theorem leftKan (i : WithTerminal WalkingCospan) : (leftCone.obj i).KanComplex := by
  rcases i with (i | _)
  · rcases i with (_ | ⟨_ | _⟩)
    · exact kanComplex_const Bool
    · exact kanComplex_const PUnit
    · exact kanComplex_const PUnit
  · exact kanComplex_const Bool

private theorem isIso_comparison_of_middle {F : WithTerminal WalkingCospan ⥤ SSet.{0}}
    [IsIso (F.map (WithTerminal.homFrom WalkingCospan.one))] :
    IsIso (withTerminalComparison F) := by
  let : IsIso (colimit.ι (WithTerminal.incl ⋙ F) WalkingCospan.one) :=
    (colimit.isColimit _).isIso_ι_app_of_isTerminal _ middleTerminal
  let : IsIso (colimit.ι (WithTerminal.incl ⋙ F) WalkingCospan.one ≫
      withTerminalComparison F) := by rw [ι_withTerminalComparison]; infer_instance
  exact IsIso.of_isIso_comp_left (colimit.ι (WithTerminal.incl ⋙ F) WalkingCospan.one) _

private abbrev f := collapse leftCone
private abbrev g := collapse rightCone
private abbrev P := pullback f g

private def fibrantCospan : KanDiagramCospanReplacement f g where
  left := leftCone
  right := rightCone
  base := baseCone
  leftLeg := f
  rightLeg := g
  leftUnit := 𝟙 _
  rightUnit := 𝟙 _
  baseUnit := 𝟙 _
  left_comm := by simp
  right_comm := by simp
  kan_base _ := by
    change (⊤_ SSet.{0}).KanComplex
    let : IsIso (terminal.from (⊤_ SSet.{0})) :=
      isIso_of_isTerminal terminalIsTerminal terminalIsTerminal _
    exact (isFibrant_iff _).2 inferInstance
  fibration_left i := (isFibrant_iff _).1 (leftKan i)
  fibration_right _ := (isFibrant_iff _).1 (kanComplex_const Bool)
  weak_left _ := simplicialGeometricWeakEquivalences_of_isIso_toKanHomotopyCategory_map _ inferInstance
  weak_right _ := simplicialGeometricWeakEquivalences_of_isIso_toKanHomotopyCategory_map _ inferInstance
  weak_base _ := simplicialGeometricWeakEquivalences_of_isIso_toKanHomotopyCategory_map _ inferInstance

private theorem originalHomotopyPullback :
    IsProjectiveKanHomotopyPullback (IsPullback.of_hasPullback f g).toCommSq := by
  apply (isProjectiveKanHomotopyPullback_iff_gap _ fibrantCospan).2
  have h : fibrantCospan.gap (IsPullback.of_hasPullback f g).toCommSq = 𝟙 P := by
    apply pullback.hom_ext
    · rw [KanDiagramCospanReplacement.gap, pullback.lift_fst]
      change pullback.fst f g ≫ 𝟙 _ = 𝟙 _ ≫ pullback.fst f g
      simp
    · rw [KanDiagramCospanReplacement.gap, pullback.lift_snd]
      change pullback.snd f g ≫ 𝟙 _ = 𝟙 _ ≫ pullback.snd f g
      simp
  rw [h]
  intro i
  change simplicialGeometricWeakEquivalences (𝟙 (P.obj i))
  exact simplicialGeometricWeakEquivalences_of_isIso_toKanHomotopyCategory_map _ inferInstance

-- The two outer objects map to distinct vertices of the original given apex.
example : leftCone.map (WithTerminal.homFrom WalkingCospan.left) ≠
    leftCone.map (WithTerminal.homFrom WalkingCospan.right) := by
  intro h
  have e : false = true := ConcreteCategory.congr_hom (NatTrans.congr_app h (op (SimplexCategory.mk 0))) PUnit.unit
  contradiction

private theorem originalConeIsHomotopyColimit : IsProjectiveKanHomotopyColimit P := by
  let : IsIso (leftCone.map (WithTerminal.homFrom WalkingCospan.one)) := by
    change IsIso (stage.map (middleTerminal.from WalkingCospan.one))
    rw [show middleTerminal.from WalkingCospan.one = 𝟙 _ from Subsingleton.elim _ _]
    infer_instance
  let : IsIso (rightCone.map (WithTerminal.homFrom WalkingCospan.one)) := by
    change IsIso (𝟙 Bits)
    infer_instance
  let : IsIso (baseCone.map (WithTerminal.homFrom WalkingCospan.one)) := by
    change IsIso (𝟙 (⊤_ SSet.{0}))
    infer_instance
  let := isIso_comparison_of_middle (F := leftCone)
  let := isIso_comparison_of_middle (F := rightCone)
  let := isIso_comparison_of_middle (F := baseCone)
  exact isProjectiveKanHomotopyColimit_of_homotopyPullback
    (IsPullback.of_hasPullback f g).toCommSq
    ((isProjectiveKanQuillenHomotopyPullback_iff _).2 originalHomotopyPullback)
    ((isProjectiveKanHomotopyColimit_iff leftCone).2
      (simplicialGeometricWeakEquivalences_of_isIso_toKanHomotopyCategory_map _ inferInstance))
    ((isProjectiveKanHomotopyColimit_iff rightCone).2
      (simplicialGeometricWeakEquivalences_of_isIso_toKanHomotopyCategory_map _ inferInstance))
    ((isProjectiveKanHomotopyColimit_iff baseCone).2
      (simplicialGeometricWeakEquivalences_of_isIso_toKanHomotopyCategory_map _ inferInstance))

-- The fourth comparison has the specified projection on the left stage.
example : simplicialGeometricWeakEquivalences (withTerminalComparison P) ∧
    colimit.ι (WithTerminal.incl ⋙ P) WalkingCospan.left ≫ withTerminalComparison P ≫
        (pullback.fst f g).app WithTerminal.star =
      (pullback.fst f g).app (.of WalkingCospan.left) ≫ bit false := by
  refine ⟨(isProjectiveKanHomotopyColimit_iff P).1 originalConeIsHomotopyColimit, ?_⟩
  rw [← withTerminalComparison_naturality (pullback.fst f g), ι_colimMap_assoc,
    ι_withTerminalComparison]
  rfl

end

end FilteredHomotopyPullbackColimitsExamples
