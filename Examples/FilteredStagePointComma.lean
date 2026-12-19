module

import HigherToposTheory.Chapter5.FilteredCofinalPoset.StagePointComma
import LeanFormalizations.Quasicategories.FinalSubcomplexNerve

/-! A nonconstant walking edge of stages has a right cone in the strict point-comma. -/

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open HigherToposTheory
open scoped Simplicial Cardinal

noncomputable section

private abbrev WalkingEdge := (Δ[1] : SSet.{0})
private abbrev LabeledEdge := WalkingEdge ⊗ nerve (Codiscrete ℕ)
private abbrev Stage :=
  LeanFormalizations.Quasicategories.SmallFinalSubcomplex LabeledEdge (ℵ₀ : Cardinal.{0})

private def labeledEdge : WalkingEdge ⟶ LabeledEdge :=
  lift (𝟙 _) (SSet.const (ComposableArrows.mk₀ (Codiscrete.mk (0 : ℕ))))

private theorem labeledEdge_fst : labeledEdge ≫ fst _ _ = 𝟙 WalkingEdge :=
  lift_fst _ _

private def startPoint : (Δ[0] : SSet.{0}) ⟶ LabeledEdge :=
  stdSimplex.δ (1 : Fin 2) ≫ labeledEdge

private theorem labeledEdge_mono : Mono labeledEdge :=
  mono_of_mono_fac labeledEdge_fst

private theorem startPoint_mono : Mono startPoint := by
  constructor
  intro Z f g _
  exact stdSimplex.isTerminalObj₀.hom_ext f g

private theorem isFinal_point (z : (Δ[0] : SSet.{0}) _⦋0⦌) :
    LeanFormalizations.Quasicategories.IsFinal (Δ[0] : SSet.{0}) z := by
  intro n f _
  exact ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩

private def stageOfMono {T : SSet.{0}} [T.Finite] (f : T ⟶ LabeledEdge) [Mono f]
    {z : T _⦋0⦌} (hz : LeanFormalizations.Quasicategories.IsFinal T z) : Stage :=
  ⟨Subcomplex.range f, hasCardinalLT_nonDegenerate_of_epi (Subcomplex.toRange f)
    ((LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff _).2 inferInstance),
    _, hz.map_iso (asIso (Subcomplex.toRange f))⟩

private def firstStage : Stage :=
  letI := startPoint_mono
  stageOfMono startPoint (isFinal_point (stdSimplex.obj₀Equiv.symm 0))

private def secondStage : Stage :=
  letI := labeledEdge_mono
  stageOfMono labeledEdge LeanFormalizations.Quasicategories.isFinal_stdSimplexOne_one

private theorem firstStage_le : firstStage ≤ secondStage :=
  Subfunctor.range_comp_le _ _

private theorem firstStage_ne : firstStage ≠ secondStage := by
  intro h
  let y : WalkingEdge _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
  have hm : labeledEdge.app (op ⦋0⦌) y ∈ secondStage.val.obj (op ⦋0⦌) := ⟨y, rfl⟩
  rw [← h] at hm
  obtain ⟨u, hu⟩ := hm
  let project := (fst WalkingEdge (nerve (Codiscrete ℕ))).app (op ⦋0⦌)
  have hproject (w : WalkingEdge _⦋0⦌) : project (labeledEdge.app (op ⦋0⦌) w) = w :=
    ConcreteCategory.congr_hom (congr_app labeledEdge_fst (op ⦋0⦌)) w
  have hu' : project (labeledEdge.app (op ⦋0⦌) ((stdSimplex.δ (1 : Fin 2)).app _ u)) =
      project (labeledEdge.app (op ⦋0⦌) y) := congrArg (fun z ↦ project z) hu
  rw [hproject, hproject] at hu'
  have he := congrArg stdSimplex.obj₀Equiv hu'
  dsimp only [y] at he
  rw [Equiv.apply_symm_apply] at he
  have : u = (stdSimplex.obj₀Equiv.symm (0 : Fin 1) : (Δ[0] : SSet.{0}) _⦋0⦌) :=
    stdSimplex.obj₀Equiv.injective ((Fin.eq_zero (stdSimplex.obj₀Equiv u : Fin 1)).trans
      (Equiv.apply_symm_apply _ _).symm)
  rw [this] at he
  exact (by decide : (0 : Fin 2) ≠ 1) he

private def stageEdge : WalkingEdge ⟶ nerve Stage :=
  yonedaEquiv.symm (ComposableArrows.mk₁ (homOfLE firstStage_le))

private theorem rightBlock_repeatedStart :
    simplicialJoinInr (Δ[0] : SSet.{0}) WalkingEdge ≫
        (simplicialJoinStdIso 0 1).hom ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 WalkingEdge := by
  rw [← Category.assoc, simplicialJoinStdIso_inr]
  change stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌) ≫
    stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) = 𝟙 (stdSimplex.obj ⦋1⦌)
  have h : AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌ ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 ⦋1⦌ := by
    ext i
    fin_cases i <;> rfl
  rw [← Functor.map_comp, h]
  exact (SSet.stdSimplex.{0}).map_id _

-- The strict comma diagram has the genuine edge firstStage → secondStage on the first
-- projection. The cone restricts to that entire diagram.
example : ∃ (j : nerve Stage ⟶ LabeledEdge) (x : (Δ[0] : SSet.{0}) ⟶ LabeledEdge)
    (d : WalkingEdge ⟶ stagePointComma j x)
    (g : simplicialRightCone WalkingEdge ⟶ stagePointComma j x),
    d ≫ pullback.fst j (simplicialUndercategoryProjection x) = stageEdge ∧
      firstStage ≠ secondStage ∧ simplicialRightConeDiagram.app WalkingEdge ≫ g = d := by
  classical
  choose v hv using fun b : Stage ↦ b.property.2
  obtain ⟨j, hjVertex, hjStage⟩ :=
    LeanFormalizations.Quasicategories.exists_nerve_map_of_final_subcomplexes
      (fun b : Stage ↦ b.val) (fun _ _ hab ↦ hab) v hv
  let a : simplicialLeftCone WalkingEdge ⟶ LabeledEdge :=
    (simplicialJoinStdIso 0 1).hom ≫ stdSimplex.σ (0 : Fin 2) ≫ stageEdge ≫ j
  let x := simplicialJoinInl (Δ[0] : SSet.{0}) WalkingEdge ≫ a
  let s := (simplicialUndercategoryHomEquiv x WalkingEdge).symm ⟨a, rfl⟩
  have hright : s ≫ simplicialUndercategoryProjection x = stageEdge ≫ j := by
    rw [simplicialUndercategoryProjection_homEquiv,
      show (simplicialUndercategoryHomEquiv x WalkingEdge s).val = a from
        congrArg Subtype.val (Equiv.apply_symm_apply _ _)]
    change simplicialJoinInr (Δ[0] : SSet.{0}) WalkingEdge ≫
      (simplicialJoinStdIso 0 1).hom ≫ stdSimplex.σ (0 : Fin 2) ≫ stageEdge ≫ j = _
    simp only [reassoc_of% rightBlock_repeatedStart]
  let d : WalkingEdge ⟶ stagePointComma j x := pullback.lift stageEdge s hright.symm
  have hC := (isKappaFiltered_iff_shared WalkingEdge ℵ₀).2
    (LeanFormalizations.Quasicategories.isKappaFiltered_stdSimplexOne Cardinal.isRegular_aleph0)
  have hc := isKappaFiltered_stagePointComma hC (by rw [Cardinal.mk_nat]) v hv hjVertex hjStage x
  have hSmall : HasCardinalLT WalkingEdge.N (ℵ₀ : Cardinal.{0}) :=
    (LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff _).2 inferInstance
  obtain ⟨g, hg⟩ := hc.2.2 hSmall d
  exact ⟨j, x, d, g, pullback.lift_fst _ _ _, firstStage_ne, hg⟩
