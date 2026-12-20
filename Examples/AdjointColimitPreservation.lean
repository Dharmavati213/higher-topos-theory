module

import HigherToposTheory.Chapter3.MarkedCartesianFibrations
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.FiberInitialSectionAdjunction
import LeanFormalizations.Quasicategories.SimplicialJoinUnit

/-!
# Examples and negative controls for HTT Proposition 5.2.3.5

1. **Positive witness (`initialSection ⊣ project : Δ[0] ⇄ Δ[1]`)**: The inclusion of the initial
   vertex `0 : Δ[0] ⟶ Δ[1]` is left adjoint to the unique projection `project : Δ[1] ⟶ Δ[0]`
   (a genuinely non-equivalence adjunction).
   - Applying the first clause (`IsQuasicategoryLeftAdjoint.isColimitDiagram_comp`) to the empty
     colimit diagram `(⊥_ SSet) ⋆ Δ[0] ⟶ Δ[0]` yields that `0` is an initial object of `Δ[1]`
     (the composite diagram is a colimit diagram in `Δ[1]`).
   - Applying opposite duality (`IsQuasicategoryLeftAdjoint.op`) produces the dual adjunction
     `projectᵒᵖ ⊣ initialSectionᵒᵖ : Δ[1]ᵒᵖ ⇄ Δ[0]ᵒᵖ`.
   - Applying the second clause (`IsQuasicategoryLeftAdjoint.isLimitDiagram_comp`) to `projectᵒᵖ ⊣
     initialSectionᵒᵖ` shows that `initialSectionᵒᵖ` preserves the terminal object of `Δ[0]ᵒᵖ`
     (a nontrivial limit preservation witness whose target `Δ[1]ᵒᵖ` is non-terminal).
2. **Negative controls (obstructions to admitting adjoints)**:
   - The terminal-vertex inclusion `terminalSection := δ 0 : Δ[0] ⟶ Δ[1]` does **not** preserve
     the empty colimit of `Δ[0]` (because there is no edge `1 → 0` in `Δ[1]`). By HTT
     Proposition 5.2.3.5, `terminalSection` admits **no right adjoint**.
   - Dually, `initialSection := δ 1 : Δ[0] ⟶ Δ[1]` does **not** preserve the empty limit of `Δ[0]`
     (again because there is no edge `1 → 0` in `Δ[1]`). By HTT Proposition 5.2.3.5,
     `initialSection` admits **no left adjoint**.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open scoped Simplicial

namespace AdjointColimitPreservationExamples

noncomputable section

private abbrev project : (Δ[1] : SSet.{0}) ⟶ Δ[0] :=
  stdSimplex.isTerminalObj₀.from _

private abbrev initialSection : (Δ[0] : SSet.{0}) ⟶ Δ[1] := stdSimplex.δ (1 : Fin 2)

private abbrev terminalSection : (Δ[0] : SSet.{0}) ⟶ Δ[1] := stdSimplex.δ (0 : Fin 2)

/-- The nontrivial adjunction `initialSection ⊣ project : Δ[0] ⇄ Δ[1]`. -/
private theorem isQuasicategoryLeftAdjoint_initialSection_project :
    IsQuasicategoryLeftAdjoint initialSection project := by
  let hp := HigherToposTheory.MarkedSSet.isCartesianFibration_toPoint (Δ[1] : SSet.{0})
  let : InnerFibration project := hp.innerFibration
  apply isQuasicategoryLeftAdjoint_of_fiberInitialSection hp initialSection
    (stdSimplex.isTerminalObj₀.hom_ext _ _)
  intro x
  let v := initialSection.app (op ⦋0⦌) x
  let d : (Δ[0] : SSet.{0}) ⟶ Δ[0] := SSet.const (project.app (op ⦋0⦌) v)
  let : IsIso d := by
    rw [stdSimplex.isTerminalObj₀.hom_ext d (𝟙 _)]
    infer_instance
  let e := asIso (pullback.fst project d)
  let y := strictFiberVertex project v rfl
  have hy : e.hom.app (op ⦋0⦌) y = v := strictFiberVertex_fst project v rfl
  have hv : v = stdSimplex.obj₀Equiv.symm 0 := by
    change initialSection.app (op ⦋0⦌) x = _
    rw [initialSection, stdSimplex.δ_one_eq_const]
    rfl
  let : (pullback project d).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd project d)
  change LeanFormalizations.Quasicategories.IsInitial _ y
  apply (SimplicialMap.isHInitial_iff_isInitial y).1
  apply (SimplicialMap.isHInitial_iff_of_iso e y).1
  rw [hy, hv]
  exact isHInitial_stdSimplex_zero

/-- Any cocone into a terminal simplicial set is a colimit diagram. -/
private theorem isColimitDiagram_of_isTerminal {K X : SSet.{0}} (hX : IsTerminal X)
    (pBar : simplicialJoin K (Δ[0] : SSet.{0}) ⟶ X) :
    IsColimitDiagram pBar := by
  rw [IsColimitDiagram, isInfinityColimit_iff_trivialKanFibrations, trivialKanFibrations_iff]
  intro n
  refine ⟨fun {a b} sq ↦ ?_⟩
  let p := simplicialJoinInl K Δ[0] ≫ pBar
  let c := (simplicialUndercategoryVertexEquiv p).symm ⟨pBar, rfl⟩
  let u : simplicialJoin (Δ[0] : SSet.{0}) Δ[n] ⟶ simplicialUndercategory p :=
    (simplicialUndercategoryHomEquiv p (simplicialJoin Δ[0] Δ[n])).symm
      ⟨hX.from _, hX.hom_ext _ _⟩
  let ℓ : Δ[n] ⟶ simplicialUndercategory (SSet.const c : (Δ[0] : SSet.{0}) ⟶ simplicialUndercategory p) :=
    (simplicialUndercategoryHomEquiv (SSet.const c) Δ[n]).symm
      ⟨u, by
        apply (simplicialUndercategoryHomEquiv p Δ[0]).injective
        apply Subtype.ext
        exact hX.hom_ext _ _⟩
  refine CommSq.HasLift.mk' ⟨ℓ, ?_, ?_⟩
  · apply (simplicialUndercategoryHomEquiv (SSet.const c) _).injective
    apply Subtype.ext
    apply (simplicialUndercategoryHomEquiv p _).injective
    apply Subtype.ext
    exact hX.hom_ext _ _
  · apply (simplicialUndercategoryHomEquiv p Δ[n]).injective
    apply Subtype.ext
    exact hX.hom_ext _ _

/-- Any cone into a terminal simplicial set is a limit diagram. -/
private theorem isLimitDiagram_of_isTerminal {K X : SSet.{0}} (hX : IsTerminal X)
    (qBar : simplicialJoin (Δ[0] : SSet.{0}) K ⟶ X) :
    IsLimitDiagram qBar := by
  rw [IsLimitDiagram, isInfinityLimit_iff_trivialKanFibrations, trivialKanFibrations_iff]
  intro n
  refine ⟨fun {a b} sq ↦ ?_⟩
  let p := simplicialJoinInr Δ[0] K ≫ qBar
  let c := (simplicialOvercategoryVertexEquiv p).symm ⟨qBar, rfl⟩
  let u : simplicialJoin (Δ[n] : SSet.{0}) Δ[0] ⟶ simplicialOvercategory p :=
    (simplicialOvercategoryHomEquiv p (simplicialJoin Δ[n] Δ[0])).symm
      ⟨hX.from _, hX.hom_ext _ _⟩
  let ℓ : Δ[n] ⟶ simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{0}) ⟶ simplicialOvercategory p) :=
    (simplicialOvercategoryHomEquiv (SSet.const c) Δ[n]).symm
      ⟨u, by
        apply (simplicialOvercategoryHomEquiv p Δ[0]).injective
        apply Subtype.ext
        exact hX.hom_ext _ _⟩
  refine CommSq.HasLift.mk' ⟨ℓ, ?_, ?_⟩
  · apply (simplicialOvercategoryHomEquiv (SSet.const c) _).injective
    apply Subtype.ext
    apply (simplicialOvercategoryHomEquiv p _).injective
    apply Subtype.ext
    exact hX.hom_ext _ _
  · apply (simplicialOvercategoryHomEquiv p Δ[n]).injective
    apply Subtype.ext
    exact hX.hom_ext _ _

/-! ### Part 1: Positive witnesses for both clauses of HTT Proposition 5.2.3.5 -/

/-- Positive witness (first clause): the left adjoint `initialSection : Δ[0] ⟶ Δ[1]` preserves
the empty colimit diagram `(⊥_ SSet) ⋆ Δ[0] ⟶ Δ[0]`, exhibiting `0` as initial in `Δ[1]`. -/
example :
    let emptyCocone : simplicialJoin (⊥_ SSet.{0}) (Δ[0] : SSet.{0}) ⟶ Δ[0] :=
      stdSimplex.isTerminalObj₀.from _
    IsColimitDiagram (emptyCocone ≫ initialSection) := by
  intro emptyCocone
  have hcolim : IsColimitDiagram emptyCocone :=
    isColimitDiagram_of_isTerminal stdSimplex.isTerminalObj₀ emptyCocone
  exact isQuasicategoryLeftAdjoint_initialSection_project.isColimitDiagram_comp emptyCocone hcolim

/-- Positive witness (opposite duality + second clause): `initialSectionᵒᵖ : Δ[0]ᵒᵖ ⟶ Δ[1]ᵒᵖ` is
right adjoint to `projectᵒᵖ : Δ[1]ᵒᵖ ⟶ Δ[0]ᵒᵖ`, and therefore preserves the empty limit diagram
`Δ[0] ⋆ (⊥_ SSet) ⟶ Δ[0]ᵒᵖ`, exhibiting the vertex `0` as terminal in `Δ[1]ᵒᵖ`. -/
example :
    let : opFunctor.{0}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
    let emptyConeOp : simplicialJoin (Δ[0] : SSet.{0}) (⊥_ SSet.{0}) ⟶ (Δ[0] : SSet.{0}).op :=
      (stdSimplex.isTerminalObj₀.isTerminalObj opFunctor.{0}).from _
    IsLimitDiagram (emptyConeOp ≫ opFunctor.map initialSection) := by
  intro hEq emptyConeOp
  have hTermOp : IsTerminal ((Δ[0] : SSet.{0}).op) :=
    stdSimplex.isTerminalObj₀.isTerminalObj opFunctor
  have hlim : IsLimitDiagram emptyConeOp :=
    isLimitDiagram_of_isTerminal hTermOp emptyConeOp
  exact isQuasicategoryLeftAdjoint_initialSection_project.op.isLimitDiagram_comp emptyConeOp hlim

/-! ### Part 2: Negative controls (non-preservation rules out adjoints) -/

/-- `∂Δ[0]` has no simplices, hence is initial in `SSet`. -/
private def isInitial_boundary_zero :
    IsInitial ((boundary (0 : ℕ) : Subcomplex (Δ[0] : SSet.{0})) : SSet.{0}) := by
  have hbot : (boundary (0 : ℕ) : Subcomplex (Δ[0] : SSet.{0})) = ⊥ := by
    ext d x
    refine ⟨fun hx ↦ ?_, fun hx ↦ False.elim hx⟩
    exact hx (fun i ↦ ⟨0, by omega⟩)
  exact SSet.Subcomplex.isInitialBot.ofIso (SSet.Subcomplex.eqToIso hbot.symm)

/-- There is no edge from `1` to `0` in `Δ[1]`. -/
private theorem no_edge_one_to_zero_deltaOne (e : (Δ[1] : SSet.{0}) ⟶ Δ[1])
    (hsrc : stdSimplex.δ (1 : Fin 2) ≫ e = SSet.const (stdSimplex.obj₀Equiv.symm 1))
    (htgt : stdSimplex.δ (0 : Fin 2) ≫ e = SSet.const (stdSimplex.obj₀Equiv.symm 0)) :
    False := by
  let d := stdSimplex.fullyFaithful.preimage e
  have hd : stdSimplex.map d = e := stdSimplex.fullyFaithful.map_preimage e
  have h0 : d.toOrderHom 0 = 1 := by
    have h : stdSimplex.map (SimplexCategory.δ (1 : Fin 2) ≫ d) =
        stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) := by
      rw [Functor.map_comp, hd]
      exact hsrc.trans stdSimplex.δ_zero_eq_const.symm
    have h' := stdSimplex.fullyFaithful.map_injective h
    have h'' := congrArg (fun f : ⦋0⦌ ⟶ ⦋1⦌ ↦ f.toOrderHom 0) h'
    exact h''
  have h1 : d.toOrderHom 1 = 0 := by
    have h : stdSimplex.map (SimplexCategory.δ (0 : Fin 2) ≫ d) =
        stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) := by
      rw [Functor.map_comp, hd]
      exact htgt.trans stdSimplex.δ_one_eq_const.symm
    have h' := stdSimplex.fullyFaithful.map_injective h
    have h'' := congrArg (fun f : ⦋0⦌ ⟶ ⦋1⦌ ↦ f.toOrderHom 0) h'
    exact h''
  have hle : d.toOrderHom 0 ≤ d.toOrderHom 1 := d.toOrderHom.monotone (by decide)
  rw [h0, h1] at hle
  exact (by decide : ¬ ((1 : Fin 2) ≤ 0)) hle

/-- Negative control (first clause): `terminalSection := δ 0 : Δ[0] ⟶ Δ[1]` does not preserve the
empty colimit of `Δ[0]`, and therefore admits no right adjoint. -/
example (g : (Δ[1] : SSet.{0}) ⟶ Δ[0]) :
    ¬ IsQuasicategoryLeftAdjoint terminalSection g := by
  intro hAdj
  let emptyCocone : simplicialJoin (⊥_ SSet.{0}) (Δ[0] : SSet.{0}) ⟶ Δ[0] :=
    stdSimplex.isTerminalObj₀.from _
  have hcolim : IsColimitDiagram emptyCocone :=
    isColimitDiagram_of_isTerminal stdSimplex.isTerminalObj₀ emptyCocone
  have hpres : IsColimitDiagram (emptyCocone ≫ terminalSection) :=
    hAdj.isColimitDiagram_comp emptyCocone hcolim
  -- Extract an edge `1 → 0` in `Δ[1]` from the trivial Kan fibration at `n = 0`
  rw [IsColimitDiagram, isInfinityColimit_iff_trivialKanFibrations, trivialKanFibrations_iff] at hpres
  let p := simplicialJoinInl (⊥_ SSet.{0}) Δ[0] ≫ (emptyCocone ≫ terminalSection)
  let c := (simplicialUndercategoryVertexEquiv p).symm ⟨emptyCocone ≫ terminalSection, rfl⟩
  let v0U : (Δ[0] : SSet.{0}) ⟶ simplicialUndercategory p :=
    (simplicialUndercategoryHomEquiv p Δ[0]).symm
      ⟨stdSimplex.isTerminalObj₀.from _ ≫ SSet.const (stdSimplex.obj₀Equiv.symm 0),
        initialIsInitial.hom_ext _ _⟩
  let sq : CommSq (isInitial_boundary_zero.to _) (boundary 0).ι
      (simplicialUndercategoryProjection (SSet.const c : (Δ[0] : SSet.{0}) ⟶
        simplicialUndercategory p)) v0U :=
    ⟨isInitial_boundary_zero.hom_ext _ _⟩
  have := hpres 0
  obtain ⟨⟨l⟩⟩ := HasLiftingProperty.sq_hasLift sq
  let edgeU : (Δ[1] : SSet.{0}) ⟶ simplicialUndercategory p :=
    (simplicialJoinStdIso 0 0).inv ≫
      (simplicialUndercategoryHomEquiv (SSet.const c) Δ[0] l.l).val
  let edge : (Δ[1] : SSet.{0}) ⟶ Δ[1] := edgeU ≫ simplicialUndercategoryProjection p
  refine no_edge_one_to_zero_deltaOne edge ?_ ?_
  · have h1 : stdSimplex.δ (1 : Fin 2) ≫ edgeU = SSet.const c := by
      dsimp only [edgeU]
      rw [← Category.assoc]
      have hδ1 : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
          simplicialJoinInl (Δ[0] : SSet.{0}) Δ[0] := by
        rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl]
        apply SSet.yonedaEquiv.injective; ext i; fin_cases i; rfl
      rw [hδ1, (simplicialUndercategoryHomEquiv (SSet.const c) Δ[0] l.l).property]
    rw [← Category.assoc, h1]
    have hc : (SSet.const c : (Δ[0] : SSet.{0}) ⟶ simplicialUndercategory p) ≫
        simplicialUndercategoryProjection p = SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
      rw [simplicialUndercategoryProjection_homEquiv, ← SSet.yonedaEquiv_symm_zero,
        ← simplicialUndercategoryVertexEquiv_apply_val]
      dsimp only [c]
      rw [Equiv.apply_symm_apply]
      change (simplicialJoinInr (⊥_ SSet.{0}) Δ[0] ≫ emptyCocone) ≫ terminalSection = _
      rw [stdSimplex.isTerminalObj₀.hom_ext (simplicialJoinInr _ _ ≫ emptyCocone) (𝟙 _),
        Category.id_comp, terminalSection, stdSimplex.δ_zero_eq_const]
    exact hc
  · have h0 : stdSimplex.δ (0 : Fin 2) ≫ edgeU = v0U := by
      dsimp only [edgeU]
      rw [← Category.assoc]
      have hδ0 : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
          simplicialJoinInr (Δ[0] : SSet.{0}) Δ[0] := by
        rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr]
        apply SSet.yonedaEquiv.injective; ext i; fin_cases i; rfl
      rw [hδ0, ← simplicialUndercategoryProjection_homEquiv, l.fac_right]
    rw [← Category.assoc, h0, simplicialUndercategoryProjection_homEquiv]
    dsimp only [v0U]
    rw [Equiv.apply_symm_apply]
    change simplicialJoinInr (⊥_ SSet.{0}) Δ[0] ≫
        (stdSimplex.isTerminalObj₀.from _ ≫ SSet.const (stdSimplex.obj₀Equiv.symm 0)) = _
    rw [← Category.assoc, SSet.comp_const]

/-- Negative control (second clause): `initialSection := δ 1 : Δ[0] ⟶ Δ[1]` does not preserve the
empty limit of `Δ[0]`, and therefore admits no left adjoint. -/
example (f : (Δ[1] : SSet.{0}) ⟶ Δ[0]) :
    ¬ IsQuasicategoryLeftAdjoint f initialSection := by
  intro hAdj
  let emptyCone : simplicialJoin (Δ[0] : SSet.{0}) (⊥_ SSet.{0}) ⟶ Δ[0] :=
    stdSimplex.isTerminalObj₀.from _
  have hlim : IsLimitDiagram emptyCone :=
    isLimitDiagram_of_isTerminal stdSimplex.isTerminalObj₀ emptyCone
  have hpres : IsLimitDiagram (emptyCone ≫ initialSection) :=
    hAdj.isLimitDiagram_comp emptyCone hlim
  rw [IsLimitDiagram, isInfinityLimit_iff_trivialKanFibrations, trivialKanFibrations_iff] at hpres
  let p := simplicialJoinInr Δ[0] (⊥_ SSet.{0}) ≫ (emptyCone ≫ initialSection)
  let c := (simplicialOvercategoryVertexEquiv p).symm ⟨emptyCone ≫ initialSection, rfl⟩
  let v1O : (Δ[0] : SSet.{0}) ⟶ simplicialOvercategory p :=
    (simplicialOvercategoryHomEquiv p Δ[0]).symm
      ⟨stdSimplex.isTerminalObj₀.from _ ≫ SSet.const (stdSimplex.obj₀Equiv.symm 1),
        initialIsInitial.hom_ext _ _⟩
  let sq : CommSq (isInitial_boundary_zero.to _) (boundary 0).ι
      (simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{0}) ⟶
        simplicialOvercategory p)) v1O :=
    ⟨isInitial_boundary_zero.hom_ext _ _⟩
  have := hpres 0
  obtain ⟨⟨l⟩⟩ := HasLiftingProperty.sq_hasLift sq
  let edgeO : (Δ[1] : SSet.{0}) ⟶ simplicialOvercategory p :=
    (simplicialJoinStdIso 0 0).inv ≫
      (simplicialOvercategoryHomEquiv (SSet.const c) Δ[0] l.l).val
  let edge : (Δ[1] : SSet.{0}) ⟶ Δ[1] := edgeO ≫ simplicialOvercategoryProjection p
  refine no_edge_one_to_zero_deltaOne edge ?_ ?_
  · have h1 : stdSimplex.δ (1 : Fin 2) ≫ edgeO = v1O := by
      dsimp only [edgeO]
      rw [← Category.assoc]
      have hδ1 : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
          simplicialJoinInl (Δ[0] : SSet.{0}) Δ[0] := by
        rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl]
        apply SSet.yonedaEquiv.injective; ext i; fin_cases i; rfl
      rw [hδ1, ← simplicialOvercategoryProjection_homEquiv, l.fac_right]
    rw [← Category.assoc, h1, simplicialOvercategoryProjection_homEquiv]
    dsimp only [v1O]
    rw [Equiv.apply_symm_apply]
    change simplicialJoinInl (Δ[0] : SSet.{0}) (⊥_ SSet.{0}) ≫
        (stdSimplex.isTerminalObj₀.from _ ≫ SSet.const (stdSimplex.obj₀Equiv.symm 1)) = _
    rw [← Category.assoc, SSet.comp_const]
  · have h0 : stdSimplex.δ (0 : Fin 2) ≫ edgeO = SSet.const c := by
      dsimp only [edgeO]
      rw [← Category.assoc]
      have hδ0 : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
          simplicialJoinInr (Δ[0] : SSet.{0}) Δ[0] := by
        rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr]
        apply SSet.yonedaEquiv.injective; ext i; fin_cases i; rfl
      rw [hδ0, (simplicialOvercategoryHomEquiv (SSet.const c) Δ[0] l.l).property]
    rw [← Category.assoc, h0]
    have hc : (SSet.const c : (Δ[0] : SSet.{0}) ⟶ simplicialOvercategory p) ≫
        simplicialOvercategoryProjection p = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
      rw [simplicialOvercategoryProjection_homEquiv, ← SSet.yonedaEquiv_symm_zero,
        ← simplicialOvercategoryVertexEquiv_apply_val]
      dsimp only [c]
      rw [Equiv.apply_symm_apply]
      change (simplicialJoinInl Δ[0] (⊥_ SSet.{0}) ≫ emptyCone) ≫ initialSection = _
      rw [stdSimplex.isTerminalObj₀.hom_ext (simplicialJoinInl _ _ ≫ emptyCone) (𝟙 _),
        Category.id_comp, initialSection, stdSimplex.δ_one_eq_const]
    exact hc

end

end AdjointColimitPreservationExamples
