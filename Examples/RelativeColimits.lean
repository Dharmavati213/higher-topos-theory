import HigherToposTheory.Chapter2.NerveLeftFibrations
import HigherToposTheory.Chapter2.MinimalInnerFibrations
import HigherToposTheory.Chapter4.RelativeColimits
import LeanFormalizations.Quasicategories.CategoricalEquivalenceCoproducts
import LeanFormalizations.Quasicategories.CocartesianInverseEdges

/-! Concrete positive witnesses and negative controls for HTT §4.3.1 (Definition 4.3.1.1,
Examples 4.3.1.3–4.3.1.4, and Proposition 4.3.1.5). Run with
`lake env lean -DwarningAsError=true Examples/RelativeColimits.lean` after building the Book.

Witnesses covered:
- **Example 4.3.1.3** (positive and negative): in `Δ[1]` over `⊤_ SSet` and `Δ[0]`, the degenerate
  edge `0 ⟶ 0` is a relative colimit (and `IsColimitDiagram` and `SimplicialMap.IsHInitial`), while
  the non-degenerate edge `0 ⟶ 1` is not a relative colimit (since `1` has no morphism back to `0`).
- **Example 4.3.1.4** (positive and negative over a non-terminal base): for the left fibration
  `nerveMap F : nerve WalkingCospan ⟶ nerve (Fin 2)` sending `left, right ↦ 0` and `one ↦ 1`, the
  non-degenerate edge `inl : left ⟶ one` is `p`-coCartesian and therefore a `p`-colimit. For the
  product projection `snd : Δ[1] ⊗ Δ[1] ⟶ Δ[1]`, the vertical edge `(0, 0) ⟶ (0, 1)` over `0` is
  not a relative colimit (proved via Proposition 4.3.1.5(4) by pullback to the fiber over `0`).
- **Proposition 4.3.1.5(1)**: for the non-isomorphism trivial Kan fibration
  `fst : Δ[1] ⊗ coherentIso ⟶ Δ[1]`, even a lift of the non-colimit edge `0 ⟶ 1` is a relative
  colimit.
- **Proposition 4.3.1.5(2)**: for `nerve WalkingCospan ⟶ nerve (Fin 2) ⟶ ⊤_ SSet`, the degenerate
  edge at `left` maps to a colimit `0 ⟶ 0` in `nerve (Fin 2)` and satisfies the equivalence.
- **Proposition 4.3.1.5(3)**: two distinct (`diag0 ≠ diag1`) yet equivalent diagrams
  `Δ[0] ⋆ Δ[0] ⟶ Δ[1] ⊗ coherentIso` over `Δ[1]` have the same relative colimit status.
- **Proposition 4.3.1.5(4)**: base change of `p : nerve WalkingCospan ⟶ nerve (Fin 2)` along the
  non-monic projection `fst : nerve (Fin 2) ⊗ Δ[1] ⟶ nerve (Fin 2)` produces an inner fibration
  and preserves the relative colimit witness, while base change of `snd : Δ[1] ⊗ Δ[1] ⟶ Δ[1]`
  along `0 : Δ[0] ⟶ Δ[1]` detects the negative control above. -/

open CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory MorphismProperty Opposite
open HigherToposTheory SSet
open scoped Simplicial CategoryTheory.Prod

namespace RelativeColimitsExamples

noncomputable section

/-! ### Helper cones for edges -/

/-- Turn an edge `e : Δ[1] ⟶ C` into a cone `Δ[0] ⋆ Δ[0] ⟶ C` using `Δ[0] ⋆ Δ[0] ≅ Δ[1]`. -/
private abbrev pointCone {C : SSet.{0}} (e : (Δ[1] : SSet.{0}) ⟶ C) :
    simplicialJoin (Δ[0] : SSet.{0}) (Δ[0] : SSet.{0}) ⟶ C :=
  (simplicialJoinStdIso 0 0).hom ≫ e

private def boundaryZeroIsInitial : IsInitial (∂Δ[0] : SSet.{0}) := by
  rw [boundary_zero]
  exact Subcomplex.isInitialBot

/-! ### Example 4.3.1.3: Positive and negative witnesses in `Δ[1]` over a point -/

/-- The degenerate edge `0 ⟶ 0` in `Δ[1]`. -/
private abbrev edge00 : (Δ[1] : SSet.{0}) ⟶ Δ[1] :=
  SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))

/-- The non-degenerate edge `0 ⟶ 1` in `Δ[1]`. -/
private abbrev edge01 : (Δ[1] : SSet.{0}) ⟶ Δ[1] := 𝟙 (Δ[1] : SSet.{0})

/-- Every degenerate edge is coCartesian along an inner fibration over a quasicategory, hence
`edge00` is a relative colimit over `⊤_ SSet` and `Δ[0]`, and therefore an ordinary colimit
diagram in `Δ[1]`. -/
theorem isRelativeColimitDiagram_edge00_stdSimplexZero :
    IsRelativeColimitDiagram (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{0})) (pointCone edge00) := by
  have hInner : InnerFibration (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{0})) := by
    have hTerm : InnerFibration (terminal.from (Δ[1] : SSet.{0})) :=
      (SSet.quasicategory_iff_innerFibration (Δ[1] : SSet.{0})).1 inferInstance
    let e : (⊤_ SSet.{0}) ≅ (Δ[0] : SSet.{0}) :=
      terminalIsTerminal.uniqueUpToIso stdSimplex.isTerminalObj₀
    have hEq : terminal.from (Δ[1] : SSet.{0}) ≫ e.hom =
        stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{0}) :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [← hEq]
    exact ⟨innerFibrations.comp_mem _ _ (SSet.mem_innerFibrations _)
      (innerFibrations.of_isIso e.hom)⟩
  rw [pointCone, isRelativeColimitDiagram_iff_isCocartesianEdge, isCocartesianEdge_iff_shared]
  exact LeanFormalizations.Quasicategories.isCocartesianEdge_const
    (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{0})) (stdSimplex.obj₀Equiv.symm (0 : Fin 2))

theorem isColimitDiagram_edge00 : IsColimitDiagram (pointCone edge00) :=
  (isRelativeColimitDiagram_stdSimplexZero_iff (pointCone edge00)).1
    isRelativeColimitDiagram_edge00_stdSimplexZero

theorem isRelativeColimitDiagram_edge00_terminal :
    IsRelativeColimitDiagram (terminal.from (Δ[1] : SSet.{0})) (pointCone edge00) :=
  (isRelativeColimitDiagram_terminal_iff (pointCone edge00)).2 isColimitDiagram_edge00

theorem isHInitial_edge00 :
    SimplicialMap.IsHInitial
      ((simplicialUndercategoryVertexEquiv
        (simplicialJoinInl (Δ[0] : SSet.{0}) Δ[0] ≫ pointCone edge00)).symm
        ⟨pointCone edge00, rfl⟩) :=
  (isRelativeColimitDiagram_terminal_iff_isHInitial (pointCone edge00)).1
    isRelativeColimitDiagram_edge00_terminal

/-- Negative control for Examples 4.3.1.3 and 4.3.1.4: the non-degenerate edge `0 ⟶ 1` in `Δ[1]`
is NOT a colimit of `0` (there is no 2-simplex `0 ⟶ 1 ⟶ 0` in `Δ[1]`). -/
theorem not_isColimitDiagram_edge01 : ¬ IsColimitDiagram (pointCone edge01) := by
  intro h
  have hTriv := (isColimitDiagram_iff_trivialKanFibrations_restrict (pointCone edge01)).1 h
  -- A trivial Kan fibration lifts `∂Δ[0] ⟶ Δ[0]`, hence is surjective on 0-simplices.
  have hLift : HasLiftingProperty (SSet.boundary (0 : ℕ)).ι
      (simplicialUndercategoryChange (r := simplicialJoinInl Δ[0] Δ[0] ≫ pointCone edge01)
        (pointCone edge01) (simplicialJoinInl Δ[0] Δ[0]) (𝟙 Δ[1]) (by simp)) := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at hTriv
    exact hTriv _ (MorphismProperty.monomorphisms.infer_property (SSet.boundary 0).ι)
  -- The vertex of `(Δ[1])_{0/}` classifying `edge00 : 0 ⟶ 0`.
  have hRestr00 : simplicialJoinInl (Δ[0] : SSet.{0}) Δ[0] ≫ pointCone edge00 =
      simplicialJoinInl (Δ[0] : SSet.{0}) Δ[0] ≫ pointCone edge01 := by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.obj₀Equiv.injective
    simp only [pointCone, edge00, edge01, simplicialJoinStdIso_inl,
      Category.comp_id, SSet.comp_const, SSet.yonedaEquiv_const]
    rfl
  let v₀ : (Δ[0] : SSet.{0}) ⟶
      simplicialUndercategory (simplicialJoinInl (Δ[0] : SSet.{0}) Δ[0] ≫ pointCone edge01) :=
    (simplicialUndercategoryHomEquiv _ Δ[0]).symm ⟨pointCone edge00, hRestr00⟩
  have sq : CommSq (boundaryZeroIsInitial.to _) (SSet.boundary (0 : ℕ)).ι
      (simplicialUndercategoryChange (r := simplicialJoinInl Δ[0] Δ[0] ≫ pointCone edge01)
        (pointCone edge01) (simplicialJoinInl Δ[0] Δ[0]) (𝟙 Δ[1]) (by simp)) v₀ :=
    ⟨boundaryZeroIsInitial.hom_ext _ _⟩
  obtain ⟨⟨l, -, hl⟩⟩ := hLift.sq_hasLift sq
  -- Unpack `l` to a 2-simplex `σ : Δ[2] ⟶ Δ[1]` whose vertices are `0, 1, 0`.
  let τ : simplicialJoin (simplicialJoin (Δ[0] : SSet.{0}) Δ[0]) Δ[0] ⟶ Δ[1] :=
    (simplicialUndercategoryHomEquiv (pointCone edge01) Δ[0] l).val
  have hτ_inl : simplicialJoinInl (simplicialJoin (Δ[0] : SSet.{0}) Δ[0]) Δ[0] ≫ τ =
      pointCone edge01 :=
    (simplicialUndercategoryHomEquiv (pointCone edge01) Δ[0] l).property
  have hτ_restr : simplicialJoinBifunctor.map
        (simplicialJoinInl (Δ[0] : SSet.{0}) Δ[0] ×ₘ 𝟙 (Δ[0] : SSet.{0})) ≫ τ =
      pointCone edge00 := by
    have h1 := simplicialUndercategoryHomEquiv_change
      (r := simplicialJoinInl Δ[0] Δ[0] ≫ pointCone edge01)
      (pointCone edge01) (simplicialJoinInl Δ[0] Δ[0]) (𝟙 Δ[1]) (by simp) l
    have h1' : (simplicialUndercategoryHomEquiv _ Δ[0] v₀).val =
        simplicialJoinBifunctor.map
          (simplicialJoinInl (Δ[0] : SSet.{0}) Δ[0] ×ₘ 𝟙 (Δ[0] : SSet.{0})) ≫ τ := by
      rw [← hl]
      exact h1.trans (congrArg (_ ≫ ·) (Category.comp_id _))
    have h2 : (simplicialUndercategoryHomEquiv _ Δ[0] v₀).val = pointCone edge00 := by
      dsimp only [v₀]
      rw [Equiv.apply_symm_apply]
    exact h1'.symm.trans h2
  -- Extract a 2-simplex `σ : Δ[2] ⟶ Δ[1]` via `Δ[0] ⋆ Δ[0] ≅ Δ[1]` and `Δ[1] ⋆ Δ[0] ≅ Δ[2]`.
  let e12 : simplicialJoin (simplicialJoin (Δ[0] : SSet.{0}) Δ[0]) Δ[0] ≅ (Δ[2] : SSet.{0}) :=
    (simplicialJoinBifunctor.mapIso ((simplicialJoinStdIso 0 0).prod (Iso.refl Δ[0]))) ≪≫
      simplicialJoinStdIso 1 0
  let σ : (Δ[2] : SSet.{0}) ⟶ Δ[1] := e12.inv ≫ τ
  let φ : (⦋2⦌ : SimplexCategory) ⟶ ⦋1⦌ := (SSet.yonedaEquiv σ).down
  -- Vertex 1 of `σ` equals vertex 1 of `edge01`, which is `1 : Fin 2`.
  have h1 : φ.toOrderHom 1 = 1 := by
    have hface : stdSimplex.δ (2 : Fin 3) ≫ σ = edge01 := by
      have hδ2 : stdSimplex.δ (2 : Fin 3) =
          (simplicialJoinStdIso 0 0).inv ≫
            simplicialJoinInl (simplicialJoin (Δ[0] : SSet.{0}) Δ[0]) Δ[0] ≫ e12.hom := by
        dsimp only [e12, Iso.trans_hom, Functor.mapIso_hom, Iso.prod, Iso.refl_hom]
        rw [← Category.assoc, ← simplicialJoinInl_naturality (simplicialJoinStdIso 0 0).inv (𝟙 Δ[0]),
          Category.assoc, ← Category.assoc (simplicialJoinBifunctor.map _),
          ← CategoryTheory.Functor.map_comp, prod_comp, Iso.inv_hom_id, Category.comp_id]
        change stdSimplex.δ (2 : Fin 3) =
          simplicialJoinInl (Δ[1] : SSet.{0}) Δ[0] ≫
            simplicialJoinBifunctor.map (𝟙 ((Δ[1] : SSet.{0}), (Δ[0] : SSet.{0}))) ≫
            (simplicialJoinStdIso 1 0).hom
        rw [CategoryTheory.Functor.map_id, Category.id_comp, simplicialJoinStdIso_inl 1 0]
        change stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) = _
        congr 1
        apply SimplexCategory.Hom.ext
        ext i
        fin_cases i <;> rfl
      rw [hδ2, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, hτ_inl, pointCone,
        Iso.inv_hom_id_assoc]
    have hcomp : (SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ σ)).down =
        SimplexCategory.δ (2 : Fin 3) ≫ φ := by
      rw [stdSimplex.yonedaEquiv_δ_comp]
      rfl
    have hval := congrArg (fun f : (Δ[1] : SSet.{0}) ⟶ Δ[1] ↦
      (SSet.yonedaEquiv f).down.toOrderHom (1 : Fin 2)) hface
    rw [hcomp] at hval
    exact hval
  -- Vertex 2 of `σ` equals vertex 1 of `edge00`, which is `0 : Fin 2`.
  have h2 : φ.toOrderHom 2 = 0 := by
    have hface : stdSimplex.δ (1 : Fin 3) ≫ σ = edge00 := by
      have hδ1 : stdSimplex.δ (1 : Fin 3) =
          (simplicialJoinStdIso 0 0).inv ≫
            simplicialJoinBifunctor.map
              (simplicialJoinInl (Δ[0] : SSet.{0}) Δ[0] ×ₘ 𝟙 (Δ[0] : SSet.{0})) ≫ e12.hom := by
        dsimp only [e12, Iso.trans_hom, Functor.mapIso_hom, Iso.prod, Iso.refl_hom]
        rw [← Category.assoc (simplicialJoinBifunctor.map _), ← Functor.map_comp, prod_comp,
          Category.id_comp, simplicialJoinStdIso_inl 0 0]
        have hinl : AugmentedSimplexCategory.inl' (⦋0⦌ : SimplexCategory) ⦋0⦌ =
            SimplexCategory.δ (1 : Fin 2) := by
          apply SimplexCategory.Hom.ext
          ext i
          fin_cases i
          rfl
        have hnat :
            simplicialJoinBifunctor.map
                (stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ×ₘ 𝟙 (Δ[0] : SSet.{0})) ≫
              (simplicialJoinStdIso 1 0).hom =
            (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.δ (1 : Fin 3) := by
          have := simplicialJoinStdIso_naturality (SimplexCategory.δ (1 : Fin 2))
            (𝟙 (⦋0⦌ : SimplexCategory))
          convert this using 2
          · simp
          · change stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) = _
            congr 1
            apply SimplexCategory.Hom.ext
            ext i
            fin_cases i <;> rfl
        have hnat' :
            (simplicialJoinStdIso 0 0).inv ≫
              simplicialJoinBifunctor.map
                (stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ×ₘ 𝟙 (Δ[0] : SSet.{0})) ≫
              (simplicialJoinStdIso 1 0).hom =
            stdSimplex.δ (1 : Fin 3) := by
          rw [hnat, Iso.inv_hom_id_assoc]
        rw [hinl]
        simpa [Category.assoc] using hnat'.symm
      rw [hδ1, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, hτ_restr, pointCone,
        Iso.inv_hom_id_assoc]
    have hcomp : (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σ)).down =
        SimplexCategory.δ (1 : Fin 3) ≫ φ := by
      rw [stdSimplex.yonedaEquiv_δ_comp]
      rfl
    have hval := congrArg (fun f : (Δ[1] : SSet.{0}) ⟶ Δ[1] ↦
      (SSet.yonedaEquiv f).down.toOrderHom (1 : Fin 2)) hface
    rw [hcomp] at hval
    exact hval
  have hmono : φ.toOrderHom 1 ≤ φ.toOrderHom 2 := φ.toOrderHom.monotone (by decide)
  rw [h1, h2] at hmono
  exact absurd hmono (by decide)

theorem not_isRelativeColimitDiagram_edge01_terminal :
    ¬ IsRelativeColimitDiagram (terminal.from (Δ[1] : SSet.{0})) (pointCone edge01) := by
  rw [isRelativeColimitDiagram_terminal_iff]
  exact not_isColimitDiagram_edge01

theorem not_isRelativeColimitDiagram_edge01_stdSimplexZero :
    ¬ IsRelativeColimitDiagram (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{0})) (pointCone edge01) := by
  rw [isRelativeColimitDiagram_stdSimplexZero_iff]
  exact not_isColimitDiagram_edge01

theorem not_isCocartesianEdge_edge01_terminal :
    ¬ IsCocartesianEdge (terminal.from (Δ[1] : SSet.{0})) edge01 := by
  rw [← isRelativeColimitDiagram_iff_isCocartesianEdge]
  exact not_isRelativeColimitDiagram_edge01_terminal

/-! ### Example 4.3.1.4 & Proposition 4.3.1.5(2), (4): Non-trivial base `nerve (Fin 2)` -/

private abbrev zeroToOne : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)

/-- The functor `left ↦ 0`, `right ↦ 0`, `one ↦ 1` from `WalkingCospan` to `Fin 2`. -/
private abbrev cospanToFin2 : WalkingCospan ⥤ Fin 2 := cospan zeroToOne zeroToOne

private abbrev pCospan : nerve WalkingCospan ⟶ nerve (Fin 2) := nerveMap cospanToFin2

local instance : InnerFibration pCospan := innerFibration_nerveMap cospanToFin2

private def edgeOf {a b : WalkingCospan} (f : a ⟶ b) : (Δ[1] : SSet.{0}) ⟶ nerve WalkingCospan :=
  SSet.yonedaEquiv.symm (nerve.edgeMk f).edge

private theorem not_one_le_zero {a b : Fin 2} (f : a ⟶ b) (ha : a = 1) (hb : b = 0) : False :=
  absurd (ha ▸ hb ▸ leOfHom f) (by decide)

private theorem cofiberedInGroupoids_cospanToFin2 : CofiberedInGroupoids cospanToFin2 := by
  refine ⟨?_, ?_⟩
  · rintro (_ | ⟨⟨⟩⟩) y f <;> fin_cases y
    · exact (not_one_le_zero f rfl rfl).elim
    · exact ⟨WalkingCospan.one, 𝟙 _, rfl, Subsingleton.elim _ _⟩
    · exact ⟨WalkingCospan.left, 𝟙 _, rfl, Subsingleton.elim _ _⟩
    · exact ⟨WalkingCospan.one, WalkingCospan.Hom.inl, rfl, Subsingleton.elim _ _⟩
    · exact ⟨WalkingCospan.right, 𝟙 _, rfl, Subsingleton.elim _ _⟩
    · exact ⟨WalkingCospan.one, WalkingCospan.Hom.inr, rfl, Subsingleton.elim _ _⟩
  · intro x y f z
    refine ⟨fun a b _ ↦ Subsingleton.elim a b, ?_⟩
    rintro ⟨⟨a, b⟩, -⟩
    have f' : WidePullbackShape.Hom x y := f
    cases f' with
    | id => exact ⟨a, Subsingleton.elim _ _⟩
    | term j =>
      rcases z with _ | j'
      · exact ⟨𝟙 _, Subsingleton.elim _ _⟩
      · rcases j' with _ | _ <;> exact absurd (leOfHom b) (by simp)

private theorem isLeftFibration_pCospan : IsLeftFibration pCospan :=
  (cofiberedInGroupoids_iff_isLeftFibration_nerveMap cospanToFin2).1
    cofiberedInGroupoids_cospanToFin2

/-- Positive witness for Example 4.3.1.4 over a non-terminal base: the non-degenerate edge
`inl : left ⟶ one` is `pCospan`-coCartesian, hence a `pCospan`-colimit diagram. -/
theorem isPRelativeColimitDiagram_inl :
    IsPRelativeColimitDiagram pCospan (pointCone (edgeOf WalkingCospan.Hom.inl)) := by
  rw [pointCone, isPRelativeColimitDiagram_iff_isPCocartesianEdge]
  exact (isPCocartesianEdge_iff_shared _ _).2
    (LeanFormalizations.Quasicategories.isCocartesianEdge_of_leftFibrations _
      ((isLeftFibration_iff_leftFibrations _).1 isLeftFibration_pCospan) _)

/-- Positive witness for Proposition 4.3.1.5(2): composing `pCospan` with
`terminal.from (nerve (Fin 2))`, the degenerate edge `id_left` projects to a colimit `0 ⟶ 0` in
`nerve (Fin 2)`, so it is a `pCospan`-colimit iff it is a colimit in `nerve WalkingCospan`. -/
theorem isRelativeColimitDiagram_idLeft_comp_iff :
    IsRelativeColimitDiagram pCospan (pointCone (edgeOf (𝟙 WalkingCospan.left))) ↔
      IsRelativeColimitDiagram (pCospan ≫ stdSimplex.isTerminalObj₀.from (nerve (Fin 2)))
        (pointCone (edgeOf (𝟙 WalkingCospan.left))) := by
  have : InnerFibration (stdSimplex.isTerminalObj₀.from (nerve (Fin 2))) := by
    have hTerm : InnerFibration (terminal.from (nerve (Fin 2))) :=
      (SSet.quasicategory_iff_innerFibration (nerve (Fin 2))).1 inferInstance
    let e : (⊤_ SSet.{0}) ≅ (Δ[0] : SSet.{0}) :=
      terminalIsTerminal.uniqueUpToIso stdSimplex.isTerminalObj₀
    have hEq : terminal.from (nerve (Fin 2)) ≫ e.hom =
        stdSimplex.isTerminalObj₀.from (nerve (Fin 2)) :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [← hEq]
    exact ⟨innerFibrations.comp_mem _ _ (SSet.mem_innerFibrations _)
      (innerFibrations.of_isIso e.hom)⟩
  refine isRelativeColimitDiagram_iff_comp pCospan
    (stdSimplex.isTerminalObj₀.from (nerve (Fin 2)))
    (p := pointCone (edgeOf (𝟙 WalkingCospan.left))) ?_
  rw [pointCone, Category.assoc, isRelativeColimitDiagram_iff_isCocartesianEdge,
    isCocartesianEdge_iff_shared]
  have hconst : edgeOf (𝟙 WalkingCospan.left) ≫ pCospan =
      SSet.const (ComposableArrows.mk₀ (0 : Fin 2)) := by
    apply SSet.yonedaEquiv.injective
    apply nerve.ext_of_isThin
    ext i
    fin_cases i <;> rfl
  rw [hconst]
  exact LeanFormalizations.Quasicategories.isCocartesianEdge_const
    (stdSimplex.isTerminalObj₀.from (nerve (Fin 2))) (ComposableArrows.mk₀ (0 : Fin 2))

/-- Positive witness for Proposition 4.3.1.5(4) along a non-monic base map: pulling back `pCospan`
along `fst : nerve (Fin 2) ⊗ Δ[1] ⟶ nerve (Fin 2)` yields an inner fibration and preserves the
relative colimit `inl`. -/
theorem isRelativeColimitDiagram_pullback_inl :
    SSet.InnerFibration (pCospan ▷ (Δ[1] : SSet.{0})) ∧
      IsRelativeColimitDiagram (pCospan ▷ (Δ[1] : SSet.{0}))
        (pointCone (edgeOf WalkingCospan.Hom.inl) ≫
          lift (𝟙 (nerve WalkingCospan)) (SSet.const (stdSimplex.obj₀Equiv.symm 0))) := by
  have hPb : IsPullback (fst (nerve WalkingCospan) (Δ[1] : SSet.{0}))
      (pCospan ▷ (Δ[1] : SSet.{0})) pCospan (fst (nerve (Fin 2)) (Δ[1] : SSet.{0})) := by
    refine IsPullback.of_isLimit (PullbackCone.isLimitAux'
      (PullbackCone.mk (fst _ _) (pCospan ▷ (Δ[1] : SSet.{0})) (by simp)) fun s ↦ ?_)
    refine ⟨lift s.fst (s.snd ≫ snd _ _), by simp, ?_, ?_⟩
    · apply CartesianMonoidalCategory.hom_ext <;> simp [s.condition]
    · intro m hm₁ hm₂
      apply CartesianMonoidalCategory.hom_ext
      · simpa using hm₁
      · simpa using congrArg (· ≫ snd _ _) hm₂
  refine innerFibration_and_isRelativeColimitDiagram_of_isPullback hPb _ ?_
  have hComp : (pointCone (edgeOf WalkingCospan.Hom.inl) ≫
        lift (𝟙 (nerve WalkingCospan)) (SSet.const (stdSimplex.obj₀Equiv.symm 0))) ≫
      fst (nerve WalkingCospan) (Δ[1] : SSet.{0}) = pointCone (edgeOf WalkingCospan.Hom.inl) := by
    simp
  rw [hComp]
  exact isPRelativeColimitDiagram_inl

/-- Negative control over a non-terminal base (`Δ[1]`): for `snd : Δ[1] ⊗ Δ[1] ⟶ Δ[1]`, the
vertical edge `(0, 0) ⟶ (0, 1)` over vertex `0` is NOT a relative colimit (detected via
Proposition 4.3.1.5(4) by pulling back to the fiber over `0`). -/
theorem not_isRelativeColimitDiagram_verticalEdge_over_simplex :
    ¬ IsRelativeColimitDiagram (snd (Δ[1] : SSet.{0}) (Δ[1] : SSet.{0}))
      (pointCone (lift edge01 (SSet.const (stdSimplex.obj₀Equiv.symm 0)))) := by
  have : InnerFibration (snd (Δ[1] : SSet.{0}) (Δ[1] : SSet.{0})) := by
    have hTerm : InnerFibration (terminal.from (Δ[1] : SSet.{0})) :=
      (SSet.quasicategory_iff_innerFibration (Δ[1] : SSet.{0})).1 inferInstance
    have hPb : IsPullback (fst (Δ[1] : SSet.{0}) (Δ[1] : SSet.{0}))
        (snd (Δ[1] : SSet.{0}) (Δ[1] : SSet.{0}))
        (terminal.from (Δ[1] : SSet.{0})) (terminal.from (Δ[1] : SSet.{0})) :=
      IsPullback.of_isLimit (PullbackCone.isLimitAux'
        (PullbackCone.mk (fst _ _) (snd _ _) (terminal.hom_ext _ _)) fun s ↦
        ⟨lift s.fst s.snd, by simp, by simp, fun {m} hm₁ hm₂ ↦ by
          apply CartesianMonoidalCategory.hom_ext <;> simpa⟩)
    exact ⟨innerFibrations.of_isPullback hPb (SSet.mem_innerFibrations _)⟩
  intro h
  -- Pull back `snd` along `δ 1 : Δ[0] ⟶ Δ[1]` (the vertex `0`).
  let g : (Δ[1] : SSet.{0}) ⟶ Δ[1] ⊗ Δ[1] :=
    lift (𝟙 (Δ[1] : SSet.{0})) (stdSimplex.isTerminalObj₀.from Δ[1] ≫ stdSimplex.δ (1 : Fin 2))
  have hPb : IsPullback g (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{0}))
      (snd (Δ[1] : SSet.{0}) (Δ[1] : SSet.{0})) (stdSimplex.δ (1 : Fin 2)) := by
    refine IsPullback.of_isLimit (PullbackCone.isLimitAux'
      (PullbackCone.mk g (stdSimplex.isTerminalObj₀.from Δ[1]) (by simp [g])) fun s ↦ ?_)
    refine ⟨s.fst ≫ fst _ _, ?_, stdSimplex.isTerminalObj₀.hom_ext _ _, ?_⟩
    · dsimp only [PullbackCone.mk_π_app_left]
      apply CartesianMonoidalCategory.hom_ext
      · simp [g]
      · simp only [g, Category.assoc, lift_snd]
        have hEq : s.fst ≫ fst (Δ[1] : SSet.{0}) Δ[1] ≫ stdSimplex.isTerminalObj₀.from Δ[1] =
            s.snd := stdSimplex.isTerminalObj₀.hom_ext _ _
        calc s.fst ≫ fst (Δ[1] : SSet.{0}) Δ[1] ≫ stdSimplex.isTerminalObj₀.from Δ[1] ≫
              stdSimplex.δ (1 : Fin 2)
            = (s.fst ≫ fst (Δ[1] : SSet.{0}) Δ[1] ≫ stdSimplex.isTerminalObj₀.from Δ[1]) ≫
                stdSimplex.δ (1 : Fin 2) := by simp only [Category.assoc]
          _ = s.snd ≫ stdSimplex.δ (1 : Fin 2) := congrArg (· ≫ stdSimplex.δ (1 : Fin 2)) hEq
          _ = s.fst ≫ snd (Δ[1] : SSet.{0}) Δ[1] := s.condition.symm
    · intro m hm₁ _
      dsimp only [PullbackCone.mk_π_app_left] at hm₁
      simpa [g] using congrArg (· ≫ fst _ _) hm₁
  have hComp : pointCone edge01 ≫ g =
      pointCone (lift edge01 (SSet.const (stdSimplex.obj₀Equiv.symm 0))) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [g, pointCone, edge01]
    · simp only [g, pointCone, edge01, Category.assoc, lift_snd]
      have hconst : stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{0}) ≫ stdSimplex.δ (1 : Fin 2) =
          SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
        apply SSet.yonedaEquiv.injective
        ext i
        fin_cases i <;> rfl
      rw [hconst]
      ext n x
      rfl
  rw [← hComp] at h
  exact not_isRelativeColimitDiagram_edge01_stdSimplexZero
    (isRelativeColimitDiagram_of_isPullback hPb (pointCone edge01) h)

/-! ### Proposition 4.3.1.5(1) & (3): Trivial Kan fibration and distinct equivalent diagrams -/

/-- The projection `fst : Δ[1] ⊗ coherentIso ⟶ Δ[1]` is a non-isomorphism trivial Kan fibration. -/
private theorem trivialKanFibrations_fst_coherentIso :
    trivialKanFibrations (fst (Δ[1] : SSet.{0}) SSet.coherentIso.{0}) := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  intro A B i hi
  exact SSet.coherentIso.rlp_cylinder_fst (Δ[1] : SSet.{0}) i hi

/-- Positive witness for Proposition 4.3.1.5(1): even a lift of the non-colimit edge `0 ⟶ 1`
is a relative colimit over the non-isomorphism trivial Kan fibration
`fst : Δ[1] ⊗ coherentIso ⟶ Δ[1]`. -/
theorem isRelativeColimitDiagram_over_trivialKanFibration :
    IsRelativeColimitDiagram (fst (Δ[1] : SSet.{0}) SSet.coherentIso.{0})
      (pointCone (lift edge01 (SSet.const SSet.coherentIso.x₀))) :=
  isRelativeColimitDiagram_of_trivialKanFibrations trivialKanFibrations_fst_coherentIso _

/-- Two genuinely distinct (`diag0 ≠ diag1`) yet equivalent diagrams
`Δ[0] ⋆ Δ[0] ⟶ Δ[1] ⊗ coherentIso`, witnessing Proposition 4.3.1.5(3). -/
private abbrev diag0 :
    simplicialJoin (Δ[0] : SSet.{0}) Δ[0] ⟶ (Δ[1] : SSet.{0}) ⊗ SSet.coherentIso.{0} :=
  pointCone (lift edge01 (SSet.const SSet.coherentIso.x₀))

private abbrev diag1 :
    simplicialJoin (Δ[0] : SSet.{0}) Δ[0] ⟶ (Δ[1] : SSet.{0}) ⊗ SSet.coherentIso.{0} :=
  pointCone (lift edge01 (SSet.const SSet.coherentIso.x₁))

theorem diag0_ne_diag1 : diag0 ≠ diag1 := by
  intro h
  have h2 := congrArg (fun f ↦
    ((f ≫ snd (Δ[1] : SSet.{0}) SSet.coherentIso.{0}).app (op ⦋0⦌))
      ((simplicialJoinInl (Δ[0] : SSet.{0}) Δ[0]).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) h
  exact coherentIso_x₀_ne_x₁ h2

theorem isRelativeColimitDiagram_diag0_iff_diag1 :
    IsRelativeColimitDiagram (fst (Δ[1] : SSet.{0}) SSet.coherentIso.{0}) diag0 ↔
      IsRelativeColimitDiagram (fst (Δ[1] : SSet.{0}) SSet.coherentIso.{0}) diag1 := by
  have : InnerFibration (fst (Δ[1] : SSet.{0}) SSet.coherentIso.{0}) := by
    have hTerm : InnerFibration (terminal.from SSet.coherentIso.{0}) :=
      (SSet.quasicategory_iff_innerFibration SSet.coherentIso.{0}).1 inferInstance
    have hPb : IsPullback (snd (Δ[1] : SSet.{0}) SSet.coherentIso.{0})
        (fst (Δ[1] : SSet.{0}) SSet.coherentIso.{0})
        (terminal.from SSet.coherentIso.{0}) (terminal.from (Δ[1] : SSet.{0})) :=
      IsPullback.of_isLimit (PullbackCone.isLimitAux'
        (PullbackCone.mk (snd _ _) (fst _ _) (terminal.hom_ext _ _)) fun s ↦
        ⟨lift s.snd s.fst, by simp, by simp, fun {m} hm₁ hm₂ ↦ by
          apply CartesianMonoidalCategory.hom_ext <;> simpa⟩)
    exact ⟨innerFibrations.of_isPullback hPb (SSet.mem_innerFibrations _)⟩
  have hQ : ((Δ[1] : SSet.{0}) ⊗ SSet.coherentIso.{0}).Quasicategory :=
    (SSet.quasicategory_iff_innerFibration _).2 (by
      have hTerm : InnerFibration (terminal.from (Δ[1] : SSet.{0})) :=
        (SSet.quasicategory_iff_innerFibration (Δ[1] : SSet.{0})).1 inferInstance
      have hComp : fst (Δ[1] : SSet.{0}) SSet.coherentIso.{0} ≫
          terminal.from (Δ[1] : SSet.{0}) =
          terminal.from ((Δ[1] : SSet.{0}) ⊗ SSet.coherentIso.{0}) :=
        terminal.hom_ext _ _
      rw [← hComp]
      exact ⟨innerFibrations.comp_mem _ _ (SSet.mem_innerFibrations _)
        (SSet.mem_innerFibrations _)⟩)
  -- Construct a coherent isomorphism cylinder `(Δ[0] ⋆ Δ[0]) ⊗ coherentIso ⟶ Δ[1] ⊗ coherentIso`.
  let H : simplicialJoin (Δ[0] : SSet.{0}) Δ[0] ⊗ SSet.coherentIso.{0} ⟶
      (Δ[1] : SSet.{0}) ⊗ SSet.coherentIso.{0} :=
    lift (fst _ _ ≫ pointCone edge01) (snd _ _)
  have hH0 : lift (𝟙 _) (SSet.const SSet.coherentIso.x₀) ≫ H = diag0 := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [H, diag0, pointCone]
    · simp only [H, diag0, pointCone, Category.assoc, lift_snd]
      ext n x
      rfl
  have hH1 : lift (𝟙 _) (SSet.const SSet.coherentIso.x₁) ≫ H = diag1 := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [H, diag1, pointCone]
    · simp only [H, diag1, pointCone, Category.assoc, lift_snd]
      ext n x
      rfl
  exact isRelativeColimitDiagram_iff_of_functionSpaceIsoClass_eq
    (fst (Δ[1] : SSet.{0}) SSet.coherentIso.{0})
    (LeanFormalizations.Quasicategories.functionSpaceIsoClass_eq_of_coherentCylinder H hH0 hH1)

end

end RelativeColimitsExamples
