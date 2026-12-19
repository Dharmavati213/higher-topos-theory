module

public import HigherToposTheory.Chapter2.BifibrationOpposite
import HigherToposTheory.Chapter2.HornPrismRetracts
import LeanFormalizations.Quasicategories.CofinalComposition
import LeanFormalizations.Quasicategories.FixedEdgeKanCriterion

/-!
# Bifibrations with a terminal base factor

[HTT Remark 2.4.7.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=158),
April 9, 2017, printed p. 140. A left fibration over an arbitrary base
lifts the last horn when the final edge projects to a degenerate edge.
Fold the final edge of the indexing simplex onto its last vertex and lift
the folding homotopy on the horn. At time one the last edge is degenerate
in the indexing simplex itself, so the quasicategory-base theorem fills the
horn there. The terminal evaluation extends that lift over the homotopy:
it is a left fibration with trivial strict vertex fibers, since each base
vertex track is constant. At time zero this yields the prescribed lift.

The cotensor fiber proof and initial whiskering argument adapt
`FixedEdgeKanCriterion` and `TriangleSectionFamilies` at Shared Lean
`add9228c0df77a23adcc9653d123929c556bdde1`. See
`LICENSES/lean-formalizations-Apache-2.0.txt`. The ordinal fold is the
underlying fold used in `HigherToposTheory.Chapter3.MarkedPrisms`.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed MorphismProperty
  Opposite SSet
open CartesianMonoidalCategory (fst snd)
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

private theorem terminalRestriction_const {X Y : SSet.{u}} (p : X ⟶ Y)
    (hp : leftFibrations p) (s : Y _⦋0⦌) :
    (monomorphisms SSet.{u}).rlp
      (sectionSpaceRestriction (stdSimplex.δ (0 : Fin 2)) p (SSet.const s)) := by
  let c : (Δ[1] : SSet.{u}) ⟶ Y := SSet.const s
  let v : (Δ[0] : SSet.{u}) ⟶ Y := SSet.const s
  let t : (Δ[1] : SSet.{u}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _
  have hcv : c = t ≫ v := (SSet.comp_const _ _).symm
  let q := pullback.snd p c
  have hq : leftFibrations q := leftFibrations.pullback_snd p c hp
  let w : pullback p c ⟶ pullback p v :=
    pullback.lift (pullback.fst p c) (q ≫ t) (by rw [pullback.condition, Category.assoc, ← hcv])
  have hw : IsPullback w q (pullback.snd p v) t := by
    refine IsPullback.of_right ?_ ?_ (IsPullback.of_hasPullback p v)
    · rw [pullback.lift_fst, ← hcv]
      exact IsPullback.of_hasPullback p c
    · exact pullback.lift_snd _ _ _
  let : KanComplex (Δ[0] : SSet.{u}) := kanComplex_standardPoint
  let : KanComplex (pullback p v) := kanComplex_pullback_of_leftFibrations p hp v
  have hv : Fibration (pullback.snd p v) :=
    (isFibrant_iff_of_isTerminal _ stdSimplex.isTerminalObj₀).1 inferInstance
  have hv' := (HomotopicalAlgebra.fibration_iff _).1 hv
  rw [kanFibrations_eq_left_inf_right] at hv'
  have hKan : Fibration q := by
    rw [HomotopicalAlgebra.fibration_iff, kanFibrations_eq_left_inf_right]
    exact ⟨hq, rightFibrations.of_isPullback hw hv'.2⟩
  let i := stdSimplex.δ.{u} (0 : Fin 2)
  let P := (monomorphisms SSet.{u}).rlp
  have he : P (edgeSectionEvaluation q (𝟙 Δ[1]) 0) :=
    (fibration_iff_rlp_monomorphisms_edgeSectionEvaluation_target q hq).1 hKan _
  change P (sectionSpaceRestriction i q (𝟙 Δ[1]) ≫ (pointSectionSpaceIso q _).hom) at he
  have hRest : P (sectionSpaceRestriction i q (𝟙 Δ[1])) :=
    (P.cancel_right_of_respectsIso _ _).1 he
  apply (P.cancel_right_of_respectsIso _
    (sectionSpaceBaseChange p c (i ≫ 𝟙 _) (i ≫ c) (by simp))).1
  rw [sectionSpaceRestriction_baseChange]
  exact P.comp_mem _ _ (rlp_of_isIso _ _) hRest

/-- The fixed-diagram comparison for cotensors restricts to the actual strict
vertex fiber of the total endpoint comparison. -/
private theorem trivial_terminalComparisonFiber {X Y : SSet.{u}} (p : X ⟶ Y)
    (hp : leftFibrations p)
    (q : MonoidalClosed.internalHom.PullbackObjObj (stdSimplex.δ (0 : Fin 2)) p)
    (v : (Δ[0] : SSet.{u}) ⟶ q.pt) (s : Y _⦋0⦌)
    (hv : v ≫ q.snd = functionSpaceDiagramPoint (SSet.const s)) :
    (monomorphisms SSet.{u}).rlp (terminal.from (pullback q.π v)) := by
  let i := stdSimplex.δ.{u} (0 : Fin 2)
  let g : (Δ[1] : SSet.{u}) ⟶ Y := SSet.const s
  let P := (monomorphisms SSet.{u}).rlp
  have hPre : functionSpaceDiagramPoint g ≫ (pre i).app Y = functionSpaceDiagramPoint (i ≫ g) := by
    apply SSet.yonedaEquiv.injective
    simpa only [SSet.yonedaEquiv_comp, functionSpaceDiagramPoint, Equiv.apply_symm_apply] using
      (functionSpaceVertexEquiv_pre i g)
  let a : (Δ[0] : SSet.{u}) ⟶ sectionSpace p (i ≫ g) :=
    pullback.lift (v ≫ q.fst) (𝟙 _) (by
      change (v ≫ q.fst) ≫ (ihom Δ[0]).map p = 𝟙 _ ≫ functionSpaceDiagramPoint (i ≫ g)
      rw [Category.id_comp, ← hPre, ← hv]
      change (v ≫ q.fst) ≫ (internalHom.obj (op (Δ[0] : SSet.{u}))).map p =
        (v ≫ q.snd) ≫ (internalHom.map i.op).app Y
      simpa only [Category.assoc] using congrArg (v ≫ ·) q.isPullback.w)
  obtain ⟨k, hk₁, hk₂, hk⟩ := isPullback_sectionSpaceRestriction i p g q
  have hav : a ≫ k = v := by
    apply q.hom_ext
    · rw [Category.assoc, hk₁]
      exact pullback.lift_fst _ _ _
    · let z := pullback.snd ((ihom Δ[0]).map p) (functionSpaceDiagramPoint (i ≫ g))
      have hz : a ≫ z = 𝟙 _ := pullback.lift_snd _ _ _
      have hcongr : a ≫ (k ≫ q.snd) = a ≫ (z ≫ functionSpaceDiagramPoint g) :=
        congrArg (a ≫ ·) hk₂
      have hcal : (a ≫ z) ≫ functionSpaceDiagramPoint g = v ≫ q.snd := by
        rw [hz, Category.id_comp]
        exact hv.symm
      exact (Category.assoc _ _ _).trans
        (hcongr.trans ((Category.assoc _ _ _).symm.trans hcal))
  let r := sectionSpaceRestriction i p g
  have hr : P r := terminalRestriction_const p hp s
  have hW : P (pullback.snd r a) := P.pullback_snd r a hr
  let : IsIso (terminal.from (Δ[0] : SSet.{u})) :=
    isIso_of_isTerminal stdSimplex.isTerminalObj₀ terminalIsTerminal _
  have hTerm : P (terminal.from (pullback r a)) := by
    rw [terminalIsTerminal.hom_ext (terminal.from (pullback r a))
      (pullback.snd r a ≫ terminal.from (Δ[0] : SSet.{u}))]
    exact P.comp_mem _ _ hW (rlp_of_isIso _ _)
  have hS := (IsPullback.of_hasPullback r a).flip.paste_vert hk.flip
  rw [hav] at hS
  let e : pullback r a ≅ pullback q.π v := hS.flip.isoPullback
  rw [terminalIsTerminal.hom_ext (terminal.from (pullback q.π v))
    (e.inv ≫ terminal.from (pullback r a))]
  exact P.comp_mem e.inv _ (rlp_of_isIso _ _) hTerm

private theorem terminalComparison_pullback_rlp {B X Y : SSet.{u}} (p : X ⟶ Y)
    (hp : leftFibrations p)
    (q : MonoidalClosed.internalHom.PullbackObjObj (stdSimplex.δ (0 : Fin 2)) p)
    (b : B ⟶ q.pt) (hb : ∀ v : (Δ[0] : SSet.{u}) ⟶ B, ∃ s : Y _⦋0⦌,
      (v ≫ b) ≫ q.snd = functionSpaceDiagramPoint (SSet.const s)) :
    (monomorphisms SSet.{u}).rlp (pullback.snd q.π b) := by
  let P := (monomorphisms SSet.{u}).rlp
  apply rlp_monomorphisms_of_leftFibrations_of_trivial_vertexFibers
  · exact leftFibrations.pullback_snd _ _ (leftFibrations_internalHomComparison hp q)
  · intro v
    obtain ⟨s, hs⟩ := hb v
    let e : pullback (pullback.snd q.π b) v ≅ pullback q.π (v ≫ b) :=
      ((IsPullback.of_hasPullback (pullback.snd q.π b) v).flip.paste_vert
        (IsPullback.of_hasPullback q.π b).flip).flip.isoPullback
    rw [terminalIsTerminal.hom_ext (terminal.from (pullback (pullback.snd q.π b) v))
      (e.hom ≫ terminal.from (pullback q.π (v ≫ b)))]
    exact P.comp_mem e.hom _ (rlp_of_isIso _ _) (trivial_terminalComparisonFiber p hp q _ s hs)

set_option backward.isDefEq.respectTransparency false in
/-- A family with constant base edges at each vertex, given on a simplicial subset,
extends once its terminal endpoint has been extended. -/
private theorem exists_extend_terminalFamily {A B X Y : SSet.{u}} {j : A ⟶ B} [Mono j]
    (p : X ⟶ Y) (hp : leftFibrations p) (H : (Δ[1] : SSet.{u}) ⊗ B ⟶ Y)
    (hH : ∀ v : (Δ[0] : SSet.{u}) ⟶ B, ∃ s : Y _⦋0⦌,
      v ≫ curry H = functionSpaceDiagramPoint (SSet.const s))
    (F : (Δ[1] : SSet.{u}) ⊗ A ⟶ X) (hF : F ≫ p = (Δ[1] ◁ j) ≫ H)
    (l : B ⟶ X)
    (hl : snd Δ[0] B ≫ l ≫ p = (stdSimplex.δ (0 : Fin 2) ▷ B) ≫ H)
    (hEnd : (stdSimplex.δ (0 : Fin 2) ▷ A) ≫ F = snd Δ[0] A ≫ j ≫ l) :
    ∃ F' : (Δ[1] : SSet.{u}) ⊗ B ⟶ X, (Δ[1] ◁ j) ≫ F' = F ∧ F' ≫ p = H := by
  let i := stdSimplex.δ.{u} (0 : Fin 2)
  let q := Functor.PullbackObjObj.ofHasPullback internalHom i p
  let b : B ⟶ q.pt := q.isPullback.lift (curry (snd Δ[0] B ≫ l)) (curry H) (by
    change curry (snd Δ[0] B ≫ l) ≫ (ihom Δ[0]).map p = curry H ≫ (pre i).app Y
    rw [← curry_natural_right, curry_pre_app, Category.assoc, hl])
  have hb₁ : b ≫ q.fst = curry (snd Δ[0] B ≫ l) := IsPullback.lift_fst _ _ _ _
  have hb₂ : b ≫ q.snd = curry H := IsPullback.lift_snd _ _ _ _
  have hb : ∀ v : (Δ[0] : SSet.{u}) ⟶ B, ∃ s : Y _⦋0⦌,
      (v ≫ b) ≫ q.snd = functionSpaceDiagramPoint (SSet.const s) := by
    intro v
    rw [Category.assoc, hb₂]
    exact hH v
  have hSquare : curry F ≫ q.π = j ≫ b := by
    apply q.hom_ext
    · rw [Category.assoc, q.π_fst, Category.assoc, hb₁]
      change curry F ≫ (pre i).app X = j ≫ curry (snd Δ[0] B ≫ l)
      rw [curry_pre_app, hEnd, ← curry_natural_left]
      rw [CartesianMonoidalCategory.whiskerLeft_snd_assoc]
    · rw [Category.assoc, q.π_snd, Category.assoc, hb₂]
      change curry F ≫ (ihom Δ[1]).map p = j ≫ curry H
      rw [← curry_natural_right, hF, curry_natural_left]
  let a : A ⟶ pullback q.π b := pullback.lift (curry F) j hSquare
  let sq : CommSq a j (pullback.snd q.π b) (𝟙 B) :=
    ⟨by rw [Category.comp_id]; exact pullback.lift_snd _ _ _⟩
  obtain ⟨L⟩ := ((terminalComparison_pullback_rlp p hp q b hb) j
    (monomorphisms.infer_property j)).sq_hasLift sq |>.exists_lift
  refine ⟨uncurry (L.l ≫ pullback.fst q.π b), ?_, ?_⟩
  · apply curry_injective
    rw [curry_natural_left, curry_uncurry, ← Category.assoc, L.fac_left]
    exact pullback.lift_fst _ _ _
  · apply curry_injective
    rw [curry_natural_right, curry_uncurry, Category.assoc]
    have hFinal := congrArg (L.l ≫ · ≫ q.snd) (pullback.condition (f := q.π) (g := b))
    have hFinal' :
        L.l ≫ pullback.fst q.π b ≫ (ihom Δ[1]).map p = (L.l ≫ pullback.snd q.π b) ≫ b ≫ q.snd := by
      have he : q.π ≫ q.snd = (ihom Δ[1]).map p := q.π_snd
      rw [← he]
      simpa only [Category.assoc] using hFinal
    rw [hFinal', L.fac_right, Category.id_comp, hb₂]

/-- Move only the penultimate vertex of the prism at time one. -/
private def collapseFinalEdgeOrderHom (n : ℕ) : Fin (n + 2) × Fin 2 →o Fin (n + 2) where
  toFun a := if a.1 = (Fin.last n).castSucc ∧ a.2 = 1 then Fin.last (n + 1) else a.1
  monotone' a b hab := by
    have h₁ : a.1.val ≤ b.1.val := hab.1
    have h₂ : a.2.val ≤ b.2.val := hab.2
    have hb₁ := b.1.isLt
    have hb₂ := b.2.isLt
    dsimp only
    split_ifs with ha hb hb <;> simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_last] at ha hb
    · exact le_rfl
    · rw [Fin.le_def, Fin.val_last]
      omega
    · exact Fin.le_last _
    · exact hab.1

private def collapseFinalEdgePrism (n : ℕ) :
    (Δ[1] : SSet.{u}) ⊗ Δ[n + 1] ⟶ Δ[n + 1] :=
  CartesianMonoidalCategory.lift (snd _ _) (fst _ _) ≫
    HornPrism.retraction (collapseFinalEdgeOrderHom n)

private theorem collapseFinalEdgePrism_app (n : ℕ) {d : ℕ}
    (x : (Δ[1] ⊗ Δ[n + 1] : SSet.{u}) _⦋d⦌) (k : Fin (d + 1)) :
    ((collapseFinalEdgePrism n).app _ x) k =
      if x.2 k = (Fin.last n).castSucc ∧ x.1 k = 1 then Fin.last (n + 1) else x.2 k := rfl

private def prismEndpoint (D : SSet.{u}) (i : Fin 2) : D ⟶ (Δ[1] : SSet.{u}) ⊗ D :=
  CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _)

private theorem whisker_endpoint_eq (D : SSet.{u}) (i : Fin 2) :
    stdSimplex.δ i ▷ D = snd Δ[0] D ≫ prismEndpoint D i.rev := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [CartesianMonoidalCategory.whiskerRight_fst, Category.assoc]
    simp only [prismEndpoint, CartesianMonoidalCategory.lift_fst, SSet.comp_const]
    fin_cases i
    · change fst Δ[0] D ≫ stdSimplex.δ (0 : Fin 2) =
        SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))
      rw [stdSimplex.δ_zero_eq_const, SSet.comp_const]
    · change fst Δ[0] D ≫ stdSimplex.δ (1 : Fin 2) =
        SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))
      rw [stdSimplex.δ_one_eq_const, SSet.comp_const]
  · simp [prismEndpoint]

private def collapseFinalEdge (n : ℕ) : (Δ[n + 1] : SSet.{u}) ⟶ Δ[n + 1] :=
  prismEndpoint _ 1 ≫ collapseFinalEdgePrism n

private theorem firstEndpoint_collapseFinalEdgePrism (n : ℕ) :
    prismEndpoint _ 0 ≫ collapseFinalEdgePrism.{u} n = 𝟙 _ := by
  ext ⟨⟨d⟩⟩ : 1
  apply ConcreteCategory.hom_ext
  intro x
  apply stdSimplex.ext
  intro k
  change ((collapseFinalEdgePrism n).app _ ((prismEndpoint _ 0).app _ x)) k = x k
  rw [collapseFinalEdgePrism_app]
  change (if x k = (Fin.last n).castSucc ∧ (0 : Fin 2) = 1 then Fin.last (n + 1) else x k) = x k
  simp

private theorem finalEdge_collapseFinalEdge (n : ℕ) :
    stdSimplexFinalEdge n ≫ collapseFinalEdge.{u} n =
      SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last (n + 1))) := by
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.ext
  intro k
  rw [collapseFinalEdge, ← Category.assoc, SSet.yonedaEquiv_comp, collapseFinalEdgePrism_app]
  fin_cases k
  · change (if (Fin.last n).castSucc = (Fin.last n).castSucc ∧ (1 : Fin 2) = 1 then
      Fin.last (n + 1) else (Fin.last n).castSucc) = Fin.last (n + 1)
    simp
  · change (if Fin.last (n + 1) = (Fin.last n).castSucc ∧ (1 : Fin 2) = 1 then
      Fin.last (n + 1) else Fin.last (n + 1)) = Fin.last (n + 1)
    simp

private theorem collapseFinalEdgePrism_const_vertices {Y : SSet.{u}} (n : ℕ)
    (g : Δ[n + 1] ⟶ Y) (hg : IsDegenerateEdge (stdSimplexFinalEdge n ≫ g))
    (v : (Δ[0] : SSet.{u}) ⟶ Δ[n + 1]) :
    ∃ s : Y _⦋0⦌, v ≫ curry (collapseFinalEdgePrism n ≫ g) =
      functionSpaceDiagramPoint (SSet.const s) := by
  let j := stdSimplex.obj₀Equiv (yonedaEquiv v)
  have hv : v = SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm j) :=
    ((congrArg SSet.yonedaEquiv.symm (Equiv.symm_apply_apply stdSimplex.obj₀Equiv _)).trans
      (Equiv.symm_apply_apply SSet.yonedaEquiv v)).symm
  let e : (Δ[1] : SSet.{u}) ⟶ Δ[n + 1] :=
    CartesianMonoidalCategory.lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫
      collapseFinalEdgePrism n
  have he : (Δ[1] ◁ v) ≫ collapseFinalEdgePrism n = fst Δ[1] Δ[0] ≫ e := by
    rw [hv, yonedaEquiv_symm_zero]
    change _ = fst Δ[1] Δ[0] ≫ (CartesianMonoidalCategory.lift _ _ ≫ _)
    rw [← Category.assoc]
    congr 1
  have hVert : IsDegenerateEdge (e ≫ g) := by
    by_cases h : j = (Fin.last n).castSucc
    · have hE : e = stdSimplexFinalEdge n := by
        apply SSet.yonedaEquiv.injective
        apply stdSimplex.ext
        intro k
        dsimp only [e]
        rw [SSet.yonedaEquiv_comp, collapseFinalEdgePrism_app]
        change (if j = (Fin.last n).castSucc ∧ k = 1 then Fin.last (n + 1) else j) =
          SSet.yonedaEquiv (stdSimplexFinalEdge.{u} n) k
        rw [h]
        fin_cases k
        · change (if (Fin.last n).castSucc = (Fin.last n).castSucc ∧ (0 : Fin 2) = 1 then
            Fin.last (n + 1) else (Fin.last n).castSucc) = (Fin.last n).castSucc
          simp
        · change (if (Fin.last n).castSucc = (Fin.last n).castSucc ∧ (1 : Fin 2) = 1 then
            Fin.last (n + 1) else (Fin.last n).castSucc) = Fin.last (n + 1)
          simp
      rwa [hE]
    · have hE : e = SSet.const (stdSimplex.obj₀Equiv.symm j) := by
        apply SSet.yonedaEquiv.injective
        apply stdSimplex.ext
        intro k
        dsimp only [e]
        rw [SSet.yonedaEquiv_comp, collapseFinalEdgePrism_app]
        change (if j = (Fin.last n).castSucc ∧ k = 1 then Fin.last (n + 1) else j) = j
        simp [h]
      rw [hE, SSet.const_comp]
      exact ⟨_, rfl⟩
  obtain ⟨s, hs⟩ := hVert
  use s
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_curry, ← Category.assoc, he, Category.assoc, hs]
  simpa using (uncurry_functionSpaceDiagramPoint (SSet.const s : Δ[1] ⟶ Y) Δ[0]).symm

private theorem leftAnodyne_initial_whiskerRight (K : SSet.{u}) :
    leftAnodyneExtensions (stdSimplex.δ (1 : Fin 2) ▷ K) := by
  let sq := Functor.PushoutObjObj.ofIsInitialRight (curriedTensor SSet)
    (stdSimplex.δ (1 : Fin 2)) (initial.to K) initialIsInitial
  change leftFibrations.llp (stdSimplex.δ (1 : Fin 2) ▷ K)
  refine (leftFibrations.llp.arrow_mk_iso_iff ?_).1
    (leftAnodyneExtensions_cartesianPushoutProduct leftAnodyneExtensions_initialEndpoint sq.flipTensor)
  exact Arrow.isoMk (Iso.refl _) (β_ _ _)

/-- A left fibration lifts a last outer horn if the final edge of the
prescribed base simplex is degenerate. The base need not be a quasicategory. -/
theorem hasLift_lastHorn_of_isLeftFibration_of_degenerateFinalEdge
    {Y X : SSet.{u}} {p : X ⟶ Y} (hp : IsLeftFibration p) {n : ℕ}
    {a : (Λ[n + 1, Fin.last (n + 1)] : SSet.{u}) ⟶ X} {g : Δ[n + 1] ⟶ Y}
    (sq : CommSq a (horn (n + 1) (Fin.last (n + 1))).ι p g)
    (hg : IsDegenerateEdge (stdSimplexFinalEdge n ≫ g)) : sq.HasLift := by
  let D : SSet.{u} := Δ[n + 1]
  let A : SSet.{u} := Λ[n + 1, Fin.last (n + 1)]
  let j : A ⟶ D := (horn (n + 1) (Fin.last (n + 1))).ι
  let H := collapseFinalEdgePrism n ≫ g
  let r := collapseFinalEdge.{u} n
  have hp' := (isLeftFibration_iff_leftFibrations p).1 hp
  have hH₀ : (stdSimplex.δ (1 : Fin 2) ▷ D) ≫ H = snd Δ[0] D ≫ g := by
    rw [whisker_endpoint_eq, Category.assoc]
    change snd Δ[0] D ≫ prismEndpoint D 0 ≫ collapseFinalEdgePrism n ≫ g = _
    rw [← Category.assoc (prismEndpoint D 0), firstEndpoint_collapseFinalEdgePrism, Category.id_comp]
  have hH₁ : (stdSimplex.δ (0 : Fin 2) ▷ D) ≫ H = snd Δ[0] D ≫ r ≫ g := by
    rw [whisker_endpoint_eq]
    simp only [H, r, collapseFinalEdge, Category.assoc]
    rfl
  have sq₀ : CommSq (snd Δ[0] A ≫ a) (stdSimplex.δ (1 : Fin 2) ▷ A)
      p (Δ[1] ◁ j ≫ H) := by
    refine ⟨?_⟩
    rw [Category.assoc, sq.w, ← whisker_exchange_assoc, hH₀,
      CartesianMonoidalCategory.whiskerLeft_snd_assoc]
  obtain ⟨F⟩ := ((leftAnodyne_initial_whiskerRight A) p hp').sq_hasLift sq₀ |>.exists_lift
  let u := prismEndpoint A 1 ≫ F.l
  have hu : u ≫ p = j ≫ r ≫ g := by
    rw [Category.assoc, F.fac_right]
    have h : prismEndpoint A 1 ≫ (Δ[1] ◁ j) = j ≫ prismEndpoint D 1 := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [prismEndpoint]
    rw [← Category.assoc, h, Category.assoc]
    rfl
  let q := pullback.snd p g
  have hq : IsLeftFibration q := (isLeftFibration_iff_leftFibrations q).2
    (leftFibrations.pullback_snd p g hp')
  let x := pullback.lift u (j ≫ r) (by rw [hu, Category.assoc])
  have sq₁ : CommSq x j q r := ⟨pullback.lift_snd _ _ _⟩
  have hr : IsDegenerateEdge (stdSimplexFinalEdge n ≫ r) :=
    ⟨_, finalEdge_collapseFinalEdge n⟩
  obtain ⟨L⟩ := (hasLift_lastHorn_of_isLeftFibration hq sq₁ hr).exists_lift
  let l := L.l ≫ pullback.fst p g
  have hl : l ≫ p = r ≫ g := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, L.fac_right]
  have hEnd : (stdSimplex.δ (0 : Fin 2) ▷ A) ≫ F.l = snd Δ[0] A ≫ j ≫ l := by
    rw [whisker_endpoint_eq, Category.assoc]
    change snd Δ[0] A ≫ u = _
    rw [← Category.assoc j, L.fac_left]
    have hx : x ≫ pullback.fst p g = u := pullback.lift_fst _ _ _
    rw [hx]
  have hl' : snd Δ[0] D ≫ l ≫ p = (stdSimplex.δ (0 : Fin 2) ▷ D) ≫ H := by
    rw [hl, hH₁]
  obtain ⟨U, hU, hUp⟩ := exists_extend_terminalFamily p hp' H
    (collapseFinalEdgePrism_const_vertices n g hg) F.l F.fac_right l hl' hEnd
  refine CommSq.HasLift.mk' ⟨prismEndpoint D 0 ≫ U, ?_, ?_⟩
  · have h : j ≫ prismEndpoint D 0 = prismEndpoint A 0 ≫ (Δ[1] ◁ j) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [prismEndpoint]
    rw [← Category.assoc, h, Category.assoc, hU]
    have hF₀ : snd Δ[0] A ≫ prismEndpoint A 0 ≫ F.l = snd Δ[0] A ≫ a :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ F.l) (whisker_endpoint_eq A (1 : Fin 2))).symm.trans F.fac_left)
    have h := congrArg (CartesianMonoidalCategory.lift
      (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1))) (𝟙 A) ≫ ·) hF₀
    simpa only [← Category.assoc, CartesianMonoidalCategory.lift_snd, Category.id_comp] using h
  · rw [Category.assoc, hUp]
    change (prismEndpoint D 0 ≫ _) = _
    rw [← Category.assoc, firstEndpoint_collapseFinalEdgePrism, Category.id_comp]

/-- HTT Remark 2.4.7.4 for a terminal second factor. -/
theorem isBifibration_iff_isLeftFibration_of_isTerminal {X S T : SSet.{u}} {p : X ⟶ S ⊗ T}
    (hT : IsTerminal T) : IsBifibration p ↔ IsLeftFibration p := by
  refine ⟨fun hp ↦ hp.isLeftFibration_of_isTerminal hT, fun hp ↦ ?_⟩
  refine ⟨⟨leftFibrations_le_innerFibrations _ ((isLeftFibration_iff_leftFibrations p).1 hp)⟩,
    fun n _ _ sq _ ↦ (hp n 0 Fin.last_pos').sq_hasLift sq, fun n _ f sq hf ↦ ?_⟩
  exact hasLift_lastHorn_of_isLeftFibration_of_degenerateFinalEdge hp sq
    (isDegenerateEdge_of_fst hT (stdSimplexFinalEdge n ≫ f) (by rwa [Category.assoc]))

/-- HTT Remark 2.4.7.4 for a terminal first factor. -/
theorem isBifibration_iff_isRightFibration_of_isTerminal {X S T : SSet.{u}} {p : X ⟶ S ⊗ T}
    (hS : IsTerminal S) : IsBifibration p ↔ IsRightFibration p := by
  refine ⟨fun hp ↦ hp.isRightFibration_of_isTerminal hS, fun hp ↦ ?_⟩
  apply (isBifibration_iff_bifibrationOp p).2
  refine (isBifibration_iff_isLeftFibration_of_isTerminal
    (p := bifibrationOp p) (hS.isTerminalObj (G := SSet.opFunctor))).2 ?_
  apply (isLeftFibration_iff_leftFibrations _).2
  rw [bifibrationOp]
  exact leftFibrations.comp_mem (SSet.opFunctor.map p) (bifibrationOpBaseIso S T).hom
    ((rightFibrations_iff_op_leftFibrations p).1 ((isRightFibration_iff_rightFibrations p).1 hp))
    (rlp_of_isIso _ _)

end

end HigherToposTheory
