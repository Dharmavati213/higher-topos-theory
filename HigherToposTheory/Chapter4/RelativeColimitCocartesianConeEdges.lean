module

public import HigherToposTheory.Chapter4.RelativeColimitOverCone
public import HigherToposTheory.Chapter4.WeaklyContractibleColimits
import all HigherToposTheory.Chapter4.RelativeColimitOverCone
import all HigherToposTheory.Chapter4.WeaklyContractibleColimits
import HigherToposTheory.Chapter4.RelativeColimitCocartesianHomotopy
import HigherToposTheory.Chapter4.RelativeColimitBaseChange
import HigherToposTheory.Chapter2.CartesianVerticalCancellation
import HigherToposTheory.Chapter3.CartesianCocartesianKanBase
import all HigherToposTheory.Chapter3.CovariantMappingSimplexApproximation
import HigherToposTheory.Chapter5.ConeCylinderComparison
import LeanFormalizations.Quasicategories.CocartesianBaseChange
import all LeanFormalizations.Quasicategories.CocartesianTriangleCancellation
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
import LeanFormalizations.Quasicategories.SimplicialSquareGluing

/-!
# Relative colimits and coCartesian cone edges

HTT Proposition 4.3.1.12 (April 2017, printed pp. 267–268, PDF pp. 285–286).
A coCartesian cylinder contracts the base cone to its given apex. The
weakly contractible colimit criterion applies in the strict apex fiber.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (kanComplex_standardPoint leftCylinderEndpoint)
open LeanFormalizations.Quasicategories.SimplicialSquareGluing
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

local notation "P" => (Δ[0] : SSet)
local notation "I" => (Δ[1] : SSet)
local notation "Cone[" K "]" => simplicialJoin K P
local notation "inlC[" K "]" => simplicialJoinInl K P
local notation "apex[" K "]" => simplicialJoinInr K P
local notation "coneMap(" f ")" => simplicialJoinBifunctor.map (f ×ₘ 𝟙 P)
local notation "toPoint" => stdSimplex.isTerminalObj₀.from
private def pointLegIso : Cone[(Δ[0] : SSet.{u})] ≅ I :=
  LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0

private def pointLeg : (Δ[1] : SSet.{u}) ⟶ Cone[P] := pointLegIso.inv

/-- Contract the base cone to its apex, keeping the apex cylinder constant. -/
private def apexCylinder (K : SSet.{u}) : I ⊗ Cone[K] ⟶ Cone[K] :=
  coneCylinderCollapse (Cone[K]) ≫ foldCone K

@[reassoc]
private theorem apexCylinder_initial (K : SSet.{u}) :
    leftCylinderEndpoint 0 (Cone[K]) ≫ apexCylinder K = 𝟙 (Cone[K]) := by
  rw [apexCylinder, ← Category.assoc, leftCylinderEndpoint_zero_coneCylinderCollapse, foldCone_inl]

@[reassoc]
private theorem apexCylinder_terminal (K : SSet.{u}) :
    leftCylinderEndpoint 1 (Cone[K]) ≫ apexCylinder K = toPoint (Cone[K]) ≫ apex[K] := by
  rw [apexCylinder, ← Category.assoc, leftCylinderEndpoint_one_coneCylinderCollapse,
    Category.assoc, foldCone_apex]

@[reassoc]
private theorem apexCylinder_apex (K : SSet.{u}) :
    (I ◁ apex[K]) ≫ apexCylinder K = toPoint (I ⊗ P) ≫ apex[K] := by
  rw [apexCylinder, coneCylinderCollapse_naturality_assoc, foldCone_join_apex, ← Category.assoc]
  exact congrArg (· ≫ apex[K]) (stdSimplex.isTerminalObj₀.hom_ext _ _)

@[reassoc]
private theorem apexCylinder_naturality {K L : SSet.{u}} (f : K ⟶ L) :
    (I ◁ coneMap(f)) ≫ apexCylinder L = apexCylinder K ≫ coneMap(f) := by
  rw [apexCylinder, apexCylinder, coneCylinderCollapse_naturality_assoc]
  simp only [foldCone, Category.assoc]
  congr 1
  let J := LeanFormalizations.Quasicategories.simplicialJoinBifunctor
  let t := toPoint (LeanFormalizations.Quasicategories.simplicialJoin P P)
  let a (A : SSet.{u}) := (LeanFormalizations.Quasicategories.simplicialJoinAssociator A P P).hom
  change J.map (J.map (f ×ₘ 𝟙 P) ×ₘ 𝟙 P) ≫ a L ≫ J.map (𝟙 L ×ₘ t) =
    (a K ≫ J.map (𝟙 K ×ₘ t)) ≫ J.map (f ×ₘ 𝟙 P)
  have h := LeanFormalizations.Quasicategories.simplicialJoinAssociator_naturality f (𝟙 P) (𝟙 P)
  rw [← Category.assoc, h, Category.assoc, Category.assoc,
    ← Functor.map_comp, ← Functor.map_comp, prod_comp, prod_comp,
    Category.id_comp, Category.comp_id]
  congr 2

private theorem pointLeg_tgt_hom : apex[(Δ[0] : SSet.{u})] ≫ pointLegIso.hom =
    stdSimplex.δ (0 : Fin 2) := by
  change LeanFormalizations.Quasicategories.simplicialJoinInr P P ≫
    (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom = _
  rw [LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
  decide

private theorem stdSimplex_one_hom_ext {n : ℕ} {f g : (Δ[n] : SSet.{u}) ⟶ I}
    (h : ∀ i : Fin (n + 1), stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) ≫ f =
      stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) ≫ g) : f = g := by
  rw [← stdSimplex.map_preimage f, ← stdSimplex.map_preimage g]
  congr 1
  ext i
  have hi := h i
  rw [← stdSimplex.map_preimage f, ← stdSimplex.map_preimage g,
    ← Functor.map_comp, ← Functor.map_comp] at hi
  exact congrArg (fun z : ⦋0⦌ ⟶ ⦋1⦌ => (z.toOrderHom 0).val) (stdSimplex.map_injective hi)

-- The base projection of the triangle 00–01–11 repeats the final vertex
-- of the canonical mixed edge.
private theorem pointLeg_apexCylinder_triangle :
    triangle01 ≫ (I ◁ pointLeg) ≫ apexCylinder (Δ[0] : SSet.{u}) =
      stdSimplex.σ (1 : Fin 2) ≫ pointLeg := by
  apply (cancel_mono pointLegIso.hom).1
  simp only [Category.assoc]
  have hh : pointLeg ≫ pointLegIso.hom = 𝟙 I := pointLegIso.inv_hom_id
  rw [hh, Category.comp_id]
  apply stdSimplex_one_hom_ext
  intro i
  fin_cases i
  · change stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) ≫ _ = _
    have h : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) ≫ triangle01.{u} =
        stdSimplex.δ (1 : Fin 2) ≫ leftCylinderEndpoint 0 I := by
      apply CartesianMonoidalCategory.hom_ext <;>
        simp only [triangle01, leftCylinderEndpoint, Category.assoc, lift_fst, lift_snd,
          SSet.comp_const, Category.comp_id] <;> decide
    rw [reassoc_of% h, reassoc_of% leftCylinderEndpoint_naturality,
      apexCylinder_initial_assoc, hh, Category.comp_id]
    decide
  · change stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) ≫ _ = _
    have h : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) ≫ triangle01.{u} =
        stdSimplex.δ (0 : Fin 2) ≫ leftCylinderEndpoint 0 I := by
      apply CartesianMonoidalCategory.hom_ext <;>
        simp only [triangle01, leftCylinderEndpoint, Category.assoc, lift_fst, lift_snd,
          SSet.comp_const, Category.comp_id] <;> decide
    rw [reassoc_of% h, reassoc_of% leftCylinderEndpoint_naturality,
      apexCylinder_initial_assoc, hh, Category.comp_id]
    decide
  · change stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) ≫ _ = _
    have h : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) ≫ triangle01.{u} =
        stdSimplex.δ (0 : Fin 2) ≫ leftCylinderEndpoint 1 I := by
      apply CartesianMonoidalCategory.hom_ext <;>
        simp only [triangle01, leftCylinderEndpoint, Category.assoc, lift_fst, lift_snd,
          SSet.comp_const, Category.comp_id] <;> decide
    rw [reassoc_of% h, reassoc_of% leftCylinderEndpoint_naturality, apexCylinder_terminal_assoc,
      ← Category.assoc (stdSimplex.δ 0), ← Category.assoc, ← Category.assoc,
      stdSimplex.isTerminalObj₀.hom_ext ((stdSimplex.δ 0 ≫ pointLeg) ≫ toPoint _) (𝟙 P),
      Category.id_comp, pointLeg_tgt_hom]
    decide

private theorem leftCylinderEndpoint_eq (K : SSet.{u}) (i : Fin 2) :
    leftCylinderEndpoint i K = lift (toPoint K ≫ stdSimplex.δ i.rev) (𝟙 K) := by
  fin_cases i
  · change leftCylinderEndpoint 0 K = lift (toPoint K ≫ stdSimplex.δ (1 : Fin 2)) (𝟙 K)
    rw [leftCylinderEndpoint, stdSimplex.δ_one_eq_const, SSet.comp_const]
  · change leftCylinderEndpoint 1 K = lift (toPoint K ≫ stdSimplex.δ (0 : Fin 2)) (𝟙 K)
    rw [leftCylinderEndpoint, stdSimplex.δ_zero_eq_const, SSet.comp_const]

private theorem timeEdge_eq {K : SSet.{u}} (v : P ⟶ K) :
    lift (𝟙 I) (toPoint I ≫ v) =
      lift (𝟙 I) (SSet.const (SSet.yonedaEquiv v)) := by
  have hv : v = SSet.const (SSet.yonedaEquiv v) :=
    (Equiv.symm_apply_apply _ _).symm.trans (SSet.yonedaEquiv_symm_zero _)
  exact congrArg (lift (𝟙 I)) ((congrArg (toPoint I ≫ ·) hv).trans (SSet.comp_const _ _))

private theorem δ₂_triangle01_endpoint : stdSimplex.δ (2 : Fin 3) ≫ triangle01.{u} =
    leftCylinderEndpoint 0 I := by
  apply CartesianMonoidalCategory.hom_ext <;>
    simp only [triangle01, leftCylinderEndpoint, Category.assoc, lift_fst, lift_snd] <;> decide

private theorem δ₀_triangle10_endpoint : stdSimplex.δ (0 : Fin 3) ≫ triangle10.{u} =
    leftCylinderEndpoint 1 I := by
  apply CartesianMonoidalCategory.hom_ext <;>
    simp only [triangle10, leftCylinderEndpoint, Category.assoc, lift_fst, lift_snd] <;> decide

private theorem δ₀_triangle01_time : stdSimplex.δ (0 : Fin 3) ≫ triangle01.{u} =
    lift (𝟙 I) (toPoint I ≫ stdSimplex.δ (0 : Fin 2)) := by
  apply CartesianMonoidalCategory.hom_ext <;>
    simp only [triangle01, Category.assoc, lift_fst, lift_snd] <;> decide

private theorem δ₂_triangle10_time : stdSimplex.δ (2 : Fin 3) ≫ triangle10.{u} =
    lift (𝟙 I) (toPoint I ≫ stdSimplex.δ (1 : Fin 2)) := by
  apply CartesianMonoidalCategory.hom_ext <;>
    simp only [triangle10, Category.assoc, lift_fst, lift_snd] <;> decide

private theorem isCocartesianEdge_last_iff_long
    {X S : SSet.{u}} [S.Quasicategory] (p : X ⟶ S) [InnerFibration p]
    (t : (Δ[2] : SSet.{u}) ⟶ X) (hf : IsCocartesianEdge p (stdSimplex.δ 2 ≫ t)) :
    IsCocartesianEdge p (stdSimplex.δ 0 ≫ t) ↔ IsCocartesianEdge p (stdSimplex.δ 1 ≫ t) := by
  simp only [isCocartesianEdge_iff_shared] at hf ⊢
  exact LeanFormalizations.Quasicategories.isCocartesianEdge_last_iff_long_of_isCocartesianEdge_first
    p t hf

private theorem isCocartesianEdge_terminal_of_initial
    {A X S : SSet.{u}} [S.Quasicategory] (p : X ⟶ S) [InnerFibration p]
    (c : I ⊗ A ⟶ X)
    (hc : ∀ x : A _⦋0⦌, IsCocartesianEdge p (lift (𝟙 I) (SSet.const x) ≫ c))
    (e : I ⟶ A) (he : IsCocartesianEdge p (e ≫ leftCylinderEndpoint 0 A ≫ c)) :
    IsCocartesianEdge p (e ≫ leftCylinderEndpoint 1 A ≫ c) := by
  let c01 := triangle01 ≫ (I ◁ e) ≫ c
  let c10 := triangle10 ≫ (I ◁ e) ≫ c
  have h01First : IsCocartesianEdge p (stdSimplex.δ 2 ≫ c01) := by
    dsimp only [c01]
    rw [reassoc_of% δ₂_triangle01_endpoint, reassoc_of% leftCylinderEndpoint_naturality]
    exact he
  have h01Last : IsCocartesianEdge p (stdSimplex.δ 0 ≫ c01) := by
    dsimp only [c01]
    rw [reassoc_of% δ₀_triangle01_time, lift_whiskerLeft_assoc, Category.assoc, timeEdge_eq]
    exact hc _
  have h10First : IsCocartesianEdge p (stdSimplex.δ 2 ≫ c10) := by
    dsimp only [c10]
    rw [reassoc_of% δ₂_triangle10_time, lift_whiskerLeft_assoc, Category.assoc, timeEdge_eq]
    exact hc _
  have hLong := (isCocartesianEdge_last_iff_long p c01 h01First).1 h01Last
  have hLong' : IsCocartesianEdge p (stdSimplex.δ 1 ≫ c10) := by
    dsimp only [c01, c10] at hLong ⊢
    rw [reassoc_of% δ₁_triangle01] at hLong
    rw [reassoc_of% δ₁_triangle10]
    exact hLong
  have hLast := (isCocartesianEdge_last_iff_long p c10 h10First).2 hLong'
  dsimp only [c10] at hLast
  rwa [reassoc_of% δ₀_triangle10_endpoint, reassoc_of% leftCylinderEndpoint_naturality] at hLast

private theorem isCocartesianEdge_first_of_vertical_last_of_long
    {X S : SSet.{u}} {p : X ⟶ S} (hp : IsCocartesianFibration p)
    (t : (Δ[2] : SSet.{u}) ⟶ X)
    (hb : t ≫ p = stdSimplex.σ 1 ≫ stdSimplex.δ 2 ≫ t ≫ p)
    (hLast : IsCocartesianEdge p (stdSimplex.δ 0 ≫ t))
    (hLong : IsCocartesianEdge p (stdSimplex.δ 1 ≫ t)) :
    IsCocartesianEdge p (stdSimplex.δ 2 ≫ t) := by
  let tOp := LeanFormalizations.Quasicategories.oppositeTriangle t
  have hrev := LeanFormalizations.Quasicategories.stdSimplex_opIso_inv_naturality.{u}
    (SimplexCategory.σ (0 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3))
  simp only [Functor.map_comp, SimplexCategory.rev_map_σ, SimplexCategory.rev_map_δ,
    show (0 : Fin 2).rev = 1 by decide, show (0 : Fin 3).rev = 2 by decide] at hrev
  have hbOp : tOp ≫ opFunctor.map p = stdSimplex.σ 0 ≫ stdSimplex.δ 0 ≫ tOp ≫ opFunctor.map p := by
    dsimp only [tOp, LeanFormalizations.Quasicategories.oppositeTriangle]
    conv_lhs =>
      rw [Category.assoc, ← Functor.map_comp, hb]
      simp only [Functor.map_comp]
    have hrev' : stdSimplex.σ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫
        (stdSimplex.opIso ⦋2⦌).inv =
        (stdSimplex.opIso ⦋2⦌).inv ≫ opFunctor.map (stdSimplex.σ (1 : Fin 2)) ≫
          opFunctor.map (stdSimplex.δ (2 : Fin 3)) := by
      rw [← Category.assoc]
      exact hrev
    simp only [Category.assoc]
    rw [reassoc_of% hrev']
  have hFirstOp : IsCartesianEdge (opFunctor.map p) (stdSimplex.δ 2 ≫ tOp) := by
    dsimp only [tOp]
    rw [LeanFormalizations.Quasicategories.oppositeTriangle_edge,
      show (2 : Fin 3).rev = 0 by decide]
    exact hLast
  have hLongOp : IsCartesianEdge (opFunctor.map p) (stdSimplex.δ 1 ≫ tOp) := by
    dsimp only [tOp]
    rw [LeanFormalizations.Quasicategories.oppositeTriangle_edge,
      show (1 : Fin 3).rev = 1 by decide]
    exact hLong
  have h := IsCartesianFibration.isCartesianEdge_last_of_vertical_first_of_long hp
    tOp hbOp hFirstOp hLongOp
  dsimp only [tOp] at h
  rw [LeanFormalizations.Quasicategories.oppositeTriangle_edge,
    show (0 : Fin 3).rev = 2 by decide] at h
  exact h

private theorem isCocartesianEdge_fiber_iff
    {X S : SSet.{u}} [S.Quasicategory] {p : X ⟶ S} [InnerFibration p]
    (s : P ⟶ S) (e : I ⟶ pullback p s) :
    IsCocartesianEdge p (e ≫ pullback.fst p s) ↔
      IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (SSet.yonedaEquiv e))) := by
  let : InnerFibration (pullback.snd p s) :=
    (innerFibration_iff _).2 (innerFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      (mem_innerFibrations p))
  let : KanComplex (Δ[0] : SSet.{u}) := kanComplex_standardPoint
  let : (Δ[0] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 0
  let : (pullback p s).Quasicategory := quasicategory_of_innerFibration (pullback.snd p s)
  rw [isIso_homMk_iff_nonempty_invStruct]
  constructor
  · intro h
    apply (isCocartesianEdge_iff_invStruct_of_kanBase (pullback.snd p s) e).1
    exact (isCocartesianEdge_iff_shared _ _).2
      (LeanFormalizations.Quasicategories.isCocartesianEdge_of_isPullback
        (IsPullback.of_hasPullback p s) e ((isCocartesianEdge_iff_shared _ _).1 h))
  · rintro ⟨inv⟩
    exact (isCocartesianEdge_iff_shared _ _).2
      (LeanFormalizations.Quasicategories.isCocartesianEdge_of_invStruct p _ <|
        ⟨(inv.map (pullback.fst p s)).ofEq (SSet.yonedaEquiv_comp _ _).symm⟩)

private theorem map_preserves_edge_iso {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    (f : A ⟶ B) (e : I ⟶ A)
    (he : IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (SSet.yonedaEquiv e)))) :
    IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (SSet.yonedaEquiv (e ≫ f)))) := by
  obtain ⟨inv⟩ := (isIso_homMk_iff_nonempty_invStruct _).1 he
  apply (isIso_homMk_iff_nonempty_invStruct _).2
  exact ⟨(inv.map f).ofEq (SSet.yonedaEquiv_comp _ _).symm⟩

private theorem relativeColimit_of_fiber_edge_isos {K X S : SSet.{u}} [S.Quasicategory]
    {p : X ⟶ S} (hp : IsCocartesianFibration p) (hK : IsWeaklyContractible K)
    {s : P ⟶ S} (a : Cone[K] ⟶ pullback p s)
    (ha : ∀ e : I ⟶ Cone[K],
      IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (SSet.yonedaEquiv (e ≫ a))))) :
    IsRelativeColimitDiagram p (a ≫ pullback.fst p s) := by
  have hshared := (isCocartesianFibration_iff_shared p).1 hp
  have hloc : IsLocallyCocartesianFibration p := ⟨(innerFibration_iff p).2 hshared.1, fun e ↦
    (isCocartesianFibration_iff_shared _).2
      (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isPullback
        (IsPullback.of_hasPullback p e) hshared)⟩
  apply (RelativeColimitEdgeTransport.isRelativeColimitDiagram_iff_isColimitDiagram_pushforward
    hloc a).2
  intro e he t
  subst s
  let v := stdSimplex.δ (0 : Fin 2) ≫ e
  let : InnerFibration p := hloc.innerFibration
  let : (Δ[0] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 0
  let fiberInner (r : P ⟶ S) : InnerFibration (pullback.snd p r) :=
    (innerFibration_iff _).2 (innerFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      (mem_innerFibrations p))
  let : InnerFibration (pullback.snd p (stdSimplex.δ (1 : Fin 2) ≫ e)) := fiberInner _
  let : InnerFibration (pullback.snd p v) := fiberInner v
  let : (RelativeColimitEdgeTransport.endpointFiber p e 1).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd p (stdSimplex.δ (1 : Fin 2) ≫ e))
  let : (RelativeColimitEdgeTransport.endpointFiber p e 0).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd p v)
  have ha' : RelativeColimitEdgeTransport.sourceDiagramOfEdge p a rfl = a := by
    simp [RelativeColimitEdgeTransport.sourceDiagramOfEdge]
  rw [ha']
  have hall (f : I ⟶ Cone[K]) :
      IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (SSet.yonedaEquiv
        (f ≫ a ≫ t.diagram)))) := by
    rw [← Category.assoc]
    exact map_preserves_edge_iso t.diagram (f ≫ a) (ha f)
  apply (isColimitDiagram_iff_forall_isIso_edge_of_isWeaklyContractible_of_inl
    hK (a ≫ t.diagram) ?_).2
  · intro z
    have hz : SSet.yonedaEquiv (SSet.yonedaEquiv.symm z : I ⟶ Cone[K]) = z :=
      Equiv.apply_symm_apply _ _
    have hw := hall (SSet.yonedaEquiv.symm z)
    rw [SSet.yonedaEquiv_comp, hz] at hw
    exact hw
  · intro z
    let f : I ⟶ K := SSet.yonedaEquiv.symm z
    have hz : SSet.yonedaEquiv f = z := Equiv.apply_symm_apply _ _
    have hw := hall (f ≫ inlC[K])
    rw [Category.assoc, SSet.yonedaEquiv_comp f, hz] at hw
    exact hw

/-- **HTT Proposition 4.3.1.12.** For a coCartesian fibration over a quasicategory,
a cone over a weakly contractible simplicial set is a relative colimit diagram
exactly when every cone edge is coCartesian, provided its base diagram has
coCartesian edges. -/
theorem isRelativeColimitDiagram_iff_forall_isCocartesianEdge_of_isWeaklyContractible
    {K X S : SSet.{u}} [S.Quasicategory] {p : X ⟶ S} (hp : IsCocartesianFibration p)
    (hK : IsWeaklyContractible K) (c : Cone[K] ⟶ X)
    (hc : ∀ e : I ⟶ K, IsCocartesianEdge p (e ≫ inlC[K] ≫ c)) :
    IsRelativeColimitDiagram p c ↔ ∀ e : I ⟶ Cone[K], IsCocartesianEdge p (e ≫ c) := by
  let : InnerFibration p := ((isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  let : X.Quasicategory := quasicategory_of_innerFibration p
  let s := apex[K] ≫ c ≫ p
  have hEndpoint₀ : leftCylinderEndpoint 0 (Cone[K]) =
      lift (toPoint (Cone[K]) ≫ stdSimplex.δ (1 : Fin 2)) (𝟙 (Cone[K])) :=
    leftCylinderEndpoint_eq (Cone[K]) 0
  have hEndpoint₁ : leftCylinderEndpoint 1 (Cone[K]) =
      lift (toPoint (Cone[K]) ≫ stdSimplex.δ (0 : Fin 2)) (𝟙 (Cone[K])) :=
    leftCylinderEndpoint_eq (Cone[K]) 1
  obtain ⟨H, h₀, hBase, hTime⟩ := MarkedSSet.exists_cocartesian_lift_leftCylinder
    hp c (apexCylinder K ≫ c ≫ p) (by
      rw [← hEndpoint₀, apexCylinder_initial_assoc])
  have hStart : leftCylinderEndpoint 0 (Cone[K]) ≫ H = c := by
    rwa [hEndpoint₀]
  let b := leftCylinderEndpoint 1 (Cone[K]) ≫ H
  have hb : b ≫ p = toPoint (Cone[K]) ≫ s := by
    dsimp only [b, s]
    rw [Category.assoc, hBase, apexCylinder_terminal_assoc]
  let a : Cone[K] ⟶ pullback p s := pullback.lift b (toPoint (Cone[K])) hb
  have ha : a ≫ pullback.fst p s = b := pullback.lift_fst _ _ _
  have hApex : ∃ v : S _⦋0⦌,
      lift (𝟙 I) (toPoint I ≫ apex[K]) ≫ H ≫ p = SSet.const v := by
    refine ⟨SSet.yonedaEquiv s, ?_⟩
    rw [hBase, ← show (lift (𝟙 I) (toPoint I) : I ⟶ I ⊗ P) ≫ (I ◁ apex[K]) =
      lift (𝟙 I) (toPoint I ≫ apex[K]) from lift_whiskerLeft _ _ _, Category.assoc,
      apexCylinder_apex_assoc, ← Category.assoc]
    have hv : s = SSet.const (SSet.yonedaEquiv s) :=
      (Equiv.symm_apply_apply _ _).symm.trans (SSet.yonedaEquiv_symm_zero _)
    change (_ ≫ toPoint (I ⊗ P)) ≫ s = _
    exact (congrArg (_ ≫ ·) hv).trans (SSet.comp_const _ _)
  have hRel : IsRelativeColimitDiagram p c ↔ IsRelativeColimitDiagram p (a ≫ pullback.fst p s) := by
    rw [ha, ← hStart]
    simp only [b, IsRelativeColimitDiagram]
    rw [hEndpoint₀, hEndpoint₁]
    exact trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_of_isCocartesian_homotopy
      p H hTime hApex
  have hTransport (e : I ⟶ Cone[K]) (he : IsCocartesianEdge p (e ≫ c)) :
      IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (SSet.yonedaEquiv (e ≫ a)))) := by
    apply (isCocartesianEdge_fiber_iff s (e ≫ a)).1
    rw [Category.assoc, ha]
    apply isCocartesianEdge_terminal_of_initial p H hTime e
    rwa [hStart]
  constructor
  · intro h e
    -- Restrict the transported relative colimit to the strict apex fiber.
    have hAbs : IsColimitDiagram a :=
      (isColimitDiagram_iff_isRelativeColimit_of_isTerminal stdSimplex.isTerminalObj₀
        (pullback.snd p s) a).2
        (isRelativeColimitDiagram_of_isPullback (IsPullback.of_hasPullback p s) a (hRel.1 h))
    let : (Δ[0] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 0
    let : InnerFibration (pullback.snd p s) :=
      (innerFibration_iff _).2 (innerFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
        (mem_innerFibrations p))
    let : (pullback p s).Quasicategory := quasicategory_of_innerFibration (pullback.snd p s)
    have ha₀ (z : K _⦋1⦌) :
        IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' ((inlC[K] ≫ a).app (op ⦋1⦌) z))) := by
      let f : I ⟶ K := SSet.yonedaEquiv.symm z
      have hf : IsCocartesianEdge p ((f ≫ inlC[K]) ≫ c) := by
        rw [Category.assoc]
        exact hc f
      have hi := hTransport (f ≫ inlC[K]) hf
      have hz : SSet.yonedaEquiv f = z := Equiv.apply_symm_apply _ _
      rw [Category.assoc, SSet.yonedaEquiv_comp f, hz] at hi
      exact hi
    have hIso :=
      (isColimitDiagram_iff_forall_isIso_edge_of_isWeaklyContractible_of_inl hK a ha₀).1 hAbs
    have hTerminal (f : I ⟶ Cone[K]) : IsCocartesianEdge p (f ≫ b) := by
      rw [← ha, ← Category.assoc]
      apply (isCocartesianEdge_fiber_iff s (f ≫ a)).2
      rw [SSet.yonedaEquiv_comp]
      exact hIso (SSet.yonedaEquiv f)
    rcases simplicialJoin_edge_cases (SSet.yonedaEquiv e) with
      ⟨f, hf⟩ | ⟨f, hf⟩ | ⟨x, y, hxy⟩
    · have he : SSet.yonedaEquiv.symm f ≫ inlC[K] = e :=
        SSet.yonedaEquiv.injective (by simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply])
      rw [← he, Category.assoc]
      exact hc _
    · have he : SSet.yonedaEquiv.symm f ≫ apex[K] = e :=
        SSet.yonedaEquiv.injective (by simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply])
      rw [← he, Category.assoc]
      have hf' : SSet.yonedaEquiv.symm f = toPoint I := stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [hf']
      have hx : apex[K] ≫ c = SSet.const (SSet.yonedaEquiv (apex[K] ≫ c)) :=
        (Equiv.symm_apply_apply _ _).symm.trans (SSet.yonedaEquiv_symm_zero _)
      rw [hx, SSet.comp_const]
      exact (isCocartesianEdge_iff_shared _ _).2
        (LeanFormalizations.Quasicategories.isCocartesianEdge_const p _)
    · have he : pointLeg ≫ coneMap(SSet.const x) = e := by
        apply SSet.yonedaEquiv.injective
        change SSet.yonedaEquiv
          (((LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv) ≫
            LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
              (SSet.const x ×ₘ 𝟙 P)) = _
        rwa [stdSimplex.isTerminalObj₀.hom_ext (SSet.const y) (𝟙 P)] at hxy
      let t10 := triangle10 ≫ (I ◁ e) ≫ H
      let t01 := triangle01 ≫ (I ◁ e) ≫ H
      have hf10 : IsCocartesianEdge p (stdSimplex.δ 2 ≫ t10) := by
        dsimp only [t10]
        rw [reassoc_of% δ₂_triangle10_time, lift_whiskerLeft_assoc, Category.assoc, timeEdge_eq]
        exact hTime _
      have hl10 : IsCocartesianEdge p (stdSimplex.δ 0 ≫ t10) := by
        dsimp only [t10]
        rw [reassoc_of% δ₀_triangle10_endpoint, reassoc_of% leftCylinderEndpoint_naturality]
        exact hTerminal e
      have hl01 : IsCocartesianEdge p (stdSimplex.δ 0 ≫ t01) := by
        dsimp only [t01]
        rw [reassoc_of% δ₀_triangle01_time, lift_whiskerLeft_assoc, Category.assoc, timeEdge_eq]
        exact hTime _
      have hd := (isCocartesianEdge_last_iff_long p t10 hf10).1 hl10
      have hd01 : IsCocartesianEdge p (stdSimplex.δ 1 ≫ t01) := by
        dsimp only [t10, t01] at hd ⊢
        rw [reassoc_of% δ₁_triangle10] at hd
        rwa [reassoc_of% δ₁_triangle01]
      -- Lift the square through the actual base edge of this cone leg.
      let f := e ≫ c ≫ p
      let baseSquare := (I ◁ pointLeg) ≫ apexCylinder (Δ[0] : SSet.{u}) ≫ pointLegIso.hom
      let square := (I ◁ e) ≫ H
      have hSquare : square ≫ p = baseSquare ≫ f := by
        dsimp only [square, baseSquare, f]
        simp only [Category.assoc, hBase]
        rw [← he, MonoidalCategory.whiskerLeft_comp, Category.assoc,
          apexCylinder_naturality_assoc]
        simp only [Category.assoc]
        have hId : pointLegIso.hom ≫ pointLeg = 𝟙 (Cone[(Δ[0] : SSet.{u})]) :=
          pointLegIso.hom_inv_id
        rw [reassoc_of% hId]
      let squarePull := pullback.lift square baseSquare hSquare
      let tPull := triangle01 ≫ squarePull
      let pPull := pullback.snd p f
      have hPullFst : tPull ≫ pullback.fst p f = t01 := by
        dsimp only [tPull, squarePull, t01, square]
        rw [Category.assoc, pullback.lift_fst]
      have hPullSnd : tPull ≫ pPull = stdSimplex.σ (1 : Fin 2) := by
        dsimp only [pPull, tPull, squarePull, baseSquare]
        rw [Category.assoc, pullback.lift_snd, reassoc_of% pointLeg_apexCylinder_triangle,
          show pointLeg ≫ pointLegIso.hom = 𝟙 I from pointLegIso.inv_hom_id, Category.comp_id]
      have hPullEdge (i : Fin 3) :
          IsCocartesianEdge pPull (stdSimplex.δ i ≫ tPull) ↔
            IsCocartesianEdge p (stdSimplex.δ i ≫ t01) := by
        rw [MarkedSSet.cocartesianPullback_edge hp f, Category.assoc, hPullFst]
      have hPullBase : tPull ≫ pPull = stdSimplex.σ 1 ≫ stdSimplex.δ 2 ≫ tPull ≫ pPull := by
        rw [hPullSnd, show stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ 1 = 𝟙 I from by decide,
          Category.comp_id]
      have hf01 := (hPullEdge 2).1 (isCocartesianEdge_first_of_vertical_last_of_long
        (MarkedSSet.cocartesianPullback hp f) tPull hPullBase ((hPullEdge 0).2 hl01) ((hPullEdge 1).2 hd01))
      dsimp only [t01] at hf01
      rwa [reassoc_of% δ₂_triangle01_endpoint, reassoc_of% leftCylinderEndpoint_naturality, hStart]
        at hf01
  · intro h
    exact hRel.2 (relativeColimit_of_fiber_edge_isos hp hK a (fun e ↦ hTransport e (h e)))

end

end HigherToposTheory
