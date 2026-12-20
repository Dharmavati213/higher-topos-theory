module

public import HigherToposTheory.Chapter4.RelativeColimits
public import HigherToposTheory.Chapter4.RelativeColimitInvariance
import all HigherToposTheory.Chapter4.RelativeColimitInvariance
public import HigherToposTheory.Chapter4.RelativeColimitCocartesianHomotopy
import all HigherToposTheory.Chapter4.RelativeColimits
public import HigherToposTheory.Chapter2.LocallyCartesianFibrations
public import LeanFormalizations.Quasicategories.CocartesianSectionEvaluation
import all LeanFormalizations.Quasicategories.CocartesianSectionEvaluation

import LeanFormalizations.Quasicategories.TrivialFibrationIsoClasses
import LeanFormalizations.Quasicategories.CoherentIsomorphismExtensions
import LeanFormalizations.Quasicategories.CategoricalEquivalenceCoproducts
import LeanFormalizations.Quasicategories.StandardSimplexVertexRestriction
import LeanFormalizations.Quasicategories.LeftAnodyneOvercategoryRestriction
import LeanFormalizations.Quasicategories.ConeApexLeftAnodyne
import LeanFormalizations.Quasicategories.CoherentSourceLeftAnodyne
import LeanFormalizations.Quasicategories.CartesianCoherentSlicePath
import all LeanFormalizations.Quasicategories.KanPullbackCospans
import all HigherToposTheory.Chapter2.HomotopyCartesianSquares
import all HigherToposTheory.Chapter2.LeftFibrationContractibleFibers

/-!
# Relative colimits and coCartesian edge transports

The transport in [HTT Proposition 4.3.1.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=283)
(printed pp. 265–266, PDF pp. 283–284) is represented by a family of coCartesian sections of one prescribed edge.
Both evaluations have values in the literal strict endpoint fibers.
-/

public section

open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
  (hasSimplicialHomotopyInverse_of_rlp_monomorphisms cocartesianEdgeSections cocartesianEdgeSectionSource edgeSectionEvaluation
    rlp_monomorphisms_cocartesianEdgeSectionSource)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {A X S : SSet.{u}}

/-- A locally coCartesian fibration is an inner fibration whose pullback
over each actual base edge is coCartesian. -/
@[expose]
def IsLocallyCocartesianFibration (q : X ⟶ S) : Prop :=
  InnerFibration q ∧ ∀ e : (Δ[1] : SSet.{u}) ⟶ S, IsCocartesianFibration (pullback.snd q e)

theorem IsLocallyCocartesianFibration.innerFibration {q : X ⟶ S}
    (hq : IsLocallyCocartesianFibration q) : InnerFibration q :=
  hq.1

theorem IsLocallyCocartesianFibration.isCocartesianFibration_pullback {q : X ⟶ S}
    (hq : IsLocallyCocartesianFibration q) (e : (Δ[1] : SSet.{u}) ⟶ S) :
    IsCocartesianFibration (pullback.snd q e) :=
  hq.2 e

namespace RelativeColimitEdgeTransport

abbrev endpointFiber (q : X ⟶ S) (e : (Δ[1] : SSet.{u}) ⟶ S) (i : Fin 2) : SSet.{u} :=
  pullback q (stdSimplex.δ i ≫ e)

/-- The endpoint fiber obtained by first pulling back over the edge is
canonically isomorphic to the strict fiber over the same endpoint. -/
def edgeEndpointFiberIso (q : X ⟶ S) (e : (Δ[1] : SSet.{u}) ⟶ S) (i : Fin 2) :
    pullback (pullback.snd q e) (stdSimplex.δ i ≫ 𝟙 (Δ[1] : SSet.{u})) ≅ endpointFiber q e i :=
  pullbackLeftPullbackSndIso q e _ ≪≫
    pullback.congrHom rfl (congrArg (· ≫ e) (Category.comp_id (stdSimplex.δ i)))

/-- The actual simplicial set of coCartesian transport sections after
pullback over the prescribed edge. -/
abbrev edgeSections (q : X ⟶ S) (e : (Δ[1] : SSet.{u}) ⟶ S) :=
  cocartesianEdgeSections (pullback.snd q e) (𝟙 (Δ[1] : SSet.{u}))

/-- Source evaluation into the original strict fiber. -/
def source (q : X ⟶ S) (e : (Δ[1] : SSet.{u}) ⟶ S) :
    (edgeSections q e : SSet.{u}) ⟶ endpointFiber q e 1 :=
  cocartesianEdgeSectionSource (pullback.snd q e) (𝟙 _) ≫ (edgeEndpointFiberIso q e 1).hom

/-- Target evaluation into the original strict fiber. -/
def target (q : X ⟶ S) (e : (Δ[1] : SSet.{u}) ⟶ S) :
    (edgeSections q e : SSet.{u}) ⟶ endpointFiber q e 0 :=
  (edgeSections q e).ι ≫ edgeSectionEvaluation (pullback.snd q e) (𝟙 _) 0 ≫
    (edgeEndpointFiberIso q e 0).hom

/-- A transport of a diagram retains its prescribed source in the strict source fiber. -/
abbrev Transport (q : X ⟶ S) (e : (Δ[1] : SSet.{u}) ⟶ S)
    (a : A ⟶ endpointFiber q e 1) :=
  { t : A ⟶ (edgeSections q e : SSet.{u}) // t ≫ source q e = a }

/-- The transported diagram in the strict target fiber. -/
def Transport.diagram {q : X ⟶ S} {e : (Δ[1] : SSet.{u}) ⟶ S}
    {a : A ⟶ endpointFiber q e 1} (t : Transport q e a) : A ⟶ endpointFiber q e 0 :=
  t.val ≫ target q e

/-- A change of diagram shape restricts a transport over the same edge. -/
def Transport.precomp {B : SSet.{u}} {q : X ⟶ S} {e : (Δ[1] : SSet.{u}) ⟶ S}
    {a : A ⟶ endpointFiber q e 1} (t : Transport q e a) (b : B ⟶ A) :
    Transport q e (b ≫ a) :=
  ⟨b ≫ t.val, by rw [Category.assoc, t.property]⟩

/-- Transported diagrams restrict by the same shape map in the target fiber. -/
@[simp]
theorem Transport.precomp_diagram {B : SSet.{u}} {q : X ⟶ S} {e : (Δ[1] : SSet.{u}) ⟶ S}
    {a : A ⟶ endpointFiber q e 1} (t : Transport q e a) (b : B ⟶ A) :
    (t.precomp b).diagram = b ≫ t.diagram :=
  Category.assoc _ _ _

/-- Source evaluation for a local coCartesian transport is a trivial Kan fibration. -/
theorem trivialKanFibrations_source {q : X ⟶ S} (hq : IsLocallyCocartesianFibration q)
    (e : (Δ[1] : SSet.{u}) ⟶ S) : trivialKanFibrations (source q e) := by
  rw [source, trivialKanFibrations_eq_rlp_monomorphisms]
  apply (monomorphisms SSet.{u}).rlp.comp_mem
  · apply rlp_monomorphisms_cocartesianEdgeSectionSource
    exact (isCocartesianFibration_iff_shared _).1 (hq.isCocartesianFibration_pullback e)
  · exact MorphismProperty.of_isIso _ _

/-- Each specified source diagram has a transport over the given edge. -/
theorem nonempty_transport {q : X ⟶ S} (hq : IsLocallyCocartesianFibration q)
    (e : (Δ[1] : SSet.{u}) ⟶ S) (a : A ⟶ endpointFiber q e 1) :
    Nonempty (Transport q e a) := by
  obtain ⟨t, ht⟩ := exists_section_of_trivialKanFibrations (trivialKanFibrations_source hq e)
  exact ⟨⟨a ≫ t, by rw [Category.assoc, ht, Category.comp_id]⟩⟩


/-- Two transports of the same diagram induce isomorphic target diagrams
in the homotopy category of the simplicial function space. -/
theorem Transport.functionSpaceIsoClass_eq {q : X ⟶ S} (hq : IsLocallyCocartesianFibration q)
    {e : (Δ[1] : SSet.{u}) ⟶ S} {a : A ⟶ endpointFiber q e 1}
    (t t' : Transport q e a) :
    SSet.functionSpaceIsoClass t.diagram = SSet.functionSpaceIsoClass t'.diagram := by
  have hf : (monomorphisms SSet.{u}).rlp (source q e) :=
    trivialKanFibrations_eq_rlp_monomorphisms ▸ trivialKanFibrations_source hq e
  obtain ⟨H, h₀, h₁, _⟩ := SSet.exists_coherentHomotopy_over_of_rlp_monomorphisms hf t.property t'.property
  let : InnerFibration (pullback.snd q (stdSimplex.δ (0 : Fin 2) ≫ e)) :=
    (innerFibration_iff _).2 (innerFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      ((innerFibration_iff q).1 hq.innerFibration))
  let : (Δ[0] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 0
  let : (endpointFiber q e 0).Quasicategory := quasicategory_of_innerFibration (pullback.snd q _)
  apply LeanFormalizations.Quasicategories.functionSpaceIsoClass_eq_of_coherentCylinder
    (H ≫ target q e)
  · rw [← Category.assoc, h₀]
    rfl
  · rw [← Category.assoc, h₁]
    rfl

/-- The absolute colimit test on the transported cone is independent of
the coCartesian section chosen over the prescribed edge. -/
theorem Transport.isColimitDiagram_iff {K : SSet.{u}} {q : X ⟶ S}
    (hq : IsLocallyCocartesianFibration q)
    {e : (Δ[1] : SSet.{u}) ⟶ S} {a : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ endpointFiber q e 1}
    (t t' : Transport q e a) :
    IsColimitDiagram t.diagram ↔ IsColimitDiagram t'.diagram := by
  let : InnerFibration (pullback.snd q (stdSimplex.δ (0 : Fin 2) ≫ e)) :=
    (innerFibration_iff _).2 (innerFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      ((innerFibration_iff q).1 hq.innerFibration))
  let : (Δ[0] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 0
  let : (endpointFiber q e 0).Quasicategory := quasicategory_of_innerFibration (pullback.snd q _)
  let f := stdSimplex.isTerminalObj₀.from (endpointFiber q e 0)
  let : InnerFibration f := (quasicategory_iff_of_isTerminal f stdSimplex.isTerminalObj₀).1 inferInstance
  exact (isRelativeColimitDiagram_stdSimplexZero_iff _).symm.trans
    ((isRelativeColimitDiagram_iff_of_functionSpaceIsoClass_eq f (t.functionSpaceIsoClass_eq hq t')).trans
      (isRelativeColimitDiagram_stdSimplexZero_iff _))


section TargetSlices

variable {K L Y : SSet.{u}}

open scoped CategoryTheory.Prod

local notation "lastPoint" => stdSimplex.δ (0 : Fin 2)

abbrev sliceProjection (a : L ⟶ Y) (q : Y ⟶ (Δ[1] : SSet.{u})) :=
  simplicialUndercategoryProjection a ≫ q

/-- The undercategory restricted to cones with free part over the last vertex. -/
abbrev targetSlice (q : Y ⟶ (Δ[1] : SSet.{u})) (a : L ⟶ Y) :=
  pullback (sliceProjection a q) lastPoint

/-- Restriction of the fixed diagram in the actual last-vertex slice. -/
def targetSliceChange (q : Y ⟶ (Δ[1] : SSet.{u})) (k : K ⟶ L) (a : L ⟶ Y)
    {b : K ⟶ Y} (w : k ≫ a = b) : targetSlice q a ⟶ targetSlice q b :=
  pullback.lift
    (pullback.fst (sliceProjection a q) lastPoint ≫ simplicialUndercategoryChange
      (r := b) a k (𝟙 Y) (by simpa only [Category.comp_id] using w))
    (pullback.snd _ _) (by
      rw [Category.assoc, ← Category.assoc (simplicialUndercategoryChange ..),
        simplicialUndercategoryChange_projection, Category.comp_id, pullback.condition])

/-- Restriction of the fixed diagram in the actual last-vertex slice. -/
abbrev targetSliceRestriction (q : Y ⟶ (Δ[1] : SSet.{u})) (k : K ⟶ L) (a : L ⟶ Y) :
    targetSlice q a ⟶ targetSlice q (k ≫ a) :=
  targetSliceChange q k a rfl

private theorem targetSliceChange_comp {B : SSet.{u}} (q : Y ⟶ (Δ[1] : SSet.{u}))
    (k : K ⟶ L) (j : L ⟶ B) (a : B ⟶ Y)
    {b : L ⟶ Y} (v : j ≫ a = b) {c : K ⟶ Y} (w : k ≫ b = c) :
    targetSliceChange q j a v ≫ targetSliceChange q k b w =
      targetSliceChange q (k ≫ j) a ((Category.assoc _ _ _).trans (congrArg (k ≫ ·) v) |>.trans w) := by
  apply pullback.hom_ext
  · simp only [targetSliceChange, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
    rw [undercategoryChange_comp]
    congr 1
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem targetSliceChange_congr {q : Y ⟶ (Δ[1] : SSet.{u})}
    {k k' : K ⟶ L} (h : k = k') {a : L ⟶ Y} {b : K ⟶ Y} (w : k ≫ a = b) :
    targetSliceChange q k a w = targetSliceChange q k' a (by rwa [← h]) := by
  subst h
  rfl

private theorem undercategoryHom_ext_of_projection_eq (a : L ⟶ (Δ[1] : SSet.{u}))
    {x y : K ⟶ simplicialUndercategory a}
    (h : x ≫ simplicialUndercategoryProjection a = y ≫ simplicialUndercategoryProjection a) : x = y := by
  let e := simplicialUndercategoryHomEquiv a K
  apply e.injective
  apply Subtype.ext
  apply LeanFormalizations.Quasicategories.stdSimplex_hom_ext_on_vertices
  intro v
  rcases simplicialJoin_vertex_mem_range L K v with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app ((e x).property.trans (e y).property.symm) _) w
  · rw [simplicialUndercategoryProjection_homEquiv a x,
      simplicialUndercategoryProjection_homEquiv a y] at h
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h _) w

private def baseTargetWitness (a : L ⟶ (Δ[1] : SSet.{u})) :
    (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory a :=
  (simplicialUndercategoryHomEquiv a _).symm
    ⟨simplicialJoinBifunctor.map (a ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      (simplicialJoinStdIso 1 0).hom ≫ stdSimplex.map (SimplexCategory.σ (1 : Fin 2)), by
      rw [← Category.assoc, ← Category.assoc, simplicialJoinInl_naturality,
        Category.assoc, Category.assoc, ← Category.assoc (simplicialJoinInl _ _),
        simplicialJoinStdIso_inl, ← stdSimplex.map_comp]
      erw [show AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌ ≫ SimplexCategory.σ (1 : Fin 2) =
        𝟙 ⦋1⦌ by decide]
      simp⟩

private theorem baseTargetWitness_projection (a : L ⟶ (Δ[1] : SSet.{u})) :
    baseTargetWitness a ≫ simplicialUndercategoryProjection a = lastPoint := by
  rw [simplicialUndercategoryProjection_homEquiv, baseTargetWitness, Equiv.apply_symm_apply]
  dsimp only
  rw [← Category.assoc, ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp,
    Category.assoc, reassoc_of% simplicialJoinStdIso_inr, ← stdSimplex.map_comp]
  exact congrArg stdSimplex.map (by decide :
    AugmentedSimplexCategory.inr' ⦋1⦌ ⦋0⦌ ≫ SimplexCategory.σ (1 : Fin 2) = SimplexCategory.δ 0)

private def targetSliceIntoRelative (q : Y ⟶ (Δ[1] : SSet.{u})) (k : K ⟶ L) (a : L ⟶ Y) :
    targetSlice q (k ≫ a) ⟶ relativeSimplicialUndercategory k a q :=
  pullback.lift (pullback.fst (sliceProjection (k ≫ a) q) lastPoint)
    (pullback.snd (sliceProjection (k ≫ a) q) lastPoint ≫ baseTargetWitness (a ≫ q)) (by
      apply undercategoryHom_ext_of_projection_eq
      simp only [Category.assoc, simplicialUndercategoryChange_projection, Category.comp_id,
        baseTargetWitness_projection]
      exact pullback.condition)

private theorem targetSliceRestriction_isPullback
    (q : Y ⟶ (Δ[1] : SSet.{u})) (k : K ⟶ L) (a : L ⟶ Y) :
    IsPullback (pullback.fst (sliceProjection a q) lastPoint) (targetSliceRestriction q k a)
      (simplicialUndercategoryRelativeComparison k a q) (targetSliceIntoRelative q k a) := by
  let f := simplicialUndercategoryRelativeComparison k a q
  let g := targetSliceIntoRelative q k a
  let r := targetSliceRestriction q k a
  have ww : pullback.fst (sliceProjection a q) lastPoint ≫ f = r ≫ g := by
    apply pullback.hom_ext
    · simp [f, g, r, targetSliceIntoRelative, targetSliceChange]
    · apply undercategoryHom_ext_of_projection_eq
      simp only [f, g, r, targetSliceIntoRelative, targetSliceChange, Category.assoc,
        pullback.lift_snd_assoc, simplicialUndercategoryRelativeComparison_snd_assoc,
        simplicialUndercategoryChange_projection, baseTargetWitness_projection]
      exact pullback.condition
  refine IsPullback.of_isLimit (PullbackCone.isLimitAux' (PullbackCone.mk _ _ ww) ?_)
  intro s
  let f₀ : s.pt ⟶ Δ[0] := s.snd ≫ pullback.snd _ _
  have h₀ : s.fst ≫ sliceProjection a q = f₀ ≫ lastPoint := by
    have h := congrArg (fun v => v ≫ pullback.snd _ _ ≫
      simplicialUndercategoryProjection (a ≫ q)) s.condition
    simpa only [f, g, f₀, targetSliceIntoRelative, Category.assoc, pullback.lift_snd_assoc,
      simplicialUndercategoryRelativeComparison_snd_assoc, simplicialUndercategoryChange_projection,
      baseTargetWitness_projection] using h
  refine ⟨pullback.lift s.fst f₀ h₀, pullback.lift_fst _ _ _, ?_, ?_⟩
  · change pullback.lift s.fst f₀ h₀ ≫ r = s.snd
    apply pullback.hom_ext
    · have h := congrArg (fun v => v ≫ pullback.fst _ _) s.condition
      simp only [f, g, targetSliceIntoRelative, Category.assoc, pullback.lift_fst] at h
      erw [simplicialUndercategoryRelativeComparison_fst] at h
      simpa only [r, targetSliceRestriction, targetSliceChange, Category.assoc, pullback.lift_fst_assoc,
        pullback.lift_fst] using h
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · intro z hz _
    dsimp only [PullbackCone.mk_pt, PullbackCone.mk_π_app_left] at z hz ⊢
    apply pullback.hom_ext
    · exact hz.trans (pullback.lift_fst _ _ _).symm
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem targetSliceRestriction_trivialKanFibrations
    (q : Y ⟶ (Δ[1] : SSet.{u})) (k : K ⟶ L) (a : L ⟶ Y)
    (h : trivialKanFibrations (simplicialUndercategoryRelativeComparison k a q)) :
    trivialKanFibrations (targetSliceRestriction q k a) :=
  trivialKanFibrations.of_isPullback (targetSliceRestriction_isPullback q k a) h

private theorem targetSliceRestriction_isLeftFibration
    (q : Y ⟶ (Δ[1] : SSet.{u})) [InnerFibration q] (k : K ⟶ L) [Mono k] (a : L ⟶ Y) :
    IsLeftFibration (targetSliceRestriction q k a) :=
  (isLeftFibration_iff_leftFibrations _).2
    (LeanFormalizations.Quasicategories.leftFibrations.of_isPullback (targetSliceRestriction_isPullback q k a)
      ((isLeftFibration_iff_leftFibrations _).1
        (isLeftFibration_simplicialUndercategoryRelativeComparison k a q)))

end TargetSlices

section TransportFamily

open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
  (edgeSectionEvaluation_fst_eq_family mem_cocartesianEdgeSections_obj_zero
    rightAnodyneExtensions_terminalCylinderEndpoint sectionEdge_vertex sectionSpaceHomEquiv)

private def parameterEndpoint (A : SSet.{u}) (i : Fin 2) :
    A ⟶ (Δ[1] : SSet.{u}) ⊗ A :=
  lift (stdSimplex.isTerminalObj₀.from A ≫ stdSimplex.δ i) (𝟙 A)

private theorem parameterEndpoint_naturality {K L : SSet.{u}} (k : K ⟶ L) (i : Fin 2) :
    parameterEndpoint K i ≫ (Δ[1] : SSet.{u}) ◁ k = k ≫ parameterEndpoint L i := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [parameterEndpoint, Category.assoc, whiskerLeft_fst, lift_fst]
    rw [← Category.assoc k, stdSimplex.isTerminalObj₀.hom_ext
      (k ≫ stdSimplex.isTerminalObj₀.from L) (stdSimplex.isTerminalObj₀.from K)]
  · simp [parameterEndpoint]

private theorem isRightAnodyne_parameterEndpoint_target (A : SSet.{u}) :
    IsRightAnodyne (parameterEndpoint A 0) := by
  have eq : parameterEndpoint A 0 = SSet.ι₁ ≫ (β_ A (Δ[1] : SSet.{u})).hom := by
    rw [SSet.ι₁, lift_braiding_hom, parameterEndpoint, stdSimplex.δ_zero_eq_const]
    rfl
  rw [eq, isRightAnodyne_iff_rightAnodyneExtensions]
  change LeanFormalizations.Quasicategories.rightFibrations.llp _
  exact LeanFormalizations.Quasicategories.rightFibrations.llp.comp_mem _ _
    (rightAnodyneExtensions_terminalCylinderEndpoint A) (MorphismProperty.of_isIso _ _)

/-- The endpoint fiber as a strict subobject of the pullback over the edge. -/
def endpointInclusion (q : X ⟶ S) (e : (Δ[1] : SSet.{u}) ⟶ S) (i : Fin 2) :
    endpointFiber q e i ⟶ pullback q e :=
  (edgeEndpointFiberIso q e i).inv ≫ pullback.fst _ _

/-- Evaluation of the actual coCartesian sections over the prescribed edge. -/
def Transport.family {q : X ⟶ S} {e : (Δ[1] : SSet.{u}) ⟶ S}
    {a : A ⟶ endpointFiber q e 1} (t : Transport q e a) :
    (Δ[1] : SSet.{u}) ⊗ A ⟶ pullback q e :=
  (sectionSpaceHomEquiv (pullback.snd q e) (𝟙 _) A (t.val ≫ (edgeSections q e).ι)).val

private theorem Transport.isCocartesianEdge_family {q : X ⟶ S} {e : (Δ[1] : SSet.{u}) ⟶ S}
    {a : A ⟶ endpointFiber q e 1} (t : Transport q e a) (x : A _⦋0⦌) :
    IsCocartesianEdge (pullback.snd q e) (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const x) ≫ t.family) := by
  apply (isCocartesianEdge_iff_shared _ _).2
  rw [Transport.family, ← sectionEdge_vertex]
  exact (mem_cocartesianEdgeSections_obj_zero _ _ _).1 (t.val.app (op ⦋0⦌) x).property

private theorem endpointEvaluation_family {q : X ⟶ S} {e : (Δ[1] : SSet.{u}) ⟶ S}
    {a : A ⟶ endpointFiber q e 1} (t : Transport q e a) (i : Fin 2) :
    parameterEndpoint A i ≫ t.family =
      t.val ≫ (edgeSections q e).ι ≫ edgeSectionEvaluation (pullback.snd q e) (𝟙 _) i ≫
        (edgeEndpointFiberIso q e i).hom ≫ endpointInclusion q e i := by
  simp only [endpointInclusion, Iso.hom_inv_id_assoc]
  rw [← Category.assoc t.val, edgeSectionEvaluation_fst_eq_family, Transport.family,
    ← Category.assoc, lift_whiskerRight, parameterEndpoint]
  rfl

private theorem Transport.family_source {q : X ⟶ S} {e : (Δ[1] : SSet.{u}) ⟶ S}
    {a : A ⟶ endpointFiber q e 1} (t : Transport q e a) :
    parameterEndpoint A 1 ≫ t.family = a ≫ endpointInclusion q e 1 := by
  rw [endpointEvaluation_family]
  simpa only [source, cocartesianEdgeSectionSource, Category.assoc] using
    congrArg (fun m => m ≫ endpointInclusion q e 1) t.property

private theorem Transport.family_target {q : X ⟶ S} {e : (Δ[1] : SSet.{u}) ⟶ S}
    {a : A ⟶ endpointFiber q e 1} (t : Transport q e a) :
    parameterEndpoint A 0 ≫ t.family = t.diagram ≫ endpointInclusion q e 0 := by
  rw [endpointEvaluation_family, Transport.diagram, target]
  simp only [Category.assoc]

end TransportFamily

section EdgeComparison

variable {K L Y : SSet.{u}}

open CartesianMonoidalCategory

private theorem trivialKanFibrations_iff_of_trivial_square
    {V V' W W' : SSet.{u}} {l : V ⟶ W} {r : V' ⟶ W'} {f : V ⟶ V'} {g : W ⟶ W'}
    (w : f ≫ r = l ≫ g) (hl : IsLeftFibration l) (hr : IsLeftFibration r)
    (hf : trivialKanFibrations f) (hg : trivialKanFibrations g) :
    trivialKanFibrations l ↔ trivialKanFibrations r := by
  constructor
  · intro h
    exact trivialKanFibrations_of_isLeftFibration_of_comp_left hf hr
      (w.symm ▸ trivialKanFibrations.comp_mem _ _ h hg)
  · intro h
    exact trivialKanFibrations_of_isLeftFibration_of_comp_right hl hg
      (w ▸ trivialKanFibrations.comp_mem _ _ hf h)

private theorem trivialKanFibrations_targetSliceRestriction_iff_of_endpoint
    (q : Y ⟶ (Δ[1] : SSet.{u})) [InnerFibration q] (k : K ⟶ L) [Mono k]
    (h : (Δ[1] : SSet.{u}) ⊗ L ⟶ Y) (i : Fin 2)
    (hL : trivialKanFibrations (targetSliceRestriction q (parameterEndpoint L i) h))
    (hK : trivialKanFibrations
      (targetSliceRestriction q (parameterEndpoint K i) ((Δ[1] : SSet.{u}) ◁ k ≫ h))) :
    trivialKanFibrations (targetSliceRestriction q k (parameterEndpoint L i ≫ h)) ↔
      trivialKanFibrations (targetSliceRestriction q ((Δ[1] : SSet.{u}) ◁ k) h) := by
  let j := (Δ[1] : SSet.{u}) ◁ k
  let d := k ≫ parameterEndpoint L i ≫ h
  have w : parameterEndpoint K i ≫ (j ≫ h) = d := by
    rw [← Category.assoc, parameterEndpoint_naturality, Category.assoc]
  let g := targetSliceChange q (parameterEndpoint K i) (j ≫ h) w
  have comm : targetSliceRestriction q (parameterEndpoint L i) h ≫
      targetSliceRestriction q k (parameterEndpoint L i ≫ h) =
      targetSliceRestriction q j h ≫ g := by
    simp only [targetSliceRestriction, g, targetSliceChange_comp]
    exact targetSliceChange_congr (parameterEndpoint_naturality k i).symm _
  let : Mono j := (tensorLeft (Δ[1] : SSet.{u})).map_mono k
  have hg : trivialKanFibrations g := by
    have aux {d' : K ⟶ Y} (w' : parameterEndpoint K i ≫ (j ≫ h) = d') :
        trivialKanFibrations (targetSliceChange q (parameterEndpoint K i) (j ≫ h) w') := by
      subst d'
      exact hK
    exact aux w
  exact trivialKanFibrations_iff_of_trivial_square comm
    (targetSliceRestriction_isLeftFibration q j h)
    (targetSliceRestriction_isLeftFibration q k (parameterEndpoint L i ≫ h)) hL hg |>.symm

/-- On the two actual last-vertex slices over an edge, restriction
for the source cone is trivial exactly when it is trivial for the
coCartesian transported cone. The comparison retains the given diagram
inclusion and the same fixed target vertex in both tests. -/
theorem Transport.trivialKanFibrations_targetSliceRestriction_iff
    {q : X ⟶ S} {e : (Δ[1] : SSet.{u}) ⟶ S} (hq : IsLocallyCocartesianFibration q)
    (k : K ⟶ L) [Mono k] {a : L ⟶ endpointFiber q e 1} (t : Transport q e a) :
    trivialKanFibrations (targetSliceRestriction (pullback.snd q e) k (a ≫ endpointInclusion q e 1)) ↔
      trivialKanFibrations
        (targetSliceRestriction (pullback.snd q e) k (t.diagram ≫ endpointInclusion q e 0)) := by
  let Q := pullback.snd q e
  let : InnerFibration Q := (innerFibration_iff _).2
    (innerFibrations.of_isPullback (IsPullback.of_hasPullback q e)
      ((innerFibration_iff q).1 hq.innerFibration))
  let : (Δ[1] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 1
  let j := (Δ[1] : SSet.{u}) ◁ k
  have hc (x : K _⦋0⦌) :
      IsCocartesianEdge Q (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const x) ≫ j ≫ t.family) := by
    rw [← Category.assoc, lift_whiskerLeft, SSet.const_comp]
    exact t.isCocartesianEdge_family (k.app _ x)
  have h₁ := trivialKanFibrations_targetSliceRestriction_iff_of_endpoint Q k t.family 1
    (targetSliceRestriction_trivialKanFibrations Q _ _
      (trivialKanFibrations_simplicialUndercategoryRelativeComparison_of_isCocartesian_natTrans
        Q t.family t.isCocartesianEdge_family))
    (targetSliceRestriction_trivialKanFibrations Q _ _
      (trivialKanFibrations_simplicialUndercategoryRelativeComparison_of_isCocartesian_natTrans
        Q (j ≫ t.family) hc))
  have h₀ := trivialKanFibrations_targetSliceRestriction_iff_of_endpoint Q k t.family 0
    (targetSliceRestriction_trivialKanFibrations Q _ _
      (trivialKanFibrations_simplicialUndercategoryRelativeComparison_of_rightAnodyne _
        (isRightAnodyne_parameterEndpoint_target L) t.family Q))
    (targetSliceRestriction_trivialKanFibrations Q _ _
      (trivialKanFibrations_simplicialUndercategoryRelativeComparison_of_rightAnodyne _
        (isRightAnodyne_parameterEndpoint_target K) (j ≫ t.family) Q))
  rw [t.family_source] at h₁
  rw [t.family_target] at h₀
  exact h₁.trans h₀.symm

end EdgeComparison

section AbsoluteTarget

open scoped CategoryTheory.Prod

variable {K L Y F : SSet.{u}}

local notation "lastPoint" => stdSimplex.δ (0 : Fin 2)

private theorem hom_into_edge_ext {K L : SSet.{u}} {f g : simplicialJoin K L ⟶ (Δ[1] : SSet.{u})}
    (hl : simplicialJoinInl K L ≫ f = simplicialJoinInl K L ≫ g)
    (hr : simplicialJoinInr K L ≫ f = simplicialJoinInr K L ≫ g) : f = g := by
  apply LeanFormalizations.Quasicategories.stdSimplex_hom_ext_on_vertices
  intro v
  rcases simplicialJoin_vertex_mem_range K L v with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app hl _) w
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app hr _) w

private def strictFiberSliceHom {q : Y ⟶ (Δ[1] : SSet.{u})} {i : F ⟶ Y}
    {p : F ⟶ (Δ[0] : SSet.{u})} (pb : IsPullback i p q lastPoint) (a : L ⟶ F) :
    simplicialUndercategory a ⟶ targetSlice q (a ≫ i) :=
  pullback.lift (simplicialUndercategoryChange (r := a ≫ i) a (𝟙 L) i (by simp))
    (stdSimplex.isTerminalObj₀.from _) (by
      rw [sliceProjection, ← Category.assoc, simplicialUndercategoryChange_projection,
        Category.assoc, pb.w, ← Category.assoc]
      exact congrArg (· ≫ lastPoint) (stdSimplex.isTerminalObj₀.hom_ext _ _))

private def strictFiberSliceIso {q : Y ⟶ (Δ[1] : SSet.{u})} {i : F ⟶ Y}
    {p : F ⟶ (Δ[0] : SSet.{u})} (pb : IsPullback i p q lastPoint) (a : L ⟶ F) :
    simplicialUndercategory a ≅ targetSlice q (a ≫ i) := by
  let T := targetSlice q (a ≫ i)
  let v : T ⟶ simplicialUndercategory (a ≫ i) := pullback.fst _ _
  let z := (simplicialUndercategoryHomEquiv (a ≫ i) T v).val
  let p₀ := stdSimplex.isTerminalObj₀.from (simplicialJoin L T)
  have w : z ≫ q = p₀ ≫ lastPoint := by
    apply hom_into_edge_ext
    · rw [← Category.assoc, (simplicialUndercategoryHomEquiv (a ≫ i) T v).property,
        Category.assoc, pb.w]
      rw [← Category.assoc a, ← Category.assoc (simplicialJoinInl L T)]
      exact congrArg (· ≫ lastPoint) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    · rw [← Category.assoc, ← simplicialUndercategoryProjection_homEquiv, Category.assoc, pullback.condition]
      rw [← Category.assoc]
      exact congrArg (· ≫ lastPoint) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hm : Mono lastPoint := by
    constructor
    intro Z f g _
    exact stdSimplex.isTerminalObj₀.hom_ext _ _
  let : Mono i := pb.mono_fst_of_mono
  let v' : T ⟶ simplicialUndercategory a := (simplicialUndercategoryHomEquiv a T).symm
    ⟨pb.lift z p₀ w, by
      apply (cancel_mono i).1
      rw [Category.assoc, pb.lift_fst]
      exact (simplicialUndercategoryHomEquiv (a ≫ i) T v).property⟩
  have inv_hom : v' ≫ strictFiberSliceHom pb a = 𝟙 T := by
    apply pullback.hom_ext
    · simp only [strictFiberSliceHom, Category.assoc, pullback.lift_fst, Category.id_comp]
      apply (simplicialUndercategoryHomEquiv (a ≫ i) T).injective
      apply Subtype.ext
      rw [simplicialUndercategoryHomEquiv_change]
      simp only [v', Equiv.apply_symm_apply, ← CategoryTheory.prod_id,
        CategoryTheory.Functor.map_id, Category.id_comp, pb.lift_fst]
      rfl
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  refine ⟨strictFiberSliceHom pb a, v', ?_, inv_hom⟩
  have hMono : Mono (strictFiberSliceHom pb a) := by
    constructor
    intro B f g eq
    have h := congrArg (fun m => m ≫ pullback.fst _ _) eq
    simp only [strictFiberSliceHom, Category.assoc, pullback.lift_fst] at h
    apply (simplicialUndercategoryHomEquiv a B).injective
    apply Subtype.ext
    apply (cancel_mono i).1
    have h' := congrArg (fun m => (simplicialUndercategoryHomEquiv (a ≫ i) B m).val) h
    simpa only [simplicialUndercategoryHomEquiv_change, ← CategoryTheory.prod_id,
      CategoryTheory.Functor.map_id, Category.id_comp] using h'
  apply (cancel_mono (strictFiberSliceHom pb a)).1
  rw [Category.assoc, inv_hom, Category.comp_id, Category.id_comp]

private theorem strictFiberSliceIso_naturality {q : Y ⟶ (Δ[1] : SSet.{u})} {i : F ⟶ Y}
    {p : F ⟶ (Δ[0] : SSet.{u})} (pb : IsPullback i p q lastPoint) (a : L ⟶ F) (k : K ⟶ L) :
    (strictFiberSliceIso pb a).hom ≫ targetSliceRestriction q k (a ≫ i) =
      simplicialUndercategoryChange (r := k ≫ a) a k (𝟙 F) (by simp) ≫
        (strictFiberSliceIso pb (k ≫ a)).hom ≫ eqToHom (by rw [Category.assoc]) := by
  have assoc : (k ≫ a) ≫ i = k ≫ (a ≫ i) := Category.assoc _ _ _
  have h : (strictFiberSliceIso pb a).hom ≫
      targetSliceChange q k (a ≫ i) assoc.symm =
      simplicialUndercategoryChange (r := k ≫ a) a k (𝟙 F) (by simp) ≫
        (strictFiberSliceIso pb (k ≫ a)).hom := by
    apply pullback.hom_ext
    · change (strictFiberSliceHom pb a ≫ targetSliceChange q k (a ≫ i) assoc.symm) ≫ pullback.fst _ _ =
        (_ ≫ strictFiberSliceHom pb (k ≫ a)) ≫ pullback.fst _ _
      simp only [strictFiberSliceHom, targetSliceChange, Category.assoc, pullback.lift_fst,
        pullback.lift_fst_assoc]
      rw [undercategoryChange_comp, undercategoryChange_comp]
      exact simplicialUndercategoryChange_eq _ _ _ _ _
        ((Category.comp_id _).trans (Category.id_comp _).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm) _
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hc {b : K ⟶ Y} (w : k ≫ (a ≫ i) = b) :
      targetSliceChange q k (a ≫ i) w ≫ eqToHom (congrArg (targetSlice q) w.symm) =
        targetSliceRestriction q k (a ≫ i) := by
    subst b
    simp only [eqToHom_refl, Category.comp_id]
  calc
    _ = ((strictFiberSliceIso pb a).hom ≫ targetSliceChange q k (a ≫ i) assoc.symm) ≫
      eqToHom (congrArg (targetSlice q) assoc) := by rw [Category.assoc, hc]
    _ = _ := by
      simpa only [Category.assoc] using congrArg (· ≫ eqToHom (congrArg (targetSlice q) assoc)) h

/-- When the fixed diagram lies over the last vertex, the relative
last-vertex test is the ordinary colimit test in the actual target fiber. -/
theorem Transport.isColimitDiagram_iff_targetSliceRestriction
    {q : X ⟶ S} {e : (Δ[1] : SSet.{u}) ⟶ S}
    {a : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ endpointFiber q e 1} (t : Transport q e a) :
    IsColimitDiagram t.diagram ↔
      trivialKanFibrations (targetSliceRestriction (pullback.snd q e) (simplicialJoinInl K Δ[0])
        (t.diagram ≫ endpointInclusion q e 0)) := by
  let Q := pullback.snd q e
  let e₀ := edgeEndpointFiberIso q e 0
  let k := simplicialJoinInl K (Δ[0] : SSet.{u})
  have pb : IsPullback (endpointInclusion q e 0) (e₀.inv ≫ pullback.snd _ _) Q lastPoint := by
    have h : lastPoint ≫ 𝟙 (Δ[1] : SSet.{u}) = lastPoint := Category.comp_id _
    exact (IsPullback.of_hasPullback Q (lastPoint ≫ 𝟙 _)).of_iso'
      e₀.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by rfl) (by rfl) (by simp) (by simp)
  rw [isColimitDiagram_iff_trivialKanFibrations_restrict]
  exact (trivialKanFibrations.arrow_mk_iso_iff
    (Arrow.isoMk (strictFiberSliceIso pb t.diagram)
      (strictFiberSliceIso pb (k ≫ t.diagram) ≪≫
        eqToIso (congrArg (targetSlice Q) (Category.assoc k t.diagram (endpointInclusion q e 0))))
      (strictFiberSliceIso_naturality pb t.diagram k)))

end AbsoluteTarget

section RelativeTransport

variable {K : SSet.{u}}

/-- View the prescribed source diagram in the strict source fiber of an
edge whose source is the prescribed vertex. -/
def sourceDiagramOfEdge (q : X ⟶ S) {s : (Δ[0] : SSet.{u}) ⟶ S}
    (a : A ⟶ pullback q s) {e : (Δ[1] : SSet.{u}) ⟶ S} (he : stdSimplex.δ (1 : Fin 2) ≫ e = s) :
    A ⟶ endpointFiber q e 1 :=
  a ≫ (pullback.congrHom rfl he).inv

private theorem endpointInclusion_fst (q : X ⟶ S) (e : (Δ[1] : SSet.{u}) ⟶ S) (i : Fin 2) :
    endpointInclusion q e i ≫ pullback.fst q e = pullback.fst q (stdSimplex.δ i ≫ e) := by
  simp only [endpointInclusion, edgeEndpointFiberIso, Iso.trans_inv, Category.assoc,
    pullbackLeftPullbackSndIso_inv_fst, pullback.congrHom_inv, pullback.map, pullback.lift_fst, Category.comp_id]

private theorem sourceDiagramOfEdge_inclusion_fst {q : X ⟶ S} {s : (Δ[0] : SSet.{u}) ⟶ S}
    (a : A ⟶ pullback q s) {e : (Δ[1] : SSet.{u}) ⟶ S} (he : stdSimplex.δ (1 : Fin 2) ≫ e = s) :
    (sourceDiagramOfEdge q a he ≫ endpointInclusion q e 1) ≫ pullback.fst q e =
      a ≫ pullback.fst q s := by
  subst s
  rw [Category.assoc, endpointInclusion_fst, sourceDiagramOfEdge]
  simp

/-- If the given cone is a relative colimit, each of its coCartesian
transports is an absolute colimit in the strict target fiber. This is the
forward implication of [HTT Proposition 4.3.1.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=283). -/
theorem isColimitDiagram_transport_of_isRelativeColimitDiagram {q : X ⟶ S}
    (hq : IsLocallyCocartesianFibration q) {s : (Δ[0] : SSet.{u}) ⟶ S}
    (a : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ pullback q s)
    (ha : IsRelativeColimitDiagram q (a ≫ pullback.fst q s))
    {e : (Δ[1] : SSet.{u}) ⟶ S} (he : stdSimplex.δ (1 : Fin 2) ≫ e = s)
    (t : Transport q e (sourceDiagramOfEdge q a he)) : IsColimitDiagram t.diagram := by
  let Q := pullback.snd q e
  let k := simplicialJoinInl K (Δ[0] : SSet.{u})
  let b := sourceDiagramOfEdge q a he ≫ endpointInclusion q e 1
  let : InnerFibration q := hq.innerFibration
  have hpb : IsRelativeColimitDiagram Q b :=
    isRelativeColimitDiagram_of_isPullback (IsPullback.of_hasPullback q e) b
      ((sourceDiagramOfEdge_inclusion_fst a he).symm ▸ ha)
  have hs : trivialKanFibrations (targetSliceRestriction Q k b) :=
    targetSliceRestriction_trivialKanFibrations Q k b hpb
  let : Mono k := mono_simplicialJoinInl K (Δ[0] : SSet.{u})
  exact t.isColimitDiagram_iff_targetSliceRestriction.2
    ((t.trivialKanFibrations_targetSliceRestriction_iff hq k).1 hs)

end RelativeTransport

section BaseEdge

open scoped CategoryTheory.Prod

variable {K L : SSet.{u}}

private def collapseToEdge (L : SSet.{u}) : simplicialJoin L (Δ[0] : SSet.{u}) ⟶ Δ[1] :=
  simplicialJoinBifunctor.map (stdSimplex.isTerminalObj₀.from L ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
    (simplicialJoinStdIso 0 0).hom

private theorem collapseToEdge_inl (L : SSet.{u}) :
    simplicialJoinInl L (Δ[0] : SSet.{u}) ≫ collapseToEdge L =
      stdSimplex.isTerminalObj₀.from L ≫ stdSimplex.δ (1 : Fin 2) := by
  rw [collapseToEdge, ← Category.assoc, simplicialJoinInl_naturality, Category.assoc,
    simplicialJoinInl_stdSimplexZero_iso]

private theorem collapseToEdge_inr (L : SSet.{u}) :
    simplicialJoinInr L (Δ[0] : SSet.{u}) ≫ collapseToEdge L = stdSimplex.δ (0 : Fin 2) := by
  rw [collapseToEdge, ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp,
    simplicialJoinStdIso_inr]
  exact congrArg stdSimplex.map (by decide : AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ 0)

private abbrev constantCone (L : SSet.{u}) (s : (Δ[0] : SSet.{u}) ⟶ S) :
    L ⟶ S := stdSimplex.isTerminalObj₀.from L ≫ s

private def undercategoryEdgeVertex (L : SSet.{u}) {s : (Δ[0] : SSet.{u}) ⟶ S}
    (e : (Δ[1] : SSet.{u}) ⟶ S) (he : stdSimplex.δ (1 : Fin 2) ≫ e = s) :
    (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory (constantCone L s) :=
  (simplicialUndercategoryHomEquiv _ _).symm
    ⟨collapseToEdge L ≫ e, by rw [← Category.assoc, collapseToEdge_inl, Category.assoc, he]⟩

private theorem rlp_monomorphisms_apexRestriction [S.Quasicategory]
    (a : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ S) :
    (monomorphisms SSet.{u}).rlp (simplicialUndercategoryChange
      (r := simplicialJoinInr K Δ[0] ≫ a) a (simplicialJoinInr K Δ[0]) (𝟙 S) (by simp)) := by
  let j := simplicialJoinInr K (Δ[0] : SSet.{u})
  exact ((monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff
    (Arrow.isoMk (simplicialUndercategoryIsoShared a) (simplicialUndercategoryIsoShared (j ≫ a))
      (simplicialUndercategoryIsoShared_restrict' a j).symm)).2
    (LeanFormalizations.Quasicategories.rlp_monomorphisms_joinExtensionsRestrict_of_rightAnodyne j
      (LeanFormalizations.Quasicategories.rightAnodyneExtensions_simplicialJoinInr_point K) a)

private theorem exists_coherent_baseEdgeVertex [S.Quasicategory]
    (s : (Δ[0] : SSet.{u}) ⟶ S)
    (t : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory (constantCone (simplicialJoin K Δ[0]) s)) :
    ∃ (e : (Δ[1] : SSet.{u}) ⟶ S) (he : stdSimplex.δ (1 : Fin 2) ≫ e = s)
      (H : SSet.coherentIso.{u} ⟶ simplicialUndercategory (constantCone (simplicialJoin K Δ[0]) s)),
      SSet.coherentIso.sourceInclusion ≫ H = t ∧
      SSet.const SSet.coherentIso.x₁ ≫ H = undercategoryEdgeVertex (simplicialJoin K Δ[0]) e he ∧
      H ≫ simplicialUndercategoryProjection _ =
        stdSimplex.isTerminalObj₀.from _ ≫ (t ≫ simplicialUndercategoryProjection _) := by
  let L := simplicialJoin K (Δ[0] : SSet.{u})
  let a := constantCone L s
  let j := simplicialJoinInr K (Δ[0] : SSet.{u})
  let r := simplicialUndercategoryChange (r := j ≫ a) a j (𝟙 S) (by simp)
  let u := (simplicialUndercategoryHomEquiv (j ≫ a) Δ[0] (t ≫ r)).val
  let e := (simplicialJoinStdIso 0 0).inv ≫ u
  have he : stdSimplex.δ (1 : Fin 2) ≫ e = s := by
    dsimp only [e]
    rw [← simplicialJoinInl_stdSimplexZero_iso, Category.assoc, Iso.hom_inv_id_assoc]
    trans j ≫ a
    · exact (simplicialUndercategoryHomEquiv (j ≫ a) Δ[0] (t ≫ r)).property
    · change j ≫ stdSimplex.isTerminalObj₀.from L ≫ s = s
      rw [← Category.assoc]
      exact (congrArg (· ≫ s) (stdSimplex.isTerminalObj₀.hom_ext _ _)).trans (Category.id_comp _)
  let t' := undercategoryEdgeVertex L e he
  have hr : t' ≫ r = t ≫ r := by
    apply (simplicialUndercategoryHomEquiv (j ≫ a) Δ[0]).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_change]
    simp only [t', undercategoryEdgeVertex, Equiv.apply_symm_apply, Category.comp_id]
    change simplicialJoinBifunctor.map (j ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ collapseToEdge L ≫ e = u
    unfold collapseToEdge e
    simp only [Category.assoc]
    rw [← Category.assoc (simplicialJoinBifunctor.map _) (simplicialJoinBifunctor.map _),
      ← CategoryTheory.Functor.map_comp, CategoryTheory.prod_comp, Category.comp_id,
      IsTerminal.hom_ext stdSimplex.isTerminalObj₀ (j ≫ stdSimplex.isTerminalObj₀.from L) (𝟙 _),
      ← CategoryTheory.prod_id, CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id_assoc]
  obtain ⟨H, h₀, h₁, h⟩ := SSet.exists_coherentHomotopy_over_of_rlp_monomorphisms
    (rlp_monomorphisms_apexRestriction a) (rfl : t ≫ r = t ≫ r) hr
  let i : SSet.coherentIso.{u} ⟶ (Δ[0] : SSet.{u}) ⊗ SSet.coherentIso.{u} :=
    CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _)
  refine ⟨e, he, i ≫ H, ?_, ?_, ?_⟩
  · rw [SSet.coherentIso.sourceInclusion_eq_const, ← Category.assoc]
    exact (congrArg (· ≫ H) (by
      dsimp only [i]
      rw [CartesianMonoidalCategory.comp_lift, Category.comp_id]
      congr 1
      exact stdSimplex.isTerminalObj₀.hom_ext _ _)).trans h₀
  · rw [← Category.assoc]
    exact (congrArg (· ≫ H) (by
      dsimp only [i]
      rw [CartesianMonoidalCategory.comp_lift, Category.comp_id]
      congr 1
      exact stdSimplex.isTerminalObj₀.hom_ext _ _)).trans h₁
  · have hrproj : r ≫ simplicialUndercategoryProjection (j ≫ a) =
        simplicialUndercategoryProjection a := by
      change simplicialUndercategoryChange _ _ _ _ ≫ _ = _
      rw [simplicialUndercategoryChange_projection, Category.comp_id]
    calc
      (i ≫ H) ≫ simplicialUndercategoryProjection a =
          i ≫ ((H ≫ r) ≫ simplicialUndercategoryProjection (j ≫ a)) := by
        rw [Category.assoc, Category.assoc, hrproj]
      _ = _ := by
        rw [h, Category.assoc, Category.assoc, hrproj, ← Category.assoc i]
        rfl

end BaseEdge

section CoherentLift

variable {K L : SSet.{u}}

private theorem exists_coherentUndercategoryLift {q : X ⟶ S} [InnerFibration q] (a : K ⟶ X)
    (v : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory a)
    (H : SSet.coherentIso.{u} ⟶ simplicialUndercategory (a ≫ q))
    (h₀ : SSet.coherentIso.sourceInclusion ≫ H =
      v ≫ simplicialUndercategoryChange (r := a ≫ q) a (𝟙 K) q (by simp))
    (hp : H ≫ simplicialUndercategoryProjection (a ≫ q) =
      stdSimplex.isTerminalObj₀.from _ ≫ (v ≫ simplicialUndercategoryProjection a ≫ q)) :
    ∃ G : SSet.coherentIso.{u} ⟶ simplicialUndercategory a,
      SSet.coherentIso.sourceInclusion ≫ G = v ∧
      G ≫ simplicialUndercategoryChange (r := a ≫ q) a (𝟙 K) q (by simp) = H := by
  let E : SSet.{u} := (⊥ : K.Subcomplex)
  let j : E ⟶ K := (⊥ : K.Subcomplex).ι
  let r := simplicialUndercategoryChange (r := j ≫ a ≫ q) (j ≫ a) (𝟙 E) q (by simp)
  let w := simplicialUndercategoryChange (r := j ≫ a ≫ q) (a ≫ q) j (𝟙 S) (by simp)
  let c := simplicialUndercategoryRelativeComparison j a q
  let ρ := simplicialUndercategoryProjection (j ≫ a)
  let π := simplicialUndercategoryProjection (j ≫ a ≫ q)
  let : IsIso ρ := isIso_simplicialUndercategoryProjection_of_isInitial Subcomplex.isInitialBot _
  let : IsIso π := isIso_simplicialUndercategoryProjection_of_isInitial Subcomplex.isInitialBot _
  let x := v ≫ simplicialUndercategoryProjection a
  let m := stdSimplex.isTerminalObj₀.from SSet.coherentIso.{u}
  let f := m ≫ x ≫ inv ρ
  have wf : f ≫ r = H ≫ w := by
    apply (cancel_mono π).1
    calc
      _ = m ≫ x ≫ q := by
        simp only [Category.assoc, r, π, simplicialUndercategoryChange_projection, f, ρ,
          IsIso.inv_hom_id_assoc]
      _ = _ := by
        rw [Category.assoc H w, show w ≫ π = simplicialUndercategoryProjection (a ≫ q) from by
          simp only [w, π, simplicialUndercategoryChange_projection, Category.comp_id]]
        exact hp.symm
  let G₀ : SSet.coherentIso.{u} ⟶ relativeSimplicialUndercategory j a q := pullback.lift f H wf
  have hc₁ : c ≫ pullback.fst r w =
      simplicialUndercategoryChange (r := j ≫ a) a j (𝟙 X) (by simp) :=
    simplicialUndercategoryRelativeComparison_fst j a q
  have hc₂ : c ≫ pullback.snd r w =
      simplicialUndercategoryChange (r := a ≫ q) a (𝟙 K) q (by simp) :=
    simplicialUndercategoryRelativeComparison_snd j a q
  have hsq : CommSq v SSet.coherentIso.sourceInclusion c G₀ := ⟨by
    apply pullback.hom_ext
    · rw [Category.assoc, hc₁, Category.assoc, show G₀ ≫ pullback.fst r w = f from pullback.lift_fst _ _ _]
      apply (cancel_mono ρ).1
      simp only [ρ, Category.assoc, simplicialUndercategoryChange_projection, Category.comp_id,
        f, IsIso.inv_hom_id, x]
      rw [← Category.assoc SSet.coherentIso.sourceInclusion,
        stdSimplex.isTerminalObj₀.hom_ext (SSet.coherentIso.sourceInclusion ≫ m) (𝟙 _), Category.id_comp]
    · rw [Category.assoc, hc₂, Category.assoc, show G₀ ≫ pullback.snd r w = H from pullback.lift_snd _ _ _]
      exact h₀.symm⟩
  let : Mono j := inferInstanceAs (Mono (⊥ : (K : SSet.{u}).Subcomplex).ι)
  have hc := isLeftFibration_simplicialUndercategoryRelativeComparison j a q
  have hl : HasLiftingProperty SSet.coherentIso.sourceInclusion c :=
    LeanFormalizations.Quasicategories.leftAnodyneExtensions_coherentSource c
      ((isLeftFibration_iff_leftFibrations _).1 hc)
  obtain ⟨lift⟩ := (hl.sq_hasLift hsq).exists_lift
  refine ⟨lift.l, lift.fac_left, ?_⟩
  have h := congrArg (· ≫ pullback.snd r w) lift.fac_right
  rw [Category.assoc, hc₂, show G₀ ≫ pullback.snd r w = H from pullback.lift_snd _ _ _] at h
  exact h

private theorem exists_coherentRelativeUndercategoryLift {q : X ⟶ S} [InnerFibration q]
    (k : K ⟶ L) (a : L ⟶ X) (v : (Δ[0] : SSet.{u}) ⟶ relativeSimplicialUndercategory k a q)
    (H : SSet.coherentIso.{u} ⟶ simplicialUndercategory (a ≫ q))
    (h₀ : SSet.coherentIso.sourceInclusion ≫ H = v ≫ pullback.snd _ _)
    (hp : H ≫ simplicialUndercategoryProjection (a ≫ q) =
      stdSimplex.isTerminalObj₀.from _ ≫
        (v ≫ pullback.snd _ _ ≫ simplicialUndercategoryProjection (a ≫ q))) :
    ∃ G : SSet.coherentIso.{u} ⟶ relativeSimplicialUndercategory k a q,
      SSet.coherentIso.sourceInclusion ≫ G = v ∧ G ≫ pullback.snd _ _ = H := by
  let r := simplicialUndercategoryChange (r := k ≫ a ≫ q) (k ≫ a) (𝟙 K) q (by simp)
  let w := simplicialUndercategoryChange (r := k ≫ a ≫ q) (a ≫ q) k (𝟙 S) (by simp)
  let x := v ≫ pullback.fst r w
  let t := v ≫ pullback.snd r w
  have wt : x ≫ r = t ≫ w := by
    simp only [x, t, Category.assoc, pullback.condition]
  have wp : w ≫ simplicialUndercategoryProjection (k ≫ a ≫ q) =
      simplicialUndercategoryProjection (a ≫ q) := by
    simp only [w, simplicialUndercategoryChange_projection, Category.comp_id]
  have rp : r ≫ simplicialUndercategoryProjection (k ≫ a ≫ q) =
      simplicialUndercategoryProjection (k ≫ a) ≫ q :=
    simplicialUndercategoryChange_projection _ _ _ _
  have htip : t ≫ simplicialUndercategoryProjection (a ≫ q) =
      x ≫ simplicialUndercategoryProjection (k ≫ a) ≫ q := by
    rw [← wp, ← Category.assoc t, ← wt, Category.assoc, rp]
  have start : SSet.coherentIso.sourceInclusion ≫ (H ≫ w) = x ≫ r := by
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ w) h₀).trans wt.symm)
  have proj : (H ≫ w) ≫ simplicialUndercategoryProjection (k ≫ a ≫ q) =
      stdSimplex.isTerminalObj₀.from _ ≫ (x ≫ simplicialUndercategoryProjection (k ≫ a) ≫ q) := by
    rw [Category.assoc, wp, hp]
    exact congrArg (_ ≫ ·) (by simpa only [t, Category.assoc] using htip)
  obtain ⟨G, hG, eG⟩ := exists_coherentUndercategoryLift (k ≫ a) x (H ≫ w) start proj
  refine ⟨pullback.lift G H eG, ?_, pullback.lift_snd _ _ _⟩
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, hG]
  · rw [Category.assoc, pullback.lift_snd, h₀]

end CoherentLift

section NormalizeFibers

open HomotopicalAlgebra LeanFormalizations.Quasicategories
open scoped SSet.modelCategoryQuillen

private theorem contractibleFibers_iff_of_coherentPath {U V : SSet.{u}} (f : U ⟶ V)
    (hf : IsLeftFibration f) (H : SSet.coherentIso.{u} ⟶ V) :
    HasSimplicialHomotopyInverse (terminal.from (pullback f (SSet.coherentIso.sourceInclusion ≫ H))) ↔
      HasSimplicialHomotopyInverse (terminal.from (pullback f ((SSet.const SSet.coherentIso.x₁ : (Δ[0] : SSet.{u}) ⟶ _) ≫ H))) := by
  let J := SSet.coherentIso.{u}
  let : (⊤_ SSet.{u}).KanComplex := HigherToposTheory.kanComplex_terminal
  let q := pullback.snd f H
  let : J.KanComplex := (SSet.modelCategoryQuillen.fibration_iff _).2
    (fun _ _ j hj ↦ SSet.coherentIso.rlp_terminal_from j
      (SSet.modelCategoryQuillen.J_le_monomorphisms _ hj))
  have hf' : leftFibrations f := (isLeftFibration_iff_leftFibrations _).1 hf
  let : Fibration q := fibration_of_leftFibrations_of_kanComplex q
    (leftFibrations.of_isPullback (IsPullback.of_hasPullback f H) hf')
  have aux (i : (Δ[0] : SSet.{u}) ⟶ J) (hi : leftAnodyneExtensions i) :
      HasSimplicialHomotopyInverse (terminal.from (pullback f (i ≫ H))) ↔
        HasSimplicialHomotopyInverse (terminal.from (pullback q (𝟙 J))) := by
    let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
    let : (pullback f (i ≫ H)).KanComplex := kanComplex_pullback_of_leftFibrations f hf' _
    let : Fibration (pullback.snd q i) := kanFibration_pullback_snd q i
    let : (pullback q i).KanComplex := isFibrant_of_fibration (pullback.snd q i)
    let : Fibration (pullback.snd q (𝟙 J)) := kanFibration_pullback_snd q (𝟙 J)
    let : (pullback q (𝟙 J)).KanComplex := isFibrant_of_fibration (pullback.snd q (𝟙 J))
    let e := pullbackLeftPullbackSndIso f H i
    let b := changeBase q i (Category.comp_id i)
    have hb : HasSimplicialHomotopyInverse b :=
      changeBase_equivalence_of_anodyne q i (Category.comp_id i)
        (leftAnodyneExtensions_le_anodyneExtensions _ hi)
    have h₀ := hasSimplicialHomotopyInverse_comp_iff_right e.inv (terminal.from (pullback q i))
      (hasSimplicialHomotopyInverse_of_isIso e.inv)
    have h₁ := hasSimplicialHomotopyInverse_comp_iff_right b (terminal.from (pullback q (𝟙 J))) hb
    rw [terminal.comp_from] at h₀ h₁
    exact h₀.trans h₁
  exact (aux _ leftAnodyneExtensions_coherentSource).trans (aux _ leftAnodyneExtensions_coherentTarget).symm

private abbrev normalizedBaseVertex {K : SSet.{u}} (b : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ S)
    {s : (Δ[0] : SSet.{u}) ⟶ S} (hb : b = constantCone _ s)
    (e : (Δ[1] : SSet.{u}) ⟶ S) (he : stdSimplex.δ (1 : Fin 2) ≫ e = s) :
    (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory b :=
  undercategoryEdgeVertex _ e he ≫ eqToHom (congrArg simplicialUndercategory hb.symm)

private theorem exists_coherent_normalizedBaseVertex {K : SSet.{u}} [S.Quasicategory]
    (b : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ S) {s : (Δ[0] : SSet.{u}) ⟶ S}
    (hb : b = constantCone _ s) (t : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory b) :
    ∃ (e : (Δ[1] : SSet.{u}) ⟶ S) (he : stdSimplex.δ (1 : Fin 2) ≫ e = s)
      (H : SSet.coherentIso.{u} ⟶ simplicialUndercategory b),
      SSet.coherentIso.sourceInclusion ≫ H = t ∧
      SSet.const SSet.coherentIso.x₁ ≫ H = normalizedBaseVertex b hb e he ∧
      H ≫ simplicialUndercategoryProjection b =
        stdSimplex.isTerminalObj₀.from _ ≫ (t ≫ simplicialUndercategoryProjection b) := by
  subst b
  simp only [normalizedBaseVertex, eqToHom_refl, Category.comp_id]
  exact exists_coherent_baseEdgeVertex s t

private theorem isRelativeColimitDiagram_of_normalizedFiberTests {K : SSet.{u}}
    [S.Quasicategory] {q : X ⟶ S} [InnerFibration q]
    (a : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ X) {s : (Δ[0] : SSet.{u}) ⟶ S}
    (ha : a ≫ q = constantCone _ s)
    (h : ∀ (e : (Δ[1] : SSet.{u}) ⟶ S) (he : stdSimplex.δ (1 : Fin 2) ≫ e = s)
      (v : (Δ[0] : SSet.{u}) ⟶ relativeSimplicialUndercategory (simplicialJoinInl K Δ[0]) a q),
      v ≫ pullback.snd _ _ = normalizedBaseVertex (a ≫ q) ha e he →
      HasSimplicialHomotopyInverse
        (terminal.from (pullback (simplicialUndercategoryRelativeComparison (simplicialJoinInl K Δ[0]) a q) v))) :
    IsRelativeColimitDiagram q a := by
  let k := simplicialJoinInl K (Δ[0] : SSet.{u})
  let : Mono k := mono_simplicialJoinInl K (Δ[0] : SSet.{u})
  let cmp := simplicialUndercategoryRelativeComparison k a q
  have hf := isLeftFibration_simplicialUndercategoryRelativeComparison k a q
  apply trivialKanFibrations_of_isLeftFibration_of_contractibleFibers cmp hf
  intro v
  obtain ⟨e, he, H, h₀, h₁, hp⟩ :=
    exists_coherent_normalizedBaseVertex (a ≫ q) ha (v ≫ pullback.snd _ _)
  obtain ⟨G, w₀, w⟩ := exists_coherentRelativeUndercategoryLift k a v H h₀ hp
  have h' := h e he (SSet.const SSet.coherentIso.x₁ ≫ G) (by rw [Category.assoc, w, h₁])
  have hp := (contractibleFibers_iff_of_coherentPath cmp hf G).2 h'
  exact (congrArg (fun v' : (Δ[0] : SSet.{u}) ⟶ _ =>
    HasSimplicialHomotopyInverse (terminal.from (pullback cmp v'))) w₀).mp hp

end NormalizeFibers

section EdgeSliceBaseChange

open scoped CategoryTheory.Prod

variable {K L Z : SSet.{u}}

local notation "lastPoint" => stdSimplex.δ (0 : Fin 2)

private abbrev edgeProjection (q : X ⟶ S) (e : (Δ[1] : SSet.{u}) ⟶ S) :=
  pullback.snd q e

private def edgeSliceToUnder {q : X ⟶ S} {e : (Δ[1] : SSet.{u}) ⟶ S} (b : L ⟶ pullback q e)
    {a : L ⟶ X} (hb : b ≫ pullback.fst q e = a) :
    targetSlice (edgeProjection q e) b ⟶ simplicialUndercategory a :=
  pullback.fst (sliceProjection b (edgeProjection q e)) lastPoint ≫
    simplicialUndercategoryChange (r := a) b (𝟙 L) (pullback.fst q e) (by simpa using hb)

private def edgeSliceCanonicalVertex {q : X ⟶ S} {e : (Δ[1] : SSet.{u}) ⟶ S}
    (b : L ⟶ pullback q e) {a : L ⟶ X} (hb : b ≫ pullback.fst q e = a) :
    (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory (a ≫ q) :=
  baseTargetWitness (b ≫ edgeProjection q e) ≫
    simplicialUndercategoryChange (r := a ≫ q) (b ≫ edgeProjection q e) (𝟙 L) e
      (by rw [Category.id_comp, Category.assoc, ← pullback.condition, ← Category.assoc, hb])

private theorem edgeSliceBaseProjection {q : X ⟶ S} {e : (Δ[1] : SSet.{u}) ⟶ S}
    (b : L ⟶ pullback q e) :
    pullback.fst (sliceProjection b (edgeProjection q e)) lastPoint ≫
      simplicialUndercategoryChange (r := b ≫ edgeProjection q e) b (𝟙 L) (edgeProjection q e) (by simp) =
      pullback.snd _ _ ≫ baseTargetWitness (b ≫ edgeProjection q e) := by
  apply undercategoryHom_ext_of_projection_eq
  simp only [Category.assoc, simplicialUndercategoryChange_projection, baseTargetWitness_projection]
  exact pullback.condition

private theorem edgeSliceToUnder_base {q : X ⟶ S} {e : (Δ[1] : SSet.{u}) ⟶ S}
    (b : L ⟶ pullback q e) {a : L ⟶ X} (hb : b ≫ pullback.fst q e = a) :
    edgeSliceToUnder b hb ≫ simplicialUndercategoryChange (r := a ≫ q) a (𝟙 L) q (by simp) =
      pullback.snd _ _ ≫ edgeSliceCanonicalVertex b hb := by
  let Q := edgeProjection q e
  let u := simplicialUndercategoryChange (r := a ≫ q) (b ≫ Q) (𝟙 L) e
    (by rw [Category.id_comp, Category.assoc, ← pullback.condition, ← Category.assoc, hb])
  calc
    _ = (pullback.fst (sliceProjection b Q) lastPoint ≫
        simplicialUndercategoryChange (r := b ≫ Q) b (𝟙 L) Q (by simp)) ≫ u := by
      simp only [edgeSliceToUnder, Category.assoc, u, undercategoryChange_comp, Category.id_comp]
      congr 1
      exact simplicialUndercategoryChange_eq _ _ _ _ _ rfl pullback.condition _
    _ = _ := by rw [edgeSliceBaseProjection, edgeSliceCanonicalVertex, Category.assoc]

private theorem edgeSliceToUnder_restrict {q : X ⟶ S} {e : (Δ[1] : SSet.{u}) ⟶ S}
    (b : L ⟶ pullback q e) {a : L ⟶ X} (hb : b ≫ pullback.fst q e = a) (k : K ⟶ L) :
    targetSliceRestriction (edgeProjection q e) k b ≫
        edgeSliceToUnder (k ≫ b) ((Category.assoc _ _ _).trans (congrArg (k ≫ ·) hb)) =
      edgeSliceToUnder b hb ≫ simplicialUndercategoryChange (r := k ≫ a) a k (𝟙 X) (by simp) := by
  simp only [targetSliceRestriction, targetSliceChange, edgeSliceToUnder, Category.assoc, pullback.lift_fst_assoc]
  rw [undercategoryChange_comp, undercategoryChange_comp]
  congr 1

private theorem edgeSliceCanonicalVertex_restrict {q : X ⟶ S} {e : (Δ[1] : SSet.{u}) ⟶ S}
    (b : L ⟶ pullback q e) {a : L ⟶ X} (hb : b ≫ pullback.fst q e = a) (k : K ⟶ L) :
    edgeSliceCanonicalVertex b hb ≫
        simplicialUndercategoryChange (r := k ≫ a ≫ q) (a ≫ q) k (𝟙 S) (by simp) =
      edgeSliceCanonicalVertex (k ≫ b) ((Category.assoc _ _ _).trans (congrArg (k ≫ ·) hb)) ≫
        eqToHom (congrArg simplicialUndercategory (Category.assoc k a q)) := by
  let Q := edgeProjection q e
  let w : k ≫ (b ≫ Q) ≫ 𝟙 _ = (k ≫ b) ≫ Q := by simp only [Category.assoc, Category.comp_id]
  have h : baseTargetWitness (b ≫ Q) ≫ simplicialUndercategoryChange (b ≫ Q) k (𝟙 _) w =
      baseTargetWitness ((k ≫ b) ≫ Q) := by
    apply undercategoryHom_ext_of_projection_eq
    simp only [Category.assoc, simplicialUndercategoryChange_projection,
      Category.comp_id, baseTargetWitness_projection]
  have eq : (k ≫ a) ≫ q = k ≫ a ≫ q := Category.assoc _ _ _
  let c := eqToHom (congrArg simplicialUndercategory eq)
  let U := simplicialUndercategoryChange (r := (k ≫ a) ≫ q) ((k ≫ b) ≫ Q) (𝟙 K) e (by
    simp only [Q, edgeProjection, Category.id_comp, Category.assoc, ← hb, pullback.condition])
  let U' := simplicialUndercategoryChange (r := k ≫ a ≫ q) ((k ≫ b) ≫ Q) (𝟙 K) e (by
    simp only [Q, edgeProjection, Category.id_comp, Category.assoc, ← hb, pullback.condition])
  let V := simplicialUndercategoryChange (r := a ≫ q) (b ≫ Q) (𝟙 L) e (by
    simp only [Q, edgeProjection, Category.id_comp, Category.assoc, ← hb, pullback.condition])
  let j := simplicialUndercategoryChange (b ≫ Q) k (𝟙 _) w
  let R := simplicialUndercategoryChange (r := k ≫ a ≫ q) (a ≫ q) k (𝟙 S) (by simp)
  have hU : U ≫ c = U' := simplicialUndercategoryChange_eq_right _ eq _ _ _
  have hV : V ≫ R = j ≫ U' := by
    dsimp only [V, R, j, U']
    rw [undercategoryChange_comp, undercategoryChange_comp]
    congr 1
  change (baseTargetWitness (b ≫ Q) ≫ V) ≫ R = (baseTargetWitness ((k ≫ b) ≫ Q) ≫ U) ≫ c
  calc
    _ = baseTargetWitness (b ≫ Q) ≫ (j ≫ U') := by rw [Category.assoc, hV]
    _ = _ := calc
      _ = (baseTargetWitness (b ≫ Q) ≫ j) ≫ U' := (Category.assoc _ _ _).symm
      _ = baseTargetWitness ((k ≫ b) ≫ Q) ≫ U' := congrArg (· ≫ U') h
      _ = _ := (congrArg (baseTargetWitness ((k ≫ b) ≫ Q) ≫ ·) hU.symm).trans
        (Category.assoc _ _ _).symm

private theorem existsUnique_edgeSliceToUnder {q : X ⟶ S} {e : (Δ[1] : SSet.{u}) ⟶ S}
    (b : L ⟶ pullback q e) {a : L ⟶ X} (hb : b ≫ pullback.fst q e = a)
    (x : Z ⟶ simplicialUndercategory a)
    (hx : x ≫ simplicialUndercategoryChange (r := a ≫ q) a (𝟙 L) q (by simp) =
      stdSimplex.isTerminalObj₀.from Z ≫ edgeSliceCanonicalVertex b hb) :
    ∃! z : Z ⟶ targetSlice (edgeProjection q e) b, z ≫ edgeSliceToUnder b hb = x := by
  let Q := edgeProjection q e
  let d := b ≫ Q
  let t := baseTargetWitness d
  let m := stdSimplex.isTerminalObj₀.from Z
  let E := (simplicialUndercategoryHomEquiv d Z (m ≫ t)).val
  let A := (simplicialUndercategoryHomEquiv a Z x).val
  have hAE : A ≫ q = E ≫ e := by
    let r := simplicialUndercategoryChange (r := a ≫ q) d (𝟙 L) e (by
      change 𝟙 L ≫ (b ≫ pullback.snd q e) ≫ e = a ≫ q
      rw [Category.id_comp, Category.assoc, ← pullback.condition, ← Category.assoc, hb])
    have hx' : x ≫ simplicialUndercategoryChange (r := a ≫ q) a (𝟙 L) q (by simp) =
        (m ≫ t) ≫ r := hx.trans (Category.assoc m t r).symm
    have h := congrArg (fun r => (simplicialUndercategoryHomEquiv (a ≫ q) Z r).val) hx'
    rw [simplicialUndercategoryHomEquiv_change, simplicialUndercategoryHomEquiv_change] at h
    simpa only [t, A, E, d, ← CategoryTheory.prod_id, CategoryTheory.Functor.map_id, Category.id_comp] using h
  let l : simplicialJoin L Z ⟶ pullback q e := pullback.lift A E hAE
  have hl₁ : l ≫ pullback.fst q e = A := pullback.lift_fst _ _ _
  have hl₂ : l ≫ Q = E := pullback.lift_snd _ _ _
  have hl : simplicialJoinInl L Z ≫ l = b := by
    apply pullback.hom_ext
    · rw [Category.assoc, hl₁, (simplicialUndercategoryHomEquiv a Z x).property, hb]
    · rw [Category.assoc, hl₂, (simplicialUndercategoryHomEquiv d Z (m ≫ t)).property]
  let y := (simplicialUndercategoryHomEquiv b Z).symm ⟨l, hl⟩
  have hy : y ≫ sliceProjection b Q = m ≫ lastPoint := by
    rw [sliceProjection, ← Category.assoc, simplicialUndercategoryProjection_homEquiv,
]
    dsimp only [y]
    rw [Equiv.apply_symm_apply]
    change (simplicialJoinInr _ _ ≫ l) ≫ Q = _
    rw [Category.assoc, hl₂, ← simplicialUndercategoryProjection_homEquiv,
      Category.assoc, baseTargetWitness_projection]
  let z := pullback.lift y m hy
  have hzF : z ≫ pullback.fst (sliceProjection b Q) lastPoint = y := pullback.lift_fst _ _ _
  have hz : z ≫ edgeSliceToUnder b hb = x := by
    rw [edgeSliceToUnder, ← Category.assoc]
    erw [hzF]
    apply (simplicialUndercategoryHomEquiv a Z).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_change]
    simp only [y, Equiv.apply_symm_apply, ← CategoryTheory.prod_id, CategoryTheory.Functor.map_id,
      Category.id_comp, hl₁]
    rfl
  refine ⟨z, hz, ?_⟩
  intro z' hz'
  apply pullback.hom_ext
  · rw [show z ≫ pullback.fst (sliceProjection b Q) lastPoint = y from pullback.lift_fst _ _ _]
    apply (simplicialUndercategoryHomEquiv b Z).injective
    apply Subtype.ext
    apply pullback.hom_ext
    · rw [edgeSliceToUnder, ← Category.assoc] at hz'
      have h := congrArg (fun r => (simplicialUndercategoryHomEquiv a Z r).val) hz'
      rw [simplicialUndercategoryHomEquiv_change] at h
      simp only [y, Equiv.apply_symm_apply, hl₁]
      simpa only [← CategoryTheory.prod_id, CategoryTheory.Functor.map_id, Category.id_comp] using h
    · have h : (z' ≫ pullback.fst (sliceProjection b Q) lastPoint) ≫
          simplicialUndercategoryChange (r := d) b (𝟙 L) Q (Category.id_comp _) = m ≫ t := by
        rw [Category.assoc]
        erw [edgeSliceBaseProjection]
        rw [← Category.assoc]
        exact congrArg (· ≫ t) (stdSimplex.isTerminalObj₀.hom_ext _ _)
      have hh := congrArg (fun r => (simplicialUndercategoryHomEquiv d Z r).val) h
      change _ ≫ Q = (simplicialUndercategoryHomEquiv b Z y).val ≫ Q
      simp only [y, Equiv.apply_symm_apply, hl₂]
      simpa only [simplicialUndercategoryHomEquiv_change, ← CategoryTheory.prod_id,
        CategoryTheory.Functor.map_id, Category.id_comp] using hh
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _


private theorem edgeSliceToUnder_base_restrict {q : X ⟶ S} {e : (Δ[1] : SSet.{u}) ⟶ S}
    (b : L ⟶ pullback q e) {a : L ⟶ X} (hb : b ≫ pullback.fst q e = a) (k : K ⟶ L) :
    edgeSliceToUnder (k ≫ b) ((Category.assoc _ _ _).trans (congrArg (k ≫ ·) hb)) ≫
        simplicialUndercategoryChange (r := k ≫ a ≫ q) (k ≫ a) (𝟙 K) q (by simp) =
      pullback.snd _ _ ≫ edgeSliceCanonicalVertex b hb ≫
        simplicialUndercategoryChange (r := k ≫ a ≫ q) (a ≫ q) k (𝟙 S) (by simp) := by
  let eq : (k ≫ a) ≫ q = k ≫ a ≫ q := Category.assoc _ _ _
  let c := eqToHom (congrArg simplicialUndercategory eq)
  let b' := k ≫ b
  let hb' : b' ≫ pullback.fst q e = k ≫ a := (Category.assoc _ _ _).trans (congrArg (k ≫ ·) hb)
  calc
    _ = (edgeSliceToUnder b' hb' ≫
        simplicialUndercategoryChange (r := (k ≫ a) ≫ q) (k ≫ a) (𝟙 K) q (by simp)) ≫ c := by
      exact ((Category.assoc _ _ _).trans (congrArg (edgeSliceToUnder b' hb' ≫ ·)
        (simplicialUndercategoryChange_eq_right _ eq _ _ _))).symm
    _ = _ := by
      have hv := congrArg (· ≫ c) (edgeSliceToUnder_base b' hb')
      exact hv.trans ((Category.assoc _ _ _).trans
        (congrArg (pullback.snd _ _ ≫ ·) (edgeSliceCanonicalVertex_restrict b hb k).symm))

private def edgeSliceIntoRelative {q : X ⟶ S} {e : (Δ[1] : SSet.{u}) ⟶ S}
    (b : L ⟶ pullback q e) {a : L ⟶ X} (hb : b ≫ pullback.fst q e = a) (k : K ⟶ L) :
    targetSlice (edgeProjection q e) (k ≫ b) ⟶ relativeSimplicialUndercategory k a q :=
  pullback.lift (edgeSliceToUnder (k ≫ b) ((Category.assoc _ _ _).trans (congrArg (k ≫ ·) hb)))
    (pullback.snd _ _ ≫ edgeSliceCanonicalVertex b hb)
    ((edgeSliceToUnder_base_restrict b hb k).trans (Category.assoc _ _ _).symm)

private theorem edgeSliceToUnder_lower_unique {q : X ⟶ S} {e : (Δ[1] : SSet.{u}) ⟶ S}
    (b : L ⟶ pullback q e) {a : L ⟶ X} (hb : b ≫ pullback.fst q e = a) (k : K ⟶ L)
    (v : Z ⟶ relativeSimplicialUndercategory k a q)
    (hv : v ≫ pullback.snd _ _ = stdSimplex.isTerminalObj₀.from Z ≫ edgeSliceCanonicalVertex b hb) :
    ∃! z : Z ⟶ targetSlice (edgeProjection q e) (k ≫ b), z ≫ edgeSliceIntoRelative b hb k = v := by
  let eq : (k ≫ a) ≫ q = k ≫ a ≫ q := Category.assoc _ _ _
  let c := eqToHom (congrArg simplicialUndercategory eq)
  let b' := k ≫ b
  let hb' : b' ≫ pullback.fst q e = k ≫ a := (Category.assoc _ _ _).trans (congrArg (k ≫ ·) hb)
  let r := simplicialUndercategoryChange (r := k ≫ a ≫ q) (k ≫ a) (𝟙 K) q (by simp)
  let w := simplicialUndercategoryChange (r := k ≫ a ≫ q) (a ≫ q) k (𝟙 S) (by simp)
  let f := v ≫ pullback.fst r w
  let m := stdSimplex.isTerminalObj₀.from Z
  have hc : f ≫ simplicialUndercategoryChange (r := (k ≫ a) ≫ q) (k ≫ a) (𝟙 K) q (by simp) =
      m ≫ edgeSliceCanonicalVertex b' hb' := by
    apply (cancel_mono c).1
    calc
      _ = f ≫ r := (Category.assoc _ _ _).trans
        (congrArg (f ≫ ·) (simplicialUndercategoryChange_eq_right _ eq _ _ _))
      _ = (v ≫ pullback.snd r w) ≫ w := by simp only [f, Category.assoc, pullback.condition]
      _ = m ≫ (edgeSliceCanonicalVertex b' hb' ≫ c) := by
        exact (congrArg (· ≫ w) hv).trans ((Category.assoc _ _ _).trans
          (congrArg (m ≫ ·) (edgeSliceCanonicalVertex_restrict b hb k)))
      _ = _ := (Category.assoc _ _ _).symm
  obtain ⟨z, hz, hzUnique⟩ := existsUnique_edgeSliceToUnder b' hb' f hc
  have h₁ : edgeSliceIntoRelative b hb k ≫ pullback.fst r w = edgeSliceToUnder b' hb' :=
    pullback.lift_fst _ _ _
  have h₂ : edgeSliceIntoRelative b hb k ≫ pullback.snd r w =
      pullback.snd _ _ ≫ edgeSliceCanonicalVertex b hb :=
    pullback.lift_snd _ _ _
  refine ⟨z, ?_, ?_⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, h₁]
      exact hz
    · rw [Category.assoc, h₂, hv, ← Category.assoc]
      exact congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  · intro z' hz'
    apply hzUnique
    have eq := congrArg (· ≫ pullback.fst r w) hz'
    rwa [Category.assoc, h₁] at eq

private theorem edgeSlice_isPullback {q : X ⟶ S} {e : (Δ[1] : SSet.{u}) ⟶ S}
    (b : L ⟶ pullback q e) {a : L ⟶ X} (hb : b ≫ pullback.fst q e = a) (k : K ⟶ L) :
    IsPullback (edgeSliceToUnder b hb) (targetSliceRestriction (edgeProjection q e) k b)
      (simplicialUndercategoryRelativeComparison k a q) (edgeSliceIntoRelative b hb k) := by
  let Q := edgeProjection q e
  let t := edgeSliceCanonicalVertex b hb
  let f := edgeSliceToUnder b hb
  let g := edgeSliceIntoRelative b hb k
  let g' := targetSliceRestriction Q k b
  let c := simplicialUndercategoryRelativeComparison k a q
  let r := simplicialUndercategoryChange (r := k ≫ a ≫ q) (k ≫ a) (𝟙 K) q (by simp)
  let w := simplicialUndercategoryChange (r := k ≫ a ≫ q) (a ≫ q) k (𝟙 S) (by simp)
  let c₀ := simplicialUndercategoryChange (r := k ≫ a) a k (𝟙 X) (by simp)
  let c₁ := simplicialUndercategoryChange (r := a ≫ q) a (𝟙 L) q (by simp)
  have hc₀ : c ≫ pullback.fst r w = c₀ := simplicialUndercategoryRelativeComparison_fst k a q
  have hc₁ : c ≫ pullback.snd r w = c₁ := simplicialUndercategoryRelativeComparison_snd k a q
  have hg₀ : g ≫ pullback.fst r w =
      edgeSliceToUnder (k ≫ b) ((Category.assoc _ _ _).trans (congrArg (k ≫ ·) hb)) :=
    pullback.lift_fst _ _ _
  have hg₁ : g ≫ pullback.snd r w = pullback.snd _ _ ≫ t := pullback.lift_snd _ _ _
  have sq : f ≫ c = g' ≫ g := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, hc₀, hg₀]
      exact (edgeSliceToUnder_restrict b hb k).symm
    · rw [Category.assoc, Category.assoc, hc₁, hg₁]
      exact (edgeSliceToUnder_base b hb).trans
        (congrArg (· ≫ t) (stdSimplex.isTerminalObj₀.hom_ext _ _) |>.trans (Category.assoc _ _ _))
  refine IsPullback.of_isLimit (PullbackCone.isLimitAux' (PullbackCone.mk _ _ sq) ?_)
  intro v
  have hv₁ : v.fst ≫ c₁ = stdSimplex.isTerminalObj₀.from _ ≫ t := by
    have hv := congrArg (· ≫ pullback.snd r w) v.condition
    rw [Category.assoc, Category.assoc, hc₁, hg₁, ← Category.assoc] at hv
    exact hv.trans (congrArg (· ≫ t) (stdSimplex.isTerminalObj₀.hom_ext _ _))
  let hyData := existsUnique_edgeSliceToUnder b hb v.fst hv₁
  let y := Classical.choose hyData
  have hy := (Classical.choose_spec hyData).1
  have hyUnique := (Classical.choose_spec hyData).2
  refine ⟨y, hy, ?_, ?_⟩
  · have ev : (y ≫ g') ≫ g = v.snd ≫ g := by
      rw [Category.assoc, ← sq, ← Category.assoc, hy, v.condition]
    obtain ⟨_, _, hu⟩ := edgeSliceToUnder_lower_unique b hb k (v.snd ≫ g)
      (by rw [Category.assoc, hg₁, ← Category.assoc]
          exact congrArg (· ≫ t) (stdSimplex.isTerminalObj₀.hom_ext _ _))
    exact (hu _ ev).trans (hu _ rfl).symm
  · intro z hz _
    exact hyUnique z hz

end EdgeSliceBaseChange

section RelativeColimitCriterion

open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse)
open scoped CategoryTheory.Prod

variable {K L : SSet.{u}}

private theorem endpointInclusion_over_edge (q : X ⟶ S)
    (e : (Δ[1] : SSet.{u}) ⟶ S) (i : Fin 2) :
    endpointInclusion q e i ≫ pullback.snd q e = constantCone _ (stdSimplex.δ i) := by
  rw [endpointInclusion, Category.assoc, pullback.condition, ← Category.assoc]
  calc
    _ = stdSimplex.isTerminalObj₀.from _ ≫ (stdSimplex.δ i ≫ 𝟙 _) :=
      congrArg (· ≫ (stdSimplex.δ i ≫ 𝟙 _)) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    _ = _ := by simp only [constantCone, Category.comp_id]

private theorem baseTargetWitness_extension_of_constant {d : L ⟶ (Δ[1] : SSet.{u})}
    (h : d = constantCone _ (stdSimplex.δ (1 : Fin 2))) :
    (simplicialUndercategoryHomEquiv d Δ[0] (baseTargetWitness d)).val = collapseToEdge L := by
  apply hom_into_edge_ext
  · rw [(simplicialUndercategoryHomEquiv d Δ[0] (baseTargetWitness d)).property,
      collapseToEdge_inl, h]
  · rw [← simplicialUndercategoryProjection_homEquiv, baseTargetWitness_projection, collapseToEdge_inr]

private theorem undercategoryHomEquiv_eqToHom {A B Z : SSet.{u}} {a b : A ⟶ B}
    (h : a = b) (f : Z ⟶ simplicialUndercategory a) :
    (simplicialUndercategoryHomEquiv b Z (f ≫ eqToHom (congrArg simplicialUndercategory h))).val =
      (simplicialUndercategoryHomEquiv a Z f).val := by
  subst b
  simp only [eqToHom_refl, Category.comp_id]

private theorem edgeSliceCanonicalVertex_eq_normalizedBaseVertex {q : X ⟶ S}
    {e : (Δ[1] : SSet.{u}) ⟶ S} (b : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ pullback q e)
    {a : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ X} (hb : b ≫ pullback.fst q e = a)
    {s : (Δ[0] : SSet.{u}) ⟶ S} (he : stdSimplex.δ (1 : Fin 2) ≫ e = s)
    (h₀ : b ≫ edgeProjection q e = constantCone _ (stdSimplex.δ (1 : Fin 2)))
    (ha : a ≫ q = constantCone _ s) :
    edgeSliceCanonicalVertex b hb = normalizedBaseVertex (a ≫ q) ha e he := by
  apply (simplicialUndercategoryHomEquiv (a ≫ q) Δ[0]).injective
  apply Subtype.ext
  rw [normalizedBaseVertex, undercategoryHomEquiv_eqToHom ha.symm,
    edgeSliceCanonicalVertex, simplicialUndercategoryHomEquiv_change]
  simp only [← CategoryTheory.prod_id, CategoryTheory.Functor.map_id, Category.id_comp,
    baseTargetWitness_extension_of_constant h₀, undercategoryEdgeVertex, Equiv.apply_symm_apply]

private theorem contractibleFiber_of_edgeSliceRestriction {q : X ⟶ S} {e : (Δ[1] : SSet.{u}) ⟶ S}
    (b : L ⟶ pullback q e) {a : L ⟶ X} (hb : b ≫ pullback.fst q e = a) (k : K ⟶ L)
    (h : trivialKanFibrations (targetSliceRestriction (edgeProjection q e) k b))
    (v : (Δ[0] : SSet.{u}) ⟶ relativeSimplicialUndercategory k a q)
    (hv : v ≫ pullback.snd _ _ = edgeSliceCanonicalVertex b hb) :
    HasSimplicialHomotopyInverse (terminal.from (pullback (simplicialUndercategoryRelativeComparison k a q) v)) := by
  obtain ⟨z, hz, _⟩ := edgeSliceToUnder_lower_unique b hb k v
    (hv.trans ((congrArg (· ≫ edgeSliceCanonicalVertex b hb)
      (stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from Δ[0]) (𝟙 _))).trans
      (Category.id_comp _)).symm)
  let h₀ := targetSliceRestriction (edgeProjection q e) k b
  let c := simplicialUndercategoryRelativeComparison k a q
  have p := (IsPullback.of_hasPullback h₀ z).paste_horiz (edgeSlice_isPullback b hb k)
  have p' : IsPullback (pullback.fst h₀ z ≫ edgeSliceToUnder b hb) (pullback.snd h₀ z) c v :=
    (congrArg (IsPullback (pullback.fst h₀ z ≫ edgeSliceToUnder b hb) (pullback.snd h₀ z) c) hz).mp p
  let E := p'.isoPullback
  have ht : trivialKanFibrations (terminal.from (pullback h₀ z)) := by
    let : IsIso (terminal.from (Δ[0] : SSet.{u})) :=
      isIso_of_isTerminal stdSimplex.isTerminalObj₀ terminalIsTerminal _
    rw [← terminal.comp_from (pullback.snd h₀ z)]
    exact trivialKanFibrations.comp_mem _ _
      (trivialKanFibrations.of_isPullback (IsPullback.of_hasPullback h₀ z) h)
      (trivialKanFibrations.of_isIso _)
  apply hasSimplicialHomotopyInverse_of_rlp_monomorphisms
  rw [← trivialKanFibrations_eq_rlp_monomorphisms, ← terminal.comp_from E.inv]
  exact trivialKanFibrations.comp_mem _ _ (trivialKanFibrations.of_isIso _) ht

/-- **HTT Proposition 4.3.1.10.** A diagram in the strict fiber of a
locally coCartesian fibration is relatively colimiting exactly when
all its transports along edges from that vertex are colimiting in the
corresponding strict target fibers. -/
theorem isRelativeColimitDiagram_iff_isColimitDiagram_transport
    [S.Quasicategory] {q : X ⟶ S} (hq : IsLocallyCocartesianFibration q)
    {s : (Δ[0] : SSet.{u}) ⟶ S} (a : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ pullback q s) :
    IsRelativeColimitDiagram q (a ≫ pullback.fst q s) ↔
      ∀ (e : (Δ[1] : SSet.{u}) ⟶ S) (he : stdSimplex.δ (1 : Fin 2) ≫ e = s)
        (t : Transport q e (sourceDiagramOfEdge q a he)), IsColimitDiagram t.diagram := by
  constructor
  · intro ha e he t
    exact isColimitDiagram_transport_of_isRelativeColimitDiagram hq a ha he t
  · intro h
    let : InnerFibration q := hq.innerFibration
    let k := simplicialJoinInl K (Δ[0] : SSet.{u})
    let : Mono k := mono_simplicialJoinInl K _
    let A := a ≫ pullback.fst q s
    have ha : A ≫ q = constantCone _ s := by
      rw [Category.assoc, pullback.condition, ← Category.assoc]
      exact congrArg (· ≫ s) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    apply isRelativeColimitDiagram_of_normalizedFiberTests A ha
    intro e he v hv
    let a' := sourceDiagramOfEdge q a he
    let b := a' ≫ endpointInclusion q e 1
    have hb : b ≫ pullback.fst q e = A := sourceDiagramOfEdge_inclusion_fst a he
    have h₀ : b ≫ edgeProjection q e = constantCone _ (stdSimplex.δ (1 : Fin 2)) := by
      rw [Category.assoc, endpointInclusion_over_edge, ← Category.assoc]
      exact congrArg (· ≫ stdSimplex.δ (1 : Fin 2)) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    obtain ⟨t⟩ := nonempty_transport hq e a'
    have htest : trivialKanFibrations (targetSliceRestriction (edgeProjection q e) k b) :=
      (t.trivialKanFibrations_targetSliceRestriction_iff hq k).2
        (t.isColimitDiagram_iff_targetSliceRestriction.1 (h e he t))
    exact contractibleFiber_of_edgeSliceRestriction b hb k htest v
      (hv.trans (edgeSliceCanonicalVertex_eq_normalizedBaseVertex b hb he h₀ ha).symm)

/-- The criterion of HTT Proposition 4.3.1.10 in terms of the actual
pushforward functors obtained by transporting each whole source fiber. -/
theorem isRelativeColimitDiagram_iff_isColimitDiagram_pushforward
    [S.Quasicategory] {q : X ⟶ S} (hq : IsLocallyCocartesianFibration q)
    {s : (Δ[0] : SSet.{u}) ⟶ S} (a : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ pullback q s) :
    IsRelativeColimitDiagram q (a ≫ pullback.fst q s) ↔
      ∀ (e : (Δ[1] : SSet.{u}) ⟶ S) (he : stdSimplex.δ (1 : Fin 2) ≫ e = s)
        (σ : Transport q e (𝟙 (endpointFiber q e 1))),
        IsColimitDiagram (sourceDiagramOfEdge q a he ≫ σ.diagram) := by
  rw [isRelativeColimitDiagram_iff_isColimitDiagram_transport hq a]
  constructor
  · intro h e he σ
    let b := sourceDiagramOfEdge q a he
    let σ' : Transport q e b := Category.comp_id b ▸ σ.precomp b
    have hDiagram : σ'.diagram = b ≫ σ.diagram := by
      simp [σ', Transport.diagram, Transport.precomp, Category.assoc]
    rw [← hDiagram]
    exact h e he σ'
  · intro h e he t
    obtain ⟨σ⟩ := nonempty_transport hq e (𝟙 (endpointFiber q e 1))
    let b := sourceDiagramOfEdge q a he
    let σ' : Transport q e b := Category.comp_id b ▸ σ.precomp b
    have hDiagram : σ'.diagram = b ≫ σ.diagram := by
      simp [σ', Transport.diagram, Transport.precomp, Category.assoc]
    exact (σ'.isColimitDiagram_iff hq t).mp (hDiagram.symm ▸ h e he σ)

end RelativeColimitCriterion

end RelativeColimitEdgeTransport

end

end HigherToposTheory
