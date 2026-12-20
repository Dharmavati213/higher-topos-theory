module

public import HigherToposTheory.Chapter5.PrintedYonedaMapping
public import HigherToposTheory.Chapter5.FactorizationSystems
public import LeanFormalizations.Quasicategories.FilteredUniverse
public import LeanFormalizations.Quasicategories.RightFibrationLocalizedTransport

import all HigherToposTheory.Chapter5.PrintedYonedaMapping
import all HigherToposTheory.Chapter5.FactorizationSystems
import HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness
import all HigherToposTheory.Chapter5.FunctorFactorizationSystem
import all HigherToposTheory.Chapter5.FactorizationSystemUniverseLift
import all HigherToposTheory.Chapter6.ArrowPullbacks
import all HigherToposTheory.Chapter4.PointedMappingFiberComparison
import all LeanFormalizations.Quasicategories.KappaRightExactUniverse
import HigherToposTheory.Chapter4.SpacesLimitExistence
import all HigherToposTheory.Chapter5.PrintedYonedaLimits
import LeanFormalizations.Quasicategories.OvercategoryRightFibration

/-!
# Strong saturation of local equivalences

[HTT Lemma 5.5.4.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=496)
identifies local equivalences as a strongly saturated class of morphisms.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace LocalEquivalences

/-- Evaluate the contravariant representable at its original argument.
The universe lift is the one used by the Book's actual Yoneda map. -/
def representedBy {C : SSet.{u}} (z : C _⦋0⦌) :
    SSet.uliftFunctor.{u + 1, u}.obj C.op ⟶ spaces.{u} :=
  printedYonedaEmbedding C.op ≫ evalAtVertex
    (printedYonedaEvaluationVertex (SSet.opObjEquiv.symm z)) spaces.{u}

/-- The precomposition map on the original two values of the represented
presheaf, read as an edge in the quasicategory of spaces. -/
def representedEdge {C : SSet.{u}} (z : C _⦋0⦌) (f : (Δ[1] : SSet.{u}) ⟶ C) :
    (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} :=
  (uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ SSet.uliftFunctor.{u + 1, u}.map (edgeOp f) ≫
    representedBy z

/-- The original precomposition test, formed by terminal and initial evaluation on
the sections of `C_{/z} → C` over the given edge. -/
def nativePrecomposition {C : SSet.{u}} [C.Quasicategory] (z : C _⦋0⦌)
    (f : (Δ[1] : SSet.{u}) ⟶ C) :
    KanHomotopyCategory.rightVertexFiber (leftJoinExtensionsProjection (SSet.const (X := Δ[0]) z))
        (rightFibrations_leftJoinExtensionsProjection _) (stdSimplex.δ 0 ≫ f) ⟶
      KanHomotopyCategory.rightVertexFiber (leftJoinExtensionsProjection (SSet.const (X := Δ[0]) z))
        (rightFibrations_leftJoinExtensionsProjection _) (stdSimplex.δ 1 ≫ f) :=
  KanHomotopyCategory.reverseEdgeTransport (leftJoinExtensionsProjection (SSet.const (X := Δ[0]) z))
    (rightFibrations_leftJoinExtensionsProjection _) f

/-- In the actual pullback over the edge, the localized inclusion of the terminal
fiber is invertible exactly when the native precomposition test is invertible. -/
theorem isIso_nativePrecomposition_iff_terminalInclusion {C : SSet.{u}} [C.Quasicategory]
    (z : C _⦋0⦌) (f : (Δ[1] : SSet.{u}) ⟶ C) :
    IsIso (nativePrecomposition z f) ↔
      IsIso (KanHomotopyCategory.localizedEdgeVertexInclusion
        (leftJoinExtensionsProjection (SSet.const (X := Δ[0]) z))
        (rightFibrations_leftJoinExtensionsProjection _) f 0) :=
  (KanHomotopyCategory.isIso_localizedEdgeVertexInclusion_terminal_iff
    (leftJoinExtensionsProjection (SSet.const (X := Δ[0]) z)) (rightFibrations_leftJoinExtensionsProjection _) f).symm

/-- Locality for a class of arrows, tested on the represented edges
into the given object. -/
def IsLocal {C : SSet.{u}} (S : Set ((Δ[1] : SSet.{u}) ⟶ C)) (z : C _⦋0⦌) : Prop :=
  ∀ f ∈ S, IsEquivalenceEdge (representedEdge z f)

/-- An arrow seen as an equivalence by every local object's representable. -/
def IsLocalEquivalence {C : SSet.{u}} (S : Set ((Δ[1] : SSet.{u}) ⟶ C))
    (f : (Δ[1] : SSet.{u}) ⟶ C) : Prop :=
  ∀ z, IsLocal S z → IsEquivalenceEdge (representedEdge z f)

private abbrev interval := (Δ[1] : SSet.{v})

private abbrev arrowAt {K C : SSet.{u}} (q : K ⟶ (ihom interval.{u}).obj C)
    (x : K _⦋0⦌) : interval.{u} ⟶ C :=
  edgeOfArrowVertex (q.app (op ⦋0⦌) x)

/-- HTT Definition 5.5.4.5. The closure conditions use the actual pushout
square, cones of degreewise small shapes in the arrow quasicategory, and
all three faces of the same 2-simplex. The smallness universe is independent
of the ambient universe. -/
structure IsStronglySaturated {C : SSet.{u}} (S : Set ((Δ[1] : SSet.{u}) ⟶ C)) : Prop where
  pushout {s : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C} :
    IsColimitDiagram (arrowCoherentPushoutSquare s) →
    edgeOfArrowVertex (s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) ∈ S →
    edgeOfArrowVertex (s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) ∈ S
  colimit {K : SSet.{u}} {q : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u})).obj C} :
    FunctorToTypes.Small.{w} K →
    IsColimitDiagram q →
    (∀ x : K _⦋0⦌, edgeOfArrowVertex ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) x) ∈ S) →
    edgeOfArrowVertex (q.app (op ⦋0⦌) (simplicialRightConeVertex K)) ∈ S
  twoOfThree (s : (Δ[2] : SSet.{u}) ⟶ C) :
    (stdSimplex.δ 2 ≫ s ∈ S → stdSimplex.δ 0 ≫ s ∈ S → stdSimplex.δ 1 ≫ s ∈ S) ∧
    (stdSimplex.δ 2 ≫ s ∈ S → stdSimplex.δ 1 ≫ s ∈ S → stdSimplex.δ 0 ≫ s ∈ S) ∧
    (stdSimplex.δ 0 ≫ s ∈ S → stdSimplex.δ 1 ≫ s ∈ S → stdSimplex.δ 2 ≫ s ∈ S)

private abbrev Lift := SSet.uliftFunctor.{u + 1, u}

private theorem rightOrthogonal_univ_iff {C : SSet.{v}} [C.Quasicategory]
    (f : interval.{v} ⟶ C) :
    f ∈ rightOrthogonal Set.univ ↔ IsEquivalenceEdge f := by
  let : C.op.Quasicategory := quasicategory_op
  refine ⟨fun hf ↦ (isEquivalenceEdge_op_iff).1 ?_, mem_rightOrthogonal_of_isEquivalenceEdge⟩
  change edgeOp f ∈ Set.ofPred IsEquivalenceEdge
  rw [(trivialFactorizationSystem C.op).left_eq_leftOrthogonal]
  intro g _
  let g' := edgeOp g ≫ (opOpIso C).hom
  have hg : edgeOp g' = g := by
    have hh : edgeOp (edgeOp g ≫ (opOpIso C).hom) =
        edgeOp (edgeOp g) ≫ (opOpIso C.op).hom := by
      rw [edgeOp, Functor.map_comp, ← Category.assoc]
      rfl
    dsimp only [g']
    rw [hh, edgeOp_edgeOp]
  rw [← hg]
  exact (isOrthogonal_op_iff).2 (hf g' (Set.mem_univ _))

private theorem postcomp_arrow_vertex {C D : SSet.{v}} (φ : C ⟶ D)
    (x : ((ihom interval.{v}).obj C) _⦋0⦌) :
    edgeOfArrowVertex (((ihom interval.{v}).map φ).app (op ⦋0⦌) x) =
      edgeOfArrowVertex x ≫ φ := by
  have hx : ∃ f, arrowVertex f = x := ⟨edgeOfArrowVertex x, arrowVertex_edgeOfArrowVertex x⟩
  obtain ⟨f, rfl⟩ := hx
  rw [arrowVertex_map, edgeOfArrowVertex_arrowVertex, edgeOfArrowVertex_arrowVertex]

private theorem representedBy_limit {C K : SSet.{u}} [C.Quasicategory] (z : C _⦋0⦌)
    {q : simplicialLeftCone K ⟶ C.op} (hq : IsLimitDiagram q) :
    IsLimitDiagram ((printedYonedaLiftedConeIso K).inv ≫ Lift.map q ≫ representedBy z) := by
  let : C.op.Quasicategory := quasicategory_op
  rw [← Category.assoc]
  unfold representedBy printedYonedaEmbedding
  rw [Category.assoc]
  exact isLimitDiagram_printedYoneda_evaluation (A := C.op) _
    (isLimitDiagram_printedYonedaLiftedCone q hq) (printedYonedaEvaluationVertex (SSet.opObjEquiv.symm z))

private theorem representedBy_post_limit {C K : SSet.{u}} [C.Quasicategory] (z : C _⦋0⦌)
    {q : simplicialLeftCone (Lift.obj K) ⟶ Lift.obj C.op} (hq : IsLimitDiagram q) :
    IsLimitDiagram (q ≫ representedBy z) := by
  let : C.op.Quasicategory := quasicategory_op
  unfold representedBy printedYonedaEmbedding
  rw [← Category.assoc]
  exact isLimitDiagram_printedYoneda_evaluation (A := C.op) q hq
    (printedYonedaEvaluationVertex (SSet.opObjEquiv.symm z))

private theorem exists_limit_liftedShape_spaces (K : SSet.{u}) (q : Lift.obj K ⟶ spaces.{u}) :
    ∃ c : simplicialLeftCone (Lift.obj K) ⟶ spaces.{u},
      simplicialLeftConeDiagram.app (Lift.obj K) ≫ c = q ∧ IsLimitDiagram c := by
  let : FunctorToTypes.Small.{u} (Lift.obj K) := fun d ↦
    small_of_injective (f := ULift.down) ULift.down_injective
  obtain ⟨c, hc, _, hlim⟩ := exists_limitDiagram_spaces q
  exact ⟨c, hc, hlim⟩

private theorem liftedArrow_atPoint {C : SSet.{u}} (x : ((ihom interval.{u}).obj C) _⦋0⦌) :
    edgeOfArrowVertex ((liftedStdExp.{u, u + 1} ⦋1⦌ C).app (op ⦋0⦌) (ULift.up x)) =
      uliftStdMapEquiv.{u, u + 1} ⦋1⦌ C (edgeOfArrowVertex x) := by
  have hx : ∃ f, arrowVertex f = x := ⟨edgeOfArrowVertex x, arrowVertex_edgeOfArrowVertex x⟩
  obtain ⟨f, rfl⟩ := hx
  rw [liftedStdExp_arrowVertex, edgeOfArrowVertex_arrowVertex, edgeOfArrowVertex_arrowVertex]

private theorem oppositeArrow_atPoint {C : SSet.{u}} (x : ((ihom interval.{u}).obj C) _⦋0⦌) :
    edgeOfArrowVertex ((arrowOpIso C).hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm x)) =
      edgeOp (edgeOfArrowVertex x) := by
  have hx : ∃ f, arrowVertex f = x := ⟨edgeOfArrowVertex x, arrowVertex_edgeOfArrowVertex x⟩
  obtain ⟨f, rfl⟩ := hx
  rw [arrowOpIso_hom_arrowVertex, edgeOfArrowVertex_arrowVertex, edgeOfArrowVertex_arrowVertex]

private abbrev testArrow {C : SSet.{u}} (z : C _⦋0⦌) :
    Lift.obj (((ihom interval.{u}).obj C).op) ⟶ (ihom interval.{u + 1}).obj spaces.{u} :=
  Lift.map (arrowOpIso C).hom ≫ liftedStdExp.{u, u + 1} ⦋1⦌ C.op ≫
    (ihom interval.{u + 1}).map (representedBy z)

private theorem testArrow_atPoint {C : SSet.{u}} (z : C _⦋0⦌) (x : ((ihom interval.{u}).obj C) _⦋0⦌) :
    edgeOfArrowVertex ((testArrow z).app (op ⦋0⦌) (ULift.up (SSet.opObjEquiv.symm x))) =
      representedEdge z (edgeOfArrowVertex x) := by
  change edgeOfArrowVertex (((ihom interval.{u + 1}).map (representedBy z)).app (op ⦋0⦌)
    ((liftedStdExp.{u, u + 1} ⦋1⦌ C.op).app (op ⦋0⦌)
      (ULift.up ((arrowOpIso C).hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm x))))) = _
  rw [postcomp_arrow_vertex, liftedArrow_atPoint, oppositeArrow_atPoint, uliftStdMapEquiv_apply]
  rfl

private theorem liftedArrow_eval {C : SSet.{u}} (i : Fin 2) :
    liftedStdExp.{u, u + 1} ⦋1⦌ C ≫
      evalAtVertex (stdSimplex.obj₀Equiv.symm i) (Lift.obj C) =
      Lift.map (LeanFormalizations.Quasicategories.arrowEndpoint C i) := by
  rw [comp_evalAtVertex]
  unfold liftedStdExp simplicialULiftExpComparison
  rw [uncurry_pre_app, uncurry_curry, ← Category.assoc, ← Category.assoc]
  unfold LeanFormalizations.Quasicategories.arrowEndpoint
  rw [Functor.map_comp]
  congr 1
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  change (Functor.LaxMonoidal.μ Lift (Δ[1] : SSet.{u}) ((ihom Δ[1]).obj C)).app d
    ⟨(uliftStdIso.{u, u + 1} ⦋1⦌).inv.app d
      ((SSet.const (stdSimplex.obj₀Equiv.symm i)).app d x), x⟩ = _
  rw [liftProduct_apply]
  rfl

private theorem oppositeCocone_apex {C K : SSet.{u}} (q : simplicialRightCone K ⟶ C) :
    (oppositeCoconeDiagram q).app (op ⦋0⦌) (simplicialLeftConeVertex K.op) =
      SSet.opObjEquiv.symm (q.app (op ⦋0⦌) (simplicialRightConeVertex K)) := by
  have h : simplicialLeftConePoint.app K.op ≫ oppositeCoconeDiagram q =
      (stdSimplex.opIso.{u} ⦋0⦌).inv ≫ opFunctor.map (simplicialRightConePoint.app K ≫ q) := by
    let q' : LeanFormalizations.Quasicategories.simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C := q
    change LeanFormalizations.Quasicategories.simplicialJoinInl Δ[0] K.op ≫
      ((oppositeUnderJoinSimplexIso K ⦋0⦌).inv ≫ opFunctor.map q') =
      (stdSimplex.opIso.{u} ⦋0⦌).inv ≫
        opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinInr K Δ[0] ≫ q')
    have h₁ := congrArg (· ≫ (oppositeUnderJoinSimplexIso K ⦋0⦌).inv)
      (oppositeUnderJoinSimplexIso_free K ⦋0⦌)
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h₁
    have h₂ := congrArg ((stdSimplex.opIso.{u} ⦋0⦌).inv ≫ ·) h₁
    rw [← Category.assoc, Iso.inv_hom_id_assoc] at h₂
    rw [← Category.assoc, ← h₂, Category.assoc, ← Functor.map_comp]
  have ha := congrArg (SSet.yonedaEquiv : ((Δ[0] : SSet.{u}) ⟶ C.op) → C.op _⦋0⦌) h
  rw [SSet.yonedaEquiv_comp] at ha
  have hc : simplicialRightConePoint.app K ≫ q =
      SSet.const (q.app (op ⦋0⦌) (simplicialRightConeVertex K)) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    rfl
  rw [hc, opPointIso_inv_comp_const, SSet.yonedaEquiv_const] at ha
  exact ha

private theorem liftedCone_apex (K : SSet.{u}) :
    (printedYonedaLiftedConeIso K).inv.app (op ⦋0⦌) (simplicialLeftConeVertex (Lift.obj K)) =
      ULift.up (simplicialLeftConeVertex K) := by
  have h : simplicialLeftConePoint.app (Lift.obj K) ≫ (printedYonedaLiftedConeIso K).inv =
      (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫ Lift.map (simplicialLeftConePoint.app K) := by
    apply (Iso.comp_inv_eq _).2
    rw [Category.assoc]
    change LeanFormalizations.Quasicategories.simplicialJoinInl Δ[0] (Lift.obj K) =
      (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫
        Lift.map (LeanFormalizations.Quasicategories.simplicialJoinInl Δ[0] K) ≫
        (uliftStdJoinIso.{u, u + 1} ⦋0⦌ K).hom
    rw [uliftStdJoinIso_inl, Iso.inv_hom_id_assoc]
  have ha := congrArg (SSet.yonedaEquiv : ((Δ[0] : SSet.{u + 1}) ⟶ Lift.obj (simplicialLeftCone K)) →
    (Lift.obj (simplicialLeftCone K)) _⦋0⦌) h
  rw [SSet.yonedaEquiv_comp] at ha
  have hc : simplicialLeftConePoint.app K = SSet.const (simplicialLeftConeVertex K) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    rfl
  rw [hc, lift_const_zero, SSet.yonedaEquiv_const] at ha
  exact ha

private theorem hasLimits_op_of_hasColimits {C K : SSet.{u}}
    (hC : ∀ p : K ⟶ C, ∃ q : simplicialRightCone K ⟶ C,
      simplicialRightConeDiagram.app K ≫ q = p ∧ IsColimitDiagram q) :
    ∀ (p : K.op ⟶ C.op), ∃ q : simplicialLeftCone K.op ⟶ C.op,
      simplicialLeftConeDiagram.app K.op ≫ q = p ∧ IsLimitDiagram q := by
  intro r
  let p : K ⟶ C := (opOpIso K).inv ≫ SSet.opFunctor.map r ≫ (opOpIso C).hom
  obtain ⟨q, hq, hc⟩ := hC p
  refine ⟨oppositeCoconeDiagram q, ?_, (isColimitDiagram_iff_isLimitDiagram_opposite q).1 hc⟩
  change simplicialJoinInr Δ[0] K.op ≫ oppositeCoconeDiagram q = r
  rw [oppositeCoconeDiagram_restrict]
  change opFunctor.map (simplicialRightConeDiagram.app K ≫ q) = r
  rw [hq]
  rfl

private theorem representedEquivalences_colimit {C K : SSet.{u}} [C.Quasicategory]
    (z : C _⦋0⦌)
    (hC : ∀ p : K ⟶ C, ∃ q : simplicialRightCone K ⟶ C,
      simplicialRightConeDiagram.app K ≫ q = p ∧ IsColimitDiagram q)
    {q : simplicialRightCone K ⟶ (ihom interval.{u}).obj C}
    (hq : IsColimitDiagram q)
    (hBase : ∀ x : K _⦋0⦌, IsEquivalenceEdge
      (representedEdge z (arrowAt (simplicialRightConeDiagram.app K ≫ q) x))) :
    IsEquivalenceEdge (representedEdge z (arrowAt q (simplicialRightConeVertex K))) := by
  let : C.op.Quasicategory := quasicategory_op
  let qOp := oppositeCoconeDiagram q ≫ (arrowOpIso C).hom
  let qTest := (printedYonedaLiftedConeIso K.op).inv ≫
    Lift.map (oppositeCoconeDiagram q) ≫ testArrow z
  have hqOp : IsLimitDiagram qOp :=
    (isLimitDiagram_iff_of_iso_right (arrowOpIso C) (oppositeCoconeDiagram q)).2
      ((isColimitDiagram_iff_isLimitDiagram_opposite q).1 hq)
  have hqTest : IsLimitDiagram qTest := by
    apply limitDiagram_of_pointwise
    intro x
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
    have hi := isLimitDiagram_eval_of_isLimitDiagram_arrow (hasLimits_op_of_hasColimits hC) hqOp i
    have h := representedBy_limit (K := K.op) z
      (q := qOp ≫ LeanFormalizations.Quasicategories.arrowEndpoint C.op i) hi
    dsimp only [qTest, testArrow]
    simp only [Category.assoc, ihom_map_comp_evalAtVertex, ← Category.assoc
      (liftedStdExp.{u, u + 1} ⦋1⦌ C.op), liftedArrow_eval]
    simpa only [qOp, Functor.map_comp, Category.assoc] using h
  have hlim := mem_rightOrthogonal_of_isLimitDiagram
    (exists_limit_liftedShape_spaces K.op) hqTest (S := Set.univ) (fun x ↦ by
      let t : K _⦋0⦌ := SSet.opObjEquiv x.down
      have hx : x = ULift.up (SSet.opObjEquiv.symm t) := ULift.ext (Equiv.symm_apply_apply _ _).symm
      change arrowAt (simplicialLeftConeDiagram.app (Lift.obj K.op) ≫ qTest) x ∈ rightOrthogonal Set.univ
      rw [rightOrthogonal_univ_iff, hx]
      dsimp only [qTest]
      have hRest : simplicialLeftConeDiagram.app K.op ≫ oppositeCoconeDiagram q =
          opFunctor.map (simplicialRightConeDiagram.app K ≫ q) := oppositeCoconeDiagram_restrict q
      rw [← Category.assoc, ← Category.assoc, printedYonedaLiftedConeIso_diagram,
        ← Functor.map_comp, hRest]
      change IsEquivalenceEdge (edgeOfArrowVertex ((testArrow z).app (op ⦋0⦌)
          (ULift.up (SSet.opObjEquiv.symm
            ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) t)))))
      rw [testArrow_atPoint]
      exact hBase t)
  have hpt : (simplicialJoinInl (Δ[0] : SSet.{u + 1}) (Lift.obj K.op)).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0) = simplicialLeftConeVertex (Lift.obj K.op) := by
    change (simplicialLeftConePoint.app (Lift.obj K.op)).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0) = _
    unfold simplicialLeftConeVertex
    rw [← Category.id_comp (simplicialLeftConePoint.app (Lift.obj K.op)), SSet.yonedaEquiv_comp]
    apply congrArg ((simplicialLeftConePoint.app (Lift.obj K.op)).app (op ⦋0⦌))
    apply stdSimplex.obj₀Equiv.injective
    exact Fin.eq_zero _ |>.trans (Fin.eq_zero _).symm
  rw [hpt] at hlim
  rw [rightOrthogonal_univ_iff] at hlim
  dsimp only [qTest, arrowAt] at hlim
  change IsEquivalenceEdge (edgeOfArrowVertex ((testArrow z).app (op ⦋0⦌)
    (ULift.up ((oppositeCoconeDiagram q).app (op ⦋0⦌)
      (((printedYonedaLiftedConeIso K.op).inv.app (op ⦋0⦌)
        (simplicialLeftConeVertex (Lift.obj K.op))).down))))) at hlim
  rw [liftedCone_apex, oppositeCocone_apex, testArrow_atPoint] at hlim
  exact hlim

private def liftedIntervalProduct :
    (interval.{u + 1} ⊗ interval.{u + 1}) ⟶ Lift.obj (interval.{u} ⊗ interval.{u}) :=
  ((uliftStdIso.{u, u + 1} ⦋1⦌).inv ⊗ₘ (uliftStdIso.{u, u + 1} ⦋1⦌).inv) ≫
    Functor.LaxMonoidal.μ Lift interval.{u} interval.{u}

private theorem liftedStandardJoin_triangle :
    (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 1).inv ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ (uliftStdIso.{u, u + 1} ⦋1⦌).inv) ≫
      (printedYonedaLiftedConeIso interval.{u}).inv =
        uliftStdMapEquiv.{u, u + 1} ⦋2⦌ _ (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 1).inv := by
  let e : (Δ[2] : SSet.{u + 1}) ≅ Lift.obj (simplicialLeftCone interval.{u}) :=
    (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 1).symm ≪≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.mapIso ((Iso.refl (Δ[0] : SSet.{u + 1})).prod
        (uliftStdIso.{u, u + 1} ⦋1⦌).symm) ≪≫ (printedYonedaLiftedConeIso interval.{u}).symm
  let e' : Lift.obj (simplicialLeftCone interval.{u}) ≅ (Δ[2] : SSet.{u + 1}) :=
    Lift.mapIso (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 1) ≪≫ uliftStdIso.{u, u + 1} ⦋2⦌
  let a := (e ≪≫ e').hom
  let ff := SSet.stdSimplex.fullyFaithful.{u + 1}
  let f := ff.preimage a
  have hf : SSet.stdSimplex.map f = a := ff.map_preimage _
  let : IsIso (SSet.stdSimplex.map f) := hf.symm ▸ (e ≪≫ e').isIso_hom
  let : IsIso f := isIso_of_reflects_iso f SSet.stdSimplex
  have h : e.hom ≫ e'.hom = 𝟙 _ := hf.symm.trans
    ((congrArg SSet.stdSimplex.map (SimplexCategory.eq_id_of_isIso f)).trans
      (SSet.stdSimplex.map_id ⦋2⦌))
  rw [uliftStdMapEquiv_apply]
  change e.hom = e'.inv
  exact (cancel_mono e'.hom).1 (h.trans e'.inv_hom_id.symm)

private theorem liftedConeIso_natural {K K' : SSet.{u}} (f : K ⟶ K') :
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ Lift.map f) ≫
      (printedYonedaLiftedConeIso K').inv =
      (printedYonedaLiftedConeIso K).inv ≫
        Lift.map (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ f)) := by
  let e := uliftStdJoinIso.{u, u + 1} ⦋0⦌ K
  let e' := uliftStdJoinIso.{u, u + 1} ⦋0⦌ K'
  change LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ Lift.map f) ≫ e'.inv =
    e.inv ≫ Lift.map (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ f))
  apply (cancel_mono e'.hom).1
  apply (cancel_epi e.hom).1
  simp [Category.assoc]
  dsimp only [e, e']
  simp only [uliftStdJoinIso, Iso.trans_hom, Functor.mapIso_hom]
  have hn := uliftJoinIso_naturality.{u, u + 1} (𝟙 (Δ[0] : SSet.{u})) f
  rw [CategoryTheory.Functor.map_id (SSet.uliftFunctor.{u + 1, u}) (Δ[0] : SSet.{u})] at hn
  rw [← Category.assoc (Lift.map (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
    (𝟙 (Δ[0] : SSet.{u}) ×ₘ f))), hn, Category.assoc, Category.assoc,
    ← Functor.map_comp, ← Functor.map_comp]
  simp

private def liftedCospanCone :
    simplicialLeftCone (Λ[2, 2] : SSet.{u + 1}) ≅ Lift.obj (simplicialLeftCone (Λ[2, 2] : SSet.{u})) :=
  LeanFormalizations.Quasicategories.simplicialJoinBifunctor.mapIso ((Iso.refl (Δ[0] : SSet.{u + 1})).prod
    (uliftHornIso.{u, u + 1} 2 2).symm) ≪≫
    (printedYonedaLiftedConeIso (Λ[2, 2] : SSet.{u})).symm

private theorem liftedCospanTriangle
    (f : interval.{u} ⟶ Λ[2, 2]) (g : interval.{u + 1} ⟶ Λ[2, 2])
    (h : g ≫ (uliftHornIso.{u, u + 1} 2 2).inv =
      (uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ Lift.map f) :
    cospanConeTriangle g ≫ liftedCospanCone.{u}.hom =
      uliftStdMapEquiv.{u, u + 1} ⦋2⦌ _ (cospanConeTriangle f) := by
  have hL : cospanConeTriangle g = (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 1).inv ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ g) := rfl
  rw [hL]
  simp only [liftedCospanCone, Iso.trans_hom, Functor.mapIso_hom, Iso.prod_hom, Iso.refl_hom,
    Iso.symm_hom, Category.assoc]
  have h₁ : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ g) ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 _ ×ₘ (uliftHornIso.{u, u + 1} 2 2).inv) =
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 _ ×ₘ (g ≫ (uliftHornIso.{u, u + 1} 2 2).inv)) := by
    rw [← Functor.map_comp]
    simp
  have h₂ : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ
      ((uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ Lift.map f)) =
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 _ ×ₘ (uliftStdIso.{u, u + 1} ⦋1⦌).inv) ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 _ ×ₘ Lift.map f) := by
    rw [← Functor.map_comp]
    simp
  rw [← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (_ ×ₘ g)),
    h₁, h, h₂, Category.assoc, liftedConeIso_natural, ← Category.assoc]
  have hTri := congrArg (· ≫ Lift.map (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
    (𝟙 (Δ[0] : SSet.{u}) ×ₘ f))) liftedStandardJoin_triangle.{u}
  calc
    _ = (uliftStdIso.{u, u + 1} ⦋2⦌).inv ≫
        Lift.map (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 1).inv ≫
        Lift.map (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ f)) := by
      simpa only [uliftStdMapEquiv_apply, Category.assoc] using hTri
    _ = _ := by
      rw [← CategoryTheory.Functor.map_comp, uliftStdMapEquiv_apply]
      rfl

private theorem liftedHornLeg
    (f : interval.{u} ⟶ Λ[2, 2]) (g : interval.{u + 1} ⟶ Λ[2, 2]) (i : Fin 3)
    (hf : f ≫ (horn.{u} 2 2).ι = stdSimplex.δ i)
    (hg : g ≫ (horn.{u + 1} 2 2).ι = stdSimplex.δ i) :
    g ≫ (uliftHornIso.{u, u + 1} 2 2).inv =
      (uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ Lift.map f := by
  let e := uliftHornIso.{u, u + 1} 2 2
  apply (cancel_mono (e.hom ≫ (horn.{u + 1} 2 2).ι)).1
  change (g ≫ e.inv) ≫ (e.hom ≫ (horn.{u + 1} 2 2).ι) =
    ((uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ Lift.map f) ≫ (e.hom ≫ (horn.{u + 1} 2 2).ι)
  rw [Category.assoc, Iso.inv_hom_id_assoc, hg]
  rw [show e.hom ≫ (horn.{u + 1} 2 2).ι = Lift.map (horn.{u} 2 2).ι ≫
      (uliftStdIso.{u, u + 1} ⦋2⦌).hom from uliftHornIso_ι 2 2]
  rw [Category.assoc, ← Category.assoc (Lift.map f), ← Functor.map_comp, hf, ← Category.assoc]
  have hh := uliftStdIso_inv_natural.{u, u + 1} (SimplexCategory.δ i)
  change (stdSimplex.δ i : (Δ[1] : SSet.{u + 1}) ⟶ Δ[2]) ≫
    (uliftStdIso.{u, u + 1} ⦋2⦌).inv =
    (uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ Lift.map (stdSimplex.δ i) at hh
  rw [← hh, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem liftedSquareTriangle (i : Fin 2) :
    prismSimplex.{u + 1} (m := 1) i ≫ liftedIntervalProduct.{u} =
      uliftStdMapEquiv.{u, u + 1} ⦋2⦌ _ (prismSimplex.{u} (m := 1) i) := by
  rw [uliftStdMapEquiv_apply]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
  unfold liftedIntervalProduct
  change (Functor.LaxMonoidal.μ Lift interval.{u} interval.{u}).app (op ⦋2⦌)
    ⟨(uliftStdIso.{u, u + 1} ⦋1⦌).inv.app (op ⦋2⦌)
        (SSet.yonedaEquiv (prismSimplex.{u + 1} (m := 1) i)).1,
      (uliftStdIso.{u, u + 1} ⦋1⦌).inv.app (op ⦋2⦌)
        (SSet.yonedaEquiv (prismSimplex.{u + 1} (m := 1) i)).2⟩ = _
  rw [liftProduct_apply]
  fin_cases i <;> rfl

private theorem liftedCospanSquare :
    cospanConeProductIso.{u + 1}.hom ≫ liftedIntervalProduct.{u} =
      liftedCospanCone.{u}.hom ≫ Lift.map cospanConeProductIso.{u}.hom := by
  apply LeanFormalizations.Quasicategories.isPushout_cospanCone.hom_ext
  · rw [← Category.assoc, cospanConeProductIso_triangleZero, liftedSquareTriangle,
      ← Category.assoc, liftedCospanTriangle _ _ (liftedHornLeg SSet.horn₂₂.ι₀₂ SSet.horn₂₂.ι₀₂ 1
        (horn.ι_ι _ _ _) (horn.ι_ι _ _ _)),
      uliftStdMapEquiv_apply]
    change (uliftStdIso.{u, u + 1} ⦋2⦌).inv ≫ Lift.map (prismSimplex.{u} (m := 1) 0) =
      ((uliftStdIso.{u, u + 1} ⦋2⦌).inv ≫ Lift.map (cospanConeTriangle SSet.horn₂₂.ι₀₂)) ≫
        Lift.map cospanConeProductIso.{u}.hom
    rw [Category.assoc, ← Functor.map_comp, cospanConeProductIso_triangleZero]
  · rw [← Category.assoc, cospanConeProductIso_triangleOne, liftedSquareTriangle,
      ← Category.assoc, liftedCospanTriangle _ _ (liftedHornLeg SSet.horn₂₂.ι₁₂ SSet.horn₂₂.ι₁₂ 0
        (horn.ι_ι _ _ _) (horn.ι_ι _ _ _)),
      uliftStdMapEquiv_apply]
    change (uliftStdIso.{u, u + 1} ⦋2⦌).inv ≫ Lift.map (prismSimplex.{u} (m := 1) 1) =
      ((uliftStdIso.{u, u + 1} ⦋2⦌).inv ≫ Lift.map (cospanConeTriangle SSet.horn₂₂.ι₁₂)) ≫
        Lift.map cospanConeProductIso.{u}.hom
    rw [Category.assoc, ← Functor.map_comp, cospanConeProductIso_triangleOne]

private theorem liftedArrow_square {C : SSet.{u}} (F : interval.{u} ⟶ (ihom interval.{u}).obj C) :
    arrowCoherentSquare (uliftStdMapEquiv.{u, u + 1} ⦋1⦌ _ F ≫ liftedStdExp.{u, u + 1} ⦋1⦌ C) =
      liftedCospanCone.{u}.hom ≫ Lift.map (arrowCoherentSquare F) := by
  have hF : uncurry (uliftStdMapEquiv.{u, u + 1} ⦋1⦌ _ F ≫ liftedStdExp.{u, u + 1} ⦋1⦌ C) =
      liftedIntervalProduct.{u} ≫ Lift.map (uncurry F) := by
    simp only [uliftStdMapEquiv_apply, liftedStdExp, ← Category.assoc]
    rw [uncurry_pre_app, Category.assoc (uliftStdIso.{u, u + 1} ⦋1⦌).inv, uncurry_natural_left,
      uncurry_map_simplicialULiftExpComparison]
    simp only [liftedIntervalProduct, tensorHom_def, Category.assoc]
  rw [arrowCoherentSquare_eq, arrowCoherentSquare_eq, hF]
  change _ = liftedCospanCone.{u}.hom ≫ Lift.map
    (cospanConeProductIso.{u}.hom ≫ (β_ interval.{u} interval.{u}).hom ≫ uncurry F)
  simp only [Functor.map_comp]
  have h : (β_ interval.{u + 1} interval.{u + 1}).hom ≫ liftedIntervalProduct.{u} =
      liftedIntervalProduct.{u} ≫ Lift.map (β_ interval.{u} interval.{u}).hom := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro x
    rcases x with ⟨a, b⟩
    change (Functor.LaxMonoidal.μ Lift interval.{u} interval.{u}).app d
      ⟨(uliftStdIso.{u, u + 1} ⦋1⦌).inv.app d b,
        (uliftStdIso.{u, u + 1} ⦋1⦌).inv.app d a⟩ =
      (Lift.map (β_ interval.{u} interval.{u}).hom).app d
        ((Functor.LaxMonoidal.μ Lift interval.{u} interval.{u}).app d
          ⟨(uliftStdIso.{u, u + 1} ⦋1⦌).inv.app d a,
            (uliftStdIso.{u, u + 1} ⦋1⦌).inv.app d b⟩)
    rw [liftProduct_apply, liftProduct_apply]
    rfl
  calc
    _ = cospanConeProductIso.{u + 1}.hom ≫ liftedIntervalProduct.{u} ≫
        Lift.map (β_ interval.{u} interval.{u}).hom ≫ Lift.map (uncurry F) := by
      rw [← Category.assoc (β_ interval.{u + 1} interval.{u + 1}).hom, h, Category.assoc]
    _ = _ := by rw [← Category.assoc, liftedCospanSquare, Category.assoc]

set_option maxHeartbeats 750000 in
private theorem representedEquivalences_pushout {C : SSet.{u}} [C.Quasicategory]
    (z : C _⦋0⦌) {F : interval.{u} ⟶ (ihom interval.{u}).obj C}
    (hF : IsColimitDiagram (arrowCoherentPushoutSquare F))
    (h : IsEquivalenceEdge (representedEdge z (arrowAt F (stdSimplex.obj₀Equiv.symm 0)))) :
    IsEquivalenceEdge (representedEdge z (arrowAt F (stdSimplex.obj₀Equiv.symm 1))) := by
  let : C.op.Quasicategory := quasicategory_op
  let FOp := edgeOp F ≫ (arrowOpIso C).hom
  let G := uliftStdMapEquiv.{u, u + 1} ⦋1⦌ _ FOp ≫ liftedStdExp.{u, u + 1} ⦋1⦌ C.op
  let T := G ≫ (ihom interval.{u + 1}).map (representedBy z)
  have hOp : IsLimitDiagram (arrowCoherentSquare FOp) :=
    (isColimitDiagram_arrowCoherentPushoutSquare_iff_isLimitDiagram_op F).1 hF
  have hT : IsLimitDiagram (arrowCoherentSquare T) := by
    have ht : arrowCoherentSquare T = arrowCoherentSquare G ≫ representedBy z := by
      dsimp only [T]
      rw [arrowCoherentSquare_eq, arrowCoherentSquare_eq, uncurry_natural_right]
      simp only [Category.assoc]
    rw [ht]
    dsimp only [G]
    rw [liftedArrow_square]
    let hom := (uliftHornIso.{u, u + 1} 2 2).symm
    change IsLimitDiagram (simplicialJoinBifunctor.map (𝟙 _ ×ₘ hom.hom) ≫
      (printedYonedaLiftedConeIso _).inv ≫ Lift.map (arrowCoherentSquare FOp) ≫ representedBy z)
    exact (isLimitDiagram_iff_of_iso_left hom _).2
      (representedBy_limit (K := (Λ[2, 2] : SSet.{u})) z hOp)
  have hAt (i : Fin 2) :
      arrowAt T (stdSimplex.obj₀Equiv.symm i) =
        representedEdge z (arrowAt F (stdSimplex.obj₀Equiv.symm (Fin.rev i))) := by
    have hTmap : T = uliftStdMapEquiv.{u, u + 1} ⦋1⦌ _ (edgeOp F) ≫ testArrow z := by
      simp only [T, G, FOp, testArrow, uliftStdMapEquiv_apply, Functor.map_comp, Category.assoc]
    rw [hTmap]
    have hv : (uliftStdMapEquiv.{u, u + 1} ⦋1⦌ _ (edgeOp F)).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm i) =
        ULift.up (SSet.opObjEquiv.symm (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i.rev))) := by
      rw [uliftStdMapEquiv_apply]
      fin_cases i <;> rfl
    change edgeOfArrowVertex ((testArrow z).app (op ⦋0⦌)
      ((uliftStdMapEquiv.{u, u + 1} ⦋1⦌ _ (edgeOp F)).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm i))) = _
    rw [hv, testArrow_atPoint]
  have hg : edgeOfArrowVertex (edgeTarget T) ∈ rightOrthogonal Set.univ := by
    rw [rightOrthogonal_univ_iff]
    change IsEquivalenceEdge (arrowAt T (stdSimplex.obj₀Equiv.symm 1))
    rw [hAt 1]
    exact h
  have hs := (rightOrthogonal_univ_iff _).1 (mem_rightOrthogonal_of_isPullback hT hg)
  change IsEquivalenceEdge (arrowAt T (stdSimplex.obj₀Equiv.symm 0)) at hs
  rw [hAt 0] at hs
  exact hs

private theorem equivalentFaces {D : SSet.{v}} [D.Quasicategory] (s : (Δ[2] : SSet.{v}) ⟶ D) :
    (IsEquivalenceEdge (stdSimplex.δ 2 ≫ s) → IsEquivalenceEdge (stdSimplex.δ 0 ≫ s) →
      IsEquivalenceEdge (stdSimplex.δ 1 ≫ s)) ∧
    (IsEquivalenceEdge (stdSimplex.δ 2 ≫ s) → IsEquivalenceEdge (stdSimplex.δ 1 ≫ s) →
      IsEquivalenceEdge (stdSimplex.δ 0 ≫ s)) ∧
    (IsEquivalenceEdge (stdSimplex.δ 0 ≫ s) → IsEquivalenceEdge (stdSimplex.δ 1 ≫ s) →
      IsEquivalenceEdge (stdSimplex.δ 2 ≫ s)) := by
  have hv (i : Fin 3) (j : Fin 2) :
      (Δ[2] : SSet.{v}).δ j (SSet.yonedaEquiv (stdSimplex.δ i)) =
        stdSimplex.obj₀Equiv.symm ((SimplexCategory.δ i).toOrderHom j.rev) := by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp]
    fin_cases i <;> fin_cases j <;> apply stdSimplex.ext <;>
      intro k <;> fin_cases k <;> rfl
  let e₀₁ : SSet.Edge (stdSimplex.obj₀Equiv.symm (0 : Fin 3)) (stdSimplex.obj₀Equiv.symm 1) :=
    SSet.Edge.mk (SSet.yonedaEquiv (stdSimplex.δ 2)) (hv 2 1) (hv 2 0)
  let e₁₂ : SSet.Edge (stdSimplex.obj₀Equiv.symm (1 : Fin 3)) (stdSimplex.obj₀Equiv.symm 2) :=
    SSet.Edge.mk (SSet.yonedaEquiv (stdSimplex.δ 0)) (hv 0 1) (hv 0 0)
  let e₀₂ : SSet.Edge (stdSimplex.obj₀Equiv.symm (0 : Fin 3)) (stdSimplex.obj₀Equiv.symm 2) :=
    SSet.Edge.mk (SSet.yonedaEquiv (stdSimplex.δ 1)) (hv 1 1) (hv 1 0)
  have hδ (i : Fin 3) :
      (Δ[2] : SSet.{v}).δ i (SSet.yonedaEquiv (𝟙 _)) = SSet.yonedaEquiv (stdSimplex.δ i) := by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, Category.comp_id]
  let α : SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂ :=
    SSet.Edge.CompStruct.mk (SSet.yonedaEquiv (𝟙 (Δ[2] : SSet.{v}))) (hδ 2) (hδ 0) (hδ 1)
  let f := SSet.HomotopyCategory.homMk (e₀₁.map s)
  let g := SSet.HomotopyCategory.homMk (e₁₂.map s)
  let h := SSet.HomotopyCategory.homMk (e₀₂.map s)
  have hcomp : f ≫ g = h := SSet.HomotopyCategory.homMk_comp_homMk (α.map s)
  have hEdge (i : Fin 3) {x y : (Δ[2] : SSet.{v}) _⦋0⦌} (e : SSet.Edge x y)
      (he : e.edge = SSet.yonedaEquiv (stdSimplex.δ i)) :
      IsEquivalenceEdge (stdSimplex.δ i ≫ s) ↔ IsIso (SSet.HomotopyCategory.homMk (e.map s)) := by
    let a := SSet.Edge.mk' (SSet.yonedaEquiv (stdSimplex.δ i ≫ s))
    have hh : (e.map s).edge = a.edge := by
      change s.app (op ⦋1⦌) e.edge = SSet.yonedaEquiv (stdSimplex.δ i ≫ s)
      rw [he, SSet.yonedaEquiv_comp]
    exact ⟨isIso_homMk_of_edge_eq a (e.map s) hh.symm, isIso_homMk_of_edge_eq (e.map s) a hh⟩
  rw [hEdge 2 e₀₁ rfl, hEdge 0 e₁₂ rfl, hEdge 1 e₀₂ rfl]
  change (IsIso f → IsIso g → IsIso h) ∧ (IsIso f → IsIso h → IsIso g) ∧
    (IsIso g → IsIso h → IsIso f)
  rw [← hcomp]
  exact ⟨fun _ _ ↦ inferInstance, fun _ _ ↦ IsIso.of_isIso_comp_left f g,
    fun _ _ ↦ IsIso.of_isIso_comp_right f g⟩

private theorem representedTriangle_face {C : SSet.{u}} (z : C _⦋0⦌) (s : (Δ[2] : SSet.{u}) ⟶ C)
    (i : Fin 3) :
    stdSimplex.δ i ≫
      (uliftStdMapEquiv.{u, u + 1} ⦋2⦌ _ ((stdSimplex.opIso ⦋2⦌).inv ≫ opFunctor.map s) ≫
        representedBy z) =
      representedEdge z (stdSimplex.δ i.rev ≫ s) := by
  rw [← Category.assoc]
  change (SSet.stdSimplex.map (SimplexCategory.δ i) ≫ _) ≫ _ = _
  rw [← uliftStdMapEquiv_pre]
  unfold representedEdge
  simp only [← Category.assoc, ← uliftStdMapEquiv_apply]
  congr 1
  apply congrArg (uliftStdMapEquiv.{u, u + 1} ⦋1⦌ C.op)
  change ((stdSimplex.δ i ≫ (stdSimplex.opIso.{u} ⦋2⦌).inv) ≫ opFunctor.map s) = _
  have h : stdSimplex.δ i ≫ (stdSimplex.opIso.{u} ⦋2⦌).inv =
      (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (stdSimplex.δ (Fin.rev i)) := by
    fin_cases i <;> apply SSet.yonedaEquiv.injective <;> apply stdSimplex.ext <;>
      intro k <;> fin_cases k <;> rfl
  rw [h, Category.assoc, ← Functor.map_comp]
  rfl

/-- Strong saturation of the representable tests in HTT Lemma 5.5.4.11.
Colimit existence is required only for the admitted degreewise small shapes. -/
theorem isStronglySaturated_isLocalEquivalence {C : SSet.{u}} [C.Quasicategory]
    (hC : ∀ (K : SSet.{u}), FunctorToTypes.Small.{w} K → ∀ (p : K ⟶ C),
      ∃ q : simplicialRightCone K ⟶ C,
      simplicialRightConeDiagram.app K ≫ q = p ∧ IsColimitDiagram q)
    (S : Set ((Δ[1] : SSet.{u}) ⟶ C)) :
    IsStronglySaturated.{u, w} {f | IsLocalEquivalence S f} where
  pushout hF hf z hz := representedEquivalences_pushout z hF (hf z hz)
  colimit hK hq hBase z hz := representedEquivalences_colimit z (hC _ hK) hq (fun x ↦ hBase x z hz)
  twoOfThree s := by
    refine ⟨fun hf hg z hz ↦ ?_, fun hf hh z hz ↦ ?_, fun hg hh z hz ↦ ?_⟩
    all_goals
      have ht := equivalentFaces
        (uliftStdMapEquiv.{u, u + 1} ⦋2⦌ _ ((stdSimplex.opIso ⦋2⦌).inv ≫ opFunctor.map s) ≫
          representedBy z)
      rw [representedTriangle_face z s 0, representedTriangle_face z s 1,
        representedTriangle_face z s 2] at ht
    · exact ht.1 (hg z hz) (hf z hz)
    · exact ht.2.2 (hf z hz) (hh z hz)
    · exact ht.2.1 (hg z hz) (hh z hz)

/-- The represented edge is the postcomposition action of a fixed-source
enriched Hom in the opposite presentation, hence the original
precomposition action in the source. -/
theorem representedEdge_enrichedAction {C : SSet.{u}} (z : C _⦋0⦌)
    (f : (Δ[1] : SSet.{u}) ⟶ C) :
    representedEdge z f =
      (uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ SSet.uliftFunctor.{u + 1, u}.map (edgeOp f) ≫
        SSet.uliftFunctor.{u + 1, u}.map (topologicalCoherentRealizationAdjunction.unit.app C.op) ≫
        liftedSimplicialNerveMap (printedYonedaEvaluationLabel (SSet.opObjEquiv.symm z)) := by
  unfold representedEdge representedBy
  exact congrArg ((uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ SSet.uliftFunctor.{u + 1, u}.map (edgeOp f) ≫ ·)
    (printedYonedaEmbedding_evaluation (SSet.opObjEquiv.symm z))

/-- An equivalence detected by all original representables is an equivalence
of the original quasicategory. -/
theorem isEquivalenceEdge_of_isLocalEquivalence_empty {C : SSet.{u}} [C.Quasicategory]
    {f : (Δ[1] : SSet.{u}) ⟶ C} (hf : IsLocalEquivalence ∅ f) : IsEquivalenceEdge f := by
  let : C.op.Quasicategory := quasicategory_op
  let : (Lift.obj C.op).Quasicategory := (quasicategory_ulift_iff C.op).2 inferInstance
  let e := uliftStdMapEquiv.{u, u + 1} ⦋1⦌ C.op (edgeOp f)
  have hE : IsEquivalenceEdge (e ≫ printedYonedaEmbedding C.op) := by
    apply (isEquivalenceEdge_iff_evalVertex _).2
    intro x
    let y : C.op _⦋0⦌ := SSet.opObjEquiv x.down
    let z : C _⦋0⦌ := SSet.opObjEquiv y
    have hy : SSet.opObjEquiv.symm z = y := Equiv.symm_apply_apply _ _
    have hx : x = printedYonedaEvaluationVertex (SSet.opObjEquiv.symm z) := by
      rw [hy]
      exact ULift.ext (Equiv.symm_apply_apply _ _).symm
    rw [hx]
    change IsEquivalenceEdge (representedEdge z f)
    exact hf z (fun g hg ↦ (Set.notMem_empty g hg).elim)
  have he : IsEquivalenceEdge e := by
    obtain ⟨ff⟩ := (printedYonedaEmbedding_isFullyFaithful (A := C.op)).ordinary
    let a := SSet.Edge.mk' (SSet.yonedaEquiv e)
    let b := SSet.Edge.mk' (SSet.yonedaEquiv (e ≫ printedYonedaEmbedding C.op))
    have hb : (a.map (printedYonedaEmbedding C.op)).edge = b.edge := by
      change (printedYonedaEmbedding C.op).app (op ⦋1⦌) (SSet.yonedaEquiv e) =
        SSet.yonedaEquiv (e ≫ printedYonedaEmbedding C.op)
      rw [SSet.yonedaEquiv_comp]
    have hmap : IsIso ((SSet.mapHomotopyCategory (printedYonedaEmbedding C.op)).map
        (SSet.HomotopyCategory.homMk a)) :=
      isIso_homMk_of_edge_eq b (a.map _) hb.symm hE
    let : (SSet.mapHomotopyCategory (printedYonedaEmbedding C.op)).ReflectsIsomorphisms :=
      ff.reflectsIsomorphisms
    let : IsIso ((SSet.mapHomotopyCategory (printedYonedaEmbedding C.op)).map
        (SSet.HomotopyCategory.homMk a)) := hmap
    exact isIso_of_reflects_iso _ (SSet.mapHomotopyCategory (printedYonedaEmbedding C.op))
  exact isEquivalenceEdge_op_iff.1 (isEquivalenceEdge_of_ulift _ he)

end LocalEquivalences

end

end HigherToposTheory
