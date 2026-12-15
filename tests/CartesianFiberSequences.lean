import HigherToposTheory
import LeanFormalizations.Quasicategories.Isofibrations
import LeanFormalizations.Quasicategories.CoherentCylinder
import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
import LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite
import LeanFormalizations.Quasicategories.CartesianTriangleCounterexample

/-! HTT Definition 2.4.1.11 and Proposition 2.4.4.2 on concrete witnesses, through the public
import. The shared modules providing the walking coherent isomorphism `J` are not imported by
the Book root. Build them first with `lake build LeanFormalizations.Quasicategories.Isofibrations
LeanFormalizations.Quasicategories.CoherentCylinder
LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite
LeanFormalizations.Quasicategories.CartesianTriangleCounterexample`, then run
`lake env lean -DwarningAsError=true tests/CartesianFiberSequences.lean`.

A locally Cartesian edge that is not Cartesian is exhibited below: every edge of a
monomorphic inner fibration is locally Cartesian, and the shared triangle counterexample has a
non-Cartesian edge. Its base is not a quasicategory, so Proposition 2.4.4.2 is not tested at
a locally Cartesian edge that is not Cartesian over a quasicategory base. -/

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty Opposite HigherToposTheory SSet
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse kanComplex_standardPoint)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace CartesianFiberSequencesTests

noncomputable section

local instance : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint

local instance : coherentIso.{u}.KanComplex :=
  (isFibrant_iff _).2 ((SSet.modelCategoryQuillen.fibration_iff _).2
    (antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ coherentIso.rlp_terminal_from))

local instance : Quasicategory (Δ[1] : SSet.{u}) := by
  let e := stdSimplex.isoNerve.{u} 1
  constructor
  intro n i f hi hn
  obtain ⟨g, hg⟩ := Quasicategory.hornFilling hi hn (f ≫ e.hom)
  exact ⟨g ≫ e.inv, by rw [← Category.assoc, ← hg]; simp⟩

private abbrev toPoint (X : SSet.{u}) : X ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from X

local instance (X : SSet.{u}) [X.Quasicategory] : InnerFibration (toPoint X) :=
  (quasicategory_iff_of_isTerminal _ stdSimplex.isTerminalObj₀).1 inferInstance

local instance : InnerFibration (𝟙 (Δ[1] : SSet.{u})) := ⟨innerFibrations.of_isIso _⟩

private theorem stdSimplex_zero_vertex_eq (a b : (Δ[0] : SSet.{u}) _⦋0⦌) : a = b :=
  stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)

/-! ### The identity of `Δ¹` over itself

The edge `e = 𝟙 Δ¹ : 0 ⟶ 1` is Cartesian over the isomorphism `p = 𝟙 Δ¹`, so it is locally
Cartesian. Here `X = 0`, `X' = 0` and `Y = 1`. -/

private abbrev v₀ : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
private abbrev v₁ : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1

private theorem idCartesian : IsCartesianEdge (𝟙 (Δ[1] : SSet.{u})) (𝟙 (Δ[1] : SSet.{u})) :=
  isCartesianEdge_of_isIso _ _

-- Definition 2.4.1.11: the edge is locally Cartesian.
example : IsLocallyPCartesianEdge (𝟙 (Δ[1] : SSet.{u})) (𝟙 (Δ[1] : SSet.{u})) :=
  idCartesian.isLocallyCartesianEdge

-- The Cartesian case of the analysis: both restriction maps out of `F` are trivial.
example : trivialKanFibrations
    (cartesianFiberSequenceFst (𝟙 (Δ[1] : SSet.{u})) (𝟙 _) (x := v₀) (y := v₁) rfl rfl) :=
  trivialKanFibrations_cartesianFiberSequenceFst _ _ _ _ idCartesian

example : trivialKanFibrations
    (cartesianFiberSequenceSnd (𝟙 (Δ[1] : SSet.{u})) (𝟙 _) (x := v₀) rfl) :=
  trivialKanFibrations_cartesianFiberSequenceSnd _ _ _

-- Proposition 2.4.4.2 after the base change, in its three forms.
example : trivialKanFibrations
    (locallyCartesianFiberSequenceFst (𝟙 (Δ[1] : SSet.{u})) (𝟙 _) (x := v₀) (y := v₁) rfl rfl) :=
  trivialKanFibrations_locallyCartesianFiberSequenceFst _ _ _ _ idCartesian.isLocallyCartesianEdge

example : ∃ g : rightMappingSpaceMapFiber (𝟙 (Δ[1] : SSet.{u})) v₀ v₁
      (cartesianFiberSequenceBaseVertex _ (𝟙 _) (x := v₀) (y := v₁) rfl rfl) ⟶
      cartesianFiberSequenceFiber (𝟙 (Δ[1] : SSet.{u})) (𝟙 _) (x := v₀) rfl,
    HasSimplicialHomotopyInverse g :=
  exists_hasSimplicialHomotopyInverse_of_isLocallyPCartesianEdge _ _ _ _
    idCartesian.isLocallyCartesianEdge

example : ∃ ι : cartesianFiberSequenceFiber (𝟙 (Δ[1] : SSet.{u})) (𝟙 _) (x := v₀) rfl ⟶
      rightMappingSpace v₀ v₁,
    IsHomotopyCartesian ι (toPoint _) (rightMappingSpaceMap (𝟙 (Δ[1] : SSet.{u})) v₀ v₁)
      (SSet.const (cartesianFiberSequenceBaseVertex _ (𝟙 _) (x := v₀) (y := v₁) rfl rfl) :
        (Δ[0] : SSet.{u}) ⟶ _) :=
  exists_isHomotopyCartesian_of_isLocallyPCartesianEdge _ _ _ _
    idCartesian.isLocallyCartesianEdge

/-! ### An invertible edge over the point

The forward edge `x₀ ⟶ x₁` of the walking coherent isomorphism `J` is invertible, hence
Cartesian over the point. Here `X' = x₀` and `Y = x₁`, and `X` is any vertex of `J`: every
vertex lies in the fiber over the point, not only the source `x₀` of the edge. -/

private abbrev forward : (Δ[1] : SSet.{u}) ⟶ coherentIso.{u} :=
  yonedaEquiv.symm coherentIso.hom.edge

private theorem forwardCartesian : IsCartesianEdge (toPoint coherentIso.{u}) forward :=
  (isCartesianEdge_iff_isIso_homMk_of_isTerminal _ stdSimplex.isTerminalObj₀ _).2
    ((isIso_homMk_iff_nonempty_invStruct _).2 ⟨coherentIso.invStructHom⟩)

private theorem forwardSource (x : coherentIso.{u} _⦋0⦌) :
    (forward ≫ toPoint coherentIso.{u}).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      (toPoint coherentIso.{u}).app (op ⦋0⦌) x :=
  stdSimplex_zero_vertex_eq _ _

example (x : coherentIso.{u} _⦋0⦌) : trivialKanFibrations
    (cartesianFiberSequenceFst (toPoint coherentIso.{u}) forward (forwardSource x) rfl) :=
  trivialKanFibrations_cartesianFiberSequenceFst _ _ _ _ forwardCartesian

example (x : coherentIso.{u} _⦋0⦌) :
    ∃ (F : SSet.{u}) (_ : F.KanComplex)
      (a : F ⟶ rightMappingSpaceMapFiber (toPoint coherentIso.{u}) x
        (forward.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))
        (cartesianFiberSequenceBaseVertex _ forward (forwardSource x) rfl))
      (b : F ⟶ cartesianFiberSequenceFiber (toPoint coherentIso.{u}) forward (forwardSource x)),
      trivialKanFibrations a ∧ trivialKanFibrations b :=
  exists_trivialKanFibrations_of_isLocallyPCartesianEdge _ _ _ _
    forwardCartesian.isLocallyCartesianEdge

example (x : coherentIso.{u} _⦋0⦌) :
    ∃ ι : cartesianFiberSequenceFiber (toPoint coherentIso.{u}) forward (forwardSource x) ⟶
      rightMappingSpace x (forward.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)),
    IsHomotopyCartesian ι (toPoint _) (rightMappingSpaceMap (toPoint coherentIso.{u}) _ _)
      (SSet.const (cartesianFiberSequenceBaseVertex _ forward (forwardSource x) rfl) :
        (Δ[0] : SSet.{u}) ⟶ _) :=
  exists_isHomotopyCartesian_of_isLocallyPCartesianEdge _ _ _ _
    forwardCartesian.isLocallyCartesianEdge

-- Remark 2.4.1.12 along the pullback of `J ⟶ Δ⁰` along itself: the image of the lifted
-- edge in `J` is again locally Cartesian.
example : IsLocallyCartesianEdge (pullback.snd (toPoint coherentIso.{u}) (toPoint coherentIso.{u}))
    (pullback.lift forward forward (stdSimplex.isTerminalObj₀.hom_ext _ _)) := by
  rw [isLocallyCartesianEdge_iff_of_isPullback
    (IsPullback.of_hasPullback (toPoint coherentIso.{u}) (toPoint coherentIso.{u})),
    pullback.lift_fst]
  exact forwardCartesian.isLocallyCartesianEdge

-- Every edge of a monomorphism is locally Cartesian: the base change to `Δ[1]` is an
-- isomorphism.
theorem isLocallyCartesianEdge_of_mono {X S : SSet.{u}} (p : X ⟶ S) [Mono p]
    (e : (Δ[1] : SSet.{u}) ⟶ X) : IsLocallyCartesianEdge p e := by
  have : IsIso (pullback.snd p (e ≫ p)) := by
    refine ⟨pullback.lift e (𝟙 _) (by simp), ?_, by simp⟩
    apply pullback.hom_ext
    · apply (cancel_mono p).1
      simp [pullback.condition]
    · simp
  exact isCartesianEdge_of_isIso _ _

-- Definition 2.4.1.11 is weaker than Definition 2.4.1.1: a locally Cartesian edge of an inner
-- fibration that is not Cartesian.
example : ∃ (A B : SSet.{0}) (p : A ⟶ B) (_ : InnerFibration p) (e : (Δ[1] : SSet.{0}) ⟶ A),
    IsLocallyPCartesianEdge p e ∧ ¬ IsPCartesianEdge p e := by
  obtain ⟨A, B, p, s, hm, hi, -, -, hn⟩ :=
    LeanFormalizations.Quasicategories.exists_innerFibration_cartesian_triangle_cancellation_counterexample
  have : InnerFibration p := ⟨hi⟩
  refine ⟨A, B, p, this, stdSimplex.δ (2 : Fin 3) ≫ s, isLocallyCartesianEdge_of_mono p _, ?_⟩
  intro h
  exact hn ((isCartesianEdge_iff_shared p _).1 h)

#print axioms isLocallyCartesianEdge_iff_of_isPullback
#print axioms trivialKanFibrations_simplicialOvercategoryRelativeComparison_of_leftAnodyne
#print axioms trivialKanFibrations_cartesianFiberSequenceFst
#print axioms trivialKanFibrations_cartesianFiberSequenceSnd
#print axioms exists_trivialKanFibrations_of_isLocallyPCartesianEdge
#print axioms exists_hasSimplicialHomotopyInverse_of_isLocallyPCartesianEdge
#print axioms isHomotopyCartesian_locallyCartesianFiberSequence

end

end CartesianFiberSequencesTests
