/-
The comparison through the point in `isIso_of_contractible` and the proof of
`kanComplex_terminal` are adapted from `homotopyInverse_of_terminal_comparison` and the
private `kanComplex_terminal` in LeanFormalizations/Quasicategories/BasedKanMappingLoops.lean.
The prism lift that ends `hasLiftingProperty_boundary_of_fibration_of_trivial_vertexFibers`
is adapted from the private `rlp_monomorphisms_of_fibration_of_fiberwiseHomotopy`,
lines 229-265 of LeanFormalizations/Quasicategories/KanHomotopyInverse.lean.
Both files are at 8ee304188d38b22d3972836a7a7f75c9c4a04c41.
Copyright (c) 2026 The lean-formalizations contributors.
Used under Apache-2.0, see LICENSES/lean-formalizations-Apache-2.0.txt.
-/
module

public import HigherToposTheory.Chapter2.LeftFibrationTransport
public import HigherToposTheory.Chapter2.SimplicialFactorizations
import LeanFormalizations.CompleteSegalSpaces.OrdinalGroupoidHorns
import LeanFormalizations.Quasicategories.StandardSimplexCylinderCollapse
import all LeanFormalizations.Quasicategories.KanHomotopyInverse
import all LeanFormalizations.Quasicategories.PullbackRelativeDeformation

/-!
# Lemma 2.1.3.4 from the Kan criterion

[HTT Remark 2.1.3.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=86)
(April 9, 2017, printed p. 68, PDF p. 86), first sentence, derives Lemma 2.1.3.4
from Proposition 2.1.3.1. Over contractible fibers each transport compares two Kan
complexes equivalent to a point, so it is invertible up to homotopy. We formalize
this deduction as a second proof of Lemma 2.1.3.4. It does not use the direct proof
`trivialKanFibrations_of_isLeftFibration_of_contractibleFibers`.

Let `p : S ⟶ T` be a left fibration whose strict fibers `S_t` over all vertices
are contractible.

1. Every transport `f_! : S_t ⟶ S_{t'}` is a map between contractible Kan
   complexes. Both are isomorphic to the point in `H`, so `f_!` is an isomorphism
   in `H`.
2. By Proposition 2.1.3.1, `p` is a Kan fibration.
3. A Kan fibration with contractible fibers is a trivial Kan fibration. The
   source leaves this step implicit. It is Lemma 2.1.3.4 for Kan fibrations, which
   are left fibrations by `kanFibrations_eq_left_inf_right`. So the deduction
   reduces the one-sided case of Lemma 2.1.3.4 to the Kan case. We prove step 3 by
   the contraction to the initial vertex from the source proof of Lemma 2.1.3.4,
   with Kan lifts in place of its horn filling. Given a boundary square over a
   simplex `g : Δ[n] ⟶ T`, contract `Δ[n]` to its initial vertex. A Kan lift moves
   the boundary map into the fiber over that vertex. The fiber is contractible, so
   the moved map extends over `Δ[n]` there. A second Kan lift carries the
   extension back along the contraction.

Step 3 only lifts against anodyne extensions and uses the fiber over a single
vertex. It does not use the one-sided vertex-fiber criterion
`rlp_monomorphisms_of_leftFibrations_of_trivial_vertexFibers` behind the direct
proof.

The deduction uses Proposition 2.1.3.1 only through its statement.
`trivialKanFibrations_of_isLeftFibration_of_contractibleFibers_of_transportCriterion`
takes the implication (2) ⇒ (1) of Proposition 2.1.3.1 for `p` as a hypothesis.
`trivialKanFibrations_of_isLeftFibration_of_contractibleFibers_viaTransport`
supplies it from `fibration_iff_isIso_leftFibrationTransport_map_homMk`. In the
source, the proof of Proposition 2.1.3.1 appeals to Lemma 2.1.3.4. Likewise, the
Book's Proposition 2.1.3.1 comes from the shared
`fibration_iff_edgeTransport_homotopyInverse`, whose proof applies the
vertex-fiber criterion to the cotensor comparison of a left fibration. So the
second proof is independent of the direct proof only relative to Proposition
2.1.3.1, as in the remark.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MorphismProperty
open CartesianMonoidalCategory (fst lift)
open LeanFormalizations.Quasicategories LeanFormalizations.Quasicategories.KanHomotopyCategory
open SSet (Edge yonedaEquiv)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Maps between contractible Kan complexes -/

/-- The terminal simplicial set is a Kan complex. -/
private theorem kanComplex_terminal : (⊤_ SSet.{u}).KanComplex := by
  change Fibration (terminal.from (⊤_ SSet.{u}))
  rw [show terminal.from (⊤_ SSet.{u}) = 𝟙 _ from terminal.hom_ext _ _]
  infer_instance

/-- Any morphism of `H` between contractible Kan complexes is an isomorphism:
both objects are isomorphic to the point. -/
private theorem isIso_of_contractible {A B : KanHomotopyCategory.{u}} (f : A ⟶ B)
    (hA : HasSimplicialHomotopyInverse (terminal.from A.obj))
    (hB : HasSimplicialHomotopyInverse (terminal.from B.obj)) : IsIso f := by
  let P : KanHomotopyCategory.{u} := ⟨⊤_ SSet.{u}, kanComplex_terminal⟩
  obtain ⟨f, rfl⟩ := Quot.exists_rep f
  let tB := classOf (X := B) (Y := P) (terminal.from B.obj)
  have : IsIso tB := (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 hB
  have : IsIso (classOf (X := A) (Y := B) f ≫ tB) := by
    rw [← classOf_comp, show f ≫ terminal.from B.obj = terminal.from A.obj from
      terminal.hom_ext _ _]
    exact (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 hA
  exact IsIso.of_isIso_comp_right (classOf (X := A) (Y := B) f) tB

/-! ### Kan fibrations with contractible fibers -/

/-- A Kan fibration whose strict vertex fibers are trivial Kan fibrations over the
point lifts against every boundary inclusion. For a given square only the fiber
over the initial vertex of the base simplex is used. The base simplex contracts to
that vertex. A Kan lift moves the boundary map into the fiber, the trivial fiber
extends it over the simplex, and a lift against the initial prism carries the
extension back. -/
private theorem hasLiftingProperty_boundary_of_fibration_of_trivial_vertexFibers
    {X Y : SSet.{u}} (p : X ⟶ Y) [Fibration p]
    (hv : ∀ v : (Δ[0] : SSet.{u}) ⟶ Y,
      (monomorphisms SSet.{u}).rlp (terminal.from (pullback p v)))
    (n : ℕ) : HasLiftingProperty (SSet.boundary.{u} n).ι p := by
  have hp := (HomotopicalAlgebra.fibration_iff p).1 inferInstance
  refine ⟨fun {a g} sq ↦ ?_⟩
  let A : SSet.{u} := SSet.boundary.{u} n
  let i : A ⟶ Δ[n] := (SSet.boundary.{u} n).ι
  have : Mono i := inferInstanceAs (Mono (SSet.boundary.{u} n).ι)
  have hsq : a ≫ p = i ≫ g := sq.w
  let c : (Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[n] := standardSimplexCylinderCollapse.{u} n
  let v : (Δ[0] : SSet.{u}) ⟶ Δ[n] := SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)
  have hc₀ : SSet.ι₀ ≫ c = SSet.stdSimplex.isTerminalObj₀.from _ ≫ v := by
    rw [(standardSimplexCylinderCollapse_endpoints.{u} n).1, SSet.comp_const]
  have hc₁ : SSet.ι₁ ≫ c = 𝟙 _ := (standardSimplexCylinderCollapse_endpoints.{u} n).2
  -- Move the boundary map along the contraction, starting from its upper end.
  let sq₁ : CommSq (fst A (Δ[0] : SSet.{u}) ≫ a) (A ◁ SSet.stdSimplex.δ (0 : Fin 2)) p
      (i ▷ (Δ[1] : SSet.{u}) ≫ c ≫ g) := ⟨by
    simp only [whiskerLeft_δ_target, Category.assoc, SSet.ι₁_comp_assoc, reassoc_of% hc₁, hsq]⟩
  obtain ⟨fill₁⟩ := ((anodyneExtensions_terminalVertexStdSimplexOne.whiskerLeft A p hp).sq_hasLift
    sq₁).exists_lift
  let F : A ⊗ (Δ[1] : SSet.{u}) ⟶ X := fill₁.l
  have hF : F ≫ p = i ▷ (Δ[1] : SSet.{u}) ≫ c ≫ g := fill₁.fac_right
  have hF₁ : SSet.ι₁ ≫ F = a := by
    have h : fst A (Δ[0] : SSet.{u}) ≫ SSet.ι₁ ≫ F = fst A (Δ[0] : SSet.{u}) ≫ a := by
      rw [← Category.assoc, ← whiskerLeft_δ_target]
      exact fill₁.fac_left
    let e : A ⟶ A ⊗ (Δ[0] : SSet.{u}) := lift (𝟙 A) (SSet.stdSimplex.isTerminalObj₀.from A)
    have he : e ≫ fst A (Δ[0] : SSet.{u}) = 𝟙 A := CartesianMonoidalCategory.lift_fst _ _
    simpa only [← Category.assoc, he, Category.id_comp] using congrArg (e ≫ ·) h
  -- Its lower end lies in the fiber over the initial vertex.
  have hF₀ : (SSet.ι₀ ≫ F) ≫ p = SSet.stdSimplex.isTerminalObj₀.from A ≫ v ≫ g := by
    rw [Category.assoc, hF, SSet.ι₀_comp_assoc, reassoc_of% hc₀, ← Category.assoc i,
      SSet.stdSimplex.isTerminalObj₀.hom_ext (i ≫ _) (SSet.stdSimplex.isTerminalObj₀.from A)]
  let φ : A ⟶ pullback p (v ≫ g) :=
    pullback.lift (SSet.ι₀ ≫ F) (SSet.stdSimplex.isTerminalObj₀.from A) hF₀
  -- The fiber is a trivial Kan fibration over the point, so `φ` extends over `Δ[n]`.
  let sq₂ : CommSq φ i (terminal.from _) (terminal.from (Δ[n] : SSet.{u})) :=
    ⟨terminal.hom_ext _ _⟩
  obtain ⟨fill₂⟩ :=
    ((hv (v ≫ g) i (monomorphisms.infer_property i)).sq_hasLift sq₂).exists_lift
  let E : (Δ[n] : SSet.{u}) ⟶ X := fill₂.l ≫ pullback.fst p (v ≫ g)
  have hE₁ : i ≫ E = SSet.ι₀ ≫ F := by
    change i ≫ fill₂.l ≫ pullback.fst p (v ≫ g) = _
    rw [← Category.assoc, fill₂.fac_left]
    exact pullback.lift_fst _ _ _
  have hE₂ : E ≫ p = SSet.ι₀ ≫ c ≫ g := by
    change (fill₂.l ≫ pullback.fst p (v ≫ g)) ≫ p = _
    rw [Category.assoc, pullback.condition, reassoc_of% hc₀, ← Category.assoc fill₂.l,
      SSet.stdSimplex.isTerminalObj₀.hom_ext (fill₂.l ≫ _) (SSet.stdSimplex.isTerminalObj₀.from _)]
  -- Carry the extension back along the contraction by a lift against the initial prism.
  let j := SSet.stdSimplex.δ.{u} (1 : Fin 2)
  let pp := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i j
  let lower := fst (Δ[n] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ E
  have compat : i ▷ (Δ[0] : SSet.{u}) ≫ lower = A ◁ j ≫ F := by
    change i ▷ (Δ[0] : SSet.{u}) ≫ fst (Δ[n] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ E =
      A ◁ SSet.stdSimplex.δ (1 : Fin 2) ≫ F
    rw [whiskerLeft_δ_source, ← Category.assoc (i ▷ _),
      CartesianMonoidalCategory.whiskerRight_fst, Category.assoc, hE₁, Category.assoc]
  let a' := pp.isPushout.desc lower F compat
  let sq₃ : CommSq a' pp.ι p (c ≫ g) := ⟨by
    apply pp.isPushout.hom_ext
    · rw [← Category.assoc, pp.isPushout.inl_desc, ← Category.assoc pp.inl, pp.inl_ι]
      change (fst (Δ[n] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ E) ≫ p =
        (Δ[n] : SSet.{u}) ◁ SSet.stdSimplex.δ (1 : Fin 2) ≫ c ≫ g
      rw [whiskerLeft_δ_source, Category.assoc, hE₂, Category.assoc]
    · rw [← Category.assoc, pp.isPushout.inr_desc, ← Category.assoc pp.inr, pp.inr_ι, hF]
      rfl⟩
  obtain ⟨fill₃⟩ := ((SSet.anodyneExtensions_pushoutObjObjι pp
    LeanFormalizations.CompleteSegalSpaces.anodyneExtensions_initialVertexStdSimplexOne p
    hp).sq_hasLift sq₃).exists_lift
  refine CommSq.HasLift.mk' ⟨SSet.ι₁ ≫ fill₃.l, ?_, ?_⟩
  · have hRight : pp.inr ≫ pp.ι = i ▷ (Δ[1] : SSet.{u}) := pp.inr_ι
    have hDesc : pp.inr ≫ a' = F := pp.isPushout.inr_desc _ _ _
    change i ≫ SSet.ι₁ ≫ fill₃.l = a
    rw [← SSet.ι₁_comp_assoc, ← hRight, Category.assoc, fill₃.fac_left, hDesc, hF₁]
  · rw [Category.assoc, fill₃.fac_right, reassoc_of% hc₁]

/-- A Kan fibration whose strict fibers over all vertices are trivial Kan
fibrations over the point is a trivial Kan fibration. -/
private theorem trivialKanFibrations_of_fibration_of_trivial_vertexFibers
    {X Y : SSet.{u}} (p : X ⟶ Y) [Fibration p]
    (hv : ∀ v : (Δ[0] : SSet.{u}) ⟶ Y,
      (monomorphisms SSet.{u}).rlp (terminal.from (pullback p v))) :
    trivialKanFibrations p :=
  (trivialKanFibrations_iff p).2
    (hasLiftingProperty_boundary_of_fibration_of_trivial_vertexFibers p hv)

/-! ### HTT Remark 2.1.3.5, first sentence -/

/-- If the strict fibers of a left fibration over all vertices are contractible,
then transport along every edge is an isomorphism in `H`. Both fibers are
isomorphic to the point in `H`. -/
theorem isIso_leftFibrationTransport_map_homMk_of_contractibleFibers {X S : SSet.{u}}
    (p : X ⟶ S) (hp : IsLeftFibration p)
    (h : ∀ t : (Δ[0] : SSet.{u}) ⟶ S, HasSimplicialHomotopyInverse (terminal.from (pullback p t)))
    {x y : S _⦋0⦌} (e : Edge x y) :
    IsIso ((leftFibrationTransport p hp).map (homMk e)) :=
  isIso_of_contractible _ (h (yonedaEquiv.symm x)) (h (yonedaEquiv.symm y))

/-- The deduction in the first sentence of HTT Remark 2.1.3.5, with Proposition
2.1.3.1 as a hypothesis. Let `p` be a left fibration whose strict fibers over all
vertices are contractible Kan complexes, and suppose that `p` is a Kan fibration as
soon as every transport is an isomorphism in `H`, the implication (2) ⇒ (1) of
Proposition 2.1.3.1. Then `p` is a trivial Kan fibration. Every transport is an
isomorphism in `H`, so `p` is a Kan fibration, and a Kan fibration with
contractible fibers is a trivial Kan fibration. -/
theorem trivialKanFibrations_of_isLeftFibration_of_contractibleFibers_of_transportCriterion
    {S T : SSet.{u}} (p : S ⟶ T) (hp : IsLeftFibration p)
    (criterion : (∀ {x y : T _⦋0⦌} (e : Edge x y),
      IsIso ((leftFibrationTransport p hp).map (homMk e))) → Fibration p)
    (h : ∀ t : (Δ[0] : SSet.{u}) ⟶ T, HasSimplicialHomotopyInverse (terminal.from (pullback p t))) :
    trivialKanFibrations p := by
  have : Fibration p :=
    criterion (isIso_leftFibrationTransport_map_homMk_of_contractibleFibers p hp h)
  refine trivialKanFibrations_of_fibration_of_trivial_vertexFibers p fun t ↦ ?_
  have : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  have : (pullback p t).KanComplex :=
    kanComplex_pullback_of_leftFibrations p ((isLeftFibration_iff_leftFibrations p).1 hp) t
  obtain ⟨r, ⟨H⟩, ⟨K⟩⟩ := h t
  exact rlp_monomorphisms_of_fibration_of_homotopyInverse _ r H K

/-- HTT Lemma 2.1.3.4 deduced from Proposition 2.1.3.1, as in the first sentence
of HTT Remark 2.1.3.5. A left fibration whose strict fibers over all vertices are
contractible Kan complexes is a trivial Kan fibration. Every transport is an
isomorphism in `H`, so the left fibration is a Kan fibration by Proposition
2.1.3.1. A Kan fibration with contractible fibers is a trivial Kan fibration.

This proof does not use the direct proof
`trivialKanFibrations_of_isLeftFibration_of_contractibleFibers`, but it is independent
of it only relative to Proposition 2.1.3.1. Through the Book's Proposition 2.1.3.1 it
still reaches `rlp_monomorphisms_of_leftFibrations_of_trivial_vertexFibers`, the
shared form of Lemma 2.1.3.4. Likewise, in the source the proof of Proposition 2.1.3.1
cites Lemma 2.1.3.4. -/
theorem trivialKanFibrations_of_isLeftFibration_of_contractibleFibers_viaTransport
    {S T : SSet.{u}} (p : S ⟶ T) (hp : IsLeftFibration p)
    (h : ∀ t : (Δ[0] : SSet.{u}) ⟶ T, HasSimplicialHomotopyInverse (terminal.from (pullback p t))) :
    trivialKanFibrations p :=
  trivialKanFibrations_of_isLeftFibration_of_contractibleFibers_of_transportCriterion p hp
    (fibration_iff_isIso_leftFibrationTransport_map_homMk p hp).2 h

end

end HigherToposTheory
