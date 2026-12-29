module

public import HigherToposTheory.Chapter2.LocallyCartesianFibrations
public import HigherToposTheory.Chapter4.InitialObjectDuality
import HigherToposTheory.Chapter2.CartesianMappingFibers
import LeanFormalizations.Quasicategories.RightExactInitialVertices
import LeanFormalizations.Quasicategories.RightMappingSpaceEdgeBaseChange

/-!
# Initial vertices in a Cartesian fibration

[HTT Lemma 2.4.4.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=151),
April 2017 edition, printed p. 133. A vertex over an initial base vertex is
initial if it is initial in its strict fiber. We use the strict mapping-space
fibers of Proposition 2.4.4.2 and the comparison between H-initiality and
strong initiality.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open LeanFormalizations
open scoped Simplicial

universe u

namespace HigherToposTheory

private theorem rlp_terminal_from_rightMappingSpace_of_isInitial {C : SSet.{u}}
    {x : C _⦋0⦌} (hx : Quasicategories.IsInitial C x) (y : C _⦋0⦌) :
    (monomorphisms SSet.{u}).rlp (terminal.from (rightMappingSpace x y)) := by
  let e := rightMappingSpaceIso x y
  rw [show terminal.from (rightMappingSpace x y) = e.hom ≫ terminal.from _ from
    terminalIsTerminal.hom_ext _ _]
  refine (monomorphisms SSet.{u}).rlp.comp_mem _ _ (MorphismProperty.of_isIso _ _) ?_
  rw [SSet.rlp_monomorphisms]
  exact Quasicategories.rightMappingSpace_terminal_rlp_of_isInitial x y hx

private theorem rlp_terminal_from_of_trivialKanSpan {A B F : SSet.{u}}
    {a : F ⟶ A} {b : F ⟶ B} (ha : trivialKanFibrations a) (hb : trivialKanFibrations b)
    (hB : (monomorphisms SSet.{u}).rlp (terminal.from B)) :
    (monomorphisms SSet.{u}).rlp (terminal.from A) := by
  obtain ⟨s, hs⟩ := exists_section_of_trivialKanFibrations ha
  have hb' : (monomorphisms SSet.{u}).rlp b := by
    rw [SSet.rlp_monomorphisms]
    exact hb
  have hF : (monomorphisms SSet.{u}).rlp (terminal.from F) := by
    rw [show terminal.from F = b ≫ terminal.from B from terminalIsTerminal.hom_ext _ _]
    exact (monomorphisms SSet.{u}).rlp.comp_mem _ _ hb' hB
  intro U V j hj
  let : HasLiftingProperty j (terminal.from F) := hF j hj
  refine ⟨fun {f g} _ ↦ ?_⟩
  let sq : CommSq (f ≫ s) j (terminal.from F) g := ⟨terminalIsTerminal.hom_ext _ _⟩
  exact CommSq.HasLift.mk' ⟨sq.lift ≫ a,
    by rw [← Category.assoc, sq.fac_left, Category.assoc, hs, Category.comp_id],
    terminalIsTerminal.hom_ext _ _⟩

/-- Every vertex of the Book right mapping space is represented by a map from
the standard edge with the specified endpoints. -/
private theorem exists_rightMappingSpaceEdgeVertex {D : SSet.{u}} (x y : D _⦋0⦌)
    (v : (rightMappingSpace x y) _⦋0⦌) :
    ∃ (e : (Δ[1] : SSet.{u}) ⟶ D)
      (hx : e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x)
      (hy : e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = y),
      rightMappingSpaceEdgeVertex e hx hy = v := by
  let iso := rightMappingSpaceIso x y
  let toEdge := Quasicategories.rightMappingSpaceVertexEquiv x y
  let edge := toEdge (iso.hom.app _ v)
  let e := SSet.yonedaEquiv.symm edge.edge
  have hEdge : SSet.yonedaEquiv e = edge.edge := Equiv.apply_symm_apply _ _
  have hx : e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x := by
    have h : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e) = x := by
      rw [stdSimplex.yonedaEquiv_δ_comp, hEdge]
      exact edge.src_eq
    rwa [stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_const] at h
  have hy : e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = y := by
    have h : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ e) = y := by
      rw [stdSimplex.yonedaEquiv_δ_comp, hEdge]
      exact edge.tgt_eq
    rwa [stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_const] at h
  refine ⟨e, hx, hy, ?_⟩
  have hPoint : Quasicategories.rightMappingSpaceEdgePoint e hx hy = iso.hom.app _ v := by
    apply toEdge.injective
    apply SSet.Edge.ext
    exact (Quasicategories.rightMappingSpaceEdgePoint_edge e hx hy).trans
      (Equiv.apply_symm_apply _ _)
  change iso.inv.app _ (Quasicategories.rightMappingSpaceEdgePoint e hx hy) = v
  rw [hPoint, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, iso.hom_inv_id]
  rfl

private theorem rlp_terminal_from_rightMappingSpaceMapFiber {C D : SSet.{u}} [D.Quasicategory]
    {p : C ⟶ D} (hp : IsCartesianFibration p) (x y : C _⦋0⦌)
    (hx : Quasicategories.IsInitial
      (pullback p (SSet.const (p.app (op ⦋0⦌) x) : (Δ[0] : SSet.{u}) ⟶ D))
      (strictFiberVertex p x rfl))
    (v : (rightMappingSpace (p.app (op ⦋0⦌) x) (p.app (op ⦋0⦌) y)) _⦋0⦌) :
    (monomorphisms SSet.{u}).rlp (terminal.from (rightMappingSpaceMapFiber p x y v)) := by
  let := hp.innerFibration
  obtain ⟨g, hg₀, hg₁, hgv⟩ := exists_rightMappingSpaceEdgeVertex _ _ v
  obtain ⟨e, he₁, heP, he⟩ := hp.2 g (SSet.const y) (by
    rw [SSet.const_comp, stdSimplex_δ_zero_comp_eq_const g hg₁])
  have hx₀ : (e ≫ p).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = p.app _ x :=
    heP.symm ▸ hg₀
  have hy₁ : e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = y := by
    simpa only [stdSimplex.δ_zero_eq_const, SSet.const_comp, yonedaEquiv_const] using
      congrArg SSet.yonedaEquiv he₁
  have hv : cartesianFiberSequenceBaseVertex p e hx₀ hy₁ = v := by
    unfold cartesianFiberSequenceBaseVertex
    exact heP.symm ▸ hgv
  obtain ⟨_, _, a, b, ha, hb⟩ :=
    exists_trivialKanFibrations_of_isLocallyPCartesianEdge p e hx₀ hy₁ he.isLocallyCartesianEdge
  rw [← hv]
  exact rlp_terminal_from_of_trivialKanSpan ha hb (rlp_terminal_from_rightMappingSpace_of_isInitial hx _)

/-- HTT Lemma 2.4.4.7 in terms of strong initiality. -/
theorem IsCartesianFibration.isInitial_of_isInitial_strictFiber {C D : SSet.{u}}
    [D.Quasicategory] {p : C ⟶ D} (hp : IsCartesianFibration p) (x : C _⦋0⦌)
    (hbase : Quasicategories.IsInitial D (p.app (op ⦋0⦌) x))
    (hfiber : Quasicategories.IsInitial
      (pullback p (SSet.const (p.app (op ⦋0⦌) x) : (Δ[0] : SSet.{u}) ⟶ D))
      (strictFiberVertex p x rfl)) : Quasicategories.IsInitial C x := by
  let := hp.innerFibration
  let := SSet.quasicategory_of_innerFibration p
  apply (Quasicategories.isInitial_iff_rlp_monomorphisms_rightMappingSpace x).2
  intro y
  have h : trivialKanFibrations (rightMappingSpaceMap p x y) := by
    refine trivialKanFibrations_of_isRightFibration_of_contractibleFibers _
      (isRightFibration_rightMappingSpaceMap p x y) fun t ↦ ?_
    let v := SSet.yonedaEquiv t
    rw [show t = SSet.const v from (Equiv.symm_apply_apply SSet.yonedaEquiv t).symm.trans
      (yonedaEquiv_symm_zero v)]
    let := kanComplex_rightMappingSpaceMapFiber p x y v
    apply (trivialKanFibrations_terminal_from_iff_hasSimplicialHomotopyInverse _).1
    rw [trivialKanFibrations_eq_rlp_monomorphisms]
    exact rlp_terminal_from_rightMappingSpaceMapFiber hp x y hfiber v
  let e := rightMappingSpaceIso x y
  rw [show terminal.from (Quasicategories.rightMappingSpace x y) =
    e.inv ≫ rightMappingSpaceMap p x y ≫ terminal.from _ from terminalIsTerminal.hom_ext _ _]
  have h' : (monomorphisms SSet.{u}).rlp (rightMappingSpaceMap p x y) := by
    rw [SSet.rlp_monomorphisms]
    exact h
  exact (monomorphisms SSet.{u}).rlp.comp_mem _ _ (MorphismProperty.of_isIso _ _)
    ((monomorphisms SSet.{u}).rlp.comp_mem _ _ h'
      (rlp_terminal_from_rightMappingSpace_of_isInitial hbase _))

/-- HTT Lemma 2.4.4.7 for the printed H-initiality predicate on actual
vertices of the base, strict fiber and total space. -/
theorem IsCartesianFibration.isHInitial_of_isHInitial_strictFiber {C D : SSet.{u}}
    [D.Quasicategory] {p : C ⟶ D} (hp : IsCartesianFibration p) (x : C _⦋0⦌)
    (hbase : SimplicialMap.IsHInitial (p.app (op ⦋0⦌) x))
    (hfiber : SimplicialMap.IsHInitial (strictFiberVertex p x rfl)) :
    SimplicialMap.IsHInitial x := by
  let := hp.innerFibration
  let : (Δ[0] : SSet.{u}).Quasicategory := inferInstance
  let := SSet.quasicategory_of_innerFibration
    (pullback.snd p (SSet.const (p.app (op ⦋0⦌) x) : (Δ[0] : SSet.{u}) ⟶ D))
  exact SimplicialMap.IsHInitial.of_isInitial (hp.isInitial_of_isInitial_strictFiber x
    ((SimplicialMap.isHInitial_iff_isInitial _).1 hbase)
    ((SimplicialMap.isHInitial_iff_isInitial _).1 hfiber))

end HigherToposTheory
