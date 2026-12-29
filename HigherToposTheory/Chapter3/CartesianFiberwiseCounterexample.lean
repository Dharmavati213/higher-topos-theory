module

public import HigherToposTheory.Chapter2.LocallyCartesianConsequences
import HigherToposTheory.Chapter2.PosetNerveFibers
import Mathlib.Order.Prod.Lex.Hom

/-!
# A fiberwise isomorphism that fails to preserve Cartesian edges

The fiberwise condition in
[HTT Proposition 3.1.3.5, printed p. 156](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=174)
does not itself
supply a map of naturally marked objects. Consider the product order and the
lexicographic order on the same four pairs, each projected to the first
coordinate. The identity on pairs induces an isomorphism on every strict
fiber. It sends the Cartesian edge from `(0,0)` to `(1,0)` to an edge
which fails to be Cartesian, because `(0,1)` is now below `(1,0)` and
cannot factor through `(0,0)`.

[Kerodon Proposition 5.1.7.15](https://kerodon.net/tag/028B) includes
preservation of Cartesian edges explicitly.
-/

open CategoryTheory CategoryTheory.Limits SSet
open scoped Simplicial

namespace HigherToposTheory

namespace CartesianFiberwiseCounterexample

private abbrev I := Fin 2
private abbrev Grid := I × I
private abbrev Chain := I ×ₗ I

local instance : SmallCategory Grid := Preorder.smallCategory Grid

private abbrev p : Grid →o I := OrderHom.fst
private def q : Chain →o I :=
  ⟨fun x ↦ (ofLex x).1, fun _ _ h ↦ (Prod.Lex.le_iff.mp h).elim le_of_lt
    (fun h ↦ le_of_eq h.1)⟩

private abbrev r : Grid →o Chain := Prod.Lex.toLexOrderHom

private theorem p_fibered : p.monotone.functor.IsFibered := by
  apply isFibered_orderHom_of_exists_greatest
  intro b k hk
  exact ⟨(k, b.2), ⟨hk, le_rfl⟩, rfl, fun _ hx hbase ↦ ⟨hbase, hx.2⟩⟩

private theorem q_fibered : q.monotone.functor.IsFibered := by
  apply isFibered_orderHom_of_exists_greatest
  intro b k hk
  by_cases h : k = q b
  · exact ⟨b, le_rfl, h.symm, fun _ hx _ ↦ hx⟩
  · have hlt := lt_of_le_of_ne hk h
    refine ⟨toLex (k, 1), Prod.Lex.le_iff.mpr (Or.inl hlt), rfl, ?_⟩
    intro x _ hx
    rcases lt_or_eq_of_le hx with hx' | hx'
    · exact Prod.Lex.le_iff.mpr (Or.inl hx')
    · exact Prod.Lex.le_iff.mpr (Or.inr ⟨hx', Fin.le_last _⟩)

private def fiberIso (s : I) : OrderHomFiber p s ≃o OrderHomFiber q s where
  toFun x := ⟨r x.val, x.property⟩
  invFun x := ⟨ofLex x.val, x.property⟩
  left_inv x := Subtype.ext rfl
  right_inv x := Subtype.ext rfl
  map_rel_iff' := by
    intro x y
    have h : x.val.1 = y.val.1 := x.property.trans y.property.symm
    change toLex x.val ≤ toLex y.val ↔ x.val ≤ y.val
    rw [Prod.Lex.toLex_le_toLex, Prod.le_def, h]
    simp

private abbrev pn := nerveMap p.monotone.functor
private abbrev qn := nerveMap q.monotone.functor
private abbrev rn := nerveMap r.monotone.functor

private theorem square : rn ≫ qn = pn := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)

private theorem fiberMap_isIso (s : (Δ[0] : SSet.{0}) ⟶ nerve I) :
    IsIso (baseChangeMap square s) := by
  let b := (SSet.yonedaEquiv s).obj 0
  have hs : posetNerveVertex b = s := posetNerveVertex_yonedaEquiv_obj s
  rw [← hs]
  let ep := (posetNerveFiber_isPullback p b).isoPullback
  let eq := (posetNerveFiber_isPullback q b).isoPullback
  let i := fiberIso b
  let ei : nerve (OrderHomFiber p b) ≅ nerve (OrderHomFiber q b) :=
    nerveFunctor.mapIso (Cat.isoOfEquiv (C := Cat.of _) (D := Cat.of _) i.equivalence
      i.symm_apply_apply i.apply_symm_apply)
  have hm : ep.hom ≫ baseChangeMap square (posetNerveVertex b) = ei.hom ≫ eq.hom := by
    apply pullback.hom_ext
    · simp only [Category.assoc, baseChangeMap_fst, ep, eq, IsPullback.isoPullback_hom_fst_assoc,
        IsPullback.isoPullback_hom_fst]
      apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      intro x
      exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have he : baseChangeMap square (posetNerveVertex b) = ep.inv ≫ ei.hom ≫ eq.hom := by
    rw [← hm, Iso.inv_hom_id_assoc]
  rw [he]
  infer_instance

private abbrev start : Grid := (0, 0)
private abbrev finish : Grid := (1, 0)
private theorem start_le_finish : start ≤ finish := by decide

private def edge : (Δ[1] : SSet.{0}) ⟶ nerve Grid :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (homOfLE start_le_finish))

private theorem edge_yoneda :
    SSet.yonedaEquiv edge = ComposableArrows.mk₁ (homOfLE start_le_finish) :=
  Equiv.apply_symm_apply _ _

private theorem projectedEdge_distinct :
    stdSimplex.δ (1 : Fin 2) ≫ edge ≫ pn ≠ stdSimplex.δ (0 : Fin 2) ≫ edge ≫ pn := by
  intro h
  have hv := congrArg (fun v : (Δ[0] : SSet.{0}) ⟶ nerve I ↦ (SSet.yonedaEquiv v).obj 0) h
  change (0 : I) = 1 at hv
  exact (by decide : (0 : I) ≠ 1) hv

private theorem edge_cartesian : IsCartesianEdge pn edge := by
  apply (isCartesianEdge_nerveMap_iff_isStronglyCartesian_hom _ edge).2
  change p.monotone.functor.IsStronglyCartesian
    (p.monotone.functor.map (SSet.yonedaEquiv edge).hom) (SSet.yonedaEquiv edge).hom
  rw [edge_yoneda]
  exact (isStronglyCartesian_orderHom_iff p start_le_finish).2
    (fun _ hxb hxa ↦ ⟨hxa, hxb.2⟩)

private theorem image_not_cartesian : ¬ IsCartesianEdge qn (edge ≫ rn) := by
  intro h
  have h' := (isCartesianEdge_nerveMap_iff_isStronglyCartesian_hom _ _).1 h
  rw [SSet.yonedaEquiv_comp] at h'
  change q.monotone.functor.IsStronglyCartesian
    (q.monotone.functor.map (r.monotone.functor.map (SSet.yonedaEquiv edge).hom))
    (r.monotone.functor.map (SSet.yonedaEquiv edge).hom) at h'
  rw [edge_yoneda] at h'
  change q.monotone.functor.IsStronglyCartesian
    (q.monotone.functor.map (r.monotone.functor.map (homOfLE start_le_finish)))
    (r.monotone.functor.map (homOfLE start_le_finish)) at h'
  have he : r.monotone.functor.map (homOfLE start_le_finish) =
      homOfLE (r.monotone start_le_finish) := Subsingleton.elim _ _
  rw [he] at h'
  have hw := (isStronglyCartesian_orderHom_iff q (r.monotone start_le_finish)).1 h'
    (toLex ((0, 1) : Grid)) (by decide) (by decide)
  exact (by decide : ¬ toLex ((0, 1) : Grid) ≤ toLex start) hw

/-- A map between Cartesian fibrations can induce isomorphisms on all strict
vertex fibers and fail to preserve a Cartesian edge over a nondegenerate base edge. -/
public theorem exists_fiberwiseIso_not_preservesCartesian :
    ∃ (X Y S : SSet.{0}) (p : X ⟶ S) (q : Y ⟶ S) (r : X ⟶ Y) (w : r ≫ q = p),
      IsCartesianFibration p ∧ IsCartesianFibration q ∧
      (∀ s : (Δ[0] : SSet.{0}) ⟶ S, IsIso (baseChangeMap w s)) ∧
      ∃ e : (Δ[1] : SSet.{0}) ⟶ X,
        stdSimplex.δ (1 : Fin 2) ≫ e ≫ p ≠ stdSimplex.δ (0 : Fin 2) ≫ e ≫ p ∧
        IsCartesianEdge p e ∧ ¬ IsCartesianEdge q (e ≫ r) :=
  ⟨_, _, _, pn, qn, rn, square,
    (isCartesianFibration_nerveMap_iff_isFibered _).2 p_fibered,
    (isCartesianFibration_nerveMap_iff_isFibered _).2 q_fibered,
    fiberMap_isIso, edge, projectedEdge_distinct, edge_cartesian, image_not_cartesian⟩

end CartesianFiberwiseCounterexample

end HigherToposTheory
