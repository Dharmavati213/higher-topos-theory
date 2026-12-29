module

public import HigherToposTheory.Chapter4.QuillenTheoremA
public import HigherToposTheory.Chapter5.Filtered
import HigherToposTheory.Chapter1.HomotopyGroupBasepointPaths
import HigherToposTheory.Chapter1.LabeledResolutionApproximation
import HigherToposTheory.Chapter1.RealizedBooleanCube
import HigherToposTheory.Chapter4.Idempotents

/-!
# Filtered ∞-categories are weakly contractible

HTT Lemma 5.3.1.20 (April 9, 2017, printed p. 388,
[PDF p. 406](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=406)).

Weak contractibility is the notion of HTT p. 19 (Book `IsWeaklyContractible`, see
HTT Theorem 4.1.3.1): the realization of the map to the point is a weak homotopy
equivalence of spaces (HTT Definition 1.1.3.4).
The argument follows the printed proof. Every based cube in the realization is
homotopic, relative to its boundary, to the realization of a simplicial map from a
finite cubical grid. Its image lies in a finite simplicial subset, whose inclusion
extends over the right cone. Cones are weakly contractible, so the cube is
null-homotopic. A path to a vertex moves an arbitrary basepoint there. The same
cone argument joins any two vertices, which settles the path components.

The printed proof reduces to homotopy groups by Whitehead's theorem. Here no
reduction is needed, since the Book definition of a weak homotopy equivalence is
already stated through path components and homotopy groups at every basepoint.

Only the cone extensions of finite diagrams are used. The general statement
`isWeaklyContractible_of_finite_factorization` applies to any simplicial set in
which the inclusion of each finite simplicial subset factors through a weakly
contractible simplicial set; no horn-filling condition is needed.

All topological inputs are existing Book results: the relative simplicial
approximation `RealizedGrid.exists_simplicialRepresentative`, injectivity of the
realization of a monomorphism `RealizedBooleanCube.injective_realization`, the
basepoint change `homotopyGroupEquivOfPath`, the comparison of components
`realizationComponentEquiv` and weak contractibility of right cones
`isWeaklyContractible_simplicialRightCone`, a Book lemma from the proof of HTT
Lemma 4.4.5.10 (the cone point inclusion is right anodyne).
-/

public section

open CategoryTheory Opposite SSet
open scoped Simplicial unitInterval Topology

universe u v

namespace HigherToposTheory

noncomputable section

private theorem subsingleton_realization_point : Subsingleton |(Δ[0] : SSet.{u})| :=
  (SimplexCategory.toTopHomeo ⦋0⦌).injective.subsingleton

private theorem pathConnectedSpace_realization_point :
    PathConnectedSpace |(Δ[0] : SSet.{u})| :=
  (SimplexCategory.toTopHomeo ⦋0⦌).symm.pathConnectedSpace

attribute [local instance] subsingleton_realization_point pathConnectedSpace_realization_point

private theorem subsingleton_homotopyGroup {Y : Type*} [TopologicalSpace Y] [Subsingleton Y]
    (y : Y) (n : ℕ) : Subsingleton (π_ (n + 1) Y y) :=
  ⟨fun a b ↦ Quotient.inductionOn₂ a b fun p q ↦ by
    rw [GenLoop.ext p q fun _ ↦ Subsingleton.elim _ _]⟩

/-- The union of two finite simplicial subsets is finite. -/
private theorem finite_sup {X : SSet.{u}} (A B : X.Subcomplex) [SSet.Finite A]
    [SSet.Finite B] : SSet.Finite (A ⊔ B : X.Subcomplex) := by
  rw [sup_eq_iSup, SSet.finite_iSup_iff]
  intro b
  cases b <;> assumption

/-- The empty simplicial subset is finite. -/
private theorem finite_bot (X : SSet.{u}) : SSet.Finite (⊥ : X.Subcomplex) :=
  SSet.finite_of_hasDimensionLT _ 0 fun _ h ↦ absurd h (Nat.not_lt_zero _)

/-- A weakly contractible simplicial set has at most one simplicial component. -/
private theorem IsWeaklyContractible.subsingleton_π₀ {W : SSet.{u}}
    (hW : IsWeaklyContractible W) : Subsingleton (π₀ W) := by
  have : Subsingleton (ZerothHomotopy |W|) := hW.1.injective.subsingleton
  exact (realizationComponentEquiv W).subsingleton

/-- A weakly contractible simplicial set has a simplicial component. -/
private theorem IsWeaklyContractible.nonempty_π₀ {W : SSet.{u}}
    (hW : IsWeaklyContractible W) : Nonempty (π₀ W) := by
  obtain ⟨c, -⟩ := hW.1.2 (Classical.arbitrary (ZerothHomotopy |(Δ[0] : SSet.{u})|))
  exact ⟨(realizationComponentEquiv W).symm c⟩

/-- A weakly contractible simplicial set has a vertex. -/
theorem IsWeaklyContractible.nonempty {W : SSet.{u}} (hW : IsWeaklyContractible W) :
    Nonempty (W _⦋0⦌) := by
  obtain ⟨c⟩ := hW.nonempty_π₀
  obtain ⟨w, -⟩ := π₀.mk_surjective c
  exact ⟨w⟩

section Factorization

variable {X : SSet.{u}}
  (h : ∀ A : X.Subcomplex, SSet.Finite A → ∃ (W : SSet.{u}) (i : (A : SSet.{u}) ⟶ W)
    (g : W ⟶ X), IsWeaklyContractible W ∧ i ≫ g = A.ι)
include h

private theorem nonempty_vertices_of_factorization : Nonempty (X _⦋0⦌) := by
  obtain ⟨W, -, g, hW, -⟩ := h ⊥ (finite_bot X)
  obtain ⟨w⟩ := hW.nonempty
  exact ⟨g.app _ w⟩

private theorem subsingleton_π₀_of_factorization : Subsingleton (π₀ X) := by
  refine ⟨fun a b ↦ ?_⟩
  induction a using π₀.rec with | mk x => ?_
  induction b using π₀.rec with | mk y => ?_
  let A : X.Subcomplex := Subcomplex.ofSimplex x ⊔ Subcomplex.ofSimplex y
  obtain ⟨W, i, g, hW, hig⟩ := h A (finite_sup _ _)
  have := hW.subsingleton_π₀
  let x' : (A : SSet.{u}) _⦋0⦌ := ⟨x, Or.inl (Subcomplex.mem_ofSimplex_obj x)⟩
  let y' : (A : SSet.{u}) _⦋0⦌ := ⟨y, Or.inr (Subcomplex.mem_ofSimplex_obj y)⟩
  have e := congrArg (mapπ₀ g) (Subsingleton.elim (π₀.mk (i.app _ x')) (π₀.mk (i.app _ y')))
  rw [mapπ₀_mk, mapπ₀_mk, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    ← NatTrans.comp_app, hig] at e
  exact e

private theorem pathConnectedSpace_of_factorization : PathConnectedSpace |X| := by
  have := subsingleton_π₀_of_factorization h
  obtain ⟨v⟩ := nonempty_vertices_of_factorization h
  rw [pathConnectedSpace_iff_zerothHomotopy]
  exact ⟨⟨realizationComponentEquiv X (π₀.mk v)⟩, (realizationComponentEquiv X).symm.subsingleton⟩

/-- The printed argument at a vertex: a based cube factors, up to homotopy relative to the
boundary, through the realization of a weakly contractible simplicial set. -/
private theorem subsingleton_homotopyGroup_vertex_of_factorization (v : X _⦋0⦌) (n : ℕ) :
    Subsingleton (π_ (n + 1) |X| (realizedVertex v)) := by
  suffices hq : ∀ q : GenLoop (Fin (n + 1)) |X| (realizedVertex v),
      GenLoop.Homotopic q GenLoop.const by
    refine ⟨fun a b ↦ Quotient.inductionOn₂ a b fun p q ↦ Quotient.sound ?_⟩
    exact (hq p).trans (hq q).symm
  intro q
  obtain ⟨m, a, r, hr, hqr⟩ := RealizedGrid.exists_simplicialRepresentative v (n + 1) q
  let e := RealizedGrid.cubicalHomeomorph.{u} m (n + 1)
  let A : X.Subcomplex := Subcomplex.range a ⊔ Subcomplex.ofSimplex v
  obtain ⟨W, i, g, hW, hig⟩ := h A (finite_sup _ _)
  let b : RealizedGrid.cubicalGrid.{u} m (n + 1) ⟶ A := Subcomplex.lift a le_sup_left
  let v' : (A : SSet.{u}) _⦋0⦌ := ⟨v, Or.inr (Subcomplex.mem_ofSimplex_obj v)⟩
  have hb (z : I^(Fin (n + 1))) : toTop.map (b ≫ A.ι) (e.symm z) = r z := by
    rw [Subcomplex.lift_ι, hr, Homeomorph.apply_symm_apply]
  have hbd (z : I^(Fin (n + 1))) (hz : z ∈ Cube.boundary (Fin (n + 1))) :
      toTop.map b (e.symm z) = realizedVertex v' := by
    apply RealizedBooleanCube.injective_realization A.ι
    rw [← toTop.map_comp_apply, hb, GenLoop.boundary r z hz, realizedVertex_naturality]
    rfl
  let s : GenLoop (Fin (n + 1)) |W| (realizedVertex (i.app _ v')) :=
    ⟨(toTop.map (b ≫ i)).hom.comp ⟨e.symm, e.symm.continuous⟩, fun z hz ↦ by
      change toTop.map (b ≫ i) (e.symm z) = _
      rw [toTop.map_comp_apply, hbd z hz, realizedVertex_naturality]⟩
  have := subsingleton_homotopyGroup
    ((toTop.map (stdSimplex.isTerminalObj₀.from W)) (realizedVertex (i.app _ v'))) n
  have hs : GenLoop.Homotopic s GenLoop.const :=
    Quotient.exact ((hW.2 _ n).injective (Subsingleton.elim _ _))
  have hgs := hs.comp_continuousMap (toTop.map g).hom
  have h₁ : (toTop.map g).hom.comp s.val = r.val := by
    ext z
    change toTop.map g (toTop.map (b ≫ i) (e.symm z)) = r z
    rw [← toTop.map_comp_apply, Category.assoc, hig, hb]
  have h₂ : (toTop.map g).hom.comp
      (GenLoop.const : GenLoop (Fin (n + 1)) |W| (realizedVertex (i.app _ v'))).val =
      (GenLoop.const : GenLoop (Fin (n + 1)) |X| (realizedVertex v)).val := by
    ext z
    change toTop.map g (realizedVertex (i.app _ v')) = realizedVertex v
    rw [realizedVertex_naturality, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, hig]
    rfl
  rw [h₁, h₂] at hgs
  exact hqr.trans hgs

private theorem subsingleton_homotopyGroup_of_factorization (x : |X|) (n : ℕ) :
    Subsingleton (π_ (n + 1) |X| x) := by
  have := pathConnectedSpace_of_factorization h
  obtain ⟨v⟩ := nonempty_vertices_of_factorization h
  have := subsingleton_homotopyGroup_vertex_of_factorization h v n
  exact (homotopyGroupEquivOfPath (PathConnectedSpace.somePath x (realizedVertex v))).subsingleton

end Factorization

/-- A simplicial set `X` is weakly contractible if the inclusion of every finite simplicial
subset `A ⊆ X` factors through a weakly contractible simplicial set. This is the argument of
HTT Lemma 5.3.1.20 with the right cone `A▷` replaced by any weakly contractible factor. -/
theorem isWeaklyContractible_of_finite_factorization {X : SSet.{u}}
    (h : ∀ A : X.Subcomplex, SSet.Finite A → ∃ (W : SSet.{u}) (i : (A : SSet.{u}) ⟶ W)
      (g : W ⟶ X), IsWeaklyContractible W ∧ i ≫ g = A.ι) :
    IsWeaklyContractible X := by
  have := pathConnectedSpace_of_factorization h
  refine ⟨Function.bijective_of_subsingleton' _, fun x n ↦ ?_⟩
  have := subsingleton_homotopyGroup_of_factorization h x n
  have := subsingleton_homotopyGroup ((toTop.map (stdSimplex.isTerminalObj₀.from X)) x) n
  exact Function.bijective_of_subsingleton' _

/-- A simplicial set in which every finite diagram extends over its right cone is weakly
contractible. No horn-filling condition is assumed. -/
theorem isWeaklyContractible_of_extend_simplicialRightCone {X : SSet.{u}}
    (h : ∀ ⦃K : SSet.{u}⦄, K.Finite → ∀ f : K ⟶ X,
      ∃ g : simplicialRightCone K ⟶ X, simplicialRightConeDiagram.app K ≫ g = f) :
    IsWeaklyContractible X := by
  refine isWeaklyContractible_of_finite_factorization fun A hA ↦ ?_
  obtain ⟨g, hg⟩ := h hA A.ι
  exact ⟨_, _, g, isWeaklyContractible_simplicialRightCone A, hg⟩

/-- HTT Lemma 5.3.1.20. A filtered ∞-category is weakly contractible. -/
theorem IsFiltered.isWeaklyContractible {C : SSet.{u}} (hC : IsFiltered C) :
    IsWeaklyContractible C :=
  isWeaklyContractible_of_extend_simplicialRightCone ((isFiltered_iff C).1 hC).2

/-- A `κ`-filtered ∞-category is weakly contractible for every regular cardinal `κ`:
finite simplicial sets are `κ`-small. This is the form used in the printed proof of
HTT Proposition 5.3.1.22. -/
theorem IsKappaFiltered.isWeaklyContractible {C : SSet.{u}} {κ : Cardinal.{v}}
    (hC : IsKappaFiltered C κ) : IsWeaklyContractible C :=
  isWeaklyContractible_of_extend_simplicialRightCone fun K _ f ↦
    hC.2.2 (hasCardinalLT_of_finite K.N κ hC.2.1.aleph0_le) f

end

end HigherToposTheory
