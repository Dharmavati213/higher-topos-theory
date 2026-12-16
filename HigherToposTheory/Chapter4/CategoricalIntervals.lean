/-
The proof of `HigherToposTheory.rlp_terminal_from_rightMappingSpace_iff_of_categoricalEquivalences`
follows the reduction to a section and two trivial fibrations in the proof of
`SSet.categoricalEquivalences_map_under` in
LeanFormalizations/Quasicategories/CategoricalBrownFactorization.lean at
8ee304188d38b22d3972836a7a7f75c9c4a04c41.
Copyright (c) 2026 The lean-formalizations contributors.
Used under Apache-2.0, see LICENSES/lean-formalizations-Apache-2.0.txt.
-/
module

public import HigherToposTheory.Chapter2.RightMappingComparison
public import HigherToposTheory.Chapter4.CategoryOfSimplices
public import HigherToposTheory.Chapter4.QuillenTheoremA
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
import all HigherToposTheory.Chapter2.CategoricalEquivalenceComparison
import HigherToposTheory.Chapter1.CoherentPosetHom
import HigherToposTheory.Chapter1.RealizedLiftingTests
import HigherToposTheory.Chapter1.SimplicialNerve
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter2.OneSidedFibrationDuality
import HigherToposTheory.Chapter2.UndercategoryFibers
import HigherToposTheory.Chapter4.OrdinaryQuillenTheoremA
import LeanFormalizations.Quasicategories.CategoricalBrownFactorization
import LeanFormalizations.Quasicategories.CoherentInnerAnodyneHoms
import LeanFormalizations.Quasicategories.JoinInnerAnodyneExtensions
import LeanFormalizations.Quasicategories.QuasicategoryReplacement
import LeanFormalizations.Quasicategories.RightMappingSpaceStdSimplex
import LeanFormalizations.Quasicategories.SimplicialJoinUnit

/-!
# Categorical intervals

This module sets up the categorical intervals of Hebestreit, Heuts and Ruit, *A short proof of
the straightening theorem* (arXiv:2111.00069), Definition 6.10 and Lemma 6.11. It is unit U5b
of their route to HTT Proposition 2.2.4.1 and is not a statement of HTT. The definition is a
**non-source variant** of HHR Definition 6.10; the differences are listed below.

## The definition

HHR call a doubly pointed simplicial set `(X, 0, 1)` a categorical interval if the coherent
hom `C[X](0, 1)` and the right mapping space `Hom^R_{X_f}(0, 1)` are weakly contractible for
some (equivalently every) Joyal-fibrant replacement `X_f` of `X` under `∂Δ¹`. Here
`IsCategoricalInterval X a b` asks for:

1. *(the coherent hom)* the hom from `a` to `b` in the Book's coherent realization,
   `realizedHom coherentRealization coherentRealizationObjectsIso a b`, is weakly
   contractible (`IsWeaklyContractible`), as in HHR;
2. *(the right mapping spaces)* for every inner anodyne map `j : X ⟶ Y` into a
   quasicategory `Y`, the map `Hom^R_Y(j a, j b) ⟶ Δ[0]` (written `terminal.from`) of the
   Book's right mapping space `rightMappingSpace` has the right lifting property against all
   monomorphisms.

The definition differs from HHR's in three ways. The first two concern the right mapping
space condition; the third concerns the whole predicate. Granting the Joyal model structure,
which the Book does not have, none of them changes which simplicial sets are intervals. What
is proved here is the comparison for inner anodyne replacements in one direction:
`IsCategoricalInterval.mk_of_isWeaklyContractible` derives the predicate from HHR's condition
for a single inner anodyne map into a quasicategory.

* *Inner anodyne maps instead of Joyal fibrant replacements.* The Joyal model structure is not
  available in the Book. An inner anodyne map into a quasicategory is a Joyal fibrant
  replacement. By `IsCategoricalInterval.mk'`, the condition for one such map implies the
  condition for all of them, so quantifying over all of them agrees with asking for one.
* *Trivially fibrant instead of weakly contractible.* For a quasicategory `Y` the right
  mapping space is a Kan complex (`rightMappingSpace_kanComplex`, HTT Proposition 1.2.2.3).
  The Book shows that a weakly contractible Kan complex is trivially fibrant
  (`rlp_monomorphisms_of_simplicialGeometricWeakEquivalences`, applied to its map to `Δ[0]`),
  and `IsCategoricalInterval.mk_of_isWeaklyContractible` uses this step. The converse, that an
  interval satisfies HHR's weakly contractible condition, is not needed downstream and is not
  stated here. The trivially fibrant form is the one consumed downstream:
  `isWeaklyContractible_nerve_categoryOfSimplices_of_rlp` turns it into the weak
  contractibility of the category of simplices `I•/X_{a,b}` of HHR §6.2.
* *No doubly pointed category.* The two vertices are explicit arguments, so the predicate
  applies directly to the underlying simplicial set of a doubly pointed object.

## Invariance

`IsCategoricalInterval.iff_of_innerAnodyneExtensions`: along an inner anodyne map
`j : X ⟶ X'`, `X` is an interval at `a, b` exactly when `X'` is one at `j a, j b`. This
replaces HHR's appeal to Joyal equivalences in Lemma 6.11.

* The coherent hom changes by a Kan anodyne map, by the shared
  `CoherentWeight.anodyneExtensions_realizedInnerAnodyneHom`, hence by a weak homotopy
  equivalence.
* Forward, the right mapping space condition holds because inner anodyne maps compose.
  Backward, the map to the quasicategory replacement of `X'` is a witness for `X`, and
  `IsCategoricalInterval.mk'` compares any two witnesses. Two inner anodyne maps
  `X ⟶ W` and `X ⟶ Y` into quasicategories map to the quasicategory replacement of their
  pushout by inner anodyne maps, which are shared categorical equivalences of
  quasicategories. For such an equivalence the right mapping space of two vertices is
  trivially fibrant exactly when that of their images is
  (`rlp_terminal_from_rightMappingSpace_iff_of_categoricalEquivalences`). The shared Brown
  factorization writes it as a section of a trivial fibration followed by a trivial
  fibration. Trivial fibrations induce trivial fibrations of right mapping spaces
  (`rlp_monomorphisms_rightMappingSpaceMap`). Trivially fibrant objects are stable under
  retracts and under images of trivial fibrations, which have sections.

## Instances

* `isCategoricalInterval_stdSimplex`: `Δ[N]` at vertices `i ≤ j`, in particular at `0` and
  `N`. The coherent hom is the nerve of the poset of subsets of `[i, j]` containing `i` and
  `j`, a cube; the subset `{i, j}` is initial in it. The right mapping space is terminal
  (`isTerminal_rightMappingSpace_stdSimplex`).
* `IsCategoricalInterval.of_innerAnodyneExtensions_stdSimplex`: a simplicial set with an inner
  anodyne map to `Δ[N]` sending `a ↦ i` and `b ↦ j`, where `i ≤ j`. This is the interface
  for the necklaces of HHR Lemma 6.11, whose inclusion `Δ[n₀] ∨ ⋯ ∨ Δ[nₖ] ⟶ Δ[n₀ + ⋯ + nₖ]`
  is inner anodyne. That inclusion is not constructed here; `HigherToposTheory.Chapter4.Necklaces`
  constructs it and applies this interface (`isCategoricalInterval_necklaceShape`).
* `isCategoricalInterval_rightMappingWeight`: the interval `Iⁿ = (Δ[n] ⋆ Δ[0]) / Δ[n]`, the
  shared collapsed cone `rightMappingWeight.obj ⦋n⦌`, at its source and target. As in HHR
  Lemma 6.11, the edge `Δ[1] ⟶ Iⁿ` (`rightMappingWeightEdge`) is inner anodyne. The wedge
  `(Δ[0] ⋆ Δ[0]) ∪ Δ[n]` of the edge and `Δ[n]` at its last vertex includes into
  `Δ[n] ⋆ Δ[0]` by an inner anodyne map: this is the shared join-pushout lemma (HTT
  Lemma 2.1.2.3) for the right anodyne inclusion of the last vertex of `Δ[n]` and the
  inclusion of the empty simplicial set into `Δ[0]`. Collapsing `Δ[n]` turns this inclusion
  into the edge of `Iⁿ` by two pastings of pushout squares. The coherent hom of `Iⁿ` is then
  contractible by invariance from `Δ[1]`, not through the identification with `Qⁿ`.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet LeanFormalizations
open LeanFormalizations.Quasicategories.RightMappingComparison
  (realizedHom realizedHomMap homMap source target)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

variable {X Y : SSet.{u}}

/-! ### Right mapping spaces with prescribed endpoints -/

/-- Postcomposition on the Book's right mapping spaces, with prescribed images of both
vertices. It is `rightMappingSpaceMap` followed by the identification of the endpoints. -/
def rightMappingSpaceMapOfEq (f : X ⟶ Y) {x y : X _⦋0⦌} {x' y' : Y _⦋0⦌}
    (hx : f.app (op ⦋0⦌) x = x') (hy : f.app (op ⦋0⦌) y = y') :
    rightMappingSpace x y ⟶ rightMappingSpace x' y' :=
  rightMappingSpaceMap f x y ≫ eqToHom (by rw [hx, hy])

/-- With `rfl` proofs, the prescribed-endpoint map is `rightMappingSpaceMap`. -/
@[simp]
theorem rightMappingSpaceMapOfEq_rfl (f : X ⟶ Y) (x y : X _⦋0⦌) :
    rightMappingSpaceMapOfEq f (x := x) (y := y) rfl rfl = rightMappingSpaceMap f x y := by
  rw [rightMappingSpaceMapOfEq, eqToHom_refl, Category.comp_id]

/-- Probes of the prescribed-endpoint map are composites with the ambient map. -/
theorem rightMappingSpaceMapOfEq_homEquiv {T : SSet.{u}} (f : X ⟶ Y) {x y : X _⦋0⦌}
    {x' y' : Y _⦋0⦌} (hx : f.app (op ⦋0⦌) x = x') (hy : f.app (op ⦋0⦌) y = y')
    (g : T ⟶ rightMappingSpace x y) :
    (rightMappingSpaceHomEquiv T x' y' (g ≫ rightMappingSpaceMapOfEq f hx hy)).val =
      (rightMappingSpaceHomEquiv T x y g).val ≫ f := by
  subst hx hy
  rw [rightMappingSpaceMapOfEq_rfl]
  exact rightMappingSpaceMap_homEquiv f x y g

/-! ### Trivially fibrant simplicial sets -/

/-- A retract of a trivially fibrant simplicial set is trivially fibrant. -/
theorem rlp_terminal_from_of_retract {A B : SSet.{u}} (i : A ⟶ B) (r : B ⟶ A)
    (h : i ≫ r = 𝟙 A) (hB : (monomorphisms SSet.{u}).rlp (terminal.from B)) :
    (monomorphisms SSet.{u}).rlp (terminal.from A) :=
  MorphismProperty.of_retract
    { i := Arrow.homMk i (𝟙 _) (terminal.hom_ext _ _)
      r := Arrow.homMk r (𝟙 _) (terminal.hom_ext _ _)
      retract := by ext <;> simp [h] } hB

/-- The target of a trivial fibration with trivially fibrant source is trivially fibrant: it
is a retract of the source through a section. The section is the Book's private
`exists_section_of_rlp_monomorphisms`, reached through `import all`. -/
theorem rlp_terminal_from_of_rlp_monomorphisms {A B : SSet.{u}} {p : A ⟶ B}
    (hp : (monomorphisms SSet.{u}).rlp p)
    (hA : (monomorphisms SSet.{u}).rlp (terminal.from A)) :
    (monomorphisms SSet.{u}).rlp (terminal.from B) := by
  obtain ⟨s, hs⟩ := exists_section_of_rlp_monomorphisms hp
  exact rlp_terminal_from_of_retract s p hs hA

/-- Trivial fibrancy of right mapping spaces is transported along equalities of vertices. -/
theorem rlp_terminal_from_rightMappingSpace_congr {a a' b b' : X _⦋0⦌} (ha : a = a')
    (hb : b = b') :
    (monomorphisms SSet.{u}).rlp (terminal.from (rightMappingSpace a b)) ↔
      (monomorphisms SSet.{u}).rlp (terminal.from (rightMappingSpace a' b')) := by
  subst ha hb
  rfl

/-- If `X` is a retract of `P` through `s` and `r`, then `Hom^R_X(a, b)` is a retract of
`Hom^R_P(s a, s b)`, so trivial fibrancy of `Hom^R_P(s a, s b)` passes to `Hom^R_X(a, b)`. -/
theorem rlp_terminal_from_rightMappingSpace_of_retract {P : SSet.{u}} (s : X ⟶ P)
    (r : P ⟶ X) (hsr : s ≫ r = 𝟙 X) (a b : X _⦋0⦌)
    (h : (monomorphisms SSet.{u}).rlp
      (terminal.from (rightMappingSpace (s.app (op ⦋0⦌) a) (s.app (op ⦋0⦌) b)))) :
    (monomorphisms SSet.{u}).rlp (terminal.from (rightMappingSpace a b)) := by
  have hv (v : X _⦋0⦌) : r.app (op ⦋0⦌) (s.app (op ⦋0⦌) v) = v :=
    congrArg (fun g : X ⟶ X ↦ g.app (op ⦋0⦌) v) hsr
  refine rlp_terminal_from_of_retract (rightMappingSpaceMap s a b)
    (rightMappingSpaceMapOfEq r (hv a) (hv b)) ?_ h
  apply (rightMappingSpaceHomEquiv _ a b).injective
  apply Subtype.ext
  rw [rightMappingSpaceMapOfEq_homEquiv, ← Category.id_comp (rightMappingSpaceMap s a b),
    ← rightMappingSpaceMapOfEq_rfl, rightMappingSpaceMapOfEq_homEquiv, Category.assoc, hsr,
    Category.comp_id]

/-- **Invariance of trivially fibrant right mapping spaces.** For a shared categorical
equivalence `q` of quasicategories, the right mapping space of two vertices is trivially
fibrant exactly when the right mapping space of their images is. -/
theorem rlp_terminal_from_rightMappingSpace_iff_of_categoricalEquivalences
    [X.Quasicategory] [Y.Quasicategory] {q : X ⟶ Y} (hq : categoricalEquivalences q)
    (a b : X _⦋0⦌) :
    (monomorphisms SSet.{u}).rlp (terminal.from (rightMappingSpace a b)) ↔
      (monomorphisms SSet.{u}).rlp
        (terminal.from (rightMappingSpace (q.app (op ⦋0⦌) a) (q.app (op ⦋0⦌) b))) := by
  obtain ⟨P, _, s, r, t, sr, st, hr, ht⟩ := hq.exists_brownFactorization
  have hq' (v : X _⦋0⦌) : t.app (op ⦋0⦌) (s.app (op ⦋0⦌) v) = q.app (op ⦋0⦌) v :=
    congrArg (fun g : X ⟶ Y ↦ g.app (op ⦋0⦌) v) st
  have hr' (v : X _⦋0⦌) : r.app (op ⦋0⦌) (s.app (op ⦋0⦌) v) = v :=
    congrArg (fun g : X ⟶ X ↦ g.app (op ⦋0⦌) v) sr
  rw [← rlp_terminal_from_rightMappingSpace_congr (hq' a) (hq' b)]
  let sa := s.app (op ⦋0⦌) a
  let sb := s.app (op ⦋0⦌) b
  constructor
  · intro h
    have hP : (monomorphisms SSet.{u}).rlp (terminal.from (rightMappingSpace sa sb)) := by
      rw [← terminal.comp_from (rightMappingSpaceMap r sa sb)]
      exact comp_mem _ _ _ (rlp_monomorphisms_rightMappingSpaceMap hr sa sb)
        ((rlp_terminal_from_rightMappingSpace_congr (hr' a) (hr' b)).2 h)
    exact rlp_terminal_from_of_rlp_monomorphisms
      (rlp_monomorphisms_rightMappingSpaceMap ht sa sb) hP
  · intro h
    apply rlp_terminal_from_rightMappingSpace_of_retract s r sr
    rw [← terminal.comp_from (rightMappingSpaceMap t sa sb)]
    exact comp_mem _ _ _ (rlp_monomorphisms_rightMappingSpaceMap ht sa sb) h

/-- The right mapping space condition for one inner anodyne map into a quasicategory implies
it for all of them. -/
theorem rlp_terminal_from_rightMappingSpace_of_innerAnodyneExtensions {a b : X _⦋0⦌}
    {W : SSet.{u}} [W.Quasicategory] {w : X ⟶ W} (hw : innerAnodyneExtensions w)
    (h : (monomorphisms SSet.{u}).rlp
      (terminal.from (rightMappingSpace (w.app (op ⦋0⦌) a) (w.app (op ⦋0⦌) b))))
    ⦃Y : SSet.{u}⦄ [Y.Quasicategory] (j : X ⟶ Y) (hj : innerAnodyneExtensions j) :
    (monomorphisms SSet.{u}).rlp
      (terminal.from (rightMappingSpace (j.app (op ⦋0⦌) a) (j.app (op ⦋0⦌) b))) := by
  let P := pushout w j
  let k := quasicategoryReplacementUnit.app P
  have hk : innerAnodyneExtensions k := innerAnodyneExtensions_quasicategoryReplacementUnit P
  have hW : innerAnodyneExtensions (pushout.inl w j ≫ k) :=
    comp_mem _ _ _ (MorphismProperty.of_isPushout (IsPushout.of_hasPushout w j) hj) hk
  have hY : innerAnodyneExtensions (pushout.inr w j ≫ k) :=
    comp_mem _ _ _ (MorphismProperty.of_isPushout (IsPushout.of_hasPushout w j).flip hw) hk
  have hc : w ≫ pushout.inl w j ≫ k = j ≫ pushout.inr w j ≫ k := by
    rw [← Category.assoc, pushout.condition, Category.assoc]
  have hv (v : X _⦋0⦌) : (pushout.inl w j ≫ k).app (op ⦋0⦌) (w.app (op ⦋0⦌) v) =
      (pushout.inr w j ≫ k).app (op ⦋0⦌) (j.app (op ⦋0⦌) v) :=
    congrArg (fun g : X ⟶ quasicategoryReplacement.obj P ↦ g.app (op ⦋0⦌) v) hc
  rw [rlp_terminal_from_rightMappingSpace_iff_of_categoricalEquivalences
    hY.categoricalEquivalence, ← rlp_terminal_from_rightMappingSpace_congr (hv a) (hv b),
    ← rlp_terminal_from_rightMappingSpace_iff_of_categoricalEquivalences
      hW.categoricalEquivalence]
  exact h

/-! ### Coherent homs -/

/-- An inner anodyne map induces weak homotopy equivalences of coherent homs. -/
theorem simplicialGeometricWeakEquivalences_realizedHomMap_of_innerAnodyneExtensions
    {j : X ⟶ Y} (hj : innerAnodyneExtensions j) (a b : X _⦋0⦌) :
    simplicialGeometricWeakEquivalences
      (realizedHomMap coherentRealization coherentRealizationObjectsIso j (x := a) (y := b)
        rfl rfl) := by
  apply simplicialGeometricWeakEquivalences_of_anodyneExtensions
  unfold realizedHomMap homMap
  exact anodyneExtensions.comp_mem _ _
    (Quasicategories.CoherentWeight.anodyneExtensions_realizedInnerAnodyneHom
      coherentRealizationStdSimplexIso coherentRealizationObjectsIso hj _ _)
    (anodyneExtensions.of_isIso _)

/-- In the simplicial thickening of a linear order, the hom from `i` to `j` is weakly
contractible when `i ≤ j`: the path `{i, j}` is initial. -/
theorem isWeaklyContractible_simplicialThickening_hom {J : Type u} [LinearOrder J]
    (i j : SimplicialThickening J) (h : i.as ≤ j.as) :
    IsWeaklyContractible (nerve (i ⟶ j)) := by
  let p : SimplicialThickening.Path i.as j.as := thickeningEndpointPath i.as j.as h
  have hp : IsInitial (C := i ⟶ j) p := by
    refine IsInitial.ofUniqueHom (fun q ↦ InducedCategory.homMk (homOfLE ?_)) (fun q f ↦ ?_)
    · rintro k (rfl | hk)
      · exact q.left
      · rw [Set.mem_singleton_iff.mp hk]
        exact q.right
    · apply InducedCategory.hom_ext
      exact Subsingleton.elim _ _
  exact isWeaklyContractible_nerve_of_isInitial hp

/-- On a standard simplex, the thickening isomorphism sends the object of a vertex to its
label. -/
theorem coherentRealizationStdSimplexIso_obj_vertex {N : ℕ} (i : Fin (N + 1)) :
    ((coherentRealizationStdSimplexIso.{u}.hom.app ⦋N⦌).obj
      (coherentRealizationObjectsIso.{u}.inv.app Δ[N] (stdSimplex.obj₀Equiv.symm i))).as =
        ULift.up i := by
  have h := coherentRealizationObjectsIso_stdSimplex ⦋N⦌
    (coherentRealizationObjectsIso.{u}.inv.app Δ[N] (stdSimplex.obj₀Equiv.symm i))
  rw [Iso.inv_hom_id_app_apply] at h
  have h' := congrArg stdSimplex.obj₀Equiv h
  rw [Equiv.apply_symm_apply] at h'
  exact ULift.ext h'.symm

/-- In a standard simplex, the coherent hom between two vertices `i ≤ j` is weakly
contractible. It is the nerve of the poset of subsets of `[i, j]` containing `i` and `j`. -/
theorem isWeaklyContractible_realizedHom_stdSimplex {N : ℕ} {i j : Fin (N + 1)} (h : i ≤ j) :
    IsWeaklyContractible (realizedHom coherentRealization.{u} coherentRealizationObjectsIso
      (stdSimplex.obj₀Equiv.symm i) (stdSimplex.obj₀Equiv.symm j)) := by
  let E := coherentRealizationStdSimplexIso.{u}.app ⦋N⦌
  let x := coherentRealizationObjectsIso.{u}.inv.app Δ[N] (stdSimplex.obj₀Equiv.symm i)
  let y := coherentRealizationObjectsIso.{u}.inv.app Δ[N] (stdSimplex.obj₀Equiv.symm j)
  have := EndpointChain.homMap_isIso E x y
  refine (isWeaklyContractible_iff_of_iso (asIso (E.hom.map x y))).2 ?_
  apply isWeaklyContractible_simplicialThickening_hom
  change ((coherentRealizationStdSimplexIso.{u}.hom.app ⦋N⦌).obj x).as ≤
    ((coherentRealizationStdSimplexIso.{u}.hom.app ⦋N⦌).obj y).as
  rw [coherentRealizationStdSimplexIso_obj_vertex, coherentRealizationStdSimplexIso_obj_vertex]
  exact h

/-! ### Categorical intervals -/

/-- **Categorical intervals, a non-source variant of HHR Definition 6.10.** A simplicial set
`X` with vertices `a` and `b` is a categorical interval if

* the hom from `a` to `b` in the Book's coherent realization of `X` is weakly contractible,
  and
* for every inner anodyne map `j : X ⟶ Y` into a quasicategory, the right mapping space
  `Hom^R_Y(j a, j b)` is trivially fibrant: its map to the point has the right lifting
  property against all monomorphisms.

HHR ask instead that `Hom^R_{X_f}(0, 1)` be weakly contractible for a Joyal fibrant
replacement `X_f`. The module docstring explains the differences. By
`IsCategoricalInterval.mk'` the second condition may be checked on a single inner anodyne
map into a quasicategory, and by `IsCategoricalInterval.mk_of_isWeaklyContractible` HHR's
weakly contractible condition for one such map implies the predicate. -/
structure IsCategoricalInterval (X : SSet.{u}) (a b : X _⦋0⦌) : Prop where
  /-- The coherent hom `C[X](a, b)` is weakly contractible. -/
  isWeaklyContractible_realizedHom :
    IsWeaklyContractible (realizedHom coherentRealization coherentRealizationObjectsIso a b)
  /-- Along every inner anodyne map into a quasicategory, the right mapping space of the
  images of `a` and `b` is trivially fibrant. -/
  rlp_rightMappingSpace : ∀ ⦃Y : SSet.{u}⦄ [Y.Quasicategory] (j : X ⟶ Y),
    innerAnodyneExtensions j →
      (monomorphisms SSet.{u}).rlp
        (terminal.from (rightMappingSpace (j.app (op ⦋0⦌) a) (j.app (op ⦋0⦌) b)))

namespace IsCategoricalInterval

/-- The second condition needs to be checked for only one inner anodyne map into a
quasicategory. -/
theorem mk' {a b : X _⦋0⦌}
    (h : IsWeaklyContractible (realizedHom coherentRealization coherentRealizationObjectsIso a b))
    {W : SSet.{u}} [W.Quasicategory] {w : X ⟶ W} (hw : innerAnodyneExtensions w)
    (hW : (monomorphisms SSet.{u}).rlp
      (terminal.from (rightMappingSpace (w.app (op ⦋0⦌) a) (w.app (op ⦋0⦌) b)))) :
    IsCategoricalInterval X a b :=
  ⟨h, rlp_terminal_from_rightMappingSpace_of_innerAnodyneExtensions hw hW⟩

open HomotopicalAlgebra in
open scoped SSet.modelCategoryQuillen in
/-- **HHR's condition for one replacement.** If `C[X](a, b)` is weakly contractible and, for
some inner anodyne map `j : X ⟶ Y` into a quasicategory, `Hom^R_Y(j a, j b)` is weakly
contractible, then `X` is a categorical interval at `a` and `b`. The right mapping space is a
Kan complex (`rightMappingSpace_kanComplex`), and a weakly contractible Kan complex is
trivially fibrant (`rlp_monomorphisms_of_simplicialGeometricWeakEquivalences`). -/
theorem mk_of_isWeaklyContractible {a b : X _⦋0⦌}
    (h : IsWeaklyContractible (realizedHom coherentRealization coherentRealizationObjectsIso a b))
    [Y.Quasicategory] {j : X ⟶ Y} (hj : innerAnodyneExtensions j)
    (hY : IsWeaklyContractible (rightMappingSpace (j.app (op ⦋0⦌) a) (j.app (op ⦋0⦌) b))) :
    IsCategoricalInterval X a b := by
  refine mk' h hj ?_
  let H := rightMappingSpace (j.app (op ⦋0⦌) a) (j.app (op ⦋0⦌) b)
  have : H.KanComplex := rightMappingSpace_kanComplex _ _
  have : (Δ[0] : SSet.{u}).KanComplex := Quasicategories.kanComplex_standardPoint
  let e : (Δ[0] : SSet.{u}) ≅ ⊤_ SSet.{u} :=
    stdSimplex.isTerminalObj₀.uniqueUpToIso terminalIsTerminal
  have : Fibration (stdSimplex.isTerminalObj₀.from H) := by
    rw [stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from H)
      (terminal.from H ≫ e.inv)]
    infer_instance
  rw [terminal.hom_ext (terminal.from H) (stdSimplex.isTerminalObj₀.from H ≫ e.hom)]
  exact comp_mem _ _ _ (rlp_monomorphisms_of_simplicialGeometricWeakEquivalences _ hY)
    (rlp_of_isIso _ _)

/-- In a quasicategory, a categorical interval has a trivially fibrant right mapping space. -/
theorem rlp_rightMappingSpace_self [X.Quasicategory] {a b : X _⦋0⦌}
    (h : IsCategoricalInterval X a b) :
    (monomorphisms SSet.{u}).rlp (terminal.from (rightMappingSpace a b)) :=
  h.rlp_rightMappingSpace (𝟙 X) (innerAnodyneExtensions.of_isIso _)

/-- On a quasicategory, the right mapping space condition may be read off the object itself:
the identity is a fibrant replacement. -/
theorem iff_of_quasicategory [X.Quasicategory] (a b : X _⦋0⦌) :
    IsCategoricalInterval X a b ↔
      IsWeaklyContractible (realizedHom coherentRealization coherentRealizationObjectsIso a b) ∧
        (monomorphisms SSet.{u}).rlp (terminal.from (rightMappingSpace a b)) :=
  ⟨fun h ↦ ⟨h.1, h.rlp_rightMappingSpace_self⟩,
    fun h ↦ mk' h.1 (innerAnodyneExtensions.of_isIso (𝟙 X)) h.2⟩

/-- In a quasicategory, the category of simplices of the right mapping space of a categorical
interval has a weakly contractible nerve. This is the input on `I•/X_{a,b}` in the proof of
HHR Proposition 6.13. -/
theorem isWeaklyContractible_nerve_categoryOfSimplices [X.Quasicategory] {a b : X _⦋0⦌}
    (h : IsCategoricalInterval X a b) :
    IsWeaklyContractible (nerve (CategoryOfSimplices (rightMappingSpace a b))) :=
  isWeaklyContractible_nerve_categoryOfSimplices_of_rlp _ h.rlp_rightMappingSpace_self

/-- **Invariance under inner anodyne maps.** Along an inner anodyne map `j : X ⟶ Y`, `X` is
a categorical interval at `a` and `b` exactly when `Y` is one at `j a` and `j b`. -/
theorem iff_of_innerAnodyneExtensions {j : X ⟶ Y} (hj : innerAnodyneExtensions j)
    (a b : X _⦋0⦌) :
    IsCategoricalInterval X a b ↔
      IsCategoricalInterval Y (j.app (op ⦋0⦌) a) (j.app (op ⦋0⦌) b) := by
  have hC := isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
    (simplicialGeometricWeakEquivalences_realizedHomMap_of_innerAnodyneExtensions hj a b)
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨hC.1 h₁, fun Z _ k hk ↦ h₂ (j ≫ k) (comp_mem _ _ _ hj hk)⟩
  · rintro ⟨h₁, h₂⟩
    let k := quasicategoryReplacementUnit.app Y
    have hk : innerAnodyneExtensions k := innerAnodyneExtensions_quasicategoryReplacementUnit Y
    exact mk' (hC.2 h₁) (comp_mem _ _ _ hj hk) (h₂ k hk)

/-- Categorical intervals are carried forward along inner anodyne maps. -/
theorem map {a b : X _⦋0⦌} (h : IsCategoricalInterval X a b) {j : X ⟶ Y}
    (hj : innerAnodyneExtensions j) {a' b' : Y _⦋0⦌} (ha : j.app (op ⦋0⦌) a = a')
    (hb : j.app (op ⦋0⦌) b = b') : IsCategoricalInterval Y a' b' := by
  subst ha hb
  exact (iff_of_innerAnodyneExtensions hj a b).1 h

/-- Categorical intervals are reflected along inner anodyne maps. -/
theorem of_map {a b : X _⦋0⦌} {j : X ⟶ Y} (hj : innerAnodyneExtensions j) {a' b' : Y _⦋0⦌}
    (h : IsCategoricalInterval Y a' b') (ha : j.app (op ⦋0⦌) a = a')
    (hb : j.app (op ⦋0⦌) b = b') : IsCategoricalInterval X a b := by
  subst ha hb
  exact (iff_of_innerAnodyneExtensions hj a b).2 h

end IsCategoricalInterval

/-! ### Standard simplices -/

/-- **Standard simplices are categorical intervals** at any two vertices `i ≤ j`. -/
theorem isCategoricalInterval_stdSimplex {N : ℕ} {i j : Fin (N + 1)} (h : i ≤ j) :
    IsCategoricalInterval (Δ[N] : SSet.{u}) (stdSimplex.obj₀Equiv.symm i)
      (stdSimplex.obj₀Equiv.symm j) := by
  refine (IsCategoricalInterval.iff_of_quasicategory _ _).2
    ⟨isWeaklyContractible_realizedHom_stdSimplex h, ?_⟩
  let e := (rightMappingSpaceIso.{u} (stdSimplex.obj₀Equiv.symm i)
    (stdSimplex.obj₀Equiv.symm j)) ≪≫
      (Quasicategories.isTerminal_rightMappingSpace_stdSimplex h).uniqueUpToIso terminalIsTerminal
  rw [terminal.hom_ext (terminal.from _) e.hom]
  exact rlp_of_isIso _ _

/-- `Δ[N]` is a categorical interval at its first and last vertices. -/
theorem isCategoricalInterval_stdSimplex_endpoints (N : ℕ) :
    IsCategoricalInterval (Δ[N] : SSet.{u}) (stdSimplex.obj₀Equiv.symm 0)
      (stdSimplex.obj₀Equiv.symm (Fin.last N)) :=
  isCategoricalInterval_stdSimplex (Fin.zero_le _)

/-- **The shape interface.** A simplicial set with an inner anodyne map to `Δ[N]` sending its
vertices `a` and `b` to `i ≤ j` is a categorical interval at `a` and `b`. For the necklace
inclusions `Δ[n₀] ∨ ⋯ ∨ Δ[nₖ] ⟶ Δ[n₀ + ⋯ + nₖ]` this is the first half of HHR
Lemma 6.11. -/
theorem IsCategoricalInterval.of_innerAnodyneExtensions_stdSimplex {K : SSet.{u}} {N : ℕ}
    {f : K ⟶ Δ[N]} (hf : innerAnodyneExtensions f) {a b : K _⦋0⦌} {i j : Fin (N + 1)}
    (hij : i ≤ j) (ha : f.app (op ⦋0⦌) a = stdSimplex.obj₀Equiv.symm i)
    (hb : f.app (op ⦋0⦌) b = stdSimplex.obj₀Equiv.symm j) : IsCategoricalInterval K a b :=
  IsCategoricalInterval.of_map hf (isCategoricalInterval_stdSimplex hij) ha hb

/-! ### The intervals `Iⁿ` -/

namespace RightMappingWeightEdge

local notation "𝒥" => Quasicategories.simplicialJoinBifunctor
local notation "jInl" => Quasicategories.simplicialJoinInl

@[reassoc]
private theorem joinMap_comp {A A' A'' B B' B'' : SSet.{u}} (f : A ⟶ A') (f' : A' ⟶ A'')
    (g : B ⟶ B') (g' : B' ⟶ B'') :
    (𝒥).map (f ×ₘ g) ≫ (𝒥).map (f' ×ₘ g') = (𝒥).map ((f ≫ f') ×ₘ (g ≫ g')) :=
  (Functor.map_comp _ _ _).symm

@[reassoc]
private theorem inl_joinMap {X Y X' Y' : SSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y') :
    jInl X Y ≫ (𝒥).map (f ×ₘ g) = f ≫ jInl X' Y' :=
  Quasicategories.simplicialJoinInl_naturality f g

/-- The last vertex of `Δ[n]`. -/
private abbrev last (n : ℕ) : (Δ[0] : SSet.{u}) ⟶ Δ[n] :=
  SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last n))

/-- The map from `Δ[n]` to the point. -/
private abbrev toPoint (n : ℕ) : (Δ[n] : SSet.{u}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _

private theorem last_toPoint (n : ℕ) : last.{u} n ≫ toPoint n = 𝟙 _ :=
  stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The map from the empty simplicial set to the point. -/
private abbrev emptyTo : (⊥_ SSet.{u}) ⟶ (Δ[0] : SSet.{u}) := initial.to _

/-- The wedge `(Δ[0] ⋆ Δ[0]) ∪ Δ[n]`, glued along the first vertex of `Δ[0] ⋆ Δ[0]` and the
last vertex of `Δ[n] ≅ Δ[n] ⋆ ∅`. -/
private abbrev wedge (n : ℕ) : SSet.{u} :=
  pushout ((𝒥).map (𝟙 (Δ[0] : SSet.{u}) ×ₘ emptyTo)) ((𝒥).map (last.{u} n ×ₘ 𝟙 (⊥_ SSet.{u})))

/-- The inclusion of the wedge into `Δ[n] ⋆ Δ[0]`. -/
private def wedgeToJoin (n : ℕ) :
    wedge.{u} n ⟶ Quasicategories.simplicialJoin (Δ[n] : SSet.{u}) Δ[0] :=
  pushout.desc ((𝒥).map (last n ×ₘ 𝟙 _)) ((𝒥).map (𝟙 _ ×ₘ emptyTo)) (by
    rw [joinMap_comp, joinMap_comp, Category.comp_id, Category.id_comp, Category.id_comp,
      Category.comp_id])

/-- The shared join-pushout lemma (HTT Lemma 2.1.2.3) for the right anodyne inclusion of the
last vertex of `Δ[n]` and the inclusion of the empty simplicial set into the point. -/
private theorem innerAnodyneExtensions_wedgeToJoin (n : ℕ) :
    innerAnodyneExtensions (wedgeToJoin.{u} n) :=
  Quasicategories.innerAnodyneExtensions_of_isPushout_of_rightAnodyne_join (last.{u} n)
    ((isRightAnodyne_iff_rightAnodyneExtensions _).1 (isRightAnodyne_const_stdSimplex_last.{u} n))
    emptyTo.{u} (IsPushout.of_hasPushout _ _) (pushout.inl_desc _ _ _) (pushout.inr_desc _ _ _)

/-- The wedge maps to `Δ[0] ⋆ Δ[0]` by collapsing `Δ[n]` to the first vertex. -/
private def wedgeCollapse (n : ℕ) :
    wedge.{u} n ⟶ Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) Δ[0] :=
  pushout.desc (𝟙 _) ((𝒥).map (toPoint n ×ₘ emptyTo)) (by
    rw [joinMap_comp, last_toPoint, Category.comp_id, Category.id_comp])

/-- The first pasting: the collapse of the wedge is a cobase change of the collapse of
`Δ[n] ⋆ ∅` onto `Δ[0] ⋆ ∅`. -/
private theorem isPushout_wedgeCollapse (n : ℕ) :
    IsPushout ((𝒥).map (toPoint.{u} n ×ₘ 𝟙 (⊥_ SSet.{u}))) (pushout.inr _ _ : _ ⟶ wedge.{u} n)
      ((𝒥).map (𝟙 _ ×ₘ emptyTo)) (wedgeCollapse n) := by
  have outer : IsPushout
      ((𝒥).map (last.{u} n ×ₘ 𝟙 (⊥_ SSet.{u})) ≫ (𝒥).map (toPoint n ×ₘ 𝟙 _))
      ((𝒥).map (𝟙 _ ×ₘ emptyTo)) ((𝒥).map (𝟙 _ ×ₘ emptyTo))
      ((pushout.inl _ _ : _ ⟶ wedge.{u} n) ≫ wedgeCollapse n) := by
    rw [joinMap_comp, last_toPoint, Category.comp_id, ← prod_id,
      CategoryTheory.Functor.map_id, wedgeCollapse, pushout.inl_desc]
    exact IsPushout.of_id_fst
  refine outer.of_left ?_ (IsPushout.of_hasPushout _ _).flip
  rw [wedgeCollapse, pushout.inr_desc, joinMap_comp, Category.id_comp, Category.comp_id]

/-- The inclusion of `Δ[n] ⋆ Δ[0]` into the collapsed cone `Iⁿ`. -/
private abbrev coneInl (n : ℕ) :
    Quasicategories.simplicialJoin (Δ[n] : SSet.{u}) Δ[0] ⟶
      Quasicategories.rightMappingCone (Δ[n] : SSet.{u}) :=
  pushout.inl _ _

/-- The source of `Iⁿ`, the collapsed copy of `Δ[n]`. -/
private abbrev coneSrc (n : ℕ) :
    (Δ[0] : SSet.{u}) ⟶ Quasicategories.rightMappingCone (Δ[n] : SSet.{u}) :=
  pushout.inr _ _

private theorem last_inl_coneInl (n : ℕ) :
    last.{u} n ≫ jInl (Δ[n] : SSet.{u}) Δ[0] ≫ coneInl n = coneSrc n := by
  rw [pushout.condition, ← Category.assoc, last_toPoint, Category.id_comp]

/-- The edge of `Iⁿ` from its source to its target, on `Δ[0] ⋆ Δ[0]`. -/
private def edge (n : ℕ) :
    Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) Δ[0] ⟶
      Quasicategories.rightMappingCone (Δ[n] : SSet.{u}) :=
  (𝒥).map (last n ×ₘ 𝟙 _) ≫ coneInl n

/-- The second pasting: the edge of `Iⁿ` is a cobase change of the inclusion of the wedge
into `Δ[n] ⋆ Δ[0]`. The outer rectangle is the collapsed cone itself. -/
private theorem isPushout_edge (n : ℕ) :
    IsPushout (wedgeToJoin.{u} n) (wedgeCollapse n) (coneInl n) (edge n) := by
  have : IsIso (jInl (Δ[n] : SSet.{u}) (⊥_ SSet.{u})) :=
    Quasicategories.isIso_simplicialJoinInl_initial _
  have : IsIso (jInl (Δ[0] : SSet.{u}) (⊥_ SSet.{u})) :=
    Quasicategories.isIso_simplicialJoinInl_initial _
  have outer : IsPushout
      ((pushout.inr _ _ : _ ⟶ wedge.{u} n) ≫ wedgeToJoin n)
      ((𝒥).map (toPoint.{u} n ×ₘ 𝟙 (⊥_ SSet.{u}))) (coneInl n)
      ((𝒥).map (𝟙 _ ×ₘ emptyTo) ≫ edge n) := by
    refine (IsPushout.of_hasPushout (jInl (Δ[n] : SSet.{u}) Δ[0]) (toPoint n)).of_iso
      (asIso (jInl _ (⊥_ SSet.{u}))) (Iso.refl _)
      (asIso (jInl _ (⊥_ SSet.{u}))) (Iso.refl _) ?_ ?_ ?_ ?_
    · rw [wedgeToJoin, pushout.inr_desc, asIso_hom, inl_joinMap, Category.id_comp,
        Iso.refl_hom, Category.comp_id]
    · rw [asIso_hom, asIso_hom, inl_joinMap]
    · rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]
    · rw [Iso.refl_hom, Category.comp_id, asIso_hom, edge, inl_joinMap_assoc, Category.id_comp,
        inl_joinMap_assoc, last_inl_coneInl]
  refine outer.of_left ?_ (isPushout_wedgeCollapse n).flip
  apply pushout.hom_ext
  · rw [wedgeToJoin, pushout.inl_desc_assoc, wedgeCollapse, pushout.inl_desc_assoc,
      Category.id_comp, edge]
  · rw [wedgeToJoin, pushout.inr_desc_assoc, wedgeCollapse, pushout.inr_desc_assoc, edge,
      joinMap_comp_assoc]
    apply (cancel_epi (jInl (Δ[n] : SSet.{u}) (⊥_ SSet.{u}))).1
    rw [inl_joinMap_assoc, inl_joinMap_assoc, Category.id_comp, Category.assoc,
      last_inl_coneInl, pushout.condition]

private theorem innerAnodyneExtensions_edge (n : ℕ) : innerAnodyneExtensions (edge.{u} n) :=
  MorphismProperty.of_isPushout (isPushout_edge n).flip (innerAnodyneExtensions_wedgeToJoin n)

/-- The edge `Δ[1] ⟶ Iⁿ`, with `Iⁿ` written as the collapsed cone. -/
private def stdEdge (n : ℕ) :
    (Δ[1] : SSet.{u}) ⟶ Quasicategories.rightMappingCone (Δ[n] : SSet.{u}) :=
  (Quasicategories.simplicialJoinStdIso.{u} 0 0).inv ≫ edge n

private theorem stdEdge_app_zero (n : ℕ) :
    (stdEdge.{u} n).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = source ⦋n⦌ := by
  have hv : stdSimplex.obj₀Equiv.{u}.symm (0 : Fin 2) =
      SSet.yonedaEquiv (stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌)) := by
    apply stdSimplex.obj₀Equiv.injective
    rw [Equiv.apply_symm_apply, yonedaEquiv_map]
    rfl
  rw [hv, ← yonedaEquiv_comp, stdEdge, ← Quasicategories.simplicialJoinStdIso_inl,
    Category.assoc, Iso.hom_inv_id_assoc, edge, inl_joinMap_assoc, last_inl_coneInl]
  rfl

private theorem stdEdge_app_one (n : ℕ) :
    (stdEdge.{u} n).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = target ⦋n⦌ := by
  have hv : stdSimplex.obj₀Equiv.{u}.symm (1 : Fin 2) =
      SSet.yonedaEquiv (stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌)) := by
    apply stdSimplex.obj₀Equiv.injective
    rw [Equiv.apply_symm_apply, yonedaEquiv_map]
    rfl
  rw [hv, ← yonedaEquiv_comp, stdEdge, ← Quasicategories.simplicialJoinStdIso_inr,
    Category.assoc, Iso.hom_inv_id_assoc, edge, ← Category.assoc,
    Quasicategories.simplicialJoinInr_naturality, Category.id_comp]
  rfl

end RightMappingWeightEdge

open RightMappingWeightEdge in
/-- The edge `Δ[1] ⟶ Iⁿ` from the source of the interval `Iⁿ = rightMappingWeight.obj ⦋n⦌` to
its target. On `Δ[1] ≅ Δ[0] ⋆ Δ[0]` it is the join of the last vertex of `Δ[n]` with `Δ[0]`,
followed by the collapse. -/
def rightMappingWeightEdge (n : ℕ) :
    (Δ[1] : SSet.{u}) ⟶ Quasicategories.rightMappingWeight.{u}.obj ⦋n⦌ :=
  stdEdge n

open RightMappingWeightEdge in
/-- **The edge of `Iⁿ` is inner anodyne** (the second half of the proof of HHR Lemma 6.11). -/
theorem innerAnodyneExtensions_rightMappingWeightEdge (n : ℕ) :
    innerAnodyneExtensions (rightMappingWeightEdge.{u} n) :=
  comp_mem _ _ _ (innerAnodyneExtensions.of_isIso _) (innerAnodyneExtensions_edge n)

open RightMappingWeightEdge in
/-- The edge of `Iⁿ` starts at the source of `Iⁿ`. -/
theorem rightMappingWeightEdge_app_zero (n : ℕ) :
    (rightMappingWeightEdge.{u} n).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = source ⦋n⦌ :=
  stdEdge_app_zero n

open RightMappingWeightEdge in
/-- The edge of `Iⁿ` ends at the target of `Iⁿ`. -/
theorem rightMappingWeightEdge_app_one (n : ℕ) :
    (rightMappingWeightEdge.{u} n).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = target ⦋n⦌ :=
  stdEdge_app_one n

/-- **The intervals `Iⁿ` are categorical intervals** (HHR Lemma 6.11). The collapsed cone
`Iⁿ = rightMappingWeight.obj ⦋n⦌` is a categorical interval at its source and its target.

Here the coherent-hom part follows by invariance from `Δ[1]`. The module
`HigherToposTheory/Chapter4/NecklaceRightMapping.lean` proves it by another route as
`isWeaklyContractible_realizedHom_rightMappingInterval`, through the identification with `Qⁿ`
and HTT Proposition 2.2.2.7. -/
theorem isCategoricalInterval_rightMappingWeight (n : ℕ) :
    IsCategoricalInterval (Quasicategories.rightMappingWeight.{u}.obj ⦋n⦌) (source ⦋n⦌)
      (target ⦋n⦌) :=
  (isCategoricalInterval_stdSimplex_endpoints 1).map
    (innerAnodyneExtensions_rightMappingWeightEdge n) (rightMappingWeightEdge_app_zero n)
    (rightMappingWeightEdge_app_one n)

end

end HigherToposTheory
