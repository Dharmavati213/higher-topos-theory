module
import HigherToposTheory.Chapter4.CategoricalIntervals

/-!
Narrow-import witnesses for categorical intervals. Run with
`lake env lean -DwarningAsError=true tests/CategoricalIntervalsImports.lean`
after building the Book.

The module alone supplies the predicate, its invariance under inner anodyne maps, the instances
`Δ[N]` and `Iⁿ`, the shape interface and the consequence for categories of simplices of right
mapping spaces. This file is itself a module, so it sees only what the module exports. The
examples are the uses planned for HHR Proposition 6.9: a functorial inner anodyne factorization
over a quasicategory keeps intervals intervals, and on quasicategories the right mapping space
condition feeds `isWeaklyContractible_nerve_categoryOfSimplices_of_rlp`.
-/

open CategoryTheory Limits MorphismProperty Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories.RightMappingComparison (realizedHom source target)
open scoped Simplicial

universe u

namespace CategoricalIntervalsImportTests

/-! ### The predicate and its two conditions -/

example {X : SSet.{u}} {a b : X _⦋0⦌} (h : IsCategoricalInterval X a b) :
    IsWeaklyContractible (realizedHom coherentRealization coherentRealizationObjectsIso a b) :=
  h.isWeaklyContractible_realizedHom

example {X Y : SSet.{u}} [Y.Quasicategory] {a b : X _⦋0⦌} (h : IsCategoricalInterval X a b)
    (j : X ⟶ Y) (hj : innerAnodyneExtensions j) :
    (monomorphisms SSet.{u}).rlp
      (terminal.from (rightMappingSpace (j.app (op ⦋0⦌) a) (j.app (op ⦋0⦌) b))) :=
  h.rlp_rightMappingSpace j hj

-- One witness suffices.
example {X W : SSet.{u}} [W.Quasicategory] {a b : X _⦋0⦌}
    (h : IsWeaklyContractible (realizedHom coherentRealization coherentRealizationObjectsIso a b))
    {w : X ⟶ W} (hw : innerAnodyneExtensions w)
    (hW : (monomorphisms SSet.{u}).rlp
      (terminal.from (rightMappingSpace (w.app (op ⦋0⦌) a) (w.app (op ⦋0⦌) b)))) :
    IsCategoricalInterval X a b :=
  IsCategoricalInterval.mk' h hw hW

-- HHR's weakly contractible condition for one inner anodyne replacement.
example {X W : SSet.{u}} [W.Quasicategory] {a b : X _⦋0⦌}
    (h : IsWeaklyContractible (realizedHom coherentRealization coherentRealizationObjectsIso a b))
    {w : X ⟶ W} (hw : innerAnodyneExtensions w)
    (hW : IsWeaklyContractible (rightMappingSpace (w.app (op ⦋0⦌) a) (w.app (op ⦋0⦌) b))) :
    IsCategoricalInterval X a b :=
  IsCategoricalInterval.mk_of_isWeaklyContractible h hw hW

/-! ### Invariance -/

-- This combines the replacement step of HHR Lemma 6.14 with the Theorem A input of HHR
-- Proposition 6.13: an inner anodyne map from an interval into a quasicategory lands in an
-- interval whose right mapping space is trivially fibrant, so its category of simplices
-- `I•/R_{a,b}` is weakly contractible.
example {X R : SSet.{u}} [R.Quasicategory] {a b : X _⦋0⦌} (h : IsCategoricalInterval X a b)
    (j : X ⟶ R) (hj : innerAnodyneExtensions j) :
    IsWeaklyContractible (nerve (CategoryOfSimplices
      (rightMappingSpace (j.app (op ⦋0⦌) a) (j.app (op ⦋0⦌) b)))) :=
  (h.map hj rfl rfl).isWeaklyContractible_nerve_categoryOfSimplices

example {X Y : SSet.{u}} {j : X ⟶ Y} (hj : innerAnodyneExtensions j) (a b : X _⦋0⦌) :
    IsCategoricalInterval X a b ↔
      IsCategoricalInterval Y (j.app (op ⦋0⦌) a) (j.app (op ⦋0⦌) b) :=
  IsCategoricalInterval.iff_of_innerAnodyneExtensions hj a b

-- Invariance of trivially fibrant right mapping spaces along shared categorical equivalences.
example {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory] {q : X ⟶ Y}
    (hq : categoricalEquivalences q) (a b : X _⦋0⦌) :
    (monomorphisms SSet.{u}).rlp (terminal.from (rightMappingSpace a b)) ↔
      (monomorphisms SSet.{u}).rlp
        (terminal.from (rightMappingSpace (q.app (op ⦋0⦌) a) (q.app (op ⦋0⦌) b))) :=
  rlp_terminal_from_rightMappingSpace_iff_of_categoricalEquivalences hq a b

/-! ### Instances -/

example : IsCategoricalInterval (Δ[2] : SSet.{u}) (stdSimplex.obj₀Equiv.symm 0)
    (stdSimplex.obj₀Equiv.symm 2) :=
  isCategoricalInterval_stdSimplex_endpoints 2

-- The doubly pointed interval `Iⁿ` of U5a is the collapsed cone at its source and target.
example (n : ℕ) : IsCategoricalInterval
    (LeanFormalizations.Quasicategories.rightMappingWeight.{u}.obj ⦋n⦌) (source ⦋n⦌)
      (target ⦋n⦌) :=
  isCategoricalInterval_rightMappingWeight n

example (n : ℕ) : innerAnodyneExtensions (rightMappingWeightEdge.{u} n) :=
  innerAnodyneExtensions_rightMappingWeightEdge n

-- The shape interface for necklaces: an endpoint-preserving inner anodyne map to `Δ[N]`.
example {K : SSet.{u}} {N : ℕ} {f : K ⟶ Δ[N]} (hf : innerAnodyneExtensions f)
    {a b : K _⦋0⦌} (ha : f.app (op ⦋0⦌) a = stdSimplex.obj₀Equiv.symm 0)
    (hb : f.app (op ⦋0⦌) b = stdSimplex.obj₀Equiv.symm (Fin.last N)) :
    IsCategoricalInterval K a b :=
  IsCategoricalInterval.of_innerAnodyneExtensions_stdSimplex hf (Fin.zero_le _) ha hb

-- On a quasicategory, the definition reads off the right mapping space of the object itself.
example {X : SSet.{u}} [X.Quasicategory] (a b : X _⦋0⦌) :
    IsCategoricalInterval X a b ↔
      IsWeaklyContractible (realizedHom coherentRealization coherentRealizationObjectsIso a b) ∧
        (monomorphisms SSet.{u}).rlp (terminal.from (rightMappingSpace a b)) :=
  IsCategoricalInterval.iff_of_quasicategory a b

/-! ### Right mapping spaces with prescribed endpoints -/

example {X Y : SSet.{u}} (f : X ⟶ Y) (x y : X _⦋0⦌) :
    rightMappingSpaceMapOfEq f (x := x) (y := y) rfl rfl = rightMappingSpaceMap f x y :=
  rightMappingSpaceMapOfEq_rfl f x y

end CategoricalIntervalsImportTests
