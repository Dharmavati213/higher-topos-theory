module
import HigherToposTheory.Chapter4.CategoricalIntervals

/-!
Import checks for categorical intervals.
See `Examples/TriangleInterval.lean` for witnesses.
-/

open CategoryTheory Limits MorphismProperty Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories.RightMappingComparison (realizedHom source target)
open scoped Simplicial

universe u

namespace CategoricalIntervalsImportTests

/-! ### The predicate and its two conditions -/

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

/-! ### Instances -/

-- The shape interface for necklaces: an endpoint-preserving inner anodyne map to `Δ[N]`.
example {K : SSet.{u}} {N : ℕ} {f : K ⟶ Δ[N]} (hf : innerAnodyneExtensions f)
    {a b : K _⦋0⦌} (ha : f.app (op ⦋0⦌) a = stdSimplex.obj₀Equiv.symm 0)
    (hb : f.app (op ⦋0⦌) b = stdSimplex.obj₀Equiv.symm (Fin.last N)) :
    IsCategoricalInterval K a b :=
  IsCategoricalInterval.of_innerAnodyneExtensions_stdSimplex hf (Fin.zero_le _) ha hb

/-! ### Right mapping spaces with prescribed endpoints -/

end CategoricalIntervalsImportTests

example : List Lean.Name := [
  ``HigherToposTheory.IsCategoricalInterval.isWeaklyContractible_realizedHom,
  ``HigherToposTheory.IsCategoricalInterval.rlp_rightMappingSpace,
  ``HigherToposTheory.IsCategoricalInterval.mk',
  ``HigherToposTheory.IsCategoricalInterval.mk_of_isWeaklyContractible,
  ``HigherToposTheory.IsCategoricalInterval.iff_of_innerAnodyneExtensions,
  ``HigherToposTheory.rlp_terminal_from_rightMappingSpace_iff_of_categoricalEquivalences,
  ``HigherToposTheory.isCategoricalInterval_rightMappingWeight,
  ``HigherToposTheory.innerAnodyneExtensions_rightMappingWeightEdge,
  ``HigherToposTheory.IsCategoricalInterval.iff_of_quasicategory,
  ``HigherToposTheory.rightMappingSpaceMapOfEq_rfl]
