import HigherToposTheory

/-!
Root-import regressions for categorical intervals, a non-source variant of Hebestreit, Heuts and
Ruit, *A short proof of the straightening theorem*, Definition 6.10 and Lemma 6.11. Run with
`lake env lean -DwarningAsError=true tests/CategoricalIntervals.lean` after building the Book.

* Standard simplices are intervals at ordered pairs of vertices, and the intervals `Iⁿ` at their
  source and target.
* The horn `Λ[2, 1]` is an interval at `0` and `2`: it maps to `Δ[2]` by an inner anodyne map.
  Its own right mapping space from `0` to `2` is empty, so the second condition cannot be read
  off `Λ[2, 1]` itself. This is why the definition asks for it after an inner anodyne map into a
  quasicategory.
* `Δ[1]` is not an interval at `1` and `0`: its right mapping space from `1` to `0` is empty.
-/

open CategoryTheory Limits MorphismProperty SSet Opposite
open HigherToposTheory
open LeanFormalizations.Quasicategories.RightMappingComparison (realizedHom source target)
open scoped Simplicial

universe u

namespace CategoricalIntervalsTests
noncomputable section

/-! ### Standard simplices -/

example : IsCategoricalInterval (Δ[0] : SSet.{u}) (stdSimplex.obj₀Equiv.symm 0)
    (stdSimplex.obj₀Equiv.symm 0) :=
  isCategoricalInterval_stdSimplex_endpoints 0

example : IsCategoricalInterval (Δ[1] : SSet.{u}) (stdSimplex.obj₀Equiv.symm 0)
    (stdSimplex.obj₀Equiv.symm 1) :=
  isCategoricalInterval_stdSimplex_endpoints 1

example : IsCategoricalInterval (Δ[2] : SSet.{u}) (stdSimplex.obj₀Equiv.symm 0)
    (stdSimplex.obj₀Equiv.symm 2) :=
  isCategoricalInterval_stdSimplex_endpoints 2

-- An inner pair of vertices.
example : IsCategoricalInterval (Δ[3] : SSet.{u}) (stdSimplex.obj₀Equiv.symm 1)
    (stdSimplex.obj₀Equiv.symm 2) :=
  isCategoricalInterval_stdSimplex (by decide)

-- The coherent hom `C[Δ[2]](0, 2)` is the nerve of `[1]`, an edge, hence weakly contractible.
example : IsWeaklyContractible (realizedHom coherentRealization.{u}
    coherentRealizationObjectsIso (stdSimplex.obj₀Equiv.symm (0 : Fin 3))
      (stdSimplex.obj₀Equiv.symm 2)) :=
  (isCategoricalInterval_stdSimplex_endpoints 2).isWeaklyContractible_realizedHom

-- In a quasicategory, the right mapping space of an interval is trivially fibrant, and its
-- category of simplices has a weakly contractible nerve.
example : (monomorphisms SSet.{u}).rlp (terminal.from (rightMappingSpace
    (stdSimplex.obj₀Equiv.symm (0 : Fin 3)) (stdSimplex.obj₀Equiv.symm 2))) :=
  (isCategoricalInterval_stdSimplex_endpoints 2).rlp_rightMappingSpace_self

example : IsWeaklyContractible (nerve (CategoryOfSimplices (rightMappingSpace
    (stdSimplex.obj₀Equiv.symm (0 : Fin 3)) (stdSimplex.obj₀Equiv.symm 2) : SSet.{u}))) :=
  (isCategoricalInterval_stdSimplex_endpoints 2).isWeaklyContractible_nerve_categoryOfSimplices

/-! ### The intervals `Iⁿ` -/

example : IsCategoricalInterval
    (LeanFormalizations.Quasicategories.rightMappingWeight.{u}.obj ⦋0⦌) (source ⦋0⦌)
      (target ⦋0⦌) :=
  isCategoricalInterval_rightMappingWeight 0

example : IsCategoricalInterval
    (LeanFormalizations.Quasicategories.rightMappingWeight.{u}.obj ⦋1⦌) (source ⦋1⦌)
      (target ⦋1⦌) :=
  isCategoricalInterval_rightMappingWeight 1

example : IsCategoricalInterval
    (LeanFormalizations.Quasicategories.rightMappingWeight.{u}.obj ⦋2⦌) (source ⦋2⦌)
      (target ⦋2⦌) :=
  isCategoricalInterval_rightMappingWeight 2

-- The edge `Δ[1] ⟶ I²` is inner anodyne, so invariance applies in both directions.
example (h : IsCategoricalInterval
    (LeanFormalizations.Quasicategories.rightMappingWeight.{u}.obj ⦋2⦌) (source ⦋2⦌)
      (target ⦋2⦌)) :
    IsCategoricalInterval (Δ[1] : SSet.{u}) (stdSimplex.obj₀Equiv.symm 0)
      (stdSimplex.obj₀Equiv.symm 1) :=
  IsCategoricalInterval.of_map (innerAnodyneExtensions_rightMappingWeightEdge 2) h
    (rightMappingWeightEdge_app_zero 2) (rightMappingWeightEdge_app_one 2)

/-! ### The horn `Λ[2, 1]` -/

/-- A vertex of the horn `Λ[2, 1]`. -/
abbrev hornVertex (k : Fin 3) : (Λ[2, 1] : SSet.{u}) _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm k, by simp⟩

/-- The horn `Λ[2, 1]` is a categorical interval at `0` and `2`, through the shape interface. -/
theorem isCategoricalInterval_horn :
    IsCategoricalInterval (Λ[2, 1] : SSet.{u}) (hornVertex 0) (hornVertex 2) :=
  IsCategoricalInterval.of_innerAnodyneExtensions_stdSimplex
    (innerAnodyneExtensions.horn_ι (by decide) (by decide)) (i := 0) (j := 2) (by decide) rfl rfl

/-- A trivially fibrant simplicial set has a vertex. -/
theorem nonempty_of_rlp_terminal_from {K : SSet.{u}}
    (h : (monomorphisms SSet.{u}).rlp (terminal.from K)) : Nonempty (K _⦋0⦌) := by
  let E : (Δ[0] : SSet.{u}).Subcomplex := ⊥
  have sq : CommSq (Subcomplex.isInitialBot.to K) E.ι (terminal.from K)
      (terminal.from _) := ⟨terminal.hom_ext _ _⟩
  have := h E.ι (monomorphisms.infer_property E.ι)
  exact ⟨SSet.yonedaEquiv sq.lift⟩

/-- The right mapping space of `Λ[2, 1]` itself from `0` to `2` is not trivially fibrant: it is
empty, since `Λ[2, 1]` has no edge from `0` to `2`. -/
theorem not_rlp_rightMappingSpace_horn :
    ¬ (monomorphisms SSet.{u}).rlp
      (terminal.from (rightMappingSpace (hornVertex.{u} 0) (hornVertex 2))) := by
  intro h
  obtain ⟨v⟩ := nonempty_of_rlp_terminal_from h
  let e₀ := LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv _ _
    ((rightMappingSpaceIso _ _).hom.app _ v)
  let e := e₀.map Λ[2, 1].ι
  have h₀ : e.edge 0 = 0 := congrArg (fun z : (Δ[2] : SSet.{u}) _⦋0⦌ ↦ z 0) e.src_eq
  have h₂ : e.edge 1 = 2 := congrArg (fun z : (Δ[2] : SSet.{u}) _⦋0⦌ ↦ z 0) e.tgt_eq
  have hmem : e.edge ∈ (horn 2 1).obj (op ⦋1⦌) := e₀.edge.2
  rw [mem_horn_iff] at hmem
  apply hmem
  rw [Set.eq_univ_iff_forall]
  intro k
  fin_cases k
  · exact Or.inl ⟨0, h₀⟩
  · exact Or.inr rfl
  · exact Or.inl ⟨1, h₂⟩

/-! ### A non-example -/

/-- `Δ[1]` is not a categorical interval at `1` and `0`: its right mapping space from `1` to `0`
has no vertex. -/
theorem not_isCategoricalInterval_stdSimplex_one_zero :
    ¬ IsCategoricalInterval (Δ[1] : SSet.{u}) (stdSimplex.obj₀Equiv.symm 1)
      (stdSimplex.obj₀Equiv.symm 0) := by
  intro h
  obtain ⟨v⟩ := nonempty_of_rlp_terminal_from h.rlp_rightMappingSpace_self
  have := (LeanFormalizations.Quasicategories.nonempty_rightMappingSpace_stdSimplex_vertices_iff
    (1 : Fin 2) 0).1 ⟨(rightMappingSpaceIso _ _).hom.app _ v⟩
  exact absurd this (by decide)

end

end CategoricalIntervalsTests

/-! The tests above do not name these declarations directly. Resolving their names
checks that they stay available through this file's imports. -/
example : List Lean.Name := [
  ``CategoricalIntervalsTests.isCategoricalInterval_horn,
  ``CategoricalIntervalsTests.not_rlp_rightMappingSpace_horn,
  ``CategoricalIntervalsTests.not_isCategoricalInterval_stdSimplex_one_zero,
  ``HigherToposTheory.isCategoricalInterval_rightMappingWeight,
  ``HigherToposTheory.IsCategoricalInterval.iff_of_innerAnodyneExtensions,
  ``HigherToposTheory.IsCategoricalInterval.mk',
  ``HigherToposTheory.IsCategoricalInterval.mk_of_isWeaklyContractible,
  ``HigherToposTheory.IsCategoricalInterval.iff_of_quasicategory,
  ``HigherToposTheory.IsCategoricalInterval.isWeaklyContractible_nerve_categoryOfSimplices,
  ``HigherToposTheory.IsCategoricalInterval.of_innerAnodyneExtensions_stdSimplex,
  ``HigherToposTheory.isCategoricalInterval_stdSimplex,
  ``HigherToposTheory.isWeaklyContractible_realizedHom_stdSimplex,
  ``HigherToposTheory.rlp_terminal_from_rightMappingSpace_iff_of_categoricalEquivalences,
  ``HigherToposTheory.innerAnodyneExtensions_rightMappingWeightEdge,
  ``HigherToposTheory.rightMappingWeightEdge_app_zero,
  ``HigherToposTheory.rightMappingWeightEdge_app_one]
