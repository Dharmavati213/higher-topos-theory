import HigherToposTheory.Chapter4.CoherentNerveCounitEquivalence

/-! Concrete witnesses for HTT Theorem 2.2.0.1, Theorem 1.1.5.13 and the passage to the nerve in
Remark 1.2.12.2. Run with
`lake env lean -DwarningAsError=true Examples/CoherentNerveCounitEquivalence.lean` after building
the Book.

The topological category `T` is the geometric realization |C[Δ[1]]| of the coherent realization
of Δ[1], and `K` is the simplicial category Sing |C[Δ[1]]| obtained by taking singular complexes
of its hom spaces. Every hom object of `K` is a Kan complex. The counits C[N(K)] ⟶ K and
|C[N(T)]| ⟶ T are equivalences. The vertex `1` of Δ[1] is final and not initial, and the vertex
`0` is initial and not final. The same holds for the corresponding objects of `K` and `T`, and
the results of this module carry this to the vertices of the coherent nerve N(K) and of the
topological nerve N(T). -/

open CategoryTheory EnrichedCategory HigherToposTheory SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison
open scoped Simplicial

universe u

namespace CoherentNerveCounitEquivalenceTests

noncomputable section

private abbrev v (i : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm i

private abbrev c (i : Fin 2) : coherentRealization.{u}.obj Δ[1] :=
  vertex coherentRealization coherentRealizationObjectsIso (v i)

/-- The topological category |C[Δ[1]]|. -/
private abbrev T : TopologicalCategory.{u, u} :=
  cgRealizationEnrichment (coherentRealization.obj Δ[1])

/-- The locally Kan simplicial category Sing |C[Δ[1]]|. -/
private abbrev K : SmallSimplicialCategory.{u} := cgSingularEnrichmentFunctor.obj T

private instance (a b : K.{u}) : (a ⟶[SSet.{u}] b).KanComplex :=
  singularEnrichmentHom_kanComplex T a b

/-! (a) The counits are equivalences. -/

-- Theorem 2.2.0.1 for `K` on the hom object from `0` to `1`.
example : simplicialGeometricWeakEquivalences
    ((coherentRealizationAdjunction.counit.app K.{u}).map
      (vertex coherentRealization coherentRealizationObjectsIso
        ((coherentNerveVertexEquiv K).symm (c 0)))
      (vertex coherentRealization coherentRealizationObjectsIso
        ((coherentNerveVertexEquiv K).symm (c 1)))) :=
  coherentNerveCounit_geometricWeakEquivalence K (c 0) (c 1)

example :
    SimplicialFunctor.IsGeometricEquivalence (coherentRealizationAdjunction.counit.app K.{u}) :=
  coherentNerveCounit_isGeometricEquivalence K

-- Theorem 1.1.5.13 for `T` on the hom space from `0` to `1`, which is nonempty.
example : cgWeakEquivalences
    ((topologicalCoherentRealizationAdjunction.counit.app T.{u}).map
      (vertex coherentRealization coherentRealizationObjectsIso
        ((topologicalNerveVertexEquiv T).symm (c 0)))
      (vertex coherentRealization coherentRealizationObjectsIso
        ((topologicalNerveVertexEquiv T).symm (c 1)))) :=
  topologicalCoherentRealizationCounit_weakEquivalence T (c 0) (c 1)

-- Theorem 1.1.5.13 for `T` on the hom space from `1` to `0`, which is empty.
example : cgWeakEquivalences
    ((topologicalCoherentRealizationAdjunction.counit.app T.{u}).map
      (vertex coherentRealization coherentRealizationObjectsIso
        ((topologicalNerveVertexEquiv T).symm (c 1)))
      (vertex coherentRealization coherentRealizationObjectsIso
        ((topologicalNerveVertexEquiv T).symm (c 0)))) :=
  topologicalCoherentRealizationCounit_weakEquivalence T (c 1) (c 0)

example : EnrichedEquivalence.IsEquivalence
    (geometricHomotopyFunctor (topologicalCoherentRealizationAdjunction.counit.app T.{u})) :=
  topologicalCoherentRealizationCounit_isGeometricEquivalence T

/-! (b) Final and initial objects of `K` and `T`, from those of Δ[1]. -/

private theorem isHFinal_T_one : TopologicalCategory.IsHFinal (C := T.{u}) (c 1) :=
  (SimplicialMap.isHFinal_iff_topological _).1 isHFinal_stdSimplex_one

private theorem not_isHFinal_T_zero : ¬ TopologicalCategory.IsHFinal (C := T.{u}) (c 0) :=
  fun h ↦ not_isHFinal_stdSimplex_zero ((SimplicialMap.isHFinal_iff_topological _).2 h)

private theorem isHInitial_T_zero : TopologicalCategory.IsHInitial (C := T.{u}) (c 0) :=
  (SimplicialMap.isHInitial_iff_topological _).1 isHInitial_stdSimplex_zero

private theorem not_isHInitial_T_one : ¬ TopologicalCategory.IsHInitial (C := T.{u}) (c 1) :=
  fun h ↦ not_isHInitial_stdSimplex_one ((SimplicialMap.isHInitial_iff_topological _).2 h)

/-! (c) Passing from `K` to its coherent nerve N(K). -/

example : SimplicialMap.IsHFinal ((coherentNerveVertexEquiv K.{u}).symm (c 1)) :=
  (isHFinal_iff_isHFinal_coherentNerve K _).1
    ((TopologicalCategory.isHFinal_iff_singular _).1 isHFinal_T_one)

example : ¬ SimplicialMap.IsHFinal ((coherentNerveVertexEquiv K.{u}).symm (c 0)) :=
  fun h ↦ not_isHFinal_T_zero ((TopologicalCategory.isHFinal_iff_singular _).2
    ((isHFinal_iff_isHFinal_coherentNerve K _).2 h))

example : SimplicialMap.IsHInitial ((coherentNerveVertexEquiv K.{u}).symm (c 0)) :=
  (isHInitial_iff_isHInitial_coherentNerve K _).1
    ((TopologicalCategory.isHInitial_iff_singular _).1 isHInitial_T_zero)

example : ¬ SimplicialMap.IsHInitial ((coherentNerveVertexEquiv K.{u}).symm (c 1)) :=
  fun h ↦ not_isHInitial_T_one ((TopologicalCategory.isHInitial_iff_singular _).2
    ((isHInitial_iff_isHInitial_coherentNerve K _).2 h))

/-! (d) Passing from `T` to its topological nerve N(T). -/

example : SimplicialMap.IsHFinal ((topologicalNerveVertexEquiv T.{u}).symm (c 1)) :=
  (TopologicalCategory.isHFinal_iff_isHFinal_topologicalNerve T _).1 isHFinal_T_one

example : ¬ SimplicialMap.IsHFinal ((topologicalNerveVertexEquiv T.{u}).symm (c 0)) :=
  fun h ↦ not_isHFinal_T_zero
    ((TopologicalCategory.isHFinal_iff_isHFinal_topologicalNerve T _).2 h)

example : SimplicialMap.IsHInitial ((topologicalNerveVertexEquiv T.{u}).symm (c 0)) :=
  (TopologicalCategory.isHInitial_iff_isHInitial_topologicalNerve T _).1 isHInitial_T_zero

example : ¬ SimplicialMap.IsHInitial ((topologicalNerveVertexEquiv T.{u}).symm (c 1)) :=
  fun h ↦ not_isHInitial_T_one
    ((TopologicalCategory.isHInitial_iff_isHInitial_topologicalNerve T _).2 h)

end

end CoherentNerveCounitEquivalenceTests
