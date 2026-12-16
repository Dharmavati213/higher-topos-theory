import HigherToposTheory

/-! Concrete witnesses for HTT Remark 1.2.12.2 through the public import. Run with
`lake env lean -DwarningAsError=true tests/HFinalInvariance.lean` after building the Book.

Final and initial vertices of Δ[1] move along the isomorphism with the nerve of the
two-element chain. The vertex `2` of the inner horn Λ[2, 1] is final, because the horn
inclusion is a categorical equivalence and `2` is final in Δ[2], although it is not strongly
final (Remark 1.2.12.8). In the simplicial set of Remark 1.2.12.8 whose vertices `0` and `1`
are isomorphic in the homotopy category, both are final although only `0` is strongly final.
Sections (b), (c) and (d) use the Book's proof of Proposition 2.2.4.1. Finally the vertices of
Δ[1] keep or lack finality in the coherent realization C[Δ[1]], in its geometric realization
and in the singular complex of that. -/

open CategoryTheory Limits Opposite HigherToposTheory SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison
open scoped Simplicial

universe u

namespace HFinalInvarianceTests

noncomputable section

private abbrev v (i : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm i

private abbrev w (i : Fin 3) : (Δ[2] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm i

/-- The Book's proof of Proposition 2.2.4.1, in the form the conditional statements take. -/
private theorem rightMappingComparison_all :
    ∀ (S : SSet.{u}) [S.Quasicategory] (a b : S _⦋0⦌),
      simplicialGeometricWeakEquivalences (rightMappingComparison a b) :=
  fun _ _ a b ↦ simplicialGeometricWeakEquivalences_rightMappingComparison a b

/-! (a) An isomorphism of simplicial sets carries final and initial vertices. -/

example : SimplicialMap.IsHFinal ((stdSimplex.isoNerve.{u} 1).hom.app (op ⦋0⦌) (v 1)) :=
  (SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence
    (SimplicialMap.IsCategoricalEquivalence.of_isIso _) _).2 isHFinal_stdSimplex_one

example : ¬ SimplicialMap.IsHFinal ((stdSimplex.isoNerve.{u} 1).hom.app (op ⦋0⦌) (v 0)) :=
  fun h ↦ not_isHFinal_stdSimplex_zero ((SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence
    (SimplicialMap.IsCategoricalEquivalence.of_isIso _) _).1 h)

example : SimplicialMap.IsHInitial ((stdSimplex.isoNerve.{u} 1).hom.app (op ⦋0⦌) (v 0)) :=
  (SimplicialMap.isHInitial_iff_of_isCategoricalEquivalence
    (SimplicialMap.IsCategoricalEquivalence.of_isIso _) _).2 isHInitial_stdSimplex_zero

example : ¬ SimplicialMap.IsHInitial ((stdSimplex.isoNerve.{u} 1).hom.app (op ⦋0⦌) (v 1)) :=
  fun h ↦ not_isHInitial_stdSimplex_one ((SimplicialMap.isHInitial_iff_of_isCategoricalEquivalence
    (SimplicialMap.IsCategoricalEquivalence.of_isIso _) _).1 h)

/-! (b) The inner horn inclusion `Λ[2, 1] ⟶ Δ[2]` is a categorical equivalence. -/

private theorem isHFinal_two : SimplicialMap.IsHFinal (w.{u} 2) :=
  SimplicialMap.isHFinal_of_isFinal_of_rightMappingComparison isFinal_stdSimplex_two_two
    rightMappingComparison_all

-- The horn inclusion sends the vertex `2` of the horn to the vertex `2` of Δ[2].
example : (Λ[2, 1].ι : (Λ[2, 1] : SSet.{u}) ⟶ Δ[2]).app (op ⦋0⦌) (innerHornTwoOneVertex 2) =
    w 2 :=
  rfl

-- So `2` is final in the horn, which is not an ∞-category ...
example : SimplicialMap.IsHFinal (innerHornTwoOneVertex.{u} 2) :=
  (SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence
    SimplicialMap.isCategoricalEquivalence_horn_two_one _).1 isHFinal_two

-- ... but it is not strongly final there.
example : ¬ IsFinal (Λ[2, 1] : SSet.{u}) (innerHornTwoOneVertex 2) :=
  not_isFinal_horn_two_one_two

-- The same conclusion from the shared Joyal equivalences.
example : SimplicialMap.IsHFinal (innerHornTwoOneVertex.{u} 2) :=
  (SimplicialMap.isHFinal_iff_of_categoricalEquivalences_of_rightMappingComparison
    rightMappingComparison_all
    (innerAnodyneExtensions.categoricalEquivalence
      (innerAnodyneExtensions.horn_ι (by decide) (by decide))) _).1 isHFinal_two

-- The geometric realization of C[Λ[2, 1] ⟶ Δ[2]] is an equivalence of topological categories.
example (x : cgRealizationEnrichment (coherentRealization.obj (Λ[2, 1] : SSet.{u}))) :
    TopologicalCategory.IsHFinal ((cgRealizationEnrichedFunctor
        (coherentRealization.map (Λ[2, 1].ι : (Λ[2, 1] : SSet.{u}) ⟶ Δ[2]))).obj x) ↔
      TopologicalCategory.IsHFinal x :=
  TopologicalCategory.isHFinal_iff_of_isGeometricEquivalence
    ((SimplicialMap.isCategoricalEquivalence_iff_topological _).1
      SimplicialMap.isCategoricalEquivalence_horn_two_one) x

example (x : cgRealizationEnrichment (coherentRealization.obj (Λ[2, 1] : SSet.{u}))) :
    TopologicalCategory.IsHInitial ((cgRealizationEnrichedFunctor
        (coherentRealization.map (Λ[2, 1].ι : (Λ[2, 1] : SSet.{u}) ⟶ Δ[2]))).obj x) ↔
      TopologicalCategory.IsHInitial x :=
  TopologicalCategory.isHInitial_iff_of_isGeometricEquivalence
    ((SimplicialMap.isCategoricalEquivalence_iff_topological _).1
      SimplicialMap.isCategoricalEquivalence_horn_two_one) x

/-! (c) Every Joyal equivalence preserves and reflects final and initial vertices. -/

example {X Y : SSet.{u}} {f : X ⟶ Y} (hf : categoricalEquivalences f) (y : X _⦋0⦌) :
    SimplicialMap.IsHFinal (f.app (op ⦋0⦌) y) ↔ SimplicialMap.IsHFinal y :=
  SimplicialMap.isHFinal_iff_of_categoricalEquivalences_of_rightMappingComparison
    rightMappingComparison_all hf y

example {X Y : SSet.{u}} {f : X ⟶ Y} (hf : categoricalEquivalences f) (x : X _⦋0⦌) :
    SimplicialMap.IsHInitial (f.app (op ⦋0⦌) x) ↔ SimplicialMap.IsHInitial x :=
  SimplicialMap.isHInitial_iff_of_categoricalEquivalences_of_rightMappingComparison
    rightMappingComparison_all hf x

/-! (d) Isomorphic vertices are final together, unlike strongly final vertices. -/

example : ∃ (X : SSet.{u}) (x y : X _⦋0⦌), ¬ X.Quasicategory ∧
    Nonempty (SSet.HomotopyCategory.mk x ≅ SSet.HomotopyCategory.mk y) ∧
    SimplicialMap.IsHFinal x ∧ SimplicialMap.IsHFinal y ∧ IsFinal X x ∧ ¬ IsFinal X y := by
  obtain ⟨X, x, y, hq, ⟨e⟩, hx, hy⟩ := exists_not_quasicategory_iso_isFinal_not_isFinal.{u}
  have hx' := SimplicialMap.isHFinal_of_isFinal_of_rightMappingComparison hx
    rightMappingComparison_all
  exact ⟨X, x, y, hq, ⟨e⟩, hx', (SimplicialMap.isHFinal_iff_of_homotopyCategoryIso e).1 hx', hx,
    hy⟩

/-! (e) Change of model on C[Δ[1]]. -/

private abbrev c (i : Fin 2) : coherentRealization.{u}.obj Δ[1] :=
  vertex coherentRealization coherentRealizationObjectsIso (v i)

private abbrev T : TopologicalCategory.{u, u} :=
  cgRealizationEnrichment (coherentRealization.obj Δ[1])

-- In the simplicial category C[Δ[1]].
example : IsHFinal (c.{u} 1) := (SimplicialMap.isHFinal_iff_simplicial _).1 isHFinal_stdSimplex_one

example : ¬ IsHFinal (c.{u} 0) :=
  fun h ↦ not_isHFinal_stdSimplex_zero ((SimplicialMap.isHFinal_iff_simplicial _).2 h)

example : IsHInitial (c.{u} 0) :=
  (SimplicialMap.isHInitial_iff_simplicial _).1 isHInitial_stdSimplex_zero

-- In the topological category |C[Δ[1]]|.
example : TopologicalCategory.IsHFinal (C := T.{u}) (c 1) :=
  (SimplicialMap.isHFinal_iff_topological _).1 isHFinal_stdSimplex_one

example : ¬ TopologicalCategory.IsHFinal (C := T.{u}) (c 0) :=
  fun h ↦ not_isHFinal_stdSimplex_zero ((SimplicialMap.isHFinal_iff_topological _).2 h)

example : TopologicalCategory.IsHInitial (C := T.{u}) (c 0) :=
  (SimplicialMap.isHInitial_iff_topological _).1 isHInitial_stdSimplex_zero

example : ¬ TopologicalCategory.IsHInitial (C := T.{u}) (c 1) :=
  fun h ↦ not_isHInitial_stdSimplex_one ((SimplicialMap.isHInitial_iff_topological _).2 h)

-- In the simplicial category Sing |C[Δ[1]]|.
example : IsHFinal (C := singularEnrichment T.{u}) (c 1) :=
  (TopologicalCategory.isHFinal_iff_singular _).1
    ((SimplicialMap.isHFinal_iff_topological _).1 isHFinal_stdSimplex_one)

example : ¬ IsHFinal (C := singularEnrichment T.{u}) (c 0) :=
  fun h ↦ not_isHFinal_stdSimplex_zero ((SimplicialMap.isHFinal_iff_topological _).2
    ((TopologicalCategory.isHFinal_iff_singular _).2 h))

example : IsHInitial (C := singularEnrichment T.{u}) (c 0) :=
  (TopologicalCategory.isHInitial_iff_singular _).1
    ((SimplicialMap.isHInitial_iff_topological _).1 isHInitial_stdSimplex_zero)

example : ¬ IsHInitial (C := singularEnrichment T.{u}) (c 1) :=
  fun h ↦ not_isHInitial_stdSimplex_one ((SimplicialMap.isHInitial_iff_topological _).2
    ((TopologicalCategory.isHInitial_iff_singular _).2 h))

-- The enriched unit C[Δ[1]] ⟶ Sing |C[Δ[1]]| is an equivalence of simplicial categories.
example : IsHFinal ((cgEnrichmentUnit (coherentRealization.{u}.obj Δ[1])).obj (c 1)) :=
  (isHFinal_iff_of_isGeometricEquivalence (cgEnrichmentUnit_isGeometricEquivalence _) _).2
    ((SimplicialMap.isHFinal_iff_simplicial _).1 isHFinal_stdSimplex_one)

example : IsHInitial ((cgEnrichmentUnit (coherentRealization.{u}.obj Δ[1])).obj (c 0)) :=
  (isHInitial_iff_of_isGeometricEquivalence (cgEnrichmentUnit_isGeometricEquivalence _) _).2
    ((SimplicialMap.isHInitial_iff_simplicial _).1 isHInitial_stdSimplex_zero)

end

end HFinalInvarianceTests
