import HigherToposTheory

/-! HTT Definition 1.2.12.1 as weak contractibility of coherent Homs, the reduction of
Proposition 2.2.4.1 to its first factor, and the conditional forms of Corollary 1.2.12.5,
through the public import. Run with
`lake env lean -DwarningAsError=true tests/HFinalContractibility.lean` after building the Book.

The witnesses are the two vertices of Δ[1]: vertex 1 is final in both senses and vertex 0 in
neither, so the two notions agree there without any hypothesis on Proposition 2.2.4.1. At
vertex 1 the map of Proposition 2.2.4.1 is a geometric weak equivalence from every vertex,
so (c) and its `f′` form are instantiated there with a proved hypothesis. The last vertex
of every Δ[n] has a right anodyne inclusion, which recovers its strong finality. -/

open CategoryTheory Limits Opposite HigherToposTheory SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison
open scoped Simplicial

universe u

namespace HFinalContractibilityTests

noncomputable section

private abbrev v (i : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm i

/-! (a) on Δ[1]. -/

-- Every coherent Hom into vertex 1 is weakly contractible.
example (x : (Δ[1] : SSet.{u}) _⦋0⦌) : simplicialGeometricWeakEquivalences
    (stdSimplex.isTerminalObj₀.from
      (realizedHom coherentRealization coherentRealizationObjectsIso x (v.{u} 1))) :=
  (SimplicialMap.isHFinal_iff_weakEquivalence _).1 isHFinal_stdSimplex_one x

-- In particular the coherent Hom along the nondegenerate edge.
example : simplicialGeometricWeakEquivalences (stdSimplex.isTerminalObj₀.from
    (realizedHom coherentRealization coherentRealizationObjectsIso (v.{u} 0) (v.{u} 1))) :=
  (SimplicialMap.isHFinal_iff_weakEquivalence _).1 isHFinal_stdSimplex_one _

-- Not every coherent Hom into vertex 0 is weakly contractible.
example : ¬ ∀ x : (Δ[1] : SSet.{u}) _⦋0⦌, simplicialGeometricWeakEquivalences
    (stdSimplex.isTerminalObj₀.from
      (realizedHom coherentRealization coherentRealizationObjectsIso x (v.{u} 0))) :=
  fun h ↦ not_isHFinal_stdSimplex_zero ((SimplicialMap.isHFinal_iff_weakEquivalence _).2 h)

-- The condition is the Book's weak contractibility (HTT p. 19), as used for Theorem 4.1.3.1.
example {X : SSet.{u}} (y : X _⦋0⦌) :
    SimplicialMap.IsHFinal y ↔ ∀ x : X _⦋0⦌,
      HigherToposTheory.IsWeaklyContractible
        (realizedHom coherentRealization coherentRealizationObjectsIso x y) :=
  SimplicialMap.isHFinal_iff_weakEquivalence y

-- Every standard simplex is a final object of H.
example (n : SimplexCategory) :
    Nonempty (IsTerminal (toSimplicialGeometricHomotopyCategory.{u}.obj (stdSimplex.obj n))) :=
  (nonempty_isTerminal_toSimplicialGeometricHomotopyCategory_obj_iff _).2
    (simplicialGeometricWeakEquivalences_stdSimplex _)

-- The simplicial-category form, on the actual coherent realization of Δ[1].
example (d : coherentRealization.{u}.obj Δ[1]) (x : coherentRealization.{u}.obj Δ[1])
    (h : IsHFinal x) :
    simplicialGeometricWeakEquivalences (stdSimplex.isTerminalObj₀.from (d ⟶[SSet.{u}] x)) :=
  (isHFinal_iff_weakEquivalence x).1 h d

/-! Agreement with strong finality on Δ[1], with no hypothesis on Proposition 2.2.4.1. -/

example (i : Fin 2) : SimplicialMap.IsHFinal (v.{u} i) ↔ IsFinal (Δ[1] : SSet.{u}) (v.{u} i) := by
  fin_cases i
  · exact iff_of_false not_isHFinal_stdSimplex_zero not_isFinal_stdSimplexOne_zero
  · exact iff_of_true isHFinal_stdSimplex_one isFinal_stdSimplexOne_one

/-! A weakly contractible right mapping space has a trivial Kan fibration to the point. -/

example {S : SSet.{u}} [S.Quasicategory] (x y : S _⦋0⦌) :
    simplicialGeometricWeakEquivalences
        (stdSimplex.isTerminalObj₀.from (HigherToposTheory.rightMappingSpace x y)) ↔
      trivialKanFibrations (terminal.from (HigherToposTheory.rightMappingSpace x y)) :=
  have := HigherToposTheory.rightMappingSpace_kanComplex x y
  simplicialGeometricWeakEquivalences_toPoint_iff_trivialKanFibrations _

/-! (b) and (c) instantiated on the quasicategory Δ[1]. -/

example (x y : (Δ[1] : SSet.{u}) _⦋0⦌) :
    simplicialGeometricWeakEquivalences (rightMappingComparison x y) ↔
      simplicialGeometricWeakEquivalences (Straightening.fiberToStraightening coherentRealization
        coherentRealizationObjectsIso (Straightening.sliceProjection y) x) :=
  simplicialGeometricWeakEquivalences_rightMappingComparison_iff x y

-- At a vertex of a quasicategory that is final in both senses, the map of Proposition 2.2.4.1
-- into it is a geometric weak equivalence: Proposition 2.2.2.7 and 2-out-of-3 against the
-- weakly contractible coherent Hom and right mapping space.
theorem rightMappingComparison_of_isFinal_of_isHFinal {S : SSet.{u}} [S.Quasicategory]
    {y : S _⦋0⦌} (hF : IsFinal S y) (hH : SimplicialMap.IsHFinal y) (x : S _⦋0⦌) :
    simplicialGeometricWeakEquivalences (HigherToposTheory.rightMappingComparison x y) := by
  have := HigherToposTheory.rightMappingSpace_kanComplex x y
  have hK : simplicialGeometricWeakEquivalences
      (stdSimplex.isTerminalObj₀.from (HigherToposTheory.rightMappingSpace x y)) :=
    (simplicialGeometricWeakEquivalences_toPoint_iff_trivialKanFibrations _).2
      (((isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection y).1 hF |>
        (trivialKanFibrations_simplicialOvercategoryProjection_iff_rightMappingSpace y).1) x)
  have hT := (SimplicialMap.isHFinal_iff_weakEquivalence y).1 hH x
  have hp := coherentRightMappingProjection_geometricWeakEquivalence
    (HigherToposTheory.rightMappingSpace x y)
  rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map] at hK hT hp ⊢
  have e : coherentRightMappingProjection.app (HigherToposTheory.rightMappingSpace x y) ≫
      stdSimplex.isTerminalObj₀.from _ =
      HigherToposTheory.rightMappingComparison x y ≫ stdSimplex.isTerminalObj₀.from _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  have h2 : IsIso (toKanHomotopyCategory.map (HigherToposTheory.rightMappingComparison x y ≫
      stdSimplex.isTerminalObj₀.from _)) := by
    rw [← e, Functor.map_comp]; exact @IsIso.comp_isIso _ _ _ _ _ _ _ hp hK
  rw [Functor.map_comp] at h2
  exact IsIso.of_isIso_comp_right _ (toKanHomotopyCategory.map (stdSimplex.isTerminalObj₀.from _))

-- So the hypothesis of (c) holds at vertex 1 of Δ[1], and (c) is not vacuous there.
theorem rightMappingComparison_stdSimplexOne_one (x : (Δ[1] : SSet.{u}) _⦋0⦌) :
    simplicialGeometricWeakEquivalences (rightMappingComparison x (v.{u} 1)) :=
  rightMappingComparison_of_isFinal_of_isHFinal isFinal_stdSimplexOne_one isHFinal_stdSimplex_one x

-- (c) at vertex 1, with that proved hypothesis.
example : SimplicialMap.IsHFinal (v.{u} 1) ↔ IsFinal (Δ[1] : SSet.{u}) (v.{u} 1) :=
  SimplicialMap.isHFinal_iff_isFinal_of_rightMappingComparison _
    rightMappingComparison_stdSimplexOne_one

-- Its `f′` form at vertex 1, with the hypothesis on the first factor derived through (b).
example : SimplicialMap.IsHFinal (v.{u} 1) ↔ IsFinal (Δ[1] : SSet.{u}) (v.{u} 1) :=
  SimplicialMap.isHFinal_iff_isFinal_of_fiberToStraightening _ fun x ↦
    (simplicialGeometricWeakEquivalences_rightMappingComparison_iff x _).1
      (rightMappingComparison_stdSimplexOne_one x)

-- At vertex 0 the hypothesis on the first factor gives the expected failure of finality.
example (h : ∀ x, simplicialGeometricWeakEquivalences
    (Straightening.fiberToStraightening coherentRealization coherentRealizationObjectsIso
      (Straightening.sliceProjection (v.{u} 0)) x)) :
    ¬ SimplicialMap.IsHFinal (v.{u} 0) := fun hH ↦
  not_isFinal_stdSimplexOne_zero ((SimplicialMap.isHFinal_iff_isFinal_of_fiberToStraightening _ h).1 hH)

/-! (d) The last vertex of a standard simplex. -/

-- Its inclusion is right anodyne, so it is strongly final.
example (n : ℕ) :
    IsFinal (Δ[n] : SSet.{u}) (stdSimplex.obj₀Equiv.symm (Fin.last n)) :=
  isFinal_of_rightAnodyneExtensions_point
    ((isRightAnodyne_iff_rightAnodyneExtensions _).1 (isRightAnodyne_const_stdSimplex_last n))

-- For n = 1 this is vertex 1.
example : IsFinal (Δ[1] : SSet.{u}) (v.{u} 1) :=
  isFinal_of_rightAnodyneExtensions_point
    ((isRightAnodyne_iff_rightAnodyneExtensions _).1 (isRightAnodyne_const_stdSimplex_last 1))

-- Given Proposition 2.2.4.1 for every quasicategory, it is also final.
example (n : ℕ) (h : ∀ (S : SSet.{u}) [S.Quasicategory] (x y : S _⦋0⦌),
      simplicialGeometricWeakEquivalences (rightMappingComparison x y)) :
    SimplicialMap.IsHFinal (stdSimplex.obj₀Equiv.{u}.symm (Fin.last n) : (Δ[n] : SSet.{u}) _⦋0⦌) :=
  SimplicialMap.isHFinal_of_isFinal_of_rightMappingComparison
    (isFinal_of_rightAnodyneExtensions_point
      ((isRightAnodyne_iff_rightAnodyneExtensions _).1 (isRightAnodyne_const_stdSimplex_last n))) h

#print axioms nonempty_isTerminal_toSimplicialGeometricHomotopyCategory_obj_iff
#print axioms isHFinal_iff_weakEquivalence
#print axioms SimplicialMap.isHFinal_iff_weakEquivalence
#print axioms simplicialGeometricWeakEquivalences_toPoint_iff_trivialKanFibrations
#print axioms simplicialGeometricWeakEquivalences_realizedHom_toPoint_iff
#print axioms simplicialGeometricWeakEquivalences_rightMappingComparison_iff
#print axioms SimplicialMap.isHFinal_iff_isFinal_of_rightMappingComparison
#print axioms SimplicialMap.isHFinal_iff_isFinal_of_fiberToStraightening
#print axioms isFinal_of_rightAnodyneExtensions_point
#print axioms SimplicialMap.isHFinal_of_isFinal_of_rightMappingComparison
#print axioms SimplicialMap.isHFinal_of_isFinal_of_fiberToStraightening

end

end HFinalContractibilityTests
