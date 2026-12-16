import HigherToposTheory

/-!
Root-import regressions for the comparison of the category of simplices `Δ/K` with Mathlib's
comma category `CostructuredArrow SSet.stdSimplex K`, adapted from the Lean check that
hora-algebra posted in the review of Book PR #252.
Run with `lake env lean -DwarningAsError=true tests/CategoryOfSimplicesComma.lean`
after building the Book.
-/

open CategoryTheory Limits MorphismProperty SSet
open HigherToposTheory
open scoped Simplicial

universe u

namespace CategoryOfSimplicesCommaTests
noncomputable section

/-! ### The equivalence for `Δ[2]` -/

/-- The face `d⁰ : Δ[1] ⟶ Δ[2]` as a morphism of `Δ/Δ[2]` to the top simplex. -/
abbrev face :
    CategoryOfSimplices.mk (stdSimplex.{u}.map (SimplexCategory.δ (0 : Fin 3))) ⟶
      CategoryOfSimplices.mk (𝟙 (Δ[2] : SSet.{u})) :=
  CategoryOfSimplices.homMk (stdSimplex.map (SimplexCategory.δ 0)) (Category.comp_id _)

example : CategoryOfSimplices (Δ[2] : SSet.{u}) ≌ CostructuredArrow stdSimplex.{u} Δ[2] :=
  CategoryOfSimplices.commaEquivalence _

-- The comparison sends the face of standard simplices to the face map of the simplex category.
example : ((CategoryOfSimplices.toComma (Δ[2] : SSet.{u})).map face).left = SimplexCategory.δ 0 :=
  stdSimplex.fullyFaithful.preimage_map _

example : ((CategoryOfSimplices.commaEquivalence (Δ[2] : SSet.{u})).functor.map face).left =
    SimplexCategory.δ 0 := by
  simp [CategoryOfSimplices.toComma_map_left]

-- The objects over `⦋1⦌` and `⦋2⦌`.
example : ((CategoryOfSimplices.toComma (Δ[2] : SSet.{u})).obj
    (CategoryOfSimplices.mk (𝟙 (Δ[2] : SSet.{u})))).left = ⦋2⦌ := by
  simp

example : ((CategoryOfSimplices.toComma (Δ[2] : SSet.{u})).obj
    (CategoryOfSimplices.mk (stdSimplex.{u}.map (SimplexCategory.δ (0 : Fin 3))))).hom =
      stdSimplex.map (SimplexCategory.δ 0) := by
  simp

-- The inverse comparison sends the face map back to the face of standard simplices.
example : (CategoryOfSimplices.fromComma (Δ[2] : SSet.{u})).map
    ((CategoryOfSimplices.toComma (Δ[2] : SSet.{u})).map face) = face := by
  ext : 1
  simp

-- The two comparisons are mutually inverse on objects by `rfl`.
example (x : CategoryOfSimplices (Δ[2] : SSet.{u})) :
    (CategoryOfSimplices.fromComma _).obj ((CategoryOfSimplices.toComma _).obj x) = x :=
  rfl

example (x : CostructuredArrow stdSimplex.{u} (Δ[2] : SSet.{u})) :
    (CategoryOfSimplices.toComma _).obj ((CategoryOfSimplices.fromComma _).obj x) = x :=
  rfl

/-! ### The comparison functors are equivalences -/

section Instances

variable (K : SSet.{u})

example : (CategoryOfSimplices.toComma K).Full := inferInstance
example : (CategoryOfSimplices.toComma K).Faithful := inferInstance
example : (CategoryOfSimplices.toComma K).EssSurj := inferInstance
example : (CategoryOfSimplices.toComma K).IsEquivalence := inferInstance
example : (CategoryOfSimplices.fromComma K).IsEquivalence := inferInstance

-- Hence both comparisons are final and initial.
example : (CategoryOfSimplices.toComma K).Final := inferInstance
example : (CategoryOfSimplices.toComma K).Initial := inferInstance
example : (CategoryOfSimplices.fromComma K).Final := inferInstance

-- A colimit over the comma category, such as a pointwise left Kan extension along the standard
-- simplex functor, is a colimit over `Δ/K`.
example (F : CostructuredArrow stdSimplex.{u} K ⥤ SSet.{u}) :
    colimit (CategoryOfSimplices.toComma K ⋙ F) ≅ colimit F :=
  Functor.Final.colimitIso (CategoryOfSimplices.toComma K) F

-- A diagram of small categories indexed by the comma category has a colimit, because `Cat` has
-- colimits indexed by `Δ/K` and `toComma K` is final.
example (G : CostructuredArrow stdSimplex.{u} K ⥤ Cat.{u, u}) : HasColimit G :=
  Functor.Final.hasColimit_of_comp (CategoryOfSimplices.toComma K)

end Instances

/-! ### Naturality in the simplicial set -/

section Naturality

variable {K L : SSet.{u}} (f : K ⟶ L)

example : CategoryOfSimplices.toComma K ⋙ CostructuredArrow.map f =
    CategoryOfSimplices.map f ⋙ CategoryOfSimplices.toComma L :=
  CategoryOfSimplices.toComma_comp_costructuredArrowMap f

example : CategoryOfSimplices.fromComma K ⋙ CategoryOfSimplices.map f =
    CostructuredArrow.map f ⋙ CategoryOfSimplices.fromComma L :=
  CategoryOfSimplices.fromComma_comp_map f

-- For the inclusion of the face `d⁰ : Δ[1] ⟶ Δ[2]`, the comparisons commute with postcomposition.
example : CategoryOfSimplices.toComma (Δ[1] : SSet.{u}) ⋙
    CostructuredArrow.map (stdSimplex.map (SimplexCategory.δ (0 : Fin 3))) =
      CategoryOfSimplices.map (stdSimplex.map (SimplexCategory.δ 0)) ⋙
        CategoryOfSimplices.toComma Δ[2] :=
  rfl

example (x : CategoryOfSimplices K) :
    (CostructuredArrow.map f).obj ((CategoryOfSimplices.toComma K).obj x) =
      (CategoryOfSimplices.toComma L).obj ((CategoryOfSimplices.map f).obj x) :=
  rfl

end Naturality

/-! ### The comma model with morphisms in `Type u` -/

example (K : SSet.{u}) : SmallCategory (CategoryOfSimplices.SmallComma K) := inferInstance

example (K : SSet.{u}) : CategoryOfSimplices K ≌ CategoryOfSimplices.SmallComma K :=
  CategoryOfSimplices.smallCommaEquivalence K

example (K : SSet.{u}) :
    (CategoryOfSimplices.smallCommaEquivalence K).functor =
      CategoryOfSimplices.toComma K ⋙ ULiftHom.up :=
  rfl

/-! ### Trivially fibrant simplicial sets -/

-- The point lifts against every map.
example : IsWeaklyContractible (nerve (CategoryOfSimplices.SmallComma (Δ[0] : SSet.{u}))) := by
  have : IsIso (terminal.from (Δ[0] : SSet.{u})) :=
    isIso_of_isTerminal stdSimplex.isTerminalObj₀ terminalIsTerminal _
  exact CategoryOfSimplices.isWeaklyContractible_nerve_smallComma_of_rlp _ (rlp_of_isIso _ _)

-- The walking coherent isomorphism lifts against every monomorphism over the point.
example : IsWeaklyContractible (nerve (CategoryOfSimplices.SmallComma coherentIso.{u})) :=
  CategoryOfSimplices.isWeaklyContractible_nerve_smallComma_of_rlp _ coherentIso.rlp_terminal_from

-- The point is a weakly contractible Kan complex.
example : IsWeaklyContractible (nerve (CategoryOfSimplices (Δ[0] : SSet.{u}))) :=
  have : (Δ[0] : SSet.{u}).KanComplex := LeanFormalizations.Quasicategories.kanComplex_standardPoint
  isWeaklyContractible_nerve_categoryOfSimplices_of_kanComplex _ (isWeaklyContractible_stdSimplex _)

-- A weakly contractible Kan complex is trivially fibrant.
example : (monomorphisms SSet.{u}).rlp (terminal.from (Δ[0] : SSet.{u})) :=
  have : (Δ[0] : SSet.{u}).KanComplex := LeanFormalizations.Quasicategories.kanComplex_standardPoint
  rlp_monomorphisms_terminal_from_of_isWeaklyContractible _ (isWeaklyContractible_stdSimplex _)

-- The two nerves are weakly contractible together.
example (K : SSet.{u}) :
    IsWeaklyContractible (nerve (CategoryOfSimplices.SmallComma K)) ↔
      IsWeaklyContractible (nerve (CategoryOfSimplices K)) :=
  CategoryOfSimplices.isWeaklyContractible_nerve_smallComma_iff K

/-! ### Right mapping spaces of quasicategories -/

section RightMapping

variable {X : SSet.{u}} [X.Quasicategory] (s t : X _⦋0⦌)
  (h : IsWeaklyContractible (rightMappingSpace s t))

include h

example : IsWeaklyContractible (nerve (CategoryOfSimplices (rightMappingSpace s t))) :=
  isWeaklyContractible_nerve_categoryOfSimplices_rightMappingSpace s t h

example : IsWeaklyContractible (nerve (CategoryOfSimplices.SmallComma (rightMappingSpace s t))) :=
  CategoryOfSimplices.isWeaklyContractible_nerve_smallComma_rightMappingSpace s t h

end RightMapping

end
end CategoryOfSimplicesCommaTests
