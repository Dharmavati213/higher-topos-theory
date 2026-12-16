module

import HigherToposTheory.Chapter4.FatJoinSimplices

/-!
Narrow-import witnesses for HTT Proposition 4.2.1.2 on two standard simplices. Run with
`lake env lean -DwarningAsError=true tests/FatJoinSimplicesImports.lean` after building the Book.

The module alone supplies the comparison on the cylinder of two standard simplices as an ordinal
map, its section, the descent of cylinder homotopies stationary on both ends, the comparison of
the two ends of a cylinder on isomorphism classes, and the categorical equivalence. This file is
itself a module, so it sees only what the module exports.
-/

open CategoryTheory MonoidalCategory MonoidalClosed SSet HigherToposTheory
open CartesianMonoidalCategory (fst snd)
open scoped Simplicial

universe u

namespace FatJoinSimplicesImportTests

noncomputable section

example {k : ℕ} (m n : ℕ) (z : ((Δ[m] ⊗ Δ[n]) ⊗ Δ[1] : SSet.{u}) _⦋k⦌) (i : Fin (k + 1)) :
    (((fatJoinStdCylinderOrdinal m n).app _ z) i : ℕ) =
      if z.2 i = 0 then (z.1.1 i : ℕ) else m + 1 + z.1.2 i :=
  fatJoinStdCylinderOrdinal_apply m n z i

example (m n : ℕ) :
    fatJoinCylinderComparison (Δ[m] : SSet.{u}) Δ[n] ≫ (simplicialJoinStdIso m n).hom =
      fatJoinStdCylinderOrdinal m n :=
  fatJoinCylinderComparison_stdSimplex m n

example (m n : ℕ) : fatJoinStdSection.{u} m n ≫ fatJoinComparison Δ[m] Δ[n] = 𝟙 _ :=
  fatJoinStdSection_comp m n

example {X Y Z : SSet.{u}} (x₀ : X _⦋0⦌) (y₀ : Y _⦋0⦌) {φ ψ : fatJoin X Y ⟶ Z}
    (h : fatJoinCylinder X Y ≫ φ = fatJoinCylinder X Y ≫ ψ) : φ = ψ :=
  fatJoin.hom_ext_of_cylinder x₀ y₀ h

example {X Y : SSet.{u}} (K : ((X ⊗ Y) ⊗ Δ[1]) ⊗ Δ[1] ⟶ fatJoin X Y)
    (h₀ : (SSet.ι₀ ▷ Δ[1]) ≫ K = fst _ _ ≫ fst X Y ≫ fatJoinInl X Y)
    (h₁ : (SSet.ι₁ ▷ Δ[1]) ≫ K = fst _ _ ≫ snd X Y ≫ fatJoinInr X Y) :
    (fatJoinCylinder X Y ▷ Δ[1]) ≫ fatJoinDeformation K h₀ h₁ = K :=
  fatJoinCylinder_whiskerRight_fatJoinDeformation K h₀ h₁

example {A B Q : SSet.{u}} [Q.Quasicategory] (H : A ⊗ Δ[1] ⟶ B)
    (hH : ∀ a : A _⦋0⦌, ∃ b : B _⦋0⦌, cylinderEdge H a = B.σ 0 b) :
    (hoFunctor ⋙ isomorphismClasses).map ((pre (SSet.ι₀ ≫ H)).app Q) =
      (hoFunctor ⋙ isomorphismClasses).map ((pre (SSet.ι₁ ≫ H)).app Q) :=
  isomorphismClasses_pre_eq_of_cylinder H hH Q

example (m n : ℕ) : categoricalEquivalences (fatJoinComparison (Δ[m] : SSet.{u}) Δ[n]) :=
  categoricalEquivalences_fatJoinComparison_stdSimplex m n

example (m n : ℕ) :
    SimplicialMap.IsCategoricalEquivalence (fatJoinComparison (Δ[m] : SSet.{u}) Δ[n]) :=
  isCategoricalEquivalence_fatJoinComparison_stdSimplex m n

end

end FatJoinSimplicesImportTests

#print axioms HigherToposTheory.isomorphismClasses_pre_eq_of_cylinder
#print axioms HigherToposTheory.fatJoin.hom_ext_of_cylinder
#print axioms HigherToposTheory.fatJoin.vertex_cases
#print axioms HigherToposTheory.cylinderEdge_fatJoinDeformation
#print axioms HigherToposTheory.fatJoinCylinderComparison_stdSimplex
#print axioms HigherToposTheory.fatJoinStdSection_comp
#print axioms HigherToposTheory.categoricalEquivalences_fatJoinComparison_stdSimplex
#print axioms HigherToposTheory.isCategoricalEquivalence_fatJoinComparison_stdSimplex
