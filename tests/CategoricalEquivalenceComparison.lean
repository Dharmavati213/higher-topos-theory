import HigherToposTheory

/-!
Witnesses for the conditional comparison of the shared `SSet.categoricalEquivalences` with the
categorical equivalences of HTT Definition 1.1.5.14. Run with
`lake env lean -DwarningAsError=true tests/CategoricalEquivalenceComparison.lean`
after building the Book.

* Unconditional: the walking coherent isomorphism `coherentIso` maps to the point by a trivial
  fibration, so its right mapping spaces map to those of the point by trivial fibrations, and
  the map to the point is essentially surjective.
* Under a hypothetical `H`, Proposition 2.2.4.1 for every quasicategory, the comparison applies
  to an inner horn inclusion, to a unit of quasicategory replacement, to the composite of the
  two, and to the trivial fibration `coherentIso ⟶ ⊤_ SSet`. The first two are also Book
  equivalences unconditionally by HTT Lemma 2.2.5.2. The point here is that the shared
  equivalence test feeds the comparison.
* Under `H`, a map that induces equivalences of homotopy categories of functor quasicategories,
  Joyal's definition as recalled before HTT Proposition 2.2.5.8, is a Book equivalence. The
  shared `SSet.categoricalEquivalences_iff_isEquivalence_hoFunctor_pre` converts the hypothesis.
-/

open CategoryTheory Limits MorphismProperty Opposite HigherToposTheory SSet
open LeanFormalizations.Quasicategories.RightMappingComparison
open scoped Simplicial

universe u

namespace CategoricalEquivalenceComparisonTests

/-- The hypothesis of the comparison: Proposition 2.2.4.1 for every quasicategory. -/
abbrev Hyp : Prop :=
  ∀ (S : SSet.{u}) [S.Quasicategory] (a b : S _⦋0⦌),
    simplicialGeometricWeakEquivalences (rightMappingComparison a b)

/-! ### Unconditional instances -/

/-- The missing lemma on a concrete trivial fibration. -/
example (x y : coherentIso.{u} _⦋0⦌) :
    (monomorphisms SSet.{u}).rlp (rightMappingSpaceMap (terminal.from coherentIso.{u}) x y) :=
  rlp_monomorphisms_rightMappingSpaceMap coherentIso.rlp_terminal_from x y

example : SimplicialMap.IsEssentiallySurjective (terminal.from coherentIso.{u}) :=
  SimplicialMap.isEssentiallySurjective_of_rlp_monomorphisms coherentIso.rlp_terminal_from

/-- The trivial fibrations of the shared Brown factorization induce trivial fibrations of right
mapping spaces. -/
example {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {q : C ⟶ D}
    (hq : categoricalEquivalences q) :
    ∃ (P : SSet.{u}) (_ : P.Quasicategory) (s : C ⟶ P) (r : P ⟶ C) (t : P ⟶ D),
      s ≫ r = 𝟙 C ∧ s ≫ t = q ∧ ∀ x y : P _⦋0⦌,
        (monomorphisms SSet.{u}).rlp (rightMappingSpaceMap r x y) ∧
          (monomorphisms SSet.{u}).rlp (rightMappingSpaceMap t x y) := by
  obtain ⟨P, hP, s, r, t, sr, st, hr, ht⟩ := hq.exists_brownFactorization
  exact ⟨P, hP, s, r, t, sr, st, fun x y ↦
    ⟨rlp_monomorphisms_rightMappingSpaceMap hr x y,
      rlp_monomorphisms_rightMappingSpaceMap ht x y⟩⟩

/-! ### Under the hypothesis of Proposition 2.2.4.1 -/

/-- An inner horn inclusion. -/
example (H : Hyp.{u}) :
    SimplicialMap.IsCategoricalEquivalence (Λ[2, 1].ι : (Λ[2, 1] : SSet.{u}) ⟶ Δ[2]) :=
  SimplicialMap.isCategoricalEquivalence_of_categoricalEquivalences H _
    (innerAnodyneExtensions.horn_ι (n := 2) (i := 1) (by decide) (by decide)).categoricalEquivalence

/-- A unit of the shared quasicategory replacement. -/
example (H : Hyp.{u}) (X : SSet.{u}) :
    SimplicialMap.IsCategoricalEquivalence (quasicategoryReplacementUnit.app X) :=
  SimplicialMap.isCategoricalEquivalence_of_categoricalEquivalences H _
    (innerAnodyneExtensions_quasicategoryReplacementUnit X).categoricalEquivalence

/-- The replacement of an inner horn inclusion, through the shared replacement test. -/
example (H : Hyp.{u}) : SimplicialMap.IsCategoricalEquivalence
    (quasicategoryReplacement.map (Λ[2, 1].ι : (Λ[2, 1] : SSet.{u}) ⟶ Δ[2])) :=
  SimplicialMap.isCategoricalEquivalence_of_categoricalEquivalences H _
    ((categoricalEquivalences_quasicategoryReplacement_map_iff _).2
      (innerAnodyneExtensions.horn_ι (n := 2) (i := 1) (by decide)
        (by decide)).categoricalEquivalence)

/-- Joyal's weak categorical equivalences, in the form recalled before HTT Proposition 2.2.5.8:
restriction along `f` induces an equivalence of homotopy categories into every quasicategory. -/
example (H : Hyp.{u}) {X Y : SSet.{u}} (f : X ⟶ Y)
    (hf : ∀ (Q : SSet.{u}) [Q.Quasicategory],
      (hoFunctor.map ((MonoidalClosed.pre f).app Q)).toFunctor.IsEquivalence) :
    SimplicialMap.IsCategoricalEquivalence f :=
  SimplicialMap.isCategoricalEquivalence_of_categoricalEquivalences H f
    ((categoricalEquivalences_iff_isEquivalence_hoFunctor_pre f).2 hf)

/-- A concrete trivial fibration: the walking coherent isomorphism over the point. -/
example (H : Hyp.{u}) : SimplicialMap.IsCategoricalEquivalence (terminal.from coherentIso.{u}) :=
  SimplicialMap.isCategoricalEquivalence_of_rlp_monomorphisms H coherentIso.rlp_terminal_from

/-- The same trivial fibration, using the hypothesis only at its source and target. -/
example (hX : ∀ a b : coherentIso.{u} _⦋0⦌,
      simplicialGeometricWeakEquivalences (rightMappingComparison a b))
    (hY : ∀ a b : (⊤_ SSet.{u}) _⦋0⦌,
      simplicialGeometricWeakEquivalences (rightMappingComparison a b)) :
    SimplicialMap.IsCategoricalEquivalence (terminal.from coherentIso.{u}) :=
  SimplicialMap.isCategoricalEquivalence_of_rlp_monomorphisms_of_rightMappingComparison
    coherentIso.rlp_terminal_from hX hY

end CategoricalEquivalenceComparisonTests
