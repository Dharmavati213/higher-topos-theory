module

public import HigherToposTheory.Chapter1.FunctorSimplicialSets
public import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import LeanFormalizations.InfinityCosmos.QuasicategoryRepresentableEquivalences
import LeanFormalizations.Quasicategories.CategoricalRestrictionEquivalences

/-!
# Invariance of functor quasicategories

[HTT Proposition 1.2.7.3, clauses (2) and (3)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=57),
April 2017, printed p. 39. The maps are the actual postcomposition and
precomposition maps of the Cartesian internal hom. The Book's comparison
with the weak categorical-equivalence test lets us apply the Shared
invariance results. Clause (1) is `functorSimplicialSet_quasicategory`.
-/

public section

open CategoryTheory MonoidalClosed SSet

universe u

namespace HigherToposTheory.SimplicialMap.IsCategoricalEquivalence

/-- HTT Proposition 1.2.7.3(2). Postcomposition with a categorical
equivalence of quasicategories gives a categorical equivalence of their
functor quasicategories with any simplicial source. -/
theorem functorSimplicialSet_postcomp
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {f : C ⟶ D}
    (hf : IsCategoricalEquivalence f) (K : SSet.{u}) :
    IsCategoricalEquivalence ((ihom K).map f) :=
  .of_categoricalEquivalences _ (hf.categoricalEquivalences.ihom_map K)

/-- HTT Proposition 1.2.7.3(3). Restriction along a categorical equivalence
of simplicial sets gives a categorical equivalence of functor
quasicategories with any quasicategory target. -/
theorem functorSimplicialSet_precomp
    {K L : SSet.{u}} {f : K ⟶ L} (hf : IsCategoricalEquivalence f)
    (C : SSet.{u}) [C.Quasicategory] :
    IsCategoricalEquivalence ((pre f).app C) :=
  .of_categoricalEquivalences _
    ((SSet.categoricalEquivalences_iff_pre f).1 hf.categoricalEquivalences C)

end HigherToposTheory.SimplicialMap.IsCategoricalEquivalence
