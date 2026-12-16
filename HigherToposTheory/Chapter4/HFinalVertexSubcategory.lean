module

public import HigherToposTheory.Chapter1.EnrichedFinality
public import HigherToposTheory.Chapter2.FinalVertexSubcategory
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences

/-!
# The full subcategory of final objects

[HTT Proposition 1.2.12.9, p. 46](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=64)
(April 9, 2017): for an ∞-category `C`, the full subcategory `C0` spanned by the final vertices
of `C` is either empty or a contractible Kan complex. Here "final" is Definition 1.2.12.1:
the object is final in `hC` regarded as an H-enriched category (`SimplicialMap.IsHFinal`).

`HigherToposTheory.Chapter2.FinalVertexSubcategory` proves the dichotomy for the strongly final
vertices of Definition 1.2.12.3, for every simplicial set. For a quasicategory, Corollary
1.2.12.5 (`SimplicialMap.isHFinal_iff_isFinal`) shows that the two predicates on objects of the
homotopy category agree (`hFinal_eq_stronglyFinal`). So the Book full subcategory on the
H-final objects is the one on the strongly final objects, and the dichotomy transfers. This
holds both for the subcomplex `fullSubcategory` and for the HTT §1.2.11 pullback object
`fullSubcategoryPullback`.

"Contractible Kan complex" is stated as a Kan complex whose map to the point is a trivial Kan
fibration, as in the strongly final form. For a Kan complex this is the Book's contractibility,
a simplicial homotopy inverse to the map to the point
(`trivialKanFibrations_terminal_from_iff_hasSimplicialHomotopyInverse`). The predicate `hFinal`
is defined for every simplicial set. The restatement needs `C` to be a quasicategory, as in the
source, because the converse half of Corollary 1.2.12.5 does. That corollary rests on
Proposition 2.2.4.1 and is imported privately from
`HigherToposTheory.Chapter4.RightMappingComparisonConsequences`.
-/

public section

open CategoryTheory Limits
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- An object of the homotopy category is final in the sense of HTT Definition 1.2.12.1 if its
vertex is H-final: final in the H-enriched homotopy category. -/
@[expose]
def hFinal (C : SSet.{u}) : ObjectProperty C.HomotopyCategory := fun X ↦
  SimplicialMap.IsHFinal (SSet.HomotopyCategory.objEquiv X)

/-- In a quasicategory an object of the homotopy category is H-final exactly when it is strongly
final. This is HTT Corollary 1.2.12.5 for the objects of the homotopy category. -/
theorem hFinal_eq_stronglyFinal (C : SSet.{u}) [C.Quasicategory] :
    hFinal C = stronglyFinal C := by
  funext X
  exact propext ((SimplicialMap.isHFinal_iff_isFinal _).trans (stronglyFinal_iff_isFinal X).symm)

/-- In a quasicategory the Book full subcategory spanned by the H-final objects is the shared
subcomplex of final vertices. -/
theorem fullSubcategory_hFinal (C : SSet.{u}) [C.Quasicategory] :
    fullSubcategory C (hFinal C) = LeanFormalizations.Quasicategories.finalVertices C := by
  rw [hFinal_eq_stronglyFinal, fullSubcategory_stronglyFinal]

/-- The full subcategory of H-final objects of a quasicategory is empty exactly when no object
of the homotopy category is H-final. -/
theorem fullSubcategory_hFinal_eq_bot_iff (C : SSet.{u}) [C.Quasicategory] :
    fullSubcategory C (hFinal C) = ⊥ ↔ ¬ ∃ X : C.HomotopyCategory, hFinal C X := by
  rw [hFinal_eq_stronglyFinal]
  exact fullSubcategory_stronglyFinal_eq_bot_iff C

/-- **HTT Proposition 1.2.12.9.** Let `C` be a quasicategory. The full subcategory spanned by
its final objects in the sense of Definition 1.2.12.1 is empty or a Kan complex whose terminal
map is a trivial Kan fibration. -/
theorem fullSubcategory_hFinal_eq_bot_or_contractibleKan (C : SSet.{u}) [C.Quasicategory] :
    fullSubcategory C (hFinal C) = ⊥ ∨
      (SSet.KanComplex (fullSubcategory C (hFinal C) : SSet.{u}) ∧
        trivialKanFibrations (terminal.from (fullSubcategory C (hFinal C) : SSet.{u}))) := by
  rw [hFinal_eq_stronglyFinal]
  exact fullSubcategory_stronglyFinal_eq_bot_or_contractibleKan C

/-- The HTT §1.2.11 pullback full subcategory of H-final objects of a quasicategory has no
vertices exactly when no object of the homotopy category is H-final. -/
theorem isEmpty_fullSubcategoryPullback_hFinal_iff (C : SSet.{u}) [C.Quasicategory] :
    IsEmpty ((fullSubcategoryPullback C (hFinal C)) _⦋0⦌) ↔
      ¬ ∃ X : C.HomotopyCategory, hFinal C X := by
  rw [hFinal_eq_stronglyFinal]
  exact isEmpty_fullSubcategoryPullback_stronglyFinal_iff C

/-- **HTT Proposition 1.2.12.9**, for the HTT §1.2.11 pullback object. Let `C` be a
quasicategory. The full subcategory spanned by its final objects in the sense of Definition
1.2.12.1 has no vertices or is a Kan complex whose terminal map is a trivial Kan fibration. -/
theorem fullSubcategoryPullback_hFinal_isEmpty_or_contractibleKan (C : SSet.{u})
    [C.Quasicategory] :
    IsEmpty ((fullSubcategoryPullback C (hFinal C)) _⦋0⦌) ∨
      (SSet.KanComplex (fullSubcategoryPullback C (hFinal C)) ∧
        trivialKanFibrations (terminal.from (fullSubcategoryPullback C (hFinal C)))) := by
  rw [hFinal_eq_stronglyFinal]
  exact fullSubcategoryPullback_stronglyFinal_isEmpty_or_contractibleKan C

end HigherToposTheory
