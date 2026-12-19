module

public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
public import HigherToposTheory.Chapter5.Filtered
import HigherToposTheory.Chapter2.SliceEquivalences

/-!
# Filteredness and categorical equivalences of diagram shapes

[HTT Remarks 5.3.1.11 and 5.3.1.16, printed pp. 383 and 386](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=401) use categorical
equivalence in the sense of Definition 1.1.5.14. The comparison in
Proposition 2.2.5.8 lets the Book apply the restriction-test results to these
maps, including the arrows of a zigzag between arbitrary diagram shapes.
-/

public section

open CategoryTheory

universe u v

namespace HigherToposTheory

/-- Postcomposition with a categorical equivalence of quasicategories induces
a categorical equivalence of the actual undercategories in HTT Remark 5.3.1.11. -/
theorem SimplicialMap.IsCategoricalEquivalence.simplicialUndercategoryPostcomp
    {K C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {q : C ⟶ D}
    (hq : SimplicialMap.IsCategoricalEquivalence q) (p : K ⟶ C) :
    SimplicialMap.IsCategoricalEquivalence (HigherToposTheory.simplicialUndercategoryPostcomp p q) :=
  .of_categoricalEquivalences _ (categoricalEquivalences_simplicialUndercategoryChange
    p q hq.categoricalEquivalences)

/-- Categorical equivalences of quasicategories preserve and reflect κ-filteredness
in the sense of HTT Remark 5.3.1.11. -/
theorem isKappaFiltered_iff_of_isCategoricalEquivalence
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {κ : Cardinal.{v}} {q : C ⟶ D}
    (hq : SimplicialMap.IsCategoricalEquivalence q) :
    IsKappaFiltered C κ ↔ IsKappaFiltered D κ :=
  isKappaFiltered_iff_of_categoricalEquivalence hq.categoricalEquivalences

/-- A prescribed diagram into a κ-filtered quasicategory extends to its right
cone if its shape is categorically equivalent to a κ-small shape. The arrows in
the zigzag use HTT Definition 1.1.5.14. -/
theorem IsKappaFiltered.extend_of_categoricallySmall
    {K L C : SSet.{u}} {κ : Cardinal.{v}} (hC : IsKappaFiltered C κ)
    (hL : HasCardinalLT L.N κ)
    (h : Relation.EqvGen (fun A B : SSet.{u} ↦ ∃ f : A ⟶ B, SimplicialMap.IsCategoricalEquivalence f) K L)
    (d : K ⟶ C) : ∃ c : simplicialRightCone K ⟶ C, simplicialRightConeDiagram.app K ≫ c = d := by
  refine ((isKappaFiltered_iff_shared C κ).1 hC).extend_of_categoricallySmall hL ?_ d
  exact Relation.EqvGen.mono (fun _ _ ⟨f, hf⟩ ↦ ⟨f, hf.categoricalEquivalences⟩) K L h

end HigherToposTheory
