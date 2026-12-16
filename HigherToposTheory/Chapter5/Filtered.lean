module

public import HigherToposTheory.Chapter1.EnrichedFinality
public import HigherToposTheory.Chapter1.SimplicialCones
public import HigherToposTheory.Chapter2.UndercategoryFiberPushouts
public import LeanFormalizations.Quasicategories.CategoricallySmallDiagramCones
public import LeanFormalizations.Quasicategories.FilteredBoundaryCones
public import LeanFormalizations.Quasicategories.FilteredPosets
public import LeanFormalizations.Quasicategories.FilteredQuasicategoryColimits
public import LeanFormalizations.Quasicategories.FilteredUndercategories
public import LeanFormalizations.Quasicategories.FinalVertexFilteredness
public import LeanFormalizations.Quasicategories.IdempotentNerveCone
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences

/-!
# Filtered ∞-categories

HTT Definition 5.3.1.7, Examples 5.3.1.8 and 5.3.1.9, Remark 5.3.1.17 and
Lemma 5.3.1.21 (April 9, 2017, printed pp. 382–388,
[PDF pp. 400–406](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=400)),
with partial results towards Remark 5.3.1.11 and Lemma 5.3.1.14.
Remark 5.3.1.17 is first proved for a strongly final vertex
(`isKappaFiltered_of_isFinal`). The printed form, for a final object in the
sense of Definition 1.2.12.1 (`isKappaFiltered_of_isHFinal`), follows by
Corollary 1.2.12.5 from `HigherToposTheory.Chapter4.RightMappingComparisonConsequences`.
The Book predicate uses the Book right cone of HTT Notation 1.2.8.4 and the
Book undercategory of HTT Remark 1.2.9.5. It is equivalent to the
[shared predicate](https://github.com/higher-category-formalization/lean-formalizations/blob/df2ec519b7c4e00f5102a66cdfff5681f5431e63/LeanFormalizations/Quasicategories/FilteredDiagrams.lean)
`LeanFormalizations.Quasicategories.IsKappaFiltered`, whose theorems we reuse.
The bound for epimorphic images, the subcomplex criterion and the change of
the universe of `κ` below are the shared lemmas of the same names.

## Set-theoretic scope

* The regular cardinal `κ` is a `Cardinal.{v}` in a universe independent of
  the universe `u` of the simplicial sets, with `κ.IsRegular` in the sense of
  Mathlib: `ℵ₀ ≤ κ` and `κ ≤ cof (ord κ)`. The case `κ = ℵ₀` is allowed and
  gives the filtered ∞-categories. Lifting `κ` to another universe does not
  change the predicate (`isKappaFiltered_lift_iff`).
* A simplicial set `K` is `κ`-small when its type `K.N` of nondegenerate
  simplices of all dimensions has cardinality less than `κ`
  (`HasCardinalLT K.N κ`, which compares after lifting both cardinals to a
  common universe). This is the definitional unfolding of the shared
  `IsKappaSmall`. For `κ = ℵ₀` these are the finite simplicial sets.
* The diagram shapes `K` range over `SSet.{u}`, the universe of `C`.
  Every diagram `K ⟶ C` factors through its image, a simplicial subset of
  `C` with no more nondegenerate simplices than `K`. Hence `κ`-filteredness
  only depends on the `κ`-small simplicial subsets of `C`
  (`isKappaFiltered_iff_subcomplex`), and the restriction of the shapes to
  one universe loses no diagrams.
-/

@[expose] public section

open CategoryTheory Opposite
open LeanFormalizations.Quasicategories (Idem)
open scoped Simplicial

universe u v w

namespace HigherToposTheory

/-- HTT Definition 5.3.1.7. Let `κ` be a regular cardinal and `C` an
∞-category. Then `C` is `κ`-filtered if every map `f : K ⟶ C` from a `κ`-small
simplicial set extends over the right cone `K ⊆ K▷`. Here `K` is `κ`-small
when it has fewer than `κ` nondegenerate simplices. -/
def IsKappaFiltered (C : SSet.{u}) (κ : Cardinal.{v}) : Prop :=
  C.Quasicategory ∧ κ.IsRegular ∧
    ∀ ⦃K : SSet.{u}⦄, HasCardinalLT K.N κ → ∀ f : K ⟶ C,
      ∃ g : simplicialRightCone K ⟶ C, simplicialRightConeDiagram.app K ≫ g = f

/-- An ∞-category is filtered if it is `ω`-filtered (HTT Definition 5.3.1.7).

Inside `namespace HigherToposTheory` this name shadows `CategoryTheory.IsFiltered`;
write `CategoryTheory.IsFiltered` for filtered ordinary categories. -/
abbrev IsFiltered (C : SSet.{u}) : Prop :=
  IsKappaFiltered C Cardinal.aleph0.{u}

/-- The Book predicate is the shared `κ`-filteredness predicate. -/
theorem isKappaFiltered_iff_shared (C : SSet.{u}) (κ : Cardinal.{v}) :
    IsKappaFiltered C κ ↔ LeanFormalizations.Quasicategories.IsKappaFiltered C κ :=
  ⟨fun ⟨hC, hκ, h⟩ ↦ ⟨hC, hκ, fun hK f ↦ h hK f⟩,
    fun h ↦ ⟨h.quasicategory, h.isRegular, fun _ hK f ↦ h.extend hK f⟩⟩

/-- Filtered ∞-categories are those with right cones on all finite diagrams:
the `ℵ₀`-small simplicial sets are the finite ones. -/
theorem isFiltered_iff (C : SSet.{u}) :
    IsFiltered C ↔ C.Quasicategory ∧ ∀ ⦃K : SSet.{u}⦄, K.Finite → ∀ f : K ⟶ C,
      ∃ g : simplicialRightCone K ⟶ C, simplicialRightConeDiagram.app K ≫ g = f :=
  (isKappaFiltered_iff_shared C _).trans (LeanFormalizations.Quasicategories.isFiltered_iff C)

/-- `κ`-filteredness does not depend on the universe in which the cardinal
`κ` is taken. -/
theorem isKappaFiltered_lift_iff (C : SSet.{u}) (κ : Cardinal.{v}) :
    IsKappaFiltered C (Cardinal.lift.{w} κ) ↔ IsKappaFiltered C κ :=
  (isKappaFiltered_iff_shared C _).trans
    ((LeanFormalizations.Quasicategories.isKappaFiltered_lift_iff C κ).trans
      (isKappaFiltered_iff_shared C κ).symm)

/-- Simplicial isomorphisms preserve and reflect `κ`-filteredness. -/
theorem isKappaFiltered_iff_of_iso {C D : SSet.{u}} (e : C ≅ D) (κ : Cardinal.{v}) :
    IsKappaFiltered C κ ↔ IsKappaFiltered D κ := by
  rw [isKappaFiltered_iff_shared, isKappaFiltered_iff_shared]
  exact LeanFormalizations.Quasicategories.isKappaFiltered_iff_of_iso e κ

/-- An epimorphic image of a simplicial set has at most as many nondegenerate
simplices: each nondegenerate simplex of the target is the image of a
nondegenerate simplex of the same dimension. -/
theorem hasCardinalLT_nonDegenerate_of_epi {X Y : SSet.{u}} (g : X ⟶ Y) [Epi g]
    {κ : Cardinal.{v}} (hX : HasCardinalLT X.N κ) : HasCardinalLT Y.N κ :=
  LeanFormalizations.Quasicategories.hasCardinalLT_nonDegenerate_of_epi g hX

/-- `κ`-filteredness only involves the `κ`-small simplicial subsets of `C`:
every diagram factors through its image, which is again `κ`-small. In
particular, the quantification over shapes in one universe in
`IsKappaFiltered` loses no diagrams. -/
theorem isKappaFiltered_iff_subcomplex (C : SSet.{u}) (κ : Cardinal.{v}) :
    IsKappaFiltered C κ ↔ C.Quasicategory ∧ κ.IsRegular ∧
      ∀ A : C.Subcomplex, HasCardinalLT (A : SSet.{u}).N κ →
        ∃ g : simplicialRightCone A ⟶ C, simplicialRightConeDiagram.app A ≫ g = A.ι :=
  (isKappaFiltered_iff_shared C κ).trans
    (LeanFormalizations.Quasicategories.isKappaFiltered_iff_subcomplex C κ)

/-- HTT Example 5.3.1.8. The nerve of a partially ordered set `A` is
`κ`-filtered if and only if every `κ`-small subset of `A` has an upper bound. -/
theorem isKappaFiltered_nerve_iff {A : Type u} [PartialOrder A] {κ : Cardinal.{v}}
    (hκ : κ.IsRegular) :
    IsKappaFiltered (nerve A) κ ↔ ∀ S : Set A, HasCardinalLT S κ → ∃ b : A, ∀ a ∈ S, a ≤ b :=
  (isKappaFiltered_iff_shared _ κ).trans
    (LeanFormalizations.Quasicategories.isKappaFiltered_nerve_iff hκ)

/-- HTT Example 5.3.1.9. An ∞-category whose inclusion into its right cone
has a left inverse is `κ`-filtered for every regular cardinal `κ`. -/
theorem isKappaFiltered_of_retraction {C : SSet.{u}} [C.Quasicategory] {κ : Cardinal.{v}}
    (hκ : κ.IsRegular) (r : simplicialRightCone C ⟶ C)
    (hr : simplicialRightConeDiagram.app C ≫ r = 𝟙 C) : IsKappaFiltered C κ :=
  (isKappaFiltered_iff_shared C κ).2
    (LeanFormalizations.Quasicategories.isKappaFiltered_of_retract hκ r hr)

/-- HTT Example 5.3.1.9. The ∞-category `Idem`, the nerve of the one-object
category with endomorphisms `1` and `e` subject to `e * e = e`, is
`κ`-filtered for every regular cardinal `κ`. Its right cone retracts onto it
as in HTT Lemma 4.4.5.9. -/
theorem isKappaFiltered_idem {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    IsKappaFiltered (Idem : SSet.{u}) κ :=
  (isKappaFiltered_iff_shared _ κ).2 (LeanFormalizations.Quasicategories.isKappaFiltered_idem hκ)

/-- The first assertion of HTT Remark 5.3.1.11: an ∞-category is
`κ`-filtered exactly when the undercategory `C_{p/}` of every `κ`-small
diagram `p` is nonempty. -/
theorem isKappaFiltered_iff_nonempty_simplicialUndercategory (C : SSet.{u}) [C.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    IsKappaFiltered C κ ↔ ∀ ⦃K : SSet.{u}⦄, HasCardinalLT K.N κ → ∀ p : K ⟶ C,
      Nonempty ((simplicialUndercategory p) _⦋0⦌) :=
  (isKappaFiltered_iff_shared C κ).trans
    (LeanFormalizations.Quasicategories.isKappaFiltered_iff_nonempty_joinExtensions C hκ)

/-- Invariance under the shared restriction test for categorical
equivalences, as in the second assertion of HTT Remark 5.3.1.11. The
comparison of `SSet.categoricalEquivalences` with HTT Definition 1.1.5.14
is open. -/
theorem isKappaFiltered_iff_of_categoricalEquivalence {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] {κ : Cardinal.{v}} {f : C ⟶ D}
    (hf : SSet.categoricalEquivalences f) : IsKappaFiltered C κ ↔ IsKappaFiltered D κ := by
  rw [isKappaFiltered_iff_shared, isKappaFiltered_iff_shared]
  exact LeanFormalizations.Quasicategories.isKappaFiltered_iff_of_categoricalEquivalence hf

/-- The forward implication of HTT Lemma 5.3.1.14: in a filtered ∞-category
every map `∂Δⁿ ⟶ C` extends along the inclusion `∂Δⁿ ⊆ Λⁿ⁺¹ₙ₊₁` into the
last outer horn, the restriction of the last coface. -/
theorem IsFiltered.extend_boundaryToLastHorn {C : SSet.{u}} (hC : IsFiltered C) (n : ℕ)
    (f : (∂Δ[n] : SSet.{u}) ⟶ C) :
    ∃ g : (Λ[n + 1, Fin.last (n + 1)] : SSet.{u}) ⟶ C,
      LeanFormalizations.Quasicategories.boundaryToLastHorn n ≫ g = f :=
  ((isKappaFiltered_iff_shared C _).1 hC).extend_boundaryToLastHorn n f

/-- An ∞-category with a strongly final vertex (HTT Definition 1.2.12.3) is
`κ`-filtered for every regular cardinal `κ`. HTT Remark 5.3.1.17 assumes a
final object in the sense of Definition 1.2.12.1; that form is
`isKappaFiltered_of_isHFinal`. -/
theorem isKappaFiltered_of_isFinal {C : SSet.{u}} [C.Quasicategory] {κ : Cardinal.{v}}
    (hκ : κ.IsRegular) (y : C _⦋0⦌) (hy : LeanFormalizations.Quasicategories.IsFinal C y) :
    IsKappaFiltered C κ :=
  (isKappaFiltered_iff_shared C κ).2
    (LeanFormalizations.Quasicategories.isKappaFiltered_of_isFinal hκ y hy)

/-- **HTT Remark 5.3.1.17.** An ∞-category with a final object in the sense of
Definition 1.2.12.1 is `κ`-filtered for every regular cardinal `κ`. In a
quasicategory such a vertex is strongly final by Corollary 1.2.12.5
(`SimplicialMap.isHFinal_iff_isFinal`), so `isKappaFiltered_of_isFinal` applies. -/
theorem isKappaFiltered_of_isHFinal {C : SSet.{u}} [C.Quasicategory] {κ : Cardinal.{v}}
    (hκ : κ.IsRegular) (y : C _⦋0⦌) (hy : SimplicialMap.IsHFinal y) :
    IsKappaFiltered C κ :=
  isKappaFiltered_of_isFinal hκ y ((SimplicialMap.isHFinal_iff_isFinal y).1 hy)

/-- HTT Lemma 5.3.1.21. If `C` is a `κ`-filtered ∞-category and `p : K ⟶ C`
is a diagram indexed by a `κ`-small simplicial set, then the undercategory
`C_{p/}` is `κ`-filtered. -/
theorem IsKappaFiltered.simplicialUndercategory {C K : SSet.{u}} {κ : Cardinal.{v}}
    (hC : IsKappaFiltered C κ) (hK : HasCardinalLT K.N κ) (p : K ⟶ C) :
    IsKappaFiltered (simplicialUndercategory p) κ :=
  (isKappaFiltered_iff_of_iso (simplicialUndercategoryIsoShared p) κ).2
    ((isKappaFiltered_iff_shared _ κ).2
      (((isKappaFiltered_iff_shared C κ).1 hC).joinExtensions hK p))

end HigherToposTheory
