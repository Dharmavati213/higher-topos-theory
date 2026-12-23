module

public import HigherToposTheory.Chapter4.HomotopyColimitRecognition
public import HigherToposTheory.Chapter4.OriginalModelOppositeLimits
public import HigherToposTheory.Chapter1.CombinatorialModelCategory
import all HigherToposTheory.Chapter4.FullSubcategoryLimitDetection
import all HigherToposTheory.Chapter4.PushoutPasting
import all HigherToposTheory.Chapter4.DiscreteIndexEnrichedDiagrams
import all HigherToposTheory.Chapter1.DiscreteSpaces
import all HigherToposTheory.Chapter4.OriginalOrdinaryStrictModelComparison
import all HigherToposTheory.Chapter4.CatInfinityMarkedModel

/-!
# Small limits and colimits in `N(A°)` from HTT Theorem 4.2.4.1

[HTT Corollary 4.2.4.8, p. 260](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=278).
Let `A` be a combinatorial simplicial model category. Then the ∞-category
`N(A°)` admits small limits and small colimits.

The printed proof reduces a diagram `K → N(A°)` to the nerve of an ordinary
small category by Proposition 4.2.3.14. It then represents the diagram by a
strict diagram, using Proposition 4.2.4.4. Finally it recognizes a strict
homotopy (co)limit as a (co)limit in `N(A°)` by Theorem 4.2.4.1.

Proposition 4.2.4.4 is false as printed. Its use is replaced by the ordinary-index
comparison `OriginalOrdinaryStrictModelComparison`. The other steps are in
`OriginalModelSmallColimits`, which proves both halves of the corollary from the
two Theorem 4.2.4.1 tests `ProjectiveColimitNerveTest A` and
`InjectiveLimitNerveTest A`.

This file obtains both tests from `HomotopyColimitRecognition`, the statement of
Theorem 4.2.4.1, at the universe of the morphisms of `A`. The statement is
applied only to small full simplicial subcategories of `A°`:

* colimits: the strict cocone, lifted to the full subcategory spanned by its
  vertices and finitely many more objects (`isColimitDiagram_bifibrantSmallFullCocone_iff`);
* limits: the opposite of the analogous lifted strict cone
  (`injectiveLimitNerveTest_of_forwardCoconeRecognition`).

Both uses need only the implication (1) ⇒ (2).

## Main results

* `exists_small_limit_and_colimitDiagrams_of_recognition`: HTT Corollary 4.2.4.8 for
  every combinatorial simplicial model category (Definition A.2.6.1 and
  `IsSimplicialModelCategory`), conditional on `HomotopyColimitRecognition`.
  Every diagram `p : K → N(A°)` on a simplicial set with small simplices extends
  to a limit diagram on the left cone and to a colimit diagram on the right cone.
  Both extensions restrict to `p` itself.
* `exists_small_limitDiagram_catInfinity_of_recognition`,
  `exists_small_colimitDiagram_catInfinity_of_recognition`: the same for `Cat∞`
  through its absolute marked simplicial model (§3.3.3).
* `largeCatInfinity_hasSmallLimits_of_recognition`: `\widehat{Cat}_∞` admits
  small limits, in the form used by HTT Theorem 5.5.3.18.
-/

public section

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits MorphismProperty Opposite SSet
open scoped Simplicial

namespace HigherToposTheory

universe u

set_option backward.isDefEq.respectTransparency false

section SmallFull

variable {I : Type u} [SmallCategory I]
  {A : Type (u + 1)} [Category.{u} A] [ModelCategory A]
  [EnrichedOrdinaryCategory SSet.{u} A]

/-- Postcomposition with an isomorphism preserves and reflects colimit diagrams. -/
private theorem isColimitDiagram_postcomp_iso_iff {K X Y : SSet.{u + 1}} (e : X ≅ Y)
    (f : simplicialJoin K (Δ[0] : SSet.{u + 1}) ⟶ X) :
    IsColimitDiagram (f ≫ e.hom) ↔ IsColimitDiagram f := by
  rw [isColimitDiagram_iff_isLimitDiagram_opposite, isColimitDiagram_iff_isLimitDiagram_opposite,
    oppositeCoconeDiagram_postcomp]
  exact (isLimitDiagram_iff_postcomp_iso_aux _ (SSet.opFunctor.mapIso e)).symm

/-- The colimit property of a corestriction of the original cocone to a small
full subcategory is that of the strict enriched cocone lifted to that
subcategory, with the same apex and legs. -/
theorem isColimitDiagram_bifibrantSmallFullCocone_iff {F : I ⥤ BifibrantObject A}
    (c : Cocone F) (T : Set ((modelBifibrantNerve A) _⦋0⦌)) [Small.{u} T]
    (hT : Set.range ((bifibrantCoconeNerve c).app (op ⦋0⦌)) ⊆ T)
    (q' : simplicialRightCone ((SSet.uliftFunctor.{u + 1, u}).obj (nerve I)) ⟶
      (fullSubcategory (modelBifibrantNerve A) (vertexObjectProperty T) : SSet.{u + 1}))
    (hq' : q' ≫ (fullSubcategory (modelBifibrantNerve A) (vertexObjectProperty T)).ι =
      bifibrantCoconeNerve c) :
    IsColimitDiagram q' ↔
      IsColimitDiagram (ordinaryStrictCocone (bifibrantSmallFullCocone c T hT)).nerve := by
  rw [← bifibrantSmallFullCocone_nerve_eq_corestriction c T hT q' hq', ← Category.assoc,
    isColimitDiagram_postcomp_iso_iff, isColimitDiagram_ulift_iff]
  unfold discreteIndexNerveMap
  rw [← discreteSimplicialNerveIso_hom]
  exact (isColimitDiagram_iff_of_iso (discreteSimplicialNerveIso I) _).symm

end SmallFull

namespace OriginalModelSmallColimits

variable {A : Type (u + 1)} [Category.{u} A] [ModelCategory A]
  [EnrichedOrdinaryCategory SSet.{u} A]

/-- The colimit test of Corollary 4.2.4.8 from Theorem 4.2.4.1, applied to the
lifted strict cocones in all small full subcategories containing their vertices. -/
theorem projectiveColimitNerveTest_of_recognition [IsLocallyPresentable.{u} A]
    (H : HomotopyColimitRecognition.{u}) (hA : IsSimplicialModelCategory.{u} A)
    (I₀ J₀ : MorphismProperty A) [IsSmall.{u} I₀] [IsSmall.{u} J₀]
    (hI₀ : I₀.rlp = trivialFibrations A) (hJ₀ : J₀.rlp = fibrations A) :
    ProjectiveColimitNerveTest A := by
  apply projectiveColimitNerveTest_of_smallFull
  intro I _ _ F hF h c hc hw S hS q' hq'
  let b := pointwiseBifibrantCocone h c hc
  let V := Set.range ((bifibrantCoconeNerve b).app (op ⦋0⦌))
  let := small_vertices_of_uliftIso (uliftRightConeIso.{u, u + 1} (nerve I))
  let : Small.{u} V := small_range _
  let : Finite S := hS
  let : Small.{u} (V ∪ S : Set _) := small_union V S
  apply (isColimitDiagram_bifibrantSmallFullCocone_iff b (V ∪ S) Set.subset_union_left q' hq').2
  apply (H _ kanComplex_discreteSimplicialIndex (kanComplex_bifibrantSmallFull hA)).1
  exact bifibrantSmallFullCocone_exhibitsHomotopyColimit h (V ∪ S) hA I₀ J₀ hI₀ hJ₀ hF c hc hw
    Set.subset_union_left

/-- The limit test of Corollary 4.2.4.8 from Theorem 4.2.4.1, applied to the
opposites of the lifted strict cones in small full subcategories. -/
theorem injectiveLimitNerveTest_of_recognition [IsLocallyPresentable.{u} A]
    (H : HomotopyColimitRecognition.{u}) (hA : IsSimplicialModelCategory.{u} A)
    (I₀ J₀ : MorphismProperty A) [IsSmall.{u} I₀] [IsSmall.{u} J₀]
    (hI₀ : I₀.rlp = trivialFibrations A) (hJ₀ : J₀.rlp = fibrations A) :
    InjectiveLimitNerveTest A :=
  injectiveLimitNerveTest_of_forwardCoconeRecognition (fun hK d hI ↦ (H d hI hK).1)
    hA I₀ J₀ hI₀ hJ₀

end OriginalModelSmallColimits

open OriginalModelSmallColimits

section Model

variable {A : Type (u + 1)} [Category.{u} A] [ModelCategory A]
  [EnrichedOrdinaryCategory SSet.{u} A]

/-- **HTT Corollary 4.2.4.8**, conditional on HTT Theorem 4.2.4.1. For a
combinatorial simplicial model category `A`, every small diagram in `N(A°)`
has a limit and a colimit. Each extension restricts to the given diagram. -/
theorem exists_small_limit_and_colimitDiagrams_of_recognition
    (H : HomotopyColimitRecognition.{u}) (hcomb : IsCombinatorialModelCategory.{u} A)
    (hA : IsSimplicialModelCategory.{u} A)
    {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K] (p : K ⟶ modelBifibrantNerve A) :
    (∃ q : simplicialLeftCone K ⟶ modelBifibrantNerve A,
      simplicialLeftConeDiagram.app K ≫ q = p ∧ IsLimitDiagram q) ∧
    (∃ q : simplicialRightCone K ⟶ modelBifibrantNerve A,
      simplicialRightConeDiagram.app K ≫ q = p ∧ IsColimitDiagram q) := by
  let := hcomb.isLocallyPresentable
  obtain ⟨I₀, J₀, _, _, -, -, hI₀, hJ₀⟩ := hcomb.exists_generators
  exact ⟨exists_small_limitDiagram_of_injectiveLimitNerveTest hA I₀ J₀ hI₀ hJ₀
      (injectiveLimitNerveTest_of_recognition H hA I₀ J₀ hI₀ hJ₀) p,
    exists_small_colimitDiagram_of_projectiveColimitNerveTest hA I₀ J₀ hI₀ hJ₀
      (projectiveColimitNerveTest_of_recognition H hA I₀ J₀ hI₀ hJ₀) p⟩

end Model

section CatInfinity

open MarkedSSet CatInfinityMarkedModel

noncomputable local instance : EnrichedOrdinaryCategory SSet.{u} SharpEnrichment.{u} :=
  sharpEnrichedOrdinaryCategory

/-- Small colimits in `Cat∞`, conditional on HTT Theorem 4.2.4.1: Corollary 4.2.4.8
for the absolute marked simplicial model. -/
theorem exists_small_colimitDiagram_catInfinity_of_recognition
    (H : HomotopyColimitRecognition.{u})
    {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K] (p : K ⟶ catInfinity.{u}) :
    ∃ q : simplicialRightCone K ⟶ catInfinity.{u},
      simplicialRightConeDiagram.app K ≫ q = p ∧ IsColimitDiagram q := by
  obtain ⟨M, hC, hW, _, hF, _⟩ := exists_absoluteMarkedModelCategory.{u}
  let : ModelCategory SharpEnrichment.{u} := M
  let : IsLocallyPresentable.{u} SharpEnrichment.{u} := MarkedSSet.isLocallyPresentable
  obtain ⟨I₀, J₀, hI, hJ, hI₀, hJ₀⟩ := exists_absoluteModel_generators hC hW
  exact exists_small_colimitDiagram_catInfinity_of_projectiveColimitNerveTest hC hW hF
    (projectiveColimitNerveTest_of_recognition H (absoluteMarked_isSimplicialModelCategory hC hW)
      I₀ J₀ hI₀ hJ₀) p

/-- Small limits in `Cat∞`, conditional on HTT Theorem 4.2.4.1: Corollary 4.2.4.8
for the absolute marked simplicial model. -/
theorem exists_small_limitDiagram_catInfinity_of_recognition
    (H : HomotopyColimitRecognition.{u})
    {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K] (p : K ⟶ catInfinity.{u}) :
    ∃ q : simplicialLeftCone K ⟶ catInfinity.{u},
      simplicialLeftConeDiagram.app K ≫ q = p ∧ IsLimitDiagram q :=
  exists_small_limitDiagram_catInfinity_of_forwardCoconeRecognition
    (fun hK d hI ↦ (H d hI hK).1) p

/-- `\widehat{Cat}_∞ = Cat∞.{u + 1}` admits limits of `u`-small diagrams,
conditional on HTT Theorem 4.2.4.1 at the universe `u + 1`. The statement is the
body of the hypothesis `LargeCatInfinityHasSmallLimits` used for HTT
Theorem 5.5.3.18 and Proposition 5.5.7.6. -/
theorem largeCatInfinity_hasSmallLimits_of_recognition
    (H : HomotopyColimitRecognition.{u + 1})
    {K : SSet.{u + 2}} [FunctorToTypes.Small.{u} K] (p : K ⟶ largeCatInfinity.{u}) :
    ∃ c : simplicialJoin (Δ[0] : SSet.{u + 2}) K ⟶ largeCatInfinity.{u},
      simplicialJoinInr _ K ≫ c = p ∧ IsLimitDiagram c := by
  let : FunctorToTypes.Small.{u + 1} K := fun d ↦ small_lift.{u + 2, u + 1, u} (K.obj d)
  exact exists_small_limitDiagram_catInfinity_of_recognition H p

end CatInfinity

end HigherToposTheory
