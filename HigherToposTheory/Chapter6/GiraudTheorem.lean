module

public import HigherToposTheory.Chapter5.AccessibleQuasicategoryComparison
public import HigherToposTheory.Chapter6.GiraudTopos
public import HigherToposTheory.Chapter6.InfinityToposGiraudAxioms
public import HigherToposTheory.Chapter6.PresentableFullSubcategories
public import HigherToposTheory.Chapter6.SliceGeometricMorphism

/-!
# Giraud's theorem for ∞-topoi

[HTT Proposition 6.1.5.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=583) (April 9, 2017,
printed p. 565) and the equivalence (1) ⇔ (3) of
[HTT Theorem 6.1.0.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=547) (printed p. 529),
with presentability in the sense of HTT Definition 5.5.0.1 (`IsPresentableQuasicategory`).

The ∞-categorical Giraud axioms for `X` are:
1. `X` is presentable;
2. colimits in `X` are universal (`HasSmallUniversalColimits`);
3. coproducts in `X` are disjoint (`DisjointCoproductPullback.HasDisjointCoproducts`);
4. every groupoid object of `X` is effective (`IsEffectiveGroupoid`).

The proof of Proposition 6.1.5.3 begins with "Let `X` be an ∞-topos". As corrected in the
[erratum](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3344),
the hypothesis used is that `X` satisfies the four axioms above, and so it is here.

## Main statements

* `exists_finiteLimitPresheafLocalization_of_giraudAxioms`: **HTT Proposition 6.1.5.3.** Under the
  four axioms there are a small quasicategory `C` with finite limits and an accessible left exact
  localization `P(C) → X`. The quasicategory `X` lies in any ambient universe `max (u + 1) w`;
  smallness and presentability are measured by `u`.
* `isInfinityTopos_of_giraudAxioms`: **HTT Theorem 6.1.0.6, (3) ⇒ (1)**, in any ambient universe.
* `IsInfinityTopos.hasSmallUniversalColimits_anyUniverse`, `IsInfinityTopos.hasDisjointCoproducts`
  and `IsInfinityTopos.isEffectiveGroupoid`: the axioms (ii), (iii) and (iv) for an ∞-topos in any
  ambient universe.
* `isInfinityTopos_iff_giraudAxioms`: **HTT Theorem 6.1.0.6, (1) ⇔ (3)**, for `X : SSet.{u + 1}`.
  Here presentability of an ∞-topos is `IsInfinityTopos.isPresentableQuasicategory`.

The direction (3) ⇒ (1) applies the construction in `Chapter6/GiraudTopos`, which uses
accessibility in the form of HTT Definition 5.4.2.1. The two forms of presentability agree by
`isPresentableQuasicategory_iff_isIndPresentableQuasicategory` (HTT Theorem 5.5.1.1).

* `IsInfinityTopos.isPresentableQuasicategory_and_descent`: **HTT Theorem 6.1.0.6, (1) ⇒ (2)**,
  for `X : SSet.{u + 1}`. Condition (2) is stated as printed: `X` is presentable, and for every
  transformation `α : p → q` of small cone diagrams such that `q` is a colimit diagram and `α|K`
  is Cartesian, `p` is a colimit diagram if and only if `α` is Cartesian.

The implication (2) ⇒ (3) is HTT Proposition 6.1.3.19 and is not proved here.
-/

public section

open CategoryTheory MonoidalClosed
open LeanFormalizations.Quasicategories (arrowEndpoint)
open scoped Simplicial

universe u w

namespace HigherToposTheory

/-- **HTT Proposition 6.1.5.3.** Let `X` be a quasicategory satisfying the ∞-categorical Giraud
axioms: `X` is presentable, colimits in `X` are universal, coproducts in `X` are disjoint, and every
groupoid object of `X` is effective. Then there exist a small quasicategory `C` which admits finite
limits and an accessible left exact localization `L : P(C) → X`: `L` has a fully faithful right
adjoint `G`, `L` is left exact, and `L ≫ G` preserves small `τ`-filtered colimits for some small
regular `τ`. The ambient universe `max (u + 1) w` of `X` is arbitrary. -/
theorem exists_finiteLimitPresheafLocalization_of_giraudAxioms
    {X : SSet.{max (u + 1) w}} [X.Quasicategory]
    (hX : IsPresentableQuasicategory.{u, max (u + 1) w} X)
    (hUniversal : HasSmallUniversalColimits.{max (u + 1) w, u} X)
    (hDisjoint : DisjointCoproductPullback.HasDisjointCoproducts X)
    (hEffective : ∀ U : SimplicialObjectIn X, IsGroupoidObject U → IsEffectiveGroupoid U) :
    ∃ (C : SSet.{u}) (_ : C.Quasicategory), AdmitsFiniteColimits C.op ∧
      ∃ (L : PresheafAmbient.presheaves.{u, w} C ⟶ X) (G : X ⟶ PresheafAmbient.presheaves.{u, w} C),
        IsQuasicategoryLeftAdjoint L G ∧ SimplicialMap.IsFullyFaithful G ∧ IsLeftExact L ∧
          ∃ τ : Cardinal.{u}, IsKappaContinuousOfSize (L ≫ G) τ :=
  GiraudPresheafPresentation.exists_finiteLimitPresheafLocalization
    ((isPresentableQuasicategory_iff_isIndPresentableQuasicategory X).1 hX) hUniversal hDisjoint hEffective

/-- **HTT Theorem 6.1.0.6, (3) ⇒ (1).** A quasicategory satisfying the ∞-categorical Giraud axioms
is an ∞-topos. The ambient universe `max (u + 1) w` of `X` is arbitrary. -/
theorem isInfinityTopos_of_giraudAxioms {X : SSet.{max (u + 1) w}} [X.Quasicategory]
    (hX : IsPresentableQuasicategory.{u, max (u + 1) w} X)
    (hUniversal : HasSmallUniversalColimits.{max (u + 1) w, u} X)
    (hDisjoint : DisjointCoproductPullback.HasDisjointCoproducts X)
    (hEffective : ∀ U : SimplicialObjectIn X, IsGroupoidObject U → IsEffectiveGroupoid U) :
    IsInfinityTopos.{u, w} X :=
  isInfinityTopos_of_giraud ((isPresentableQuasicategory_iff_isIndPresentableQuasicategory X).1 hX) hUniversal hDisjoint hEffective

/-- **HTT Theorem 6.1.0.6, (1) ⇔ (3).** A quasicategory `X : SSet.{u + 1}` is an ∞-topos if and
only if it satisfies the ∞-categorical Giraud axioms: `X` is presentable, colimits in `X` are
universal, coproducts in `X` are disjoint, and every groupoid object of `X` is effective. -/
theorem isInfinityTopos_iff_giraudAxioms {X : SSet.{u + 1}} [X.Quasicategory] :
    IsInfinityTopos.{u, u + 1} X ↔
      IsPresentableQuasicategory.{u, u + 1} X ∧ HasSmallUniversalColimits.{u + 1, u} X ∧
        DisjointCoproductPullback.HasDisjointCoproducts X ∧
          ∀ U : SimplicialObjectIn X, IsGroupoidObject U → IsEffectiveGroupoid U :=
  ⟨fun hX ↦ ⟨hX.isPresentableQuasicategory, hX.hasSmallUniversalColimits_anyUniverse,
      hX.hasDisjointCoproducts, hX.isEffectiveGroupoid⟩,
    fun ⟨hP, hU, hD, hE⟩ ↦ isInfinityTopos_of_giraudAxioms.{u, u + 1} hP hU hD hE⟩

/-- **HTT Theorem 6.1.0.6, (1) ⇒ (2).** An ∞-topos `X : SSet.{u + 1}` is presentable, and for every
transformation `α : p → q` of diagrams `K^▷ → X` over a small simplicial set `K` such that `q` is a
colimit diagram and `α|K` is a Cartesian transformation, `p` is a colimit diagram if and only if
`α` is a Cartesian transformation. -/
theorem IsInfinityTopos.isPresentableQuasicategory_and_descent {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) :
    IsPresentableQuasicategory.{u, u + 1} X ∧
      ∀ (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K]
        (α : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X),
        IsColimitDiagram (α ≫ arrowEndpoint X 1) →
          IsCartesianTransformation (simplicialRightConeDiagram.app K ≫ α) →
            (IsColimitDiagram (α ≫ arrowEndpoint X 0) ↔ IsCartesianTransformation α) :=
  ⟨hX.isPresentableQuasicategory, fun _ _ _ hq hK ↦
    hX.isColimitDiagram_iff_isCartesianTransformation hq hK⟩

end HigherToposTheory
