module

public import HigherToposTheory.Chapter6.GiraudTopos
public import HigherToposTheory.Chapter6.IndPresentabilityComparison
public import HigherToposTheory.Chapter6.PresentableFullSubcategories
public import HigherToposTheory.Chapter6.SliceGeometricMorphism

/-!
# Giraud's theorem for ∞-topoi

[HTT Proposition 6.1.5.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=583) (April 9, 2017,
printed p. 565) and the implication (3) ⇒ (1) of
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
* `isInfinityTopos_of_giraudAxioms`: **HTT Theorem 6.1.0.6, (3) ⇒ (1).**
* `IsInfinityTopos.isPresentableQuasicategory_and_hasSmallUniversalColimits`: the axioms (i) and (ii)
  for an ∞-topos, which is the part of **(1) ⇒ (3)** available here.

The proof applies the construction in `Chapter6/GiraudTopos`, which uses accessibility in the form of
HTT Definition 5.4.2.1, through `IsPresentableQuasicategory.isIndPresentableQuasicategory`.

The axioms (iii) and (iv) for an ∞-topos, and the descent condition (2) of Theorem 6.1.0.6, are
not proved here. In the source they come from Proposition 6.1.3.10, Theorem 6.1.3.9 (4) and
Proposition 6.1.3.19.
-/

public section

open CategoryTheory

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
    hX.isIndPresentableQuasicategory hUniversal hDisjoint hEffective

/-- **HTT Theorem 6.1.0.6, (3) ⇒ (1).** A quasicategory satisfying the ∞-categorical Giraud axioms
is an ∞-topos. The ambient universe `max (u + 1) w` of `X` is arbitrary. -/
theorem isInfinityTopos_of_giraudAxioms {X : SSet.{max (u + 1) w}} [X.Quasicategory]
    (hX : IsPresentableQuasicategory.{u, max (u + 1) w} X)
    (hUniversal : HasSmallUniversalColimits.{max (u + 1) w, u} X)
    (hDisjoint : DisjointCoproductPullback.HasDisjointCoproducts X)
    (hEffective : ∀ U : SimplicialObjectIn X, IsGroupoidObject U → IsEffectiveGroupoid U) :
    IsInfinityTopos.{u, w} X :=
  isInfinityTopos_of_giraud hX.isIndPresentableQuasicategory hUniversal hDisjoint hEffective

/-- **HTT Theorem 6.1.0.6, (1) ⇒ (3), axioms (i) and (ii).** An ∞-topos is presentable and its
small colimits are universal. -/
theorem IsInfinityTopos.isPresentableQuasicategory_and_hasSmallUniversalColimits
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) :
    IsPresentableQuasicategory.{u, u + 1} X ∧ HasSmallUniversalColimits.{u + 1, u} X :=
  ⟨hX.isPresentableQuasicategory, hX.hasSmallUniversalColimits⟩

end HigherToposTheory
