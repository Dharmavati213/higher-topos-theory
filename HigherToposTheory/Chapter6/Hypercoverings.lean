module

public import HigherToposTheory.Chapter6.SimplicialCoskeleton
public import HigherToposTheory.Chapter6.EffectiveEpimorphisms
public import HigherToposTheory.Chapter6.CechTruncation
public import HigherToposTheory.Chapter5.AdjunctionUnitCriterion
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter1.FunctorSimplicialSets
public import HigherToposTheory.Chapter6.GeometricMorphismComposition
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import HigherToposTheory.Chapter7.InfinityToposTruncatedLocality
import all HigherToposTheory.Chapter5.SmallFunctorCoreColimits

/-!
# Hypercoverings

[HTT Definition 6.5.3.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=693), April 9, 2017,
printed p. 675. Let `X` be a quasicategory and `U• : N(Δ)ᵒᵖ ⟶ X` a simplicial object. For each
`n ≥ 0` the `(n - 1)`-coskeleton `coskₙ₋₁` of Notation 6.5.3.1 is restriction to `N(Δ≤ₙ₋₁)ᵒᵖ`
followed by its right adjoint, and `U•` is a *hypercovering* if every unit map
`Uₙ ⟶ (coskₙ₋₁ U•)ₙ` is an effective epimorphism. It is an *effective hypercovering* if moreover
its colimit is a final object.

## Main definitions

- `Hypercovering.matchingDegree n`: the cutoff `n - 1`, with the bottom element for `n = 0`, so
  that `(cosk₋₁ U•)₀` is a final object.
- `Hypercovering.matchingEdge`: the edge `Uₙ ⟶ (coskₙ₋₁ U•)ₙ`, the component at `U•` and `[n]`
  of an actual unit transformation `id ⟶ R ∘ restriction` of the adjunction of
  `SimplicialCoskeleton.RightExtension`.
- `IsHypercovering U`: for every `n`, every right extension `R` and every unit transformation `η`
  of the adjunction (`η.IsUnit`), the edge `matchingEdge n R η U` is an effective epimorphism.
- `IsEffectiveHypercovering U`: a hypercovering with an augmentation which is a simplicial
  resolution of a final object.

## Main results

- `Hypercovering.nonempty_unit`: if `X` admits countable limits, for every `n` a right extension
  and a unit transformation exist, so the quantifiers in `IsHypercovering` are not vacuous.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

namespace Hypercovering

open SimplicialCoskeleton

/-- The cutoff `n - 1` of the coskeleton used in degree `n`. In degree `0` the truncated index is
empty, and the corresponding right extension takes the value of a final object. -/
@[expose] def matchingDegree (n : ℕ) : WithBot ℕ :=
  match n with
  | 0 => ⊥
  | k + 1 => (k : WithBot ℕ)

@[simp] theorem matchingDegree_zero : matchingDegree 0 = ⊥ := rfl

@[simp] theorem matchingDegree_succ (n : ℕ) : matchingDegree (n + 1) = (n : WithBot ℕ) := rfl

/-- The vertex of `Fun(N(Δ)ᵒᵖ, X)` given by a simplicial object. -/
abbrev vertex {X : SSet.{u}} (U : SimplicialObjectIn X) : (simplicialObjectCategory X) _⦋0⦌ :=
  functionSpaceVertexEquiv _ X U

/-- **The unit map `Uₙ ⟶ (coskₙ₋₁ U•)ₙ`.** The component at `U•` of a unit transformation
`η : id ⟶ R ∘ restriction` of the adjunction between restriction to `N(Δ≤ₙ₋₁)ᵒᵖ` and the right
extension `R`, evaluated at the vertex `[n]`. -/
@[expose] def matchingEdge {X : SSet.{u}} (n : ℕ) (R : RightExtension (matchingDegree n) X)
    (η : AdjunctionUnitTransformation (restriction (matchingDegree n) X) R.extension)
    (U : SimplicialObjectIn X) :
    Edge ((evalAtVertex (CechTruncation.degreeVertex.{u} n) X).app (op ⦋0⦌) (vertex U))
      ((evalAtVertex (CechTruncation.degreeVertex.{u} n) X).app (op ⦋0⦌)
        ((restriction (matchingDegree n) X ≫ R.extension).app (op ⦋0⦌) (vertex U))) :=
  (η.component (vertex U)).map (evalAtVertex (CechTruncation.degreeVertex.{u} n) X)

/-- The source of `matchingEdge` is the term `Uₙ` of the simplicial object. -/
theorem matchingEdge_source {X : SSet.{u}} (n : ℕ) (U : SimplicialObjectIn X) :
    (evalAtVertex (CechTruncation.degreeVertex.{u} n) X).app (op ⦋0⦌) (vertex U) =
      U.app (op ⦋0⦌) (CechTruncation.degreeVertex.{u} n) :=
  evalAtVertex_functionSpaceVertexEquiv U _

/-- If `X` admits countable limits, then in every degree the coskeleton has a right extension and
the adjunction has a unit transformation. -/
theorem nonempty_unit {X : SSet.{u}} [X.Quasicategory] (hX : AdmitsCountableLimits X) (n : ℕ) :
    ∃ (R : RightExtension (matchingDegree n) X)
      (η : AdjunctionUnitTransformation (restriction (matchingDegree n) X) R.extension),
      @AdjunctionUnitTransformation.IsUnit _ _ _ _ η (functorSimplicialSet_quasicategory _ _) := by
  obtain ⟨R⟩ := nonempty_rightExtension (matchingDegree n) X hX
  let : ((ihom (simplexCategoryNerve.{u}).op).obj X).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : ((ihom (truncatedIndex.{u} (matchingDegree n))).obj X).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 R.adjunction
  exact ⟨R, η, hη⟩

end Hypercovering

open Hypercovering SimplicialCoskeleton

/-- An ∞-topos admits the countable limits used by the coskeleton of Notation 6.5.3.1. -/
theorem IsInfinityTopos.admitsCountableLimits {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) : AdmitsCountableLimits X := by
  intro K hK d
  let : Fact (Cardinal.aleph.{u + 1} 1).IsRegular := ⟨Cardinal.isRegular_aleph_one⟩
  let : FunctorToTypes.Small.{u} K := fun m ↦ by
    have h := hasCardinalLT_degree_of_isKappaSmall hK m.unop.len
    rw [hasCardinalLT_iff_cardinal_mk_lt, Cardinal.lt_aleph_one_iff, Cardinal.mk_le_aleph0_iff] at h
    exact Countable.toSmall _
  obtain ⟨q, hq, hl⟩ := IsInfinityTopos.exists_isLimitDiagram hX d
  exact ⟨q, hq, hl⟩

/-- **HTT Definition 6.5.3.2 (hypercovering).** A simplicial object `U•` of a quasicategory `X` is a
hypercovering if for each `n ≥ 0` the unit map `Uₙ ⟶ (coskₙ₋₁ U•)ₙ` is an effective epimorphism.
The unit map is the component of any unit transformation of the coskeleton adjunction of Notation
6.5.3.1. By `Hypercovering.nonempty_unit` such data exist when `X` admits countable limits, in
particular in an ∞-topos. -/
@[expose] def IsHypercovering {X : SSet.{u}} [X.Quasicategory] (U : SimplicialObjectIn X) : Prop :=
  ∀ (n : ℕ) (R : RightExtension (matchingDegree n) X)
    (η : AdjunctionUnitTransformation (restriction (matchingDegree n) X) R.extension),
    @AdjunctionUnitTransformation.IsUnit _ _ _ _ η (functorSimplicialSet_quasicategory _ _) →
      IsEffectiveEpimorphism (matchingEdge n R η U)

/-- **HTT Definition 6.5.3.2 (effective hypercovering).** A hypercovering whose colimit is a final
object: it has an augmentation which is a simplicial resolution (a colimit diagram) with final
augmentation vertex. -/
@[expose] def IsEffectiveHypercovering {X : SSet.{u}} [X.Quasicategory] (U : SimplicialObjectIn X) : Prop :=
  IsHypercovering U ∧ ∃ V : AugmentedSimplicialObjectIn X, V.forget = U ∧
    IsSimplicialResolution V ∧ IsFinal X (SSet.yonedaEquiv V.augmentationVertex)

end

end HigherToposTheory
