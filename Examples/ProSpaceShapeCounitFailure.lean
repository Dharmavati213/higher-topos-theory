module

import HigherToposTheory

/-!
# Examples for HTT Warning 7.1.6.16 (`ProSpaceShapeCounitFailure`)

Positive and negative examples contrasting:
1. The cofiltered tail tower `Tail n = {k ≥ n}` whose `Set`-level and `∞`-categorical Pro-space
   `X̂_tail` (`Y ↦ colim_n Y^{Tail n}`) has trivial local-systems limit `𝒮_{/X̂_tail} ≃ Δ[0]`
   and shape `Sh(Δ[0]) ≃ const(*)` NOT equivalent to `X̂_tail` (with explicit counit failure).
2. Discrete representable Pro-spaces `powerSpaces A` (`Y ↦ Y^A`), whose slice ∞-topos
   `𝒮_{/A} ≃ ∏_A 𝒮` has shape `Sh(𝒮_{/A}) ≃ powerSpaces A` (verified for `*`, `Fin 2`, `∅`,
   and arbitrary `u`-small `A`).
-/

open CategoryTheory Opposite SSet HigherToposTheory
open HigherToposTheory.ProSpaceShapeCounitFailure
open scoped Simplicial

namespace HigherToposTheoryExamples

/-- Set-level counterexample: `lim_n Tail n = ∅`, `X̂_tail(∅) = ∅`, `X̂_tail(Bool)` is infinite,
and the canonical shape counit `SetSliceShape ⟶ SetTailProFunctor` fails to be bijective at both
`∅` and `Bool`. -/
example :
    IsEmpty SetTailLimit.{0} ∧
      IsEmpty (SetTailProFunctor.{0} PEmpty.{1}) ∧
      Infinite (SetTailProFunctor.{0} (ULift.{0} Bool)) ∧
      ¬ Function.Bijective (setTailShapeCounit.{0} PEmpty.{1}) ∧
      ¬ Function.Bijective (setTailShapeCounit.{0} (ULift.{0} Bool)) :=
  ⟨setTailLimit_isEmpty,
    setTailProFunctor_empty_isEmpty,
    setTailProFunctor_bool_infinite,
    not_bijective_setTailShapeCounit_empty,
    not_bijective_setTailShapeCounit_bool⟩

/-- Set-level positive contrast: for every representable Pro-set `A`, evaluation at `A` gives a
bijective shape counit `(A → Y) ⟶ (A → Y)`. -/
example (A Y : Type) :
    Function.Bijective (fun f : A → Y ↦ f) :=
  bijective_setRepresentableCounit A Y

/-- ∞-categorical counterexample (HTT Warning 7.1.6.16): `X̂_tail = tailGermSpaces` is an accessible
left exact functor `𝒮 ⟶ 𝒮` (a Pro-space) with `X̂_tail(∅)` empty, `X̂_tail(*)` contractible, and
`π₀(X̂_tail(Bool))` infinite; its local-systems limit `Δ[0]` has a canonical cone to the tail slice
tower `{𝒮_{/Tail n}}`, and ANY ∞-topos admitting a homotopy-compatible cone collapses to `Δ[0]`
with shape not equivalent to `X̂_tail`. -/
example :
    IsProSpace tailGermSpaces.{0} ∧
      IsEmpty ((spaces.vertexEquiv (tailGermSpaces.{0}.app (op ⦋0⦌) emptySpaceVertex)).obj _⦋0⦌) ∧
      Nonempty (Unique ((spaces.vertexEquiv
        (tailGermSpaces.{0}.app (op ⦋0⦌) (spaces.ofKan onePointSpace.{0}))).obj _⦋0⦌)) ∧
      Infinite (SSet.π₀ (spaces.vertexEquiv
        (tailGermSpaces.{0}.app (op ⦋0⦌) (spaces.ofKan (discreteKan (ULift.{0} Bool))))).obj) ∧
      IsProSpace (shapeFunctor trivialToposTerminalMorphism.{0}) ∧
      ¬ tailShapeCounit.{0}.IsEquivalence :=
  ⟨isProSpace_tailGermSpaces,
    tailGermSpaces_empty_isEmpty,
    tailGermSpaces_point_unique,
    tailGermSpaces_bool_pi0_infinite,
    isProSpace_shapeFunctor_trivialTopos,
    not_isEquivalence_tailShapeCounit⟩

/-- Universal collapse & failure for any ∞-topos `X` equipped with a homotopy-compatible cone of
geometric morphisms `π n : X ⟶ 𝒮_{/Tail n}` and any geometric morphism `q : X ⟶ 𝒮`. -/
example {X : SSet.{1}} (hX : IsInfinityTopos.{0, 1} X)
    (π : ∀ n : ℕ, GeometricMorphism.{0, 1} X (tailSliceTopos.{0} n))
    (hcompat : ∀ n : ℕ,
      AreHomotopic ((tailSliceTransition.{0} (Nat.zero_le n)).inverseImage ≫ (π n).inverseImage)
        (π 0).inverseImage)
    (q : GeometricMorphism.{0, 1} X spaces.{0}) :
    SimplicialMap.IsCategoricalEquivalence (stdSimplex.isTerminalObj₀.from X) ∧
      ¬ IsEquivProSpace (shapeFunctor q) tailGermSpaces.{0} :=
  ⟨isCategoricalEquivalence_toPoint_of_tailSliceCone hX π hcompat,
    not_isEquivProSpace_shape_tailGermSpaces_of_tailSliceCone hX π hcompat q⟩

/-- Existential statement of HTT Warning 7.1.6.16. -/
example :
    ∃ (Xhat : ProSpace.{0}) (X : SSet.{1}) (q : GeometricMorphism.{0, 1} X spaces.{0}),
      IsProSpace (shapeFunctor q) ∧
      Nonempty (ProSpaceMorphism (shapeFunctor q) Xhat.functor) ∧
      ¬ IsEquivProSpace (shapeFunctor q) Xhat.functor :=
  exists_proSpace_shape_not_equiv

/-- Positive contrast (representable discrete Pro-spaces): for `*`, `Fin 2`, `∅`, and any small
type `A`, `powerSpaces A` is a Pro-space and the shape `Sh(𝒮_{/A})` of the discrete slice ∞-topos
`𝒮_{/A} ≃ ∏_A 𝒮` IS equivalent in `Pro(𝒮)` to `powerSpaces A`. -/
example (A : Type) :
    IsProSpace (powerSpaces A) ∧
      IsInfinityTopos.{0, 1} (discreteSliceTopos A) ∧
      IsEquivProSpace (shapeFunctor (representableSliceTerminalMorphism A)) (powerSpaces A) ∧
      IsEquivProSpace (shapeFunctor (representableSliceTerminalMorphism PUnit.{1}))
        (powerSpaces PUnit.{1}) ∧
      IsEquivProSpace (shapeFunctor (representableSliceTerminalMorphism (ULift.{0} (Fin 2))))
        (powerSpaces (ULift.{0} (Fin 2))) ∧
      IsEquivProSpace (shapeFunctor (representableSliceTerminalMorphism PEmpty.{1}))
        (powerSpaces PEmpty.{1}) :=
  ⟨isProSpace_powerSpaces A,
    isInfinityTopos_discreteSliceTopos A,
    isEquivProSpace_representableShape A,
    isEquivProSpace_representableShape_punit,
    isEquivProSpace_representableShape_fin2,
    isEquivProSpace_representableShape_pempty⟩

end HigherToposTheoryExamples
