module

public import HigherToposTheory.Chapter1.PerfectModelRecognition
public import HigherToposTheory.Chapter2.CovariantEquivalencePushouts
public import HigherToposTheory.Chapter2.SimplicialFactorizations

import HigherToposTheory.Chapter2.CovariantGeometricEquivalence
import HigherToposTheory.Chapter2.CovariantPerfectness
import HigherToposTheory.Chapter3.MarkedCofibrations
import Mathlib.CategoryTheory.LiftingProperties.Over
import Mathlib.CategoryTheory.Presentable.Comma
import Mathlib.CategoryTheory.Presentable.IsDiscrete
import Mathlib.CategoryTheory.Presentable.Presheaf
import Mathlib.CategoryTheory.Presentable.Type

/-!
# The covariant model category

[HTT Proposition 2.1.4.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=87)
(April 2017, printed pp. 69–70) recognizes the covariant model structure on
the slice over an arbitrary simplicial set. Its generating cofibrations
are the standard boundary inclusions over all simplices of the base.
-/

public section

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- The boundary inclusion placed over the base by the simplex `σ`. -/
abbrev covariantBoundaryInclusion {S : SSet.{u}} {n : ℕ} (σ : (Δ[n] : SSet.{u}) ⟶ S) :
    Over.mk ((SSet.boundary n).ι ≫ σ) ⟶ Over.mk σ := Over.homMk (SSet.boundary n).ι rfl

/-- The generating cofibrations of the covariant model category over `S`. -/
@[expose] def covariantBoundaryGenerators (S : SSet.{u}) : MorphismProperty (Over S) :=
  ofHoms fun (i : Σ n : ℕ, (Δ[n] : SSet.{u}) ⟶ S) ↦ covariantBoundaryInclusion i.2

instance (S : SSet.{u}) : IsSmall.{u} (covariantBoundaryGenerators S) := isSmall_ofHoms _

/-- Every standard boundary inclusion placed over `S` is a covariant generator. -/
theorem covariantBoundaryGenerators_boundaryInclusion {S : SSet.{u}} {n : ℕ} (σ : (Δ[n] : SSet.{u}) ⟶ S) :
    covariantBoundaryGenerators S (covariantBoundaryInclusion σ) := by
  unfold covariantBoundaryGenerators
  exact ofHoms.mk (⟨n, σ⟩ : Σ n : ℕ, (Δ[n] : SSet.{u}) ⟶ S)

/-- Right lifting against the generating cofibrations in the slice is the
trivial Kan fibration condition on the original simplicial map. -/
theorem covariantBoundaryGenerators_rlp_iff {S : SSet.{u}} {X Y : Over S} (p : X ⟶ Y) :
    (covariantBoundaryGenerators S).rlp p ↔ trivialKanFibrations p.left := by
  rw [trivialKanFibrations_iff]
  constructor
  · intro hp n
    refine hasLiftingProperty_left_of_forall_over (SSet.boundary n).ι p (fun σ ↦ ?_)
    exact hp (covariantBoundaryInclusion σ) (covariantBoundaryGenerators_boundaryInclusion σ)
  · intro hp
    rintro _ _ _ ⟨⟨n, σ⟩⟩
    let : HasLiftingProperty (covariantBoundaryInclusion σ).left p.left := hp n
    exact HasLiftingProperty.over (covariantBoundaryInclusion σ) p

private theorem isLocallyPresentable_covariantSlice (S : SSet.{u}) :
    IsLocallyPresentable.{u} (Over S) := by
  let : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  let : IsCardinalAccessibleCategory (Over S) Cardinal.aleph0.{u} :=
    Comma.isCardinalAccessibleCategory (𝟭 SSet.{u}) (Functor.fromPUnit S) Cardinal.aleph0.{u}
  exact ⟨Cardinal.aleph0, inferInstance, {}⟩

private theorem isWeaklySaturated_covariantCofibrations (S : SSet.{u}) :
    IsWeaklySaturated.{u} (covariantCofibrations S) := by
  have h : covariantCofibrations S = (monomorphisms SSet.{u}).inverseImage (Over.forget S) := by
    ext X Y f
    exact covariantCofibrations_iff f
  rw [h]
  exact isWeaklySaturated_inverseImage (Over.forgetAdjStar S) (monomorphisms SSet.{u})

/-- The boundary inclusions over the simplices of `S` generate precisely the
covariant cofibrations. -/
theorem weakSaturation_covariantBoundaryGenerators (S : SSet.{u}) :
    weakSaturation.{u} (covariantBoundaryGenerators S) = covariantCofibrations S := by
  let : IsLocallyPresentable.{u} (Over S) := isLocallyPresentable_covariantSlice S
  let : IsWeaklySaturated.{u} (covariantCofibrations S) := isWeaklySaturated_covariantCofibrations S
  let I := covariantBoundaryGenerators S
  let : HasFunctorialFactorization (weakSaturation.{u} I) I.rlp :=
    hasFunctorialFactorization_smallObject I
  have hLeft : I.rlp.llp = weakSaturation.{u} I :=
    llp_eq_of_le_llp_of_hasFactorization_of_isStableUnderRetracts (weakSaturation_le_llp_rlp I)
  refine le_antisymm (weakSaturation_le ?_) ?_
  · rintro _ _ _ ⟨⟨n, σ⟩⟩
    exact (covariantCofibrations_iff (covariantBoundaryInclusion σ)).2 inferInstance
  · rw [← hLeft]
    intro X Y i hi A B p hp
    have hpUnderlying : (monomorphisms SSet.{u}).rlp p.left := by
      rw [SSet.rlp_monomorphisms]
      exact (covariantBoundaryGenerators_rlp_iff p).1 hp
    let : HasLiftingProperty i.left p.left := hpUnderlying i.left ((covariantCofibrations_iff i).1 hi)
    exact HasLiftingProperty.over i p

/-- HTT Proposition 2.1.4.7. The printed covariant classes on the slice over
any simplicial set form a left proper model category. The boundary inclusions
and a small family of generating trivial cofibrations exhibit its combinatorial
structure. -/
theorem exists_covariantModelCategory (S : SSet.{u}) :
    ∃ M : ModelCategory (Over S), letI := M
      IsLeftProper (Over S) ∧ IsLocallyPresentable.{u} (Over S) ∧
        cofibrations (Over S) = covariantCofibrations S ∧
        weakEquivalences (Over S) = covariantHEquivalences S ∧
        fibrations (Over S) = covariantHFibrations S ∧
        cofibrations (Over S) = weakSaturation.{u} (covariantBoundaryGenerators S) ∧
        ∃ (J : MorphismProperty (Over S)) (_ : IsSmall.{u} J),
          trivialCofibrations (Over S) = weakSaturation.{u} J := by
  let : IsLocallyPresentable.{u} (Over S) := isLocallyPresentable_covariantSlice S
  let : IsWeaklySaturated.{u} (covariantCofibrations S) := isWeaklySaturated_covariantCofibrations S
  let I := covariantBoundaryGenerators S
  let W := covariantHEquivalences S
  have hGen : weakSaturation.{u} I = covariantCofibrations S :=
    weakSaturation_covariantBoundaryGenerators S
  have hPush : I ≤ preservesWeakEquivalencesAfterPushout W := by
    intro X Y f hf X' Y' X'' Y'' a b i g g' i' first second hg
    have hcf : covariantCofibrations S f := hGen ▸ le_weakSaturation I f hf
    have hci : covariantCofibrations S i := (covariantCofibrations S).of_isPushout first.flip hcf
    exact covariantHEquivalences_of_isPushout_of_covariantCofibration second.flip hg hci
  have hTriv : I.rlp ≤ W := by
    intro X Y p hp
    apply covariantHEquivalences_of_rlp_monomorphisms
    rw [SSet.rlp_monomorphisms]
    exact (covariantBoundaryGenerators_rlp_iff p).1 hp
  obtain ⟨M, hProper, hCof, hEquiv, hFib, hTrivGen⟩ :=
    exists_leftProper_combinatorialModelCategory_of_perfect W I
      (isPerfectMorphismClass_covariantHEquivalences S) hPush hTriv
  refine ⟨M, hProper, inferInstance, hCof.trans hGen, hEquiv, ?_, hCof, hTrivGen⟩
  rw [hFib, hGen]
  ext X Y p
  exact ⟨fun h ↦ (covariantHFibrations_iff p).2 (fun _ _ i hc hw ↦ h i ⟨hc, hw⟩),
    fun h _ _ i hi ↦ (covariantHFibrations_iff p).1 h i hi.1 hi.2⟩

end HigherToposTheory
