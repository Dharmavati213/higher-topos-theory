module

import HigherToposTheory.Chapter7.NisnevichEtalePointHeight
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.KrullDimension.PID
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Examples for heights under étale maps

1. Along the étale open immersion `D(2) = Spec ℤ[1/2] → Spec ℤ`, each prime of `ℤ[1/2]` has the
   height of its contraction. A prime with nonzero contraction has height `1`. In particular the
   prime over `(3)` has height `1`.
2. The flat map `ℚ → ℚ[X]` does not preserve heights: `(X)` has height `1` over the prime `0` of
   height `0`. By the height theorem it is therefore not quasi-finite.
3. The quasi-finite map `ℚ[X] → ℚ`, `X ↦ 0`, does not preserve heights: the prime `0` of `ℚ`
   lies over `(X)`. By the height theorem it is therefore not flat.
-/

open AlgebraicGeometry Polynomial HigherToposTheory.NisnevichEtalePointHeight

namespace HigherToposTheory.NisnevichEtalePointHeight.Examples

/-- The ring `ℤ[1/2]` of the open subscheme `D(2)` of `Spec ℤ`. -/
abbrev IntHalf := Localization.Away (2 : ℤ)

/-- The inclusion of `D(2)` into `Spec ℤ`, as a map of commutative rings. -/
noncomputable abbrev toIntHalf : CommRingCat.of ℤ ⟶ CommRingCat.of IntHalf :=
  CommRingCat.ofHom (algebraMap ℤ IntHalf)

theorem etale_toIntHalf : toIntHalf.hom.Etale :=
  RingHom.etale_algebraMap.mpr inferInstance

/-- Every prime of `ℤ[1/2]` has the height of its contraction to `ℤ`. -/
theorem height_eq_height_comap_intHalf (Q : PrimeSpectrum IntHalf) :
    Q.asIdeal.height = (Q.asIdeal.comap (algebraMap ℤ IntHalf)).height :=
  height_eq_height_comap_of_etale toIntHalf etale_toIntHalf Q

/-- A prime of `ℤ[1/2]` with nonzero contraction has height `1`. -/
theorem height_eq_one_intHalf (Q : PrimeSpectrum IntHalf)
    (hQ : Q.asIdeal.comap (algebraMap ℤ IntHalf) ≠ ⊥) : Q.asIdeal.height = 1 := by
  rw [height_eq_height_comap_intHalf]
  have : (Q.asIdeal.comap (algebraMap ℤ IntHalf)).IsMaximal := IsPrime.to_maximal_ideal hQ
  exact IsPrincipalIdealRing.height_eq_one_of_isMaximal _ Int.not_isField

theorem three_isPrime : (Ideal.span {(3 : ℤ)}).IsPrime :=
  (Ideal.span_singleton_prime (by norm_num)).mpr Int.prime_three

theorem disjoint_powers_two_three :
    Disjoint (Submonoid.powers (2 : ℤ) : Set ℤ) (Ideal.span {(3 : ℤ)}) := by
  rw [Set.disjoint_left]
  rintro _ ⟨k, rfl⟩ h
  have h3 : (3 : ℤ) ∣ 2 := Int.prime_three.dvd_of_dvd_pow (Ideal.mem_span_singleton.mp h)
  norm_num at h3

/-- The point of `D(2)` over the point `(3)` of `Spec ℤ`. -/
noncomputable def pointOverThree : PrimeSpectrum IntHalf :=
  ⟨(Ideal.span {(3 : ℤ)}).map (algebraMap ℤ IntHalf),
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers 2) IntHalf _ three_isPrime
      disjoint_powers_two_three⟩

theorem comap_pointOverThree :
    pointOverThree.asIdeal.comap (algebraMap ℤ IntHalf) = Ideal.span {(3 : ℤ)} :=
  IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers 2) IntHalf three_isPrime
    disjoint_powers_two_three

/-- The prime over `(3)` in `ℤ[1/2]` has height `1`, the height of `(3)` in `ℤ`. -/
theorem height_pointOverThree : pointOverThree.asIdeal.height = 1 :=
  height_eq_one_intHalf _ (by
    rw [comap_pointOverThree, Ne, Ideal.span_singleton_eq_bot]
    norm_num)

/-- The local ring of `D(2)` at each point has the Krull dimension of the local ring of
`Spec ℤ` at its image. -/
theorem ringKrullDim_stalk_intHalf (x : Spec (CommRingCat.of IntHalf)) :
    ringKrullDim ((Spec (CommRingCat.of IntHalf)).presheaf.stalk x) =
      ringKrullDim ((Spec (CommRingCat.of ℤ)).presheaf.stalk (Spec.map toIntHalf x)) :=
  have : Etale (Spec.map toIntHalf) := HasRingHomProperty.Spec_iff.mpr etale_toIntHalf
  ringKrullDim_stalk_eq_of_etale (Spec.map toIntHalf) x

/-- The point `(X)` of `Spec ℚ[X]`. -/
noncomputable def pointX : PrimeSpectrum ℚ[X] :=
  ⟨Ideal.span {X}, (Ideal.span_singleton_prime X_ne_zero).mpr prime_X⟩

theorem height_pointX_ne_zero : pointX.asIdeal.height ≠ 0 := by
  rw [Ne, Ideal.height_eq_zero_iff_eq_bot]
  change Ideal.span {X} ≠ ⊥
  rw [Ne, Ideal.span_singleton_eq_bot]
  exact X_ne_zero

theorem height_prime_rat (P : PrimeSpectrum ℚ) : P.asIdeal.height = 0 := by
  rw [Ideal.height_eq_zero_iff_eq_bot]
  exact (Ideal.eq_bot_or_top P.asIdeal).resolve_right Ideal.IsPrime.ne_top'

/-- The flat map `ℚ → ℚ[X]` is not quasi-finite: it does not preserve the height of `(X)`. -/
theorem not_quasiFinite_C : ¬ (algebraMap ℚ ℚ[X]).QuasiFinite := by
  intro hqf
  have hflat : (algebraMap ℚ ℚ[X]).Flat := RingHom.flat_algebraMap_iff.mpr inferInstance
  have h := height_eq_height_comap_of_flat_of_quasiFinite
    (CommRingCat.ofHom (algebraMap ℚ ℚ[X])) hflat hqf pointX
  exact height_pointX_ne_zero (h.trans (height_prime_rat (PrimeSpectrum.comap _ pointX)))

/-- The quasi-finite map `ℚ[X] → ℚ`, `X ↦ 0`, is not flat: the prime `0` of `ℚ`, of height `0`,
lies over `(X)`. -/
theorem not_flat_evalZero : ¬ (evalRingHom (0 : ℚ)).Flat := by
  intro hflat
  have hqf : (evalRingHom (0 : ℚ)).QuasiFinite :=
    .of_finite (.of_surjective _ fun a ↦ ⟨C a, eval_C⟩)
  have h := height_eq_height_comap_of_flat_of_quasiFinite
    (CommRingCat.ofHom (evalRingHom (0 : ℚ))) hflat hqf (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℚ)
  have hX : (⊥ : Ideal ℚ).comap (evalRingHom (0 : ℚ)) ≠ ⊥ := fun he ↦ X_ne_zero (by
    simpa using (he ▸ (Ideal.mem_comap.mpr (by simp) :
      (X : ℚ[X]) ∈ (⊥ : Ideal ℚ).comap (evalRingHom (0 : ℚ)))))
  have h0 : ((⊥ : Ideal ℚ).comap (evalRingHom (0 : ℚ))).height ≠ 0 := by
    rw [Ne, Ideal.height_eq_zero_iff_eq_bot]
    exact hX
  exact h0 (h.symm.trans (height_prime_rat ⟨⊥, Ideal.isPrime_bot⟩))

end HigherToposTheory.NisnevichEtalePointHeight.Examples
