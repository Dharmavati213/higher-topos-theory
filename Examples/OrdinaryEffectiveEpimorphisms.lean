module

import HigherToposTheory.Chapter6.OrdinaryEffectiveEpimorphisms
import HigherToposTheory.Chapter6.EffectiveRelationsInSets
import Mathlib.CategoryTheory.Category.Preorder

/-!
The parity map `Fin 4 ⟶ Fin 2` of types is surjective, hence an effective epimorphism. Through
the criterion it is the quotient map of an effective equivalence relation, and a map out of
`Fin 4` that only depends on parity factors through it.

In the poset `Fin 2`, the arrow `0 ⟶ 1` is an epimorphism and its own kernel pair is the
identity pair. The identity of `0` coequalizes that pair but does not factor through `0 ⟶ 1`,
so the arrow is not an effective epimorphism.
-/

open CategoryTheory HigherToposTheory Limits

namespace OrdinaryEffectiveEpimorphismsExamples

private def parity : Fin 4 ⟶ Fin 2 :=
  TypeCat.ofHom fun x ↦ ⟨x.val % 2, Nat.mod_lt _ (by decide)⟩

private theorem effectiveEpi_parity : EffectiveEpi parity := by
  apply (effectiveEpi_iff_surjective_types parity).2
  intro x
  refine ⟨⟨x.val, Nat.lt_trans x.isLt (by decide)⟩, Fin.ext ?_⟩
  exact Nat.mod_eq_of_lt x.isLt

private theorem parityKernelPair :
    IsKernelPair parity (pullback.fst parity parity) (pullback.snd parity parity) :=
  IsKernelPair.of_hasPullback parity

/-- Parity is the quotient map of an effective equivalence relation on `Fin 4`. -/
example :
    ∃ (S : Type) (q₁ q₂ : S ⟶ Fin 4), IsEquivalenceRelation q₁ q₂ ∧
      IsKernelPair parity q₁ q₂ ∧ IsPushout q₁ q₂ parity parity :=
  (exists_effectiveEquivalenceRelation_iff_precomp parityKernelPair).2
    ((effectiveEpi_iff_precomp parityKernelPair).1 effectiveEpi_parity)

/-- The indicator of the even elements. -/
private def isEven : Fin 4 ⟶ Bool :=
  TypeCat.ofHom fun x ↦ decide (x.val % 2 = 0)

private theorem parity_val (x : Fin 4) : (parity x).val = x.val % 2 :=
  rfl

private theorem isEven_apply (x : Fin 4) : isEven x = decide (x.val % 2 = 0) :=
  rfl

/-- The indicator of the even elements factors through parity. -/
example : ∃ h : Fin 2 ⟶ Bool, parity ≫ h = isEven := by
  have hc : isEven ∈ {g : Fin 4 ⟶ Bool |
      pullback.fst parity parity ≫ g = pullback.snd parity parity ≫ g} := by
    ext z
    have hz := congrArg (fun f ↦ (f z).val) (pullback.condition (f := parity) (g := parity))
    simp only [types_comp_apply, parity_val] at hz
    change isEven (pullback.fst parity parity z) = isEven (pullback.snd parity parity z)
    rw [isEven_apply, isEven_apply, hz]
  rw [← ((effectiveEpi_iff_precomp parityKernelPair).1 effectiveEpi_parity Bool).2] at hc
  exact hc

private def zeroToOne : (0 : Fin 2) ⟶ 1 :=
  homOfLE (by decide)

private instance : Mono zeroToOne :=
  ⟨fun _ _ _ ↦ Subsingleton.elim _ _⟩

private instance : Epi zeroToOne :=
  ⟨fun _ _ _ ↦ Subsingleton.elim _ _⟩

/-- In the poset `Fin 2`, the epimorphism `0 ⟶ 1` is not an effective epimorphism. -/
example : Epi zeroToOne ∧ ¬ EffectiveEpi zeroToOne := by
  refine ⟨inferInstance, fun h ↦ ?_⟩
  have hc : 𝟙 (0 : Fin 2) ∈ {g : (0 : Fin 2) ⟶ 0 | 𝟙 0 ≫ g = 𝟙 0 ≫ g} := rfl
  rw [← ((effectiveEpi_iff_precomp (IsKernelPair.id_of_mono zeroToOne)).1 h 0).2] at hc
  obtain ⟨g, -⟩ := hc
  exact absurd (leOfHom g) (by decide)

end OrdinaryEffectiveEpimorphismsExamples
