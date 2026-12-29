module

public import HigherToposTheory.Chapter4.CofinalContravariantEquivalence

/-!
# Right anodyne maps and contravariant trivial cofibrations

[HTT Proposition 4.1.2.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=246)
(April 2017, pp. 228–229) characterizes right anodyne maps by the contravariant
cofibration and equivalence conditions over their target or any subsequent base.
-/

public section

open CategoryTheory LeanFormalizations.Quasicategories

universe u

namespace HigherToposTheory

variable {A B : SSet.{u}}

/-- A map is right anodyne precisely when it is a contravariant trivial
cofibration over its target, the equivalence of (1) and (3). -/
theorem isRightAnodyne_iff_contravariantTrivialCofibration_over_target (i : A ⟶ B) :
    IsRightAnodyne i ↔ (contravariantCofibrations B ⊓ contravariantHEquivalences B)
      (Over.homMk i (Category.comp_id i) : Over.mk i ⟶ Over.mk (𝟙 B)) := by
  refine ⟨fun h => contravariantCofibrations_inf_contravariantHEquivalences_of_isRightAnodyne _ h,
    fun h => ?_⟩
  let : Mono i := (contravariantCofibrations_iff _).1 h.1
  exact (isCofinal_iff_isRightAnodyne_of_mono i).1
    ((isCofinal_iff_contravariantHEquivalence_over_target i).2 h.2)

/-- A map is right anodyne precisely when it is a contravariant trivial
cofibration over every subsequent base, the equivalence of (1) and (2). -/
theorem isRightAnodyne_iff_contravariantTrivialCofibration_over_every_base (i : A ⟶ B) :
    IsRightAnodyne i ↔ ∀ (C : SSet.{u}) (j : B ⟶ C),
      (contravariantCofibrations C ⊓ contravariantHEquivalences C)
        (Over.homMk i rfl : Over.mk (i ≫ j) ⟶ Over.mk j) := by
  refine ⟨fun h _ _ =>
    contravariantCofibrations_inf_contravariantHEquivalences_of_isRightAnodyne _ h,
    fun h => ?_⟩
  apply (isRightAnodyne_iff_contravariantTrivialCofibration_over_target i).2
  obtain ⟨hMono, hEquiv⟩ := h B (𝟙 B)
  refine ⟨(contravariantCofibrations_iff _).2 ((contravariantCofibrations_iff _).1 hMono), ?_⟩
  simpa only [Category.comp_id] using hEquiv

end HigherToposTheory
