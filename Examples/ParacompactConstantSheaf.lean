module

import HigherToposTheory.Chapter7.ParacompactConstantSheaf

/-!
# Constant sheaves on the real line (HTT Theorem 7.1.0.1)

For a paracompact Hausdorff space `X` and a Kan complex `K`, HTT Theorem 7.1.0.1 identifies the
components of `p_* p^* K` with homotopy classes of continuous maps `X ⟶ |K|`. Two continuous maps
therefore land in the same component exactly when they are homotopic.

On the real line every map `f : ℝ ⟶ |K|` is homotopic to the constant map at `f 0` through the
moving family `x ↦ f ((1 - t) x)`. So its component in `p_* p^* K` is the component of a constant
map, and two maps `ℝ ⟶ |K|` land in the same component exactly when their values at `0` are joined
by a path in `|K|`.
-/

open CategoryTheory HigherToposTheory Opposite SSet TopologicalSpace
open scoped Simplicial

namespace HigherToposTheory.Examples.ParacompactConstantSheaf

noncomputable section

/-- Two continuous maps `X ⟶ |K|` are homotopic exactly when HTT Theorem 7.1.0.1 sends them to
the same component of `p_* p^* K`. -/
theorem homotopic_iff_component_eq (X : Type) [TopologicalSpace X] [T2Space X]
    [ParacompactSpace X] (K : SSet.{0}) [K.KanComplex] (f g : C(X, |K|)) :
    f.Homotopic g ↔
      paracompact_constantSheaf_equiv X K (Quot.mk _ f) =
        paracompact_constantSheaf_equiv X K (Quot.mk _ g) := by
  rw [(paracompact_constantSheaf_equiv X K).injective.eq_iff]
  constructor
  · exact fun h ↦ Quot.sound h
  · intro h
    exact ContinuousMap.Homotopic.equivalence.eqvGen_iff.1 (Quot.eqvGen_exact h)

/-- The moving contraction `x ↦ f ((1 - t) x)` of a map out of the real line. -/
def contraction {Y : Type} [TopologicalSpace Y] (f : C(ℝ, Y)) :
    ContinuousMap.Homotopy f (ContinuousMap.const ℝ (f 0)) where
  toFun p := f ((1 - (p.1 : ℝ)) * p.2)
  continuous_toFun := f.continuous.comp
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_snd)
  map_zero_left x := by simp
  map_one_left x := by simp

/-- Every map `ℝ ⟶ |K|` lands in the component of `p_* p^* K` of the constant map at its value
at `0`. -/
theorem component_eq_const (K : SSet.{0}) [K.KanComplex] (f : C(ℝ, |K|)) :
    paracompact_constantSheaf_equiv ℝ K (Quot.mk _ f) =
      paracompact_constantSheaf_equiv ℝ K (Quot.mk _ (ContinuousMap.const ℝ (f 0))) :=
  (homotopic_iff_component_eq ℝ K f _).1 ⟨contraction f⟩

/-- Two maps `ℝ ⟶ |K|` give the same component of `p_* p^* K` exactly when the constant maps at
their values at `0` are homotopic. -/
theorem component_eq_iff (K : SSet.{0}) [K.KanComplex] (f g : C(ℝ, |K|)) :
    paracompact_constantSheaf_equiv ℝ K (Quot.mk _ f) =
        paracompact_constantSheaf_equiv ℝ K (Quot.mk _ g) ↔
      (ContinuousMap.const ℝ (f 0)).Homotopic (ContinuousMap.const ℝ (g 0)) := by
  rw [component_eq_const K f, component_eq_const K g]
  exact (homotopic_iff_component_eq ℝ K _ _).symm

/-- The theorem holds for every left adjoint of the direct image, for instance the chosen one. -/
example (K : SSet.{0}) [K.KanComplex] :
    Nonempty (ContinuousMapHomotopyClasses ℝ |K| ≃
      π₀ (sheafSections
        ((sheafDirectImage (projectionToPoint ℝ) spaces.{0}).app (op ⦋0⦌)
          ((constantSheafPullback ℝ).app (op ⦋0⦌)
            (pointSheafFunctor.app (op ⦋0⦌) (spaces.ofKan (KanCat.of K))))) ⊤)) :=
  paracompact_constantSheaf_bijection ℝ (isQuasicategoryLeftAdjoint_constantSheafPullback ℝ) K
    (pointSheafFunctor.app (op ⦋0⦌) (spaces.ofKan (KanCat.of K)))
    ⟨eqToIso (by rw [sheafValue_pointSheafFunctor_top])⟩

end

end HigherToposTheory.Examples.ParacompactConstantSheaf
