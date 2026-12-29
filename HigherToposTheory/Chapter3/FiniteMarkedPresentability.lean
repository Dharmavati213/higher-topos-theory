module

public import HigherToposTheory.Chapter3.MarkedSmallObject
public import Mathlib.CategoryTheory.Presentable.Finite
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import Mathlib.CategoryTheory.Limits.Over

/-!
# Finite presentability in the marked slice

Finite marked simplicial sets give the test objects for the filtered-colimit
compatible replacement in the proof of
[HTT Proposition 3.1.3.7(1), printed p. 158](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=176).
Their marked edges form a finite set even when there are infinitely many
degenerate simplices in all degrees together. Placing such a test object over
a fixed base preserves finite presentability.
-/

public section

open CategoryTheory Limits SSet

universe u

namespace HigherToposTheory.MarkedSSet

/-- A marked simplicial set with finitely many nondegenerate simplices is finitely presentable. -/
instance isFinitelyPresentable_of_finite (X : MarkedSSet.{u}) [X.obj.Finite] :
    IsFinitelyPresentable.{u} X := by
  let : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  apply isCardinalPresentable_of_hasCardinalLT_marked Cardinal.aleph0 X
  apply (hasCardinalLT_aleph0_iff _).2
  exact Finite.of_injective (fun e : X.marked ↦ SSet.yonedaEquiv e.1)
    (fun _ _ he ↦ Subtype.ext (SSet.yonedaEquiv.injective he))

/-- A finitely presentable marked simplicial set remains finitely presentable when
equipped with a map to a fixed simplicial base. -/
theorem isFinitelyPresentableOver_of_left {S : SSet.{u}} (X : MarkedSSetOver S)
    [IsFinitelyPresentable.{u} X.left] : IsFinitelyPresentable.{u} X := by
  let : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  let F := Over.forget (sharp.obj S)
  let : IsFinitelyPresentable.{u} (F.obj X) := inferInstanceAs (IsFinitelyPresentable.{u} X.left)
  refine IsCardinalPresentable.mk fun J _ _ D c hc ↦ ⟨?_, ?_⟩
  · intro g
    obtain ⟨j, f, hf⟩ := IsCardinalPresentable.exists_hom_of_isColimit Cardinal.aleph0
      (isColimitOfPreserves F hc) (F.map g)
    have hf' : f ≫ (c.ι.app j).left = g.left := hf
    have hw : f ≫ (D.obj j).hom = X.hom :=
      calc
        _ = f ≫ ((c.ι.app j).left ≫ c.pt.hom) :=
          congrArg (f ≫ ·) (Over.w (c.ι.app j)).symm
        _ = g.left ≫ c.pt.hom := by rw [← Category.assoc, hf']
        _ = _ := Over.w g
    exact ⟨j, Over.homMk f hw, Over.OverMorphism.ext hf'⟩
  · intro j f g h
    obtain ⟨k, a, ha⟩ := IsCardinalPresentable.exists_eq_of_isColimit' Cardinal.aleph0
      (isColimitOfPreserves F hc) (F.map f) (F.map g)
      (congrArg CommaMorphism.left h)
    exact ⟨k, a, Over.OverMorphism.ext ha⟩

/-- Place a finitely presentable marked simplicial set over a specified base map. -/
theorem isFinitelyPresentableOver_mk {S : SSet.{u}} (X : MarkedSSet.{u})
    [IsFinitelyPresentable.{u} X] (p : X.obj ⟶ S) :
    IsFinitelyPresentable.{u} (MarkedSSetOver.mk X p) :=
  @isFinitelyPresentableOver_of_left _ (MarkedSSetOver.mk X p)
    (inferInstanceAs (IsFinitelyPresentable.{u} X))

end HigherToposTheory.MarkedSSet
