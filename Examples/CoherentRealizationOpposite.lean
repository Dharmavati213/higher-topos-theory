module

import HigherToposTheory.Chapter1.CoherentRealizationOpposite

/-! Concrete path and degeneracy tests for the native opposite on a standard simplex. -/

open CategoryTheory EnrichedCategory Opposite
open scoped Simplicial

namespace HigherToposTheoryTests.CoherentRealizationOpposite
open HigherToposTheory HigherToposTheory.NativeCoherentOpposite SimplicialThickening
noncomputable section

abbrev V4 := I.{0} ⦋3⦌
abbrev v0 : V4 := ULift.up 0
abbrev v1 : V4 := ULift.up 1
abbrev v2 : V4 := ULift.up 2
abbrev v3 : V4 := ULift.up 3

def samplePath : Path v0 v3 where
  I := {v0,v1,v3}
  left := by simp
  right := by simp
  left_le := fun _ _ ↦ Fin.zero_le _
  le_right := fun _ _ ↦ Fin.le_last _

private abbrev start : cosimplicialThickening.{0}.obj ⦋3⦌ := ⟨v0⟩
private abbrev finish : cosimplicialThickening.{0}.obj ⦋3⦌ := ⟨v3⟩
private def sample : (nerve (Path v0 v3)) _⦋0⦌ := ComposableArrows.mk₀ samplePath

private def reflected : Path v0 v3 :=
  (show (nerve (Path v0 v3)) _⦋0⦌ from
    ((revForward ⦋3⦌).map start finish).app (op ⦋0⦌) sample).obj 0

example : v2 ∈ reflected.I :=
  ⟨v1, by change v1 ∈ ({v0,v1,v3} : Set V4); simp, rfl⟩

example : v1 ∉ reflected.I := by
  rintro ⟨x,h,e⟩
  have hx : x = v2 := by
    have h' := congrArg (rev (d := ⦋3⦌)) e
    rwa [revrev] at h'
  subst x
  change v2 ∈ ({v0,v1,v3} : Set V4) at h
  simp [v0, v1, v2, v3] at h

private abbrev fold : ⦋3⦌ ⟶ ⦋2⦌ := SimplexCategory.σ (0 : Fin 3)

private abbrev v0' : I.{0} ⦋2⦌ := ULift.up 0
private abbrev v2' : I.{0} ⦋2⦌ := ULift.up 2

private def folded : Path v0' v2' :=
  (show (nerve (Path v0' v2')) _⦋0⦌ from
    ((cosimplicialThickening.{0}.map fold).map start finish).app (op ⦋0⦌) sample).obj 0

example : folded.I = ({v0',v2'} : Set (I.{0} ⦋2⦌)) := by
  change fold.toOrderHom.uliftMap '' ({v0,v1,v3} : Set V4) = _
  rw [Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton]
  change ({ULift.up 0, ULift.up 0, ULift.up 2} : Set (I.{0} ⦋2⦌)) = _
  simp

end
end HigherToposTheoryTests.CoherentRealizationOpposite
