module

import HigherToposTheory.Chapter1.MatchingFilteredSubcolimits
import Mathlib.CategoryTheory.Limits.Shapes.Preorder.Fin
import Mathlib.CategoryTheory.Presentable.Type
import Mathlib.SetTheory.Cardinal.Aleph

/-! A two-stage diagram and a three-stage diagram grow from a singleton to a
two-element type. The total comparison interchanges the two elements. -/

open CategoryTheory Limits Cardinal HigherToposTheory

namespace MatchingFilteredSubcolimitsExample

private def inclusions {I : Type} [Preorder I] (n : I → ℕ) (hn : Monotone n) :
    I ⥤ Type where
  obj i := Fin (n i)
  map h := ↾(Fin.castLE (hn (leOfHom h)))
  map_id _ := by ext x; rfl
  map_comp _ _ := by ext x; rfl

private def leftDiagram : Fin 2 ⥤ Type :=
  inclusions (fun i ↦ i.val + 1) (fun _ _ h ↦ Nat.add_le_add_right h 1)

private def rightDiagram : Fin 3 ⥤ Type :=
  inclusions (fun i ↦ min (i.val + 1) 2) (fun _ _ h ↦ min_le_min_right _ (Nat.add_le_add_right h 1))

private noncomputable def comparison : colimit leftDiagram ≅ colimit rightDiagram :=
  (colimit.isColimit leftDiagram).coconePointUniqueUpToIso
    (colimitOfDiagramTerminal (Fin.isTerminalLast 1) leftDiagram) ≪≫
    (Equiv.swap (0 : Fin 2) 1).toIso ≪≫
    ((colimit.isColimit rightDiagram).coconePointUniqueUpToIso
      (colimitOfDiagramTerminal (Fin.isTerminalLast 2) rightDiagram)).symm

private abbrev κ : Cardinal.{0} := ℵ₀
private noncomputable abbrev τ : Cardinal.{0} := ℵ₁

local instance : Fact κ.IsRegular := ⟨isRegular_aleph0⟩
local instance : Fact τ.IsRegular := ⟨isRegular_aleph_one⟩
local instance : IsCardinalFiltered (Fin 2) τ :=
  isCardinalFiltered_preorder _ _ (fun _ f _ ↦ ⟨Fin.last 1, fun j ↦ Fin.le_last (f j)⟩)
local instance : IsCardinalFiltered (Fin 3) τ :=
  isCardinalFiltered_preorder _ _ (fun _ f _ ↦ ⟨Fin.last 2, fun j ↦ Fin.le_last (f j)⟩)

local instance (a : Fin 2) : IsCardinalPresentable (leftDiagram.obj a) τ :=
  (Types.isCardinalPresentable_iff τ).2
    (hasCardinalLT_of_finite (Fin (a.val + 1)) _ aleph0_lt_aleph_one.le)
local instance (b : Fin 3) : IsCardinalPresentable (rightDiagram.obj b) τ :=
  (Types.isCardinalPresentable_iff τ).2
    (hasCardinalLT_of_finite (Fin (min (b.val + 1) 2)) _ aleph0_lt_aleph_one.le)

/-- Both zero stages survive the restriction and the resulting comparison
commutes with the specified swap of the two-element total colimits. -/
example : ∃ (S : Set (Fin 2)) (T : Set (Fin 3)), 0 ∈ S ∧ 0 ∈ T ∧
    ∃ e : colimit (S.mono_coe.functor ⋙ leftDiagram) ≅
        colimit (T.mono_coe.functor ⋙ rightDiagram),
      e.hom ≫ colimit.pre rightDiagram T.mono_coe.functor =
        colimit.pre leftDiagram S.mono_coe.functor ≫ comparison.hom := by
  have hA : HasCardinalLT ({0} : Set (Fin 2)) τ :=
    hasCardinalLT_of_finite _ _ aleph0_lt_aleph_one.le
  have hB : HasCardinalLT ({0} : Set (Fin 3)) τ :=
    hasCardinalLT_of_finite _ _ aleph0_lt_aleph_one.le
  obtain ⟨S, T, hS, hT, _, _, _, _, e, he⟩ :=
    exists_matching_filtered_subcolimits (show κ < τ from aleph0_lt_aleph_one) leftDiagram rightDiagram
      comparison hA hB
  exact ⟨S, T, hS (by simp), hT (by simp), e, he⟩

end MatchingFilteredSubcolimitsExample
