module

import HigherToposTheory.Chapter3.EnrichedModel.PresentableUniverseCore

/-! The continuous presheaf enlargement of `Type 0` in `Type 1`. -/

open CategoryTheory
open HigherToposTheory.PresentableUniverseCore

namespace HigherToposTheory.Examples.PresentableUniverseCore

noncomputable section

local instance : Fact (Cardinal.aleph0.{0}).IsRegular := Cardinal.fact_isRegular_aleph0
local instance : Fact (Cardinal.lift.{1} Cardinal.aleph0.{0}).IsRegular :=
  ⟨Cardinal.IsRegular.lift Fact.out⟩

private abbrev Enlarged := (isContinuous.{0, 1} (Type 0) Cardinal.aleph0).FullSubcategory
private abbrev J : Type 0 ⥤ Enlarged := toContinuousPresheaves (Type 0) Cardinal.aleph0

example : IsCardinalLocallyPresentable Enlarged (Cardinal.lift.{1} Cardinal.aleph0.{0}) :=
  isCardinalLocallyPresentable_continuousPresheaves.{0, 0} (Type 0) Cardinal.aleph0

example : ∃ f g : J.obj PUnit ⟶ J.obj Bool, f ≠ g := by
  let f : PUnit ⟶ Bool := ↾fun _ ↦ true
  let g : PUnit ⟶ Bool := ↾fun _ ↦ false
  refine ⟨J.map f, J.map g, fun h ↦ ?_⟩
  have e := (fullyFaithful_toContinuousPresheaves (Type 0) Cardinal.aleph0).map_injective h
  exact Bool.noConfusion (congrArg (fun k : PUnit ⟶ Bool ↦ k PUnit.unit) e)

example (I : Type) [SmallCategory I] [IsCardinalFiltered I Cardinal.aleph0.{0}] :
    Limits.PreservesColimitsOfShape I J :=
  preservesColimitsOfShape_toContinuousPresheaves (Type 0) Cardinal.aleph0 I

end

end HigherToposTheory.Examples.PresentableUniverseCore
