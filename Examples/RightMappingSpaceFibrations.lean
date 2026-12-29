import HigherToposTheory.Chapter2.RightMappingSpaceFibrations

open CategoryTheory Limits HigherToposTheory HomotopicalAlgebra Opposite
open scoped Simplicial SSet.modelCategoryQuillen

namespace RightMappingSpaceFibrationsTests

/-- The nonidentity functor out of the walking arrow `Fin 2` into `Fin 3`. -/
def F : Fin 2 ⥤ Fin 3 :=
  (show Monotone (fun i : Fin 2 ↦ (⟨i.1, by omega⟩ : Fin 3)) from fun a b h ↦ h).functor

local instance : SSet.InnerFibration (nerveMap F) := innerFibration_nerveMap F

-- The Kan fibration for the nerve of a nonidentity functor.
example (x y : (nerve (Fin 2) : SSet) _⦋0⦌) :
    Fibration (rightMappingSpaceMap (nerveMap F) x y) :=
  fibration_rightMappingSpaceMap _ x y

example (x y : (nerve (Fin 2) : SSet) _⦋0⦌) :
    IsRightFibration (rightMappingSpaceMap (nerveMap F) x y) :=
  isRightFibration_rightMappingSpaceMap _ x y

-- Terminal projection `C ⟶ Δ[0]`: `Hom^R_C(x, y)` is a Kan complex (HTT 1.2.2.3).
section Terminal

variable (C : SSet.{0}) [C.Quasicategory] (p : C ⟶ (Δ[0] : SSet.{0}))

private theorem innerFib : SSet.InnerFibration p :=
  (SSet.quasicategory_iff_of_isTerminal p SSet.stdSimplex.isTerminalObj₀).1 inferInstance

private theorem quasi₀ : (Δ[0] : SSet.{0}).Quasicategory :=
  (SSet.quasicategory_iff_of_isTerminal (𝟙 (Δ[0] : SSet.{0})) SSet.stdSimplex.isTerminalObj₀).2
    ⟨MorphismProperty.of_isIso _ _⟩

example (x y : C _⦋0⦌) : Fibration (rightMappingSpaceMap p x y) :=
  have := innerFib C p
  have := quasi₀
  fibration_rightMappingSpaceMap p x y

example (x y : C _⦋0⦌) : (rightMappingSpace x y).KanComplex :=
  rightMappingSpace_kanComplex x y

end Terminal

end RightMappingSpaceFibrationsTests
