module
import HigherToposTheory.Chapter2.CoherentRelativeFirstFiberNaturality

open CategoryTheory Limits Opposite
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison (enrichedFunctorCategory realizedHomMap)
open HigherToposTheory
open scoped Simplicial

attribute [local instance] enrichedFunctorCategory

local notation "R" => coherentRealization
local notation "v" => coherentRealizationObjectsIso

/-- Separate client check for the concrete HTT coherent realization at a nontrivial base map. -/
example :
    let X := (Δ[1] : SSet.{0})
    let P := (Δ[0] : SSet.{0})
    let p : X ⟶ P := SSet.stdSimplex.isTerminalObj₀.from _
    let q : X ⟶ X := 𝟙 X
    let b : P ⟶ X := SSet.stdSimplex.δ (0 : Fin 2)
    let i := p ≫ b
    let w : i ≫ q = p ≫ b := Category.comp_id i
    let x : P _⦋0⦌ := SSet.yonedaEquiv (𝟙 P)
    (rightMappingRealization R v).map (relativeFirstFiberBaseChange p q i b w x) ≫
        Straightening.fiberToStraightening R v q (b.app (op ⦋0⦌) x) =
      Straightening.fiberToStraightening R v p x ≫
        realizedHomMap R v (relativeFirstFiberConeMap p q i b w)
          (relativeFirstFiberBaseChange_label p q i b w x) (relativeFirstFiberBaseChange_apex p q i b w) :=
  coherentRelativeFirstFiber_naturality _ _ _ _ _ _

/-!
The witness uses a non-identity map of bases. Its source fiber really
contains the whole standard edge: the chosen probe projects to its identity.
-/
noncomputable section

private abbrev pointBase : SSet.{0} := Δ[0]
private abbrev edge : SSet.{0} := Δ[1]
private def toPoint : edge ⟶ pointBase := SSet.stdSimplex.isTerminalObj₀.from _
private def pointVertex : pointBase _⦋0⦌ := SSet.yonedaEquiv (𝟙 pointBase)
private def sourcePoint : pointBase ⟶ pointBase := SSet.const pointVertex
private def edgeInSourceFiber : edge ⟶ pullback toPoint sourcePoint :=
  pullback.lift (𝟙 edge) toPoint (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

example : edgeInSourceFiber ≫ pullback.fst toPoint sourcePoint = 𝟙 edge :=
  pullback.lift_fst _ _ _

/-- Ordinary imports can still reduce the helper to precisely the original Book cone map. -/
example {X Y S T : SSet.{0}} (p : X ⟶ S) (q : Y ⟶ T)
    (i : X ⟶ Y) (b : S ⟶ T) (w : i ≫ q = p ≫ b) :
    relativeFirstFiberConeMap p q i b w = simplicialRelativeRightConeMap p q i b w := by
  rfl

end

/-! The tests above do not name these declarations directly. Resolving their names
checks that they stay available through this file's imports. -/
example : List Lean.Name := [
  ``relativeFirstFiberConeMap_eq]
