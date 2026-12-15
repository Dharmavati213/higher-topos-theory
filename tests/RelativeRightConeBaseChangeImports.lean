module
import HigherToposTheory.Chapter2.RelativeRightConeBaseChange

open CategoryTheory Limits
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory

/-- Check that changing the ambient base genuinely changes the cone, not just its names:
use the map from the identity at Δ¹ to the identity at Δ⁰. -/
example :
    let s : (Δ[0] : SSet.{0}) ⟶ Δ[1] := SSet.stdSimplex.δ (0 : Fin 2)
    let b : (Δ[1] : SSet.{0}) ⟶ Δ[0] := SSet.stdSimplex.isTerminalObj₀.from _
    let w : b ≫ 𝟙 (Δ[0] : SSet.{0}) = 𝟙 (Δ[1] : SSet.{0}) ≫ b :=
      (Category.comp_id b).trans (Category.id_comp b).symm
    let p := 𝟙 (Δ[1] : SSet.{0})
    let q := 𝟙 (Δ[0] : SSet.{0})
    let k := 𝟙 (pullback p s)
    simplicialJoinBifunctor.map ((k ≫ pullback.fst p s) ×ₘ 𝟙 (Δ[0] : SSet.{0})) ≫
        pushout.inl (simplicialJoinInl _ (Δ[0] : SSet.{0})) p ≫ simplicialRelativeRightConeMap p q b b w =
      simplicialJoinBifunctor.map
        ((k ≫ simplicialRelativeRightConeFiberMap p q b b w s ≫ pullback.fst q (s ≫ b)) ×ₘ 𝟙 (Δ[0] : SSet.{0})) ≫
        pushout.inl (simplicialJoinInl _ (Δ[0] : SSet.{0})) q :=
  simplicialRelativeRightConeMap_fiberJoin _ _ _ _ _ _ _


/-- At the same genuinely changing base, the map preserves both actual endpoint legs. -/
example :
    let b : (Δ[1] : SSet.{0}) ⟶ Δ[0] := SSet.stdSimplex.isTerminalObj₀.from _
    let p := 𝟙 (Δ[1] : SSet.{0})
    let q := 𝟙 (Δ[0] : SSet.{0})
    let w : b ≫ q = p ≫ b := (Category.comp_id b).trans (Category.id_comp b).symm
    pushout.inr (simplicialJoinInl _ (Δ[0] : SSet.{0})) p ≫
        simplicialRelativeRightConeMap p q b b w =
      b ≫ pushout.inr (simplicialJoinInl _ (Δ[0] : SSet.{0})) q ∧
    simplicialJoinInr _ (Δ[0] : SSet.{0}) ≫
        pushout.inl (simplicialJoinInl _ (Δ[0] : SSet.{0})) p ≫
        simplicialRelativeRightConeMap p q b b w =
      simplicialJoinInr _ (Δ[0] : SSet.{0}) ≫
        pushout.inl (simplicialJoinInl _ (Δ[0] : SSet.{0})) q :=
  ⟨simplicialRelativeRightConeMap_base _ _ _ _ _, simplicialRelativeRightConeMap_tip _ _ _ _ _⟩

#print axioms simplicialRelativeRightConeMap_fiberJoin
#print axioms simplicialRelativeRightConeMap_base
#print axioms simplicialRelativeRightConeMap_tip

end HigherToposTheory
