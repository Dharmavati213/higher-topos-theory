module

public import HigherToposTheory.Chapter1.SimplicialJoin
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# Base change of the relative right cone and its strict fiber

The functorial square of simplicial sets preserves the base leg, tip, and
fiber join underlying the canonical first-fiber map of HTT Proposition
2.2.3.15. Its equality is independent of the assertion of weak equivalence.
The cone type is the same pushout as `simplicialRelativeRightCone` in
`RelativeCones`, so the latter module need not be imported or changed here.
-/

public section

open CategoryTheory Limits
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

variable {X Y S T K : SSet.{u}} (p : X ⟶ S) (q : Y ⟶ T)
    (i : X ⟶ Y) (b : S ⟶ T) (w : i ≫ q = p ≫ b)

/-- Map of actual attached simplicial cones, with arbitrary change of base. -/
def simplicialRelativeRightConeMap :
    pushout (simplicialJoinInl X (Δ[0] : SSet.{u})) p ⟶
      pushout (simplicialJoinInl Y (Δ[0] : SSet.{u})) q :=
  pushout.desc
    (simplicialJoinBifunctor.map (i ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      pushout.inl (simplicialJoinInl Y (Δ[0] : SSet.{u})) q)
    (b ≫ pushout.inr (simplicialJoinInl Y (Δ[0] : SSet.{u})) q)
    (by rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc,
      pushout.condition, ← Category.assoc, w, Category.assoc])

/-- Map of strict pullback fibers at the fixed source point and its actual image. -/
def simplicialRelativeRightConeFiberMap (s : (Δ[0] : SSet.{u}) ⟶ S) :
    pullback p s ⟶ pullback q (s ≫ b) :=
  pullback.lift (pullback.fst p s ≫ i) (pullback.snd p s)
    (by rw [Category.assoc, w, ← Category.assoc, pullback.condition, Category.assoc])

/-- The strict fiber map followed by the target fiber inclusion is the original total map
after the source fiber inclusion. -/
theorem simplicialRelativeRightConeFiberMap_fst (s : (Δ[0] : SSet.{u}) ⟶ S) :
    simplicialRelativeRightConeFiberMap p q i b w s ≫ pullback.fst q (s ≫ b) =
      pullback.fst p s ≫ i := by
  rw [simplicialRelativeRightConeFiberMap, pullback.lift_fst]

/-- The strict fiber map preserves the projection to the point. -/
theorem simplicialRelativeRightConeFiberMap_snd (s : (Δ[0] : SSet.{u}) ⟶ S) :
    simplicialRelativeRightConeFiberMap p q i b w s ≫ pullback.snd q (s ≫ b) =
      pullback.snd p s := by
  rw [simplicialRelativeRightConeFiberMap, pullback.lift_snd]

/-- With nonconstant ambient maps and arbitrary probes, the free join leg of
the first-fiber map is functorial in the original commutative square. -/
theorem simplicialRelativeRightConeMap_fiberJoin (s : (Δ[0] : SSet.{u}) ⟶ S)
    (k : K ⟶ pullback p s) :
    simplicialJoinBifunctor.map ((k ≫ pullback.fst p s) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        pushout.inl (simplicialJoinInl X (Δ[0] : SSet.{u})) p ≫ simplicialRelativeRightConeMap p q i b w =
      simplicialJoinBifunctor.map
        ((k ≫ simplicialRelativeRightConeFiberMap p q i b w s ≫ pullback.fst q (s ≫ b)) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        pushout.inl (simplicialJoinInl Y (Δ[0] : SSet.{u})) q := by
  rw [simplicialRelativeRightConeMap, pushout.inl_desc, ← Category.assoc, ← simplicialJoinBifunctor.map_comp,
    prod_comp, Category.id_comp, Category.assoc, simplicialRelativeRightConeFiberMap_fst]

/-- The attached-cone map acts on its free join leg by joining the total map
with the identity of the cone point. -/
theorem simplicialRelativeRightConeMap_join :
    pushout.inl (simplicialJoinInl X (Δ[0] : SSet.{u})) p ≫ simplicialRelativeRightConeMap p q i b w =
      simplicialJoinBifunctor.map (i ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        pushout.inl (simplicialJoinInl Y (Δ[0] : SSet.{u})) q :=
  pushout.inl_desc _ _ _

/-- The attached-cone map takes the source base inclusion to the new base
inclusion after exactly the specified map of bases. -/
theorem simplicialRelativeRightConeMap_base :
    pushout.inr (simplicialJoinInl X (Δ[0] : SSet.{u})) p ≫ simplicialRelativeRightConeMap p q i b w =
      b ≫ pushout.inr (simplicialJoinInl Y (Δ[0] : SSet.{u})) q :=
  pushout.inr_desc _ _ _

/-- The terminal cone point is preserved by the change-of-base cone map. -/
theorem simplicialRelativeRightConeMap_tip :
    simplicialJoinInr X (Δ[0] : SSet.{u}) ≫
        pushout.inl (simplicialJoinInl X (Δ[0] : SSet.{u})) p ≫ simplicialRelativeRightConeMap p q i b w =
      simplicialJoinInr Y (Δ[0] : SSet.{u}) ≫
        pushout.inl (simplicialJoinInl Y (Δ[0] : SSet.{u})) q := by
  rw [simplicialRelativeRightConeMap, pushout.inl_desc, ← Category.assoc,
    simplicialJoinInr_naturality, Category.id_comp]

end
end HigherToposTheory

end
