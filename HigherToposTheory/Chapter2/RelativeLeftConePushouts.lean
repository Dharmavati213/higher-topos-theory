module

public import HigherToposTheory.Chapter2.RelativeCones

import HigherToposTheory.Chapter1.SimplicialOvercategories
import LeanFormalizations.Quasicategories.JoinExtensionsAdjunction
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected

/-!
# Pushouts of relative left cones

Taking the relative left cone over a fixed simplicial set preserves pushout
squares. The absolute left join preserves pushouts, and the two copies of the
base in the cone pushout agree along the cone of the common source.
-/

public section

open CategoryTheory Limits
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

local notation "P" => Δ[0]

set_option backward.isDefEq.respectTransparency false in
/-- Attaching left cones over a fixed base carries pushout squares to pushout squares. -/
theorem isPushout_simplicialRelativeLeftConeFunctor {S : SSet.{u}} {A B C D : Over S}
    {f : A ⟶ B} {g : A ⟶ C} {h : B ⟶ D} {k : C ⟶ D}
    (po : IsPushout f g h k) :
    let F := simplicialRelativeLeftConeFunctor S
    IsPushout (F.map f) (F.map g) (F.map h) (F.map k) := by
  have poForget : IsPushout f.left g.left h.left k.left := po.map (Over.forget S)
  let L := simplicialJoinUnderLeft P ⋙ Under.forget P
  let : (simplicialJoinUnderLeft P).IsLeftAdjoint :=
    (LeanFormalizations.Quasicategories.simplicialJoinUnderLeftAdjunction P).isLeftAdjoint
  have poL := poForget.map L
  let F := simplicialRelativeLeftConeFunctor S
  have w : F.map f ≫ F.map h = F.map g ≫ F.map k := by
    rw [← F.map_comp, ← F.map_comp, po.w]
  apply IsPushout.of_isColimit' ⟨w⟩
  apply PushoutCocone.isColimitAux'
  intro s
  let a := simplicialRelativeLeftConeLeg B.hom ≫ s.inl
  let b := simplicialRelativeLeftConeLeg C.hom ≫ s.inr
  let c := simplicialRelativeLeftConeBase B.hom ≫ s.inl
  have ha : L.map f.left ≫ a = L.map g.left ≫ b := by
    change simplicialJoinBifunctor.map (𝟙 P ×ₘ f.left) ≫
      simplicialRelativeLeftConeLeg B.hom ≫ s.inl =
      simplicialJoinBifunctor.map (𝟙 P ×ₘ g.left) ≫
      simplicialRelativeLeftConeLeg C.hom ≫ s.inr
    rw [← simplicialRelativeLeftConeLeg_map_assoc f.left f.w,
      ← simplicialRelativeLeftConeLeg_map_assoc g.left g.w]
    exact congrArg (simplicialRelativeLeftConeLeg A.hom ≫ ·) s.condition
  have hb : simplicialRelativeLeftConeBase C.hom ≫ s.inr = c := by
    dsimp only [c]
    rw [← simplicialRelativeLeftConeBase_map_assoc f.left f.w,
      ← simplicialRelativeLeftConeBase_map_assoc g.left g.w]
    exact congrArg (simplicialRelativeLeftConeBase A.hom ≫ ·) s.condition.symm
  let e := poL.desc a b ha
  have he : simplicialJoinInr P D.left ≫ e = D.hom ≫ c := by
    apply poForget.hom_ext
    · rw [← Category.assoc, ← simplicialJoinInr_naturality (𝟙 P) h.left, Category.assoc]
      change simplicialJoinInr P B.left ≫ L.map h.left ≫ e = h.left ≫ (D.hom ≫ c)
      rw [poL.inl_desc, Over.w_assoc h]
      dsimp only [a, c]
      rw [← Category.assoc, pushout.condition, Category.assoc]
    · rw [← Category.assoc, ← simplicialJoinInr_naturality (𝟙 P) k.left, Category.assoc]
      change simplicialJoinInr P C.left ≫ L.map k.left ≫ e = k.left ≫ (D.hom ≫ c)
      rw [poL.inr_desc, Over.w_assoc k, ← hb]
      dsimp only [b]
      rw [← Category.assoc, pushout.condition, Category.assoc]
  let t : F.obj D ⟶ s.pt := pushout.desc e c he
  have h₁ : F.map h ≫ t = s.inl := by
    apply pushout.hom_ext
    · change simplicialRelativeLeftConeLeg B.hom ≫ simplicialRelativeLeftConeMap h.left h.w ≫ t = a
      rw [simplicialRelativeLeftConeLeg_map_assoc]
      change L.map h.left ≫ simplicialRelativeLeftConeLeg D.hom ≫ t = a
      rw [show simplicialRelativeLeftConeLeg D.hom ≫ t = e from pushout.inl_desc _ _ _]
      exact poL.inl_desc _ _ _
    · change simplicialRelativeLeftConeBase B.hom ≫ simplicialRelativeLeftConeMap h.left h.w ≫ t = c
      rw [simplicialRelativeLeftConeBase_map_assoc]
      exact pushout.inr_desc _ _ _
  have h₂ : F.map k ≫ t = s.inr := by
    apply pushout.hom_ext
    · change simplicialRelativeLeftConeLeg C.hom ≫ simplicialRelativeLeftConeMap k.left k.w ≫ t = b
      rw [simplicialRelativeLeftConeLeg_map_assoc]
      change L.map k.left ≫ simplicialRelativeLeftConeLeg D.hom ≫ t = b
      rw [show simplicialRelativeLeftConeLeg D.hom ≫ t = e from pushout.inl_desc _ _ _]
      exact poL.inr_desc _ _ _
    · change simplicialRelativeLeftConeBase C.hom ≫ simplicialRelativeLeftConeMap k.left k.w ≫ t = _
      rw [simplicialRelativeLeftConeBase_map_assoc, hb]
      exact pushout.inr_desc _ _ _
  refine ⟨t, h₁, h₂, fun {d} hd₁ hd₂ ↦ ?_⟩
  change F.map h ≫ d = s.inl at hd₁
  change F.map k ≫ d = s.inr at hd₂
  apply (IsPushout.of_hasPushout (simplicialJoinInr P D.left) D.hom).hom_ext
  · apply poL.hom_ext
    · change simplicialJoinBifunctor.map (𝟙 P ×ₘ h.left) ≫ (simplicialRelativeLeftConeLeg D.hom ≫ d) =
        simplicialJoinBifunctor.map (𝟙 P ×ₘ h.left) ≫ (simplicialRelativeLeftConeLeg D.hom ≫ t)
      rw [← simplicialRelativeLeftConeLeg_map_assoc h.left h.w,
        ← simplicialRelativeLeftConeLeg_map_assoc h.left h.w]
      exact congrArg (simplicialRelativeLeftConeLeg B.hom ≫ ·) (hd₁.trans h₁.symm)
    · change simplicialJoinBifunctor.map (𝟙 P ×ₘ k.left) ≫ (simplicialRelativeLeftConeLeg D.hom ≫ d) =
        simplicialJoinBifunctor.map (𝟙 P ×ₘ k.left) ≫ (simplicialRelativeLeftConeLeg D.hom ≫ t)
      rw [← simplicialRelativeLeftConeLeg_map_assoc k.left k.w,
        ← simplicialRelativeLeftConeLeg_map_assoc k.left k.w]
      exact congrArg (simplicialRelativeLeftConeLeg C.hom ≫ ·) (hd₂.trans h₂.symm)
  · change simplicialRelativeLeftConeBase D.hom ≫ d = simplicialRelativeLeftConeBase D.hom ≫ t
    rw [← simplicialRelativeLeftConeBase_map_assoc h.left h.w,
      ← simplicialRelativeLeftConeBase_map_assoc h.left h.w]
    exact congrArg (simplicialRelativeLeftConeBase B.hom ≫ ·) (hd₁.trans h₁.symm)

end
end HigherToposTheory
