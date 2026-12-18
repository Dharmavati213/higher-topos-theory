module

public import HigherToposTheory.Chapter3.MarkedLimits
public import Mathlib.CategoryTheory.Comma.Over.Pullback

/-!
# Forgetting markings after base change

The underlying simplicial set of a marked slice pullback is canonically the
ordinary simplicial pullback, naturally in the marked slice object. This
identifies the marked and ordinary strict vertex-fiber maps used in
[HTT Proposition 3.1.3.5, printed pp. 156–157](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=174).
-/

public section

open CategoryTheory Limits

universe u

namespace HigherToposTheory.MarkedSSet

variable {S T : SSet.{u}}

/-- Forgetting a marked slice pullback agrees naturally with pulling back in simplicial
sets. The isomorphism is over the new base. -/
noncomputable def forgetBaseChangeIso (g : T ⟶ S) :
    Over.pullback (sharp.map g) ⋙ Over.post (X := sharp.obj T) forget ≅
      Over.post (X := sharp.obj S) forget ⋙ Over.pullback g := by
  refine NatIso.ofComponents (fun X ↦ Over.isoMk
    (PreservesPullback.iso forget X.hom (sharp.map g))
    (PreservesPullback.iso_hom_snd forget X.hom (sharp.map g))) ?_
  intro X Y f
  let θ := fun Z : MarkedSSetOver S ↦ (PreservesPullback.iso forget Z.hom (sharp.map g)).hom
  let a : pullback X.hom (sharp.map g) ⟶ pullback Y.hom (sharp.map g) :=
    ((Over.pullback (sharp.map g)).map f).left
  let b : pullback (forget.map X.hom) (forget.map (sharp.map g)) ⟶
      pullback (forget.map Y.hom) (forget.map (sharp.map g)) :=
    ((Over.pullback g).map ((Over.post forget).map f)).left
  have ha₁ : a ≫ pullback.fst Y.hom (sharp.map g) =
      pullback.fst X.hom (sharp.map g) ≫ f.left := pullback.lift_fst _ _ _
  have ha₂ : a ≫ pullback.snd Y.hom (sharp.map g) =
      pullback.snd X.hom (sharp.map g) := pullback.lift_snd _ _ _
  have hb₁ : b ≫ pullback.fst (forget.map Y.hom) (forget.map (sharp.map g)) =
      pullback.fst (forget.map X.hom) (forget.map (sharp.map g)) ≫ forget.map f.left :=
    pullback.lift_fst _ _ _
  have hb₂ : b ≫ pullback.snd (forget.map Y.hom) (forget.map (sharp.map g)) =
      pullback.snd (forget.map X.hom) (forget.map (sharp.map g)) := pullback.lift_snd _ _ _
  apply Over.OverMorphism.ext
  change forget.map a ≫ θ Y = θ X ≫ b
  apply pullback.hom_ext
  · simp only [θ, Category.assoc, hb₁, PreservesPullback.iso_hom_fst,
      PreservesPullback.iso_hom_fst_assoc, ← forget.map_comp, ha₁]
  · simp only [θ, Category.assoc, hb₂, PreservesPullback.iso_hom_snd, ← forget.map_comp, ha₂]

/-- The comparison retains the original projection to the total space. -/
@[reassoc]
theorem forgetBaseChangeIso_hom_fst (g : T ⟶ S) (X : MarkedSSetOver S) :
    ((forgetBaseChangeIso g).hom.app X).left ≫ pullback.fst X.hom.hom g =
      (pullback.fst X.hom (sharp.map g)).hom :=
  PreservesPullback.iso_hom_fst forget X.hom (sharp.map g)

/-- The comparison retains the projection to the new base. -/
@[reassoc]
theorem forgetBaseChangeIso_hom_snd (g : T ⟶ S) (X : MarkedSSetOver S) :
    ((forgetBaseChangeIso g).hom.app X).left ≫ pullback.snd X.hom.hom g =
      (pullback.snd X.hom (sharp.map g)).hom :=
  PreservesPullback.iso_hom_snd forget X.hom (sharp.map g)

end HigherToposTheory.MarkedSSet
