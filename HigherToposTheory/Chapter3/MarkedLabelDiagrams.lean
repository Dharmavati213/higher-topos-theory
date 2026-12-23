module

public import HigherToposTheory.Chapter3.MarkedLabelCategory
import all HigherToposTheory.Chapter3.MarkedLabelCategory
import all HigherToposTheory.Chapter3.AmbientMarkedEvaluation
import all HigherToposTheory.Chapter3.MarkedPresheafChangeOfBase
import all HigherToposTheory.Chapter2.CoherentStraighteningChangeOfBase
import all HigherToposTheory.Chapter2.CoherentStraighteningAdjunction

/-!
# Diagrams with values in a family of marked simplicial sets

TODO
-/

public section

open CategoryTheory CartesianMonoidalCategory EnrichedCategory Limits MonoidalCategory
  MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

namespace MarkedSimplicialPresheafDiagram

variable {B D : SmallSimplicialCategory.{u}}

/-- Isomorphisms of marked values that commute with the actions are an isomorphism of marked
diagrams. -/
def isoOfValues (F G : MarkedSimplicialPresheafDiagram B) (e : ∀ b, F.value b ≅ G.value b)
    (h : ∀ x y, F.diagram.presheaf.action x y ≫ (e x).hom.hom =
      (x ⟶[SSet.{u}] y) ◁ (e y).hom.hom ≫ G.diagram.presheaf.action x y) : F ≅ G := by
  have hi (b : B) (d : SimplexCategoryᵒᵖ) (v : (G.value b).obj.obj d) :
      (e b).hom.hom.app d ((e b).inv.hom.app d v) = v :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (congrArg MarkedSSet.Hom.hom (e b).inv_hom_id) d) v
  have hi' (b : B) (d : SimplexCategoryᵒᵖ) (v : (F.value b).obj.obj d) :
      (e b).inv.hom.app d ((e b).hom.hom.app d v) = v :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (congrArg MarkedSSet.Hom.hom (e b).hom_inv_id) d) v
  have h' (x y : B) : G.diagram.presheaf.action x y ≫ (e x).inv.hom =
      (x ⟶[SSet.{u}] y) ◁ (e y).inv.hom ≫ F.diagram.presheaf.action x y := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    rintro ⟨f, v⟩
    have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (h x y) d)
      ⟨f, (e y).inv.hom.app d v⟩
    change (e x).hom.hom.app d ((F.diagram.presheaf.action x y).app d
      ⟨f, (e y).inv.hom.app d v⟩) = (G.diagram.presheaf.action x y).app d
        ⟨f, (e y).hom.hom.app d ((e y).inv.hom.app d v)⟩ at h₁
    rw [hi] at h₁
    change (e x).inv.hom.app d ((G.diagram.presheaf.action x y).app d ⟨f, v⟩) =
      (F.diagram.presheaf.action x y).app d ⟨f, (e y).inv.hom.app d v⟩
    rw [← h₁, hi']
  let f : F ⟶ G := ⟨SimplicialPresheaf.Transformation.ofAction (fun b ↦ (e b).hom.hom) h,
    fun x a ha ↦ by
      rw [show SimplicialPresheafDiagram.component _ x = (e x).hom.hom from
        SimplicialPresheaf.Transformation.mapValue_ofAction _ _ _]
      exact (e x).hom.map_mem ha⟩
  let g : G ⟶ F := ⟨SimplicialPresheaf.Transformation.ofAction (fun b ↦ (e b).inv.hom) h',
    fun x a ha ↦ by
      rw [show SimplicialPresheafDiagram.component _ x = (e x).inv.hom from
        SimplicialPresheaf.Transformation.mapValue_ofAction _ _ _]
      exact (e x).inv.map_mem ha⟩
  have hf (b : B) : SimplicialPresheafDiagram.component f.hom b = (e b).hom.hom :=
    SimplicialPresheaf.Transformation.mapValue_ofAction _ _ _
  have hg (b : B) : SimplicialPresheafDiagram.component g.hom b = (e b).inv.hom :=
    SimplicialPresheaf.Transformation.mapValue_ofAction _ _ _
  refine ⟨f, g, Hom.ext (SimplicialPresheafDiagram.hom_ext fun b ↦ ?_),
    Hom.ext (SimplicialPresheafDiagram.hom_ext fun b ↦ ?_)⟩
  · refine (SimplicialPresheafDiagram.component_comp _ _ _).trans ?_
    rw [hf, hg]
    exact (congrArg MarkedSSet.Hom.hom (e b).hom_inv_id).trans
      (SimplicialPresheafDiagram.component_id _ _).symm
  · refine (SimplicialPresheafDiagram.component_comp _ _ _).trans ?_
    rw [hf, hg]
    exact (congrArg MarkedSSet.Hom.hom (e b).inv_hom_id).trans
      (SimplicialPresheafDiagram.component_id _ _).symm

/-- The action on a restricted diagram. -/
private theorem restrict_obj_action (i : B ⟶ D) (F : MarkedSimplicialPresheafDiagram D) (x y : B) :
    ((restrict i).obj F).diagram.presheaf.action x y =
      i.map x y ▷ (F.value (i.obj y)).obj ≫ F.diagram.presheaf.action (i.obj x) (i.obj y) := by
  have h := SimplicialPresheafDiagram.restrictValueIso_action i F.diagram x y
  change _ ≫ 𝟙 _ = (i.map x y ⊗ₘ 𝟙 _) ≫ _ at h
  rw [Category.comp_id, tensorHom_id] at h
  exact h

end MarkedSimplicialPresheafDiagram

section Labels

variable {T : Type u} (val : T → MarkedSSet.{u})

set_option backward.isDefEq.respectTransparency false in
/-- The diagram on `labelCategory val` that takes each object to the corresponding member of the
family. -/
def labelEvaluation : MarkedSimplicialPresheafDiagram (labelCategory val) where
  diagram := ⟨SimplicialPresheaf.ofAction (fun x ↦ (labelValue x).obj) labelEval labelEval_id
    labelEval_comp⟩
  marked x := (labelValue x).marked
  const_mem x := (labelValue x).const_mem
  action_mem {x y} g {e} he := by
    rw [SimplicialPresheaf.translateSimplex_eq, SimplicialPresheaf.ofAction_action]
    let a := MarkedSSet.sharpEvaluation (labelValue y) (labelValue x)
    have ha : lift g e ∈ (MarkedSSet.sharp.obj (x ⟶[SSet.{u}] y) ⊗ labelValue y).marked := by
      change (lift g e ≫ fst _ _ ∈ Set.univ) ∧ (lift g e ≫ snd _ _ ∈ (labelValue y).marked)
      exact ⟨trivial, by rwa [lift_snd]⟩
    exact a.map_mem ha

attribute [local irreducible] labelEval labelHom

private theorem labelEvaluation_action (x y : labelCategory val) :
    (labelEvaluation val).diagram.presheaf.action x y = labelEval x y :=
  SimplicialPresheaf.ofAction_action _ _ _ _ x y

variable {val} {B : SmallSimplicialCategory.{u}}

variable (val) (R : MarkedSimplicialPresheafDiagram B)

set_option backward.isDefEq.respectTransparency false in
/-- A marked diagram as a functor to the category of its values, enlarged by a further family. -/
def diagramLabel : B ⟶ labelCategory (Sum.elim val R.value) where
  obj b := label (.inr b)
  map x y := labelHom (x := label (.inr x)) (y := label (.inr y)) (R.action x y)
  map_id x := by
    apply hom_ext_lact
    rintro d ⟨⟩ v
    exact (lact_labelHom _ _ v).trans ((ConcreteCategory.congr_hom
      (NatTrans.congr_app (R.diagram.presheaf.action_id x) d) v).trans
        (lact_id (label (.inr x)) v).symm)
  map_comp x y z := by
    apply hom_ext_lact
    rintro d ⟨f, g⟩ v
    refine (lact_labelHom _ _ v).trans ((ConcreteCategory.congr_hom
      (NatTrans.congr_app (R.diagram.presheaf.action_comp x y z) d) ⟨f, g, v⟩).trans ?_)
    refine Eq.trans ?_ (lact_comp _ _ v).symm
    exact ((lact_labelHom (x := label (.inr x)) (y := label (.inr y)) (R.action x y) f _).trans
      (congrArg (fun w ↦ (R.diagram.presheaf.action x y).app d ⟨f, w⟩)
        (lact_labelHom (x := label (.inr y)) (y := label (.inr z)) (R.action y z) g v))).symm

end Labels

end

end HigherToposTheory
