module

public import HigherToposTheory.Chapter1.DiscreteSimplicialCategory
public import HigherToposTheory.Chapter2.CoherentDiagramKanReplacement

/-!
# Simplicial presheaves on a discrete enrichment

The ordinary diagram retains the object values and arrow actions of the
original simplicial presheaf. Its inverse uses the same action in every
degree of each constant discrete simplicial Hom.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory Opposite SSet
open scoped Simplicial CategoryTheory.Prod MonoidalCategory

universe u

namespace HigherToposTheory.OrdinalStraighteningQuillen
noncomputable section

variable {J : Type u} [SmallCategory J]

abbrev DiscreteBase (J : Type u) [SmallCategory J] :=
  discreteSimplicialCategory (Cat.of J)

abbrev DiscreteDiagrams (J : Type u) [SmallCategory J] :=
  SimplicialPresheafDiagram (DiscreteBase J)

private abbrev originalArrow {x y : DiscreteBase J} (f : (show J from x) ⟶ (show J from y))
    (d : SimplexCategoryᵒᵖ) : (x ⟶[SSet.{u}] y).obj d := f

set_option backward.isDefEq.respectTransparency false in
private def discreteActionMap (F : SimplicialPresheaf (DiscreteBase J))
    {x y : DiscreteBase J} (f : (show J from x) ⟶ (show J from y)) :
    F.value y ⟶ F.value x where
  app d := ↾fun a ↦ (F.action x y).app d ⟨originalArrow f d, a⟩
  naturality d e k := by
    apply ConcreteCategory.hom_ext
    intro a
    have h := (F.action x y).naturality_apply k ⟨originalArrow f d, a⟩
    change (F.action x y).app e ⟨(x ⟶[SSet.{u}] y).map k (originalArrow f d), (F.value y).map k a⟩ =
      (F.value x).map k ((F.action x y).app d ⟨originalArrow f d, a⟩) at h
    rw [discreteSimplicialHom_restrict (C := Cat.of J)] at h
    exact h

set_option backward.isDefEq.respectTransparency false in
private def ordinaryValue (F : DiscreteDiagrams J) : Jᵒᵖ ⥤ SSet.{u} where
  obj x := F.presheaf.value x.unop
  map f := discreteActionMap F.presheaf f.unop
  map_id x := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro a
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (F.presheaf.action_id x.unop) d) a
  map_comp {x y z} f g := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro a
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (F.presheaf.action_comp z.unop y.unop x.unop) d) ⟨g.unop, f.unop, a⟩

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
private def toOrdinary : DiscreteDiagrams J ⥤ (Jᵒᵖ ⥤ SSet.{u}) where
  obj := ordinaryValue
  map η :=
    { app := fun x ↦ SimplicialPresheafDiagram.component η x.unop
      naturality := by
        intro x y f
        apply SSet.hom_ext
        intro d
        apply ConcreteCategory.hom_ext
        intro a
        exact ConcreteCategory.congr_hom
          (NatTrans.congr_app (η.action_naturality y.unop x.unop) d) ⟨f.unop, a⟩ }
  map_id F := by
    ext x : 2
    exact SimplicialPresheafDiagram.component_id F x.unop
  map_comp f g := by
    ext x : 2
    exact SimplicialPresheafDiagram.component_comp f g x.unop

set_option backward.isDefEq.respectTransparency false in
private def ordinaryAction (F : Jᵒᵖ ⥤ SSet.{u}) (x y : DiscreteBase J) :
    (x ⟶[SSet.{u}] y) ⊗ F.obj (op y) ⟶ F.obj (op x) where
  app d := ↾fun z ↦ (F.map (show (op y : Jᵒᵖ) ⟶ op x from
    (show (show J from x) ⟶ (show J from y) from z.1).op)).app d z.2
  naturality d e k := by
    apply ConcreteCategory.hom_ext
    rintro ⟨f, a⟩
    change (F.map (show (op y : Jᵒᵖ) ⟶ op x from ((x ⟶[SSet.{u}] y).map k f : (show J from x) ⟶ (show J from y)).op)).app e
        ((F.obj (op y)).map k a) =
      (F.obj (op x)).map k ((F.map (show (op y : Jᵒᵖ) ⟶ op x from (f : (show J from x) ⟶ (show J from y)).op)).app d a)
    rw [discreteSimplicialHom_restrict (C := Cat.of J)]
    exact (F.map (show (op y : Jᵒᵖ) ⟶ op x from (f : (show J from x) ⟶ (show J from y)).op)).naturality_apply k a

set_option backward.isDefEq.respectTransparency false in
private theorem ordinaryAction_id (F : Jᵒᵖ ⥤ SSet.{u}) (x : DiscreteBase J) :
    (λ_ (F.obj (op x))).inv ≫ eId SSet.{u} x ▷ F.obj (op x) ≫ ordinaryAction F x x = 𝟙 _ := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro a
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_id (op x)) d) a

set_option backward.isDefEq.respectTransparency false in
private theorem ordinaryAction_comp (F : Jᵒᵖ ⥤ SSet.{u}) (x y z : DiscreteBase J) :
    (α_ (x ⟶[SSet.{u}] y) (y ⟶[SSet.{u}] z) (F.obj (op z))).inv ≫
      eComp SSet.{u} x y z ▷ F.obj (op z) ≫ ordinaryAction F x z =
        (x ⟶[SSet.{u}] y) ◁ ordinaryAction F y z ≫ ordinaryAction F x y := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨g, f, a⟩
  let p : (show J from x) ⟶ (show J from y) := g
  let q : (show J from y) ⟶ (show J from z) := f
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_comp q.op p.op) d) a

private def fromOrdinaryValue (F : Jᵒᵖ ⥤ SSet.{u}) : DiscreteDiagrams J :=
  ⟨SimplicialPresheaf.ofAction (fun x ↦ F.obj (op x)) (ordinaryAction F) (ordinaryAction_id F)
    (ordinaryAction_comp F)⟩

private theorem fromOrdinaryValue_action (F : Jᵒᵖ ⥤ SSet.{u}) (x y : DiscreteBase J) :
    (fromOrdinaryValue F).presheaf.action x y = ordinaryAction F x y :=
  SimplicialPresheaf.ofAction_action _ _ (ordinaryAction_id F) (ordinaryAction_comp F) x y

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
private def fromOrdinary : (Jᵒᵖ ⥤ SSet.{u}) ⥤ DiscreteDiagrams J where
  obj := fromOrdinaryValue
  map {F G} η := SimplicialPresheaf.Transformation.ofAction (fun x ↦ η.app (op x)) (by
    intro x y
    rw [fromOrdinaryValue_action, fromOrdinaryValue_action]
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨f, a⟩
    let p : (show J from x) ⟶ (show J from y) := f
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (η.naturality p.op) d) a)
  map_id F := by
    apply SimplicialPresheafDiagram.hom_ext
    intro x
    rw [SimplicialPresheafDiagram.component_id]
    exact SimplicialPresheaf.Transformation.mapValue_ofAction _ _ x
  map_comp f g := by
    apply SimplicialPresheafDiagram.hom_ext
    intro x
    rw [SimplicialPresheafDiagram.component_comp]
    change SimplicialPresheaf.Transformation.mapValue (.ofAction _ _) x =
      SimplicialPresheaf.Transformation.mapValue (.ofAction _ _) x ≫
        SimplicialPresheaf.Transformation.mapValue (.ofAction _ _) x
    rw [SimplicialPresheaf.Transformation.mapValue_ofAction, SimplicialPresheaf.Transformation.mapValue_ofAction,
      SimplicialPresheaf.Transformation.mapValue_ofAction, NatTrans.comp_app]

private theorem fromOrdinary_component (F G : Jᵒᵖ ⥤ SSet.{u})
    (η : F ⟶ G) (x : DiscreteBase J) :
    SimplicialPresheafDiagram.component (fromOrdinary.map η) x = η.app (op x) :=
  SimplicialPresheaf.Transformation.mapValue_ofAction _ _ x

private theorem toOrdinary_map_app {F G : DiscreteDiagrams J} (η : F ⟶ G) (x : Jᵒᵖ) :
    (toOrdinary.map η).app x = SimplicialPresheafDiagram.component η x.unop := rfl

set_option backward.isDefEq.respectTransparency false in
private theorem fromOrdinary_ordinaryValue_action (F : DiscreteDiagrams J) (x y : DiscreteBase J) :
    (fromOrdinaryValue (ordinaryValue F)).presheaf.action x y = F.presheaf.action x y := by
  rw [fromOrdinaryValue_action]
  rfl

set_option backward.isDefEq.respectTransparency false in
private def discreteDiagramUnit (F : DiscreteDiagrams J) :
    F ≅ fromOrdinary.obj (toOrdinary.obj F) where
  hom := SimplicialPresheaf.Transformation.ofAction (fun _ ↦ 𝟙 _) (by
    intro x y
    rw [Category.comp_id, whiskerLeft_id, Category.id_comp]
    exact (fromOrdinary_ordinaryValue_action F x y).symm)
  inv := SimplicialPresheaf.Transformation.ofAction (fun _ ↦ 𝟙 _) (by
    intro x y
    rw [Category.comp_id, whiskerLeft_id, Category.id_comp]
    exact fromOrdinary_ordinaryValue_action F x y)
  hom_inv_id := by
    apply SimplicialPresheafDiagram.hom_ext
    intro x
    rw [SimplicialPresheafDiagram.component_comp, SimplicialPresheafDiagram.component_id]
    change SimplicialPresheaf.Transformation.mapValue (.ofAction _ _) x ≫
      SimplicialPresheaf.Transformation.mapValue (.ofAction _ _) x = _
    rw [SimplicialPresheaf.Transformation.mapValue_ofAction, SimplicialPresheaf.Transformation.mapValue_ofAction,
      Category.comp_id]
  inv_hom_id := by
    apply SimplicialPresheafDiagram.hom_ext
    intro x
    rw [SimplicialPresheafDiagram.component_comp, SimplicialPresheafDiagram.component_id]
    change SimplicialPresheaf.Transformation.mapValue (.ofAction _ _) x ≫
      SimplicialPresheaf.Transformation.mapValue (.ofAction _ _) x = _
    rw [SimplicialPresheaf.Transformation.mapValue_ofAction, SimplicialPresheaf.Transformation.mapValue_ofAction,
      Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
private def discreteDiagramCounit (F : Jᵒᵖ ⥤ SSet.{u}) :
    toOrdinary.obj (fromOrdinary.obj F) ≅ F :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
    intro x y f
    rw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]
    change discreteActionMap (fromOrdinaryValue F).presheaf f.unop = F.map f
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro a
    change ((fromOrdinaryValue F).presheaf.action y.unop x.unop).app d ⟨f.unop, a⟩ =
      (F.map f).app d a
    rw [fromOrdinaryValue_action]
    rfl)

private theorem unit_component (F : DiscreteDiagrams J) (x : DiscreteBase J) :
    SimplicialPresheafDiagram.component (discreteDiagramUnit F).hom x = 𝟙 _ :=
  SimplicialPresheaf.Transformation.mapValue_ofAction _ _ x

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- Discrete simplicial enrichment gives exactly the original ordinary
diagram category, retaining value and morphism components. -/
def discreteDiagramEquivalence (J : Type u) [SmallCategory J] :
    DiscreteDiagrams J ≌ (Jᵒᵖ ⥤ SSet.{u}) where
  functor := toOrdinary
  inverse := fromOrdinary
  unitIso := NatIso.ofComponents discreteDiagramUnit (by
    intro F G η
    apply SimplicialPresheafDiagram.hom_ext
    intro x
    rw [SimplicialPresheafDiagram.component_comp, SimplicialPresheafDiagram.component_comp]
    change _ ≫ SimplicialPresheafDiagram.component (discreteDiagramUnit G).hom x =
      SimplicialPresheafDiagram.component (discreteDiagramUnit F).hom x ≫
        SimplicialPresheaf.Transformation.mapValue (.ofAction _ _) x
    rw [unit_component, unit_component, Category.comp_id, Category.id_comp,
      SimplicialPresheaf.Transformation.mapValue_ofAction]
    rfl)
  counitIso := NatIso.ofComponents discreteDiagramCounit (by
    intro F G η
    have hc (X : Jᵒᵖ ⥤ SSet.{u}) (x : Jᵒᵖ) :
        (discreteDiagramCounit X).hom.app x = 𝟙 _ := rfl
    apply NatTrans.ext
    funext x
    change ((toOrdinary.map (fromOrdinary.map η)).app x) ≫ (discreteDiagramCounit G).hom.app x =
      (discreteDiagramCounit F).hom.app x ≫ η.app x
    rw [hc, hc, Category.comp_id, Category.id_comp, toOrdinary_map_app, fromOrdinary_component])
  functor_unitIso_comp F := by
    apply NatTrans.ext
    funext x
    change SimplicialPresheafDiagram.component (discreteDiagramUnit F).hom x.unop ≫ 𝟙 _ = 𝟙 _
    rw [unit_component, Category.comp_id]

end
end HigherToposTheory.OrdinalStraighteningQuillen
