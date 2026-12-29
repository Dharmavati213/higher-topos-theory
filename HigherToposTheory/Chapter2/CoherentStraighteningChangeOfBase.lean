module

public import HigherToposTheory.Chapter2.CoherentDiagramKanReplacement
public import HigherToposTheory.Chapter1.SimplicialCategoryDegreewise
public import HigherToposTheory.Chapter2.CoherentStraighteningSourceChange

/-!
# Change of base for straightening

The two changes of base in [HTT Proposition 2.2.1.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=92).
The enriched extension is the simplicial coend of a presheaf with the mixed
hom objects of the change-of-index functor.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory Opposite SSet
open scoped Simplicial MonoidalCategory CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

namespace SimplicialPresheafDiagram

set_option backward.isDefEq.respectTransparency false

variable {B D : SmallSimplicialCategory.{u}}

private abbrev H {C : SmallSimplicialCategory.{u}} (x y : C) (n : SimplexCategoryᵒᵖ) :=
  (x ⟶[SSet.{u}] y).obj n

private abbrev comp {C : SmallSimplicialCategory.{u}} {x y z : C} {n : SimplexCategoryᵒᵖ}
    (f : H x y n) (g : H y z n) : H x z n :=
  (eComp SSet.{u} x y z).app n ⟨f, g⟩

private abbrev lid {C : SmallSimplicialCategory.{u}} (x : C) (n : SimplexCategoryᵒᵖ) : H x x n :=
  (eId SSet.{u} x).app n PUnit.unit

private theorem comp_assoc {C : SmallSimplicialCategory.{u}} {w x y z : C}
    {n : SimplexCategoryᵒᵖ} (f : H w x n) (g : H x y n) (h : H y z n) :
    comp (comp f g) h = comp f (comp g h) :=
  @Category.assoc C (homCategoryAtDegree C n) w x y z f g h

private theorem comp_lid {C : SmallSimplicialCategory.{u}} {x y : C}
    {n : SimplexCategoryᵒᵖ} (f : H x y n) : comp (lid x n) f = f :=
  @Category.id_comp C (homCategoryAtDegree C n) x y f

private theorem comp_rid {C : SmallSimplicialCategory.{u}} {x y : C}
    {n : SimplexCategoryᵒᵖ} (f : H x y n) : comp f (lid y n) = f :=
  @Category.comp_id C (homCategoryAtDegree C n) x y f

private theorem comp_map {C : SmallSimplicialCategory.{u}} {x y z : C}
    {m n : SimplexCategoryᵒᵖ} (a : m ⟶ n) (f : H x y m) (g : H y z m) :
    (x ⟶[SSet.{u}] z).map a (comp f g) =
      comp ((x ⟶[SSet.{u}] y).map a f) ((y ⟶[SSet.{u}] z).map a g) :=
  ((eComp SSet.{u} x y z).naturality_apply a ⟨f, g⟩).symm

private abbrev act {C : SmallSimplicialCategory.{u}} (F : SimplicialPresheaf C)
    {x y : C} {n : SimplexCategoryᵒᵖ} (f : H x y n) (v : (F.value y).obj n) :
    (F.value x).obj n := (F.action x y).app n ⟨f, v⟩

private theorem act_id {C : SmallSimplicialCategory.{u}} (F : SimplicialPresheaf C) (x : C)
    {n : SimplexCategoryᵒᵖ} (v : (F.value x).obj n) : act F (lid x n) v = v :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (F.action_id x) n) v

private theorem act_comp {C : SmallSimplicialCategory.{u}} (F : SimplicialPresheaf C) {x y z : C}
    {n : SimplexCategoryᵒᵖ} (f : H x y n) (g : H y z n) (v : (F.value z).obj n) :
    act F (comp f g) v = act F f (act F g v) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (F.action_comp x y z) n) ⟨f, g, v⟩

private theorem act_map {C : SmallSimplicialCategory.{u}} (F : SimplicialPresheaf C) {x y : C}
    {m n : SimplexCategoryᵒᵖ} (a : m ⟶ n) (f : H x y m) (v : (F.value y).obj m) :
    (F.value x).map a (act F f v) = act F ((x ⟶[SSet.{u}] y).map a f) ((F.value y).map a v) :=
  ((F.action x y).naturality_apply a ⟨f, v⟩).symm

private abbrev mapH (i : B ⟶ D) {x y : B} {n : SimplexCategoryᵒᵖ} (f : H x y n) :=
  (i.map x y).app n f

private theorem mapH_comp (i : B ⟶ D) {x y z : B} {n : SimplexCategoryᵒᵖ}
    (f : H x y n) (g : H y z n) : mapH i (comp f g) = comp (mapH i f) (mapH i g) :=
  (degreeFunctor i n).map_comp f g

private theorem mapH_id (i : B ⟶ D) (x : B) (n : SimplexCategoryᵒᵖ) :
    mapH i (lid x n) = lid (i.obj x) n :=
  (degreeFunctor i n).map_id x

private theorem mapH_naturality (i : B ⟶ D) {x y : B} {m n : SimplexCategoryᵒᵖ}
    (a : m ⟶ n) (f : H x y m) :
    mapH i ((x ⟶[SSet.{u}] y).map a f) =
      (i.obj x ⟶[SSet.{u}] i.obj y).map a (mapH i f) :=
  (i.map x y).naturality_apply a f

/-- Data representing one generator of the enriched extension in a given degree. -/
private abbrev Generator (i : B ⟶ D) (F : SimplicialPresheaf B) (d : D) (n : SimplexCategoryᵒᵖ) :=
  Σ x : B, H d (i.obj x) n × (F.value x).obj n

/-- The balanced relation in the enriched coend. -/
private inductive Balance (i : B ⟶ D) (F : SimplicialPresheaf B) (d : D) (n : SimplexCategoryᵒᵖ) :
    Generator i F d n → Generator i F d n → Prop where
  | step {x y : B} (h : H d (i.obj x) n) (f : H x y n) (v : (F.value y).obj n) :
      Balance i F d n ⟨x, h, act F f v⟩ ⟨y, comp h (mapH i f), v⟩

private abbrev Coend (i : B ⟶ D) (F : SimplicialPresheaf B) (d : D) (n : SimplexCategoryᵒᵖ) :=
  Quot (Balance i F d n)

private def coendMap (i : B ⟶ D) (F : SimplicialPresheaf B) (d : D)
    {m n : SimplexCategoryᵒᵖ} (a : m ⟶ n) : Coend i F d m → Coend i F d n :=
  Quot.map (fun z ↦ ⟨z.1, (d ⟶[SSet.{u}] i.obj z.1).map a z.2.1, (F.value z.1).map a z.2.2⟩)
    (by
      intro x y h
      cases h with
      | step p f v =>
        dsimp
        rw [comp_map, act_map, ← mapH_naturality]
        exact Balance.step _ _ _)

private def coendValue (i : B ⟶ D) (F : SimplicialPresheaf B) (d : D) : SSet.{u} where
  obj n := Coend i F d n
  map a := ↾(coendMap i F d a)
  map_id n := by
    apply ConcreteCategory.hom_ext
    intro z
    refine Quot.inductionOn z ?_
    rintro ⟨x, h, v⟩
    change Quot.mk (Balance i F d n) ⟨x, (d ⟶[SSet.{u}] i.obj x).map (𝟙 n) h,
      (F.value x).map (𝟙 n) v⟩ = Quot.mk _ ⟨x, h, v⟩
    simp only [Functor.map_id_apply]
  map_comp a b := by
    apply ConcreteCategory.hom_ext
    intro z
    refine Quot.inductionOn z ?_
    rintro ⟨x, h, v⟩
    change Quot.mk (Balance i F d _) ⟨x, (d ⟶[SSet.{u}] i.obj x).map (a ≫ b) h,
      (F.value x).map (a ≫ b) v⟩ = Quot.mk _ ⟨x, (d ⟶[SSet.{u}] i.obj x).map b
      ((d ⟶[SSet.{u}] i.obj x).map a h), (F.value x).map b ((F.value x).map a v)⟩
    simp only [Functor.map_comp_apply]

private def coendAct (i : B ⟶ D) (F : SimplicialPresheaf B) {d e : D}
    {n : SimplexCategoryᵒᵖ} (h : H d e n) : Coend i F e n → Coend i F d n :=
  Quot.map (fun z ↦ ⟨z.1, comp h z.2.1, z.2.2⟩)
    (by
      intro x y r
      cases r with
      | step k f v =>
        dsimp
        rw [← comp_assoc]
        exact Balance.step _ _ _)

private def coendAction (i : B ⟶ D) (F : SimplicialPresheaf B) (d e : D) :
    (d ⟶[SSet.{u}] e) ⊗ coendValue i F e ⟶ coendValue i F d where
  app n := ↾fun z ↦ coendAct i F z.1 z.2
  naturality m n a := by
    apply ConcreteCategory.hom_ext
    rintro ⟨h, z⟩
    refine Quot.inductionOn z ?_
    rintro ⟨x, k, v⟩
    change Quot.mk (Balance i F d n) ⟨x, comp ((d ⟶[SSet.{u}] e).map a h) ((e ⟶[SSet.{u}] i.obj x).map a k),
      (F.value x).map a v⟩ = Quot.mk _ ⟨x, (d ⟶[SSet.{u}] i.obj x).map a (comp h k),
      (F.value x).map a v⟩
    rw [comp_map]

private abbrev extensionObj (i : B ⟶ D) (F : SimplicialPresheaf B) : SimplicialPresheaf D :=
  SimplicialPresheaf.ofAction (coendValue i F) (coendAction i F)
    (fun d ↦ by
      apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      intro z
      refine Quot.inductionOn z ?_
      rintro ⟨x, h, v⟩
      change Quot.mk (Balance i F d n) ⟨x, comp (lid d n) h, v⟩ = Quot.mk _ ⟨x, h, v⟩
      rw [comp_lid])
    (fun d e k ↦ by
      apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      rintro ⟨h, g, z⟩
      refine Quot.inductionOn z ?_
      rintro ⟨x, t, v⟩
      change Quot.mk (Balance i F d n) ⟨x, comp (comp h g) t, v⟩ = Quot.mk _ ⟨x, comp h (comp g t), v⟩
      rw [comp_assoc])

private def restrictionAction (i : B ⟶ D) (F : SimplicialPresheaf D) (x y : B) :
    (x ⟶[SSet.{u}] y) ⊗ F.value (i.obj y) ⟶ F.value (i.obj x) :=
  i.map x y ▷ F.value (i.obj y) ≫ F.action (i.obj x) (i.obj y)

private abbrev restrictionObj (i : B ⟶ D) (F : SimplicialPresheaf D) : SimplicialPresheaf B :=
  SimplicialPresheaf.ofAction (fun x ↦ F.value (i.obj x)) (restrictionAction i F)
    (fun x ↦ by
      apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      intro v
      change act F (mapH i (lid x n)) v = v
      rw [mapH_id, act_id])
    (fun x y z ↦ by
      apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      rintro ⟨f, g, v⟩
      change act F (mapH i (comp f g)) v = act F (mapH i f) (act F (mapH i g) v)
      rw [mapH_comp, act_comp])

private theorem restrictionObj_action (i : B ⟶ D) (F : SimplicialPresheaf D) (x y : B) :
    (restrictionObj i F).action x y = restrictionAction i F x y :=
  SimplicialPresheaf.ofAction_action _ _ _ _ _ _

private theorem restrictionObj_act (i : B ⟶ D) (F : SimplicialPresheaf D) {x y : B}
    {n : SimplexCategoryᵒᵖ} (f : H x y n) (v : (F.value (i.obj y)).obj n) :
    act (restrictionObj i F) f v = act F (mapH i f) v := by
  change ((restrictionObj i F).action x y).app n ⟨f, v⟩ =
    (restrictionAction i F x y).app n ⟨f, v⟩
  exact congrArg (fun k ↦ k.app n ⟨f, v⟩) (restrictionObj_action i F x y)

private theorem extensionObj_act (i : B ⟶ D) (F : SimplicialPresheaf B) {x y : D}
    {n : SimplexCategoryᵒᵖ} (f : H x y n) (v : Coend i F y n) :
    act (extensionObj i F) f v = coendAct i F f v := by
  have e : (extensionObj i F).action x y = coendAction i F x y :=
    SimplicialPresheaf.ofAction_action _ _ _ _ _ _
  change ((extensionObj i F).action x y).app n ⟨f, v⟩ = (coendAction i F x y).app n ⟨f, v⟩
  exact congrArg (fun k ↦ k.app n ⟨f, v⟩) e

private theorem mapValue_act {C : SmallSimplicialCategory.{u}} {F G : SimplicialPresheaf C}
    (a : F.Transformation G) {x y : C} {n : SimplexCategoryᵒᵖ}
    (f : H x y n) (v : (F.value y).obj n) :
    (SimplicialPresheaf.Transformation.mapValue (F := F) (G := G) a x).app n (act F f v) =
      act G f ((SimplicialPresheaf.Transformation.mapValue (F := F) (G := G) a y).app n v) := by
  change (F.action x y ≫ SimplicialPresheaf.Transformation.mapValue (F := F) (G := G) a x).app n
    ⟨f, v⟩ =
    ((x ⟶[SSet.{u}] y) ◁ SimplicialPresheaf.Transformation.mapValue (F := F) (G := G) a y ≫
      G.action x y).app n ⟨f, v⟩
  rw [SimplicialPresheaf.Transformation.action_naturality (F := F) (G := G) a x y]

/-- Restriction of enriched presheaves along a simplicial functor. -/
def restrict (i : B ⟶ D) : SimplicialPresheafDiagram D ⥤ SimplicialPresheafDiagram B where
  obj F := ⟨restrictionObj i F.presheaf⟩
  map {F G} a := SimplicialPresheaf.Transformation.ofAction
    (fun x ↦ component a (i.obj x)) (fun x y ↦ by
      apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      rintro ⟨f, v⟩
      change (component a (i.obj x)).app n (act (restrictionObj i F.presheaf) f v) =
        act (restrictionObj i G.presheaf) f ((component a (i.obj y)).app n v)
      simp only [restrictionObj_act]
      exact mapValue_act a (mapH i f) v)
  map_id F := by
    ext x
    simp
    rfl
  map_comp a b := by
    ext x
    simp
    rfl

private theorem restrict_act (i : B ⟶ D) (F : SimplicialPresheafDiagram D) {x y : B}
    {n : SimplexCategoryᵒᵖ} (f : H x y n) (v : (F.presheaf.value (i.obj y)).obj n) :
    act ((restrict i).obj F).presheaf f v = act F.presheaf (mapH i f) v :=
  restrictionObj_act i F.presheaf f v

private theorem restrict_action (i : B ⟶ D) (F : SimplicialPresheafDiagram D) (x y : B) :
    ((restrict i).obj F).presheaf.action x y = restrictionAction i F.presheaf x y :=
  restrictionObj_action i F.presheaf x y

/-- The value of the restriction at an old object is the original value at its image. -/
def restrictValueIso (i : B ⟶ D) (F : SimplicialPresheafDiagram D) (x : B) :
    ((restrict i).obj F).presheaf.value x ≅ F.presheaf.value (i.obj x) :=
  Iso.refl _

/-- The value comparison for restriction intertwines the original mixed actions. -/
theorem restrictValueIso_action (i : B ⟶ D) (F : SimplicialPresheafDiagram D) (x y : B) :
    ((restrict i).obj F).presheaf.action x y ≫ (restrictValueIso i F x).hom =
      (i.map x y ⊗ₘ (restrictValueIso i F y).hom) ≫ F.presheaf.action (i.obj x) (i.obj y) := by
  simp only [restrictValueIso, Iso.refl_hom, Category.comp_id, tensorHom_id,
    restrict_action, restrictionAction]
  rfl

private theorem restrict_component (i : B ⟶ D) {F G : SimplicialPresheafDiagram D}
    (a : F ⟶ G) (x : B) : component ((restrict i).map a) x = component a (i.obj x) :=
  SimplicialPresheaf.Transformation.mapValue_ofAction _ _ _

private theorem tensor_restrict_action (i : B ⟶ D) (F : SimplicialPresheafDiagram B)
    (G : SimplicialPresheafDiagram D) (m : ∀ x, F.presheaf.value x ⟶ G.presheaf.value (i.obj x))
    (x y : B) :
    (i.map x y ⊗ₘ m y) ≫ G.presheaf.action (i.obj x) (i.obj y) =
      (x ⟶[SSet.{u}] y) ◁ m y ≫ ((restrict i).obj G).presheaf.action x y := by
  rw [restrict_action, restrictionAction]
  exact (congrArg (fun k ↦ k ≫ G.presheaf.action (i.obj x) (i.obj y))
    (tensorHom_def' (i.map x y) (m y))).trans (Category.assoc _ _ _)

private def restrictionHomEquiv (i : B ⟶ D) (F : SimplicialPresheafDiagram B)
    (G : SimplicialPresheafDiagram D) :
    {m : ∀ x, F.presheaf.value x ⟶ G.presheaf.value (i.obj x) //
      ∀ x y, F.presheaf.action x y ≫ m x = (i.map x y ⊗ₘ m y) ≫ G.presheaf.action (i.obj x) (i.obj y)}
      ≃ (F ⟶ (restrict i).obj G) where
  toFun a := SimplicialPresheaf.Transformation.ofAction a.val fun x y ↦
    (a.property x y).trans (tensor_restrict_action i F G a.val x y)
  invFun a := ⟨component a, fun x y ↦
    (SimplicialPresheaf.Transformation.action_naturality a x y).trans
      (tensor_restrict_action i F G (component a) x y).symm⟩
  left_inv a := by
    apply Subtype.ext
    funext x
    exact SimplicialPresheaf.Transformation.mapValue_ofAction _ _ _
  right_inv a := by
    apply hom_ext
    intro x
    exact SimplicialPresheaf.Transformation.mapValue_ofAction _ _ _

private theorem restrictionHomEquiv_component (i : B ⟶ D) (F : SimplicialPresheafDiagram B)
    (G : SimplicialPresheafDiagram D) (a) (x : B) :
    component (restrictionHomEquiv i F G a) x = a.val x :=
  SimplicialPresheaf.Transformation.mapValue_ofAction _ _ _

private def coendTransform (i : B ⟶ D) {F G : SimplicialPresheaf B}
    (t : F.Transformation G) (d : D) (n : SimplexCategoryᵒᵖ) : Coend i F d n → Coend i G d n :=
  Quot.map (fun z ↦ ⟨z.1, z.2.1,
    (SimplicialPresheaf.Transformation.mapValue t z.1).app n z.2.2⟩)
    (by
      intro x y r
      cases r with
      | step h f v =>
        dsimp
        rw [mapValue_act]
        exact Balance.step _ _ _)

private def extensionMapValue (i : B ⟶ D) {F G : SimplicialPresheaf B}
    (t : F.Transformation G) (d : D) : coendValue i F d ⟶ coendValue i G d where
  app n := ↾(coendTransform i t d n)
  naturality m n a := by
    apply ConcreteCategory.hom_ext
    intro z
    refine Quot.inductionOn z ?_
    rintro ⟨x, h, v⟩
    change Quot.mk (Balance i G d n) ⟨x, (d ⟶[SSet.{u}] i.obj x).map a h,
      (SimplicialPresheaf.Transformation.mapValue t x).app n ((F.value x).map a v)⟩ =
      Quot.mk _ ⟨x, (d ⟶[SSet.{u}] i.obj x).map a h,
        (G.value x).map a ((SimplicialPresheaf.Transformation.mapValue t x).app m v)⟩
    rw [(SimplicialPresheaf.Transformation.mapValue t x).naturality_apply a v]

/-- Enriched extension of presheaves, given by a simplicial coend. -/
def extend (i : B ⟶ D) : SimplicialPresheafDiagram B ⥤ SimplicialPresheafDiagram D where
  obj F := ⟨extensionObj i F.presheaf⟩
  map {F G} a := SimplicialPresheaf.Transformation.ofAction (extensionMapValue i a) (fun d e ↦ by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    rintro ⟨f, z⟩
    change coendTransform i a d n (act (extensionObj i F.presheaf) f z) =
      act (extensionObj i G.presheaf) f (coendTransform i a e n z)
    simp only [extensionObj_act]
    refine Quot.inductionOn z ?_
    rintro ⟨x, h, v⟩
    rfl)
  map_id F := by
    apply hom_ext
    intro d
    rw [component_id]
    change SimplicialPresheaf.Transformation.mapValue (SimplicialPresheaf.Transformation.ofAction _ _) d = _
    rw [SimplicialPresheaf.Transformation.mapValue_ofAction]
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro z
    refine Quot.inductionOn z ?_
    rintro ⟨x, h, v⟩
    change Quot.mk (Balance i F.presheaf d n) ⟨x, h, (component (𝟙 F) x).app n v⟩ = Quot.mk _ ⟨x, h, v⟩
    rw [component_id]
    rfl
  map_comp {F G K} a b := by
    apply hom_ext
    intro d
    rw [component_comp]
    change SimplicialPresheaf.Transformation.mapValue (SimplicialPresheaf.Transformation.ofAction _ _) d =
      SimplicialPresheaf.Transformation.mapValue (SimplicialPresheaf.Transformation.ofAction _ _) d ≫
      SimplicialPresheaf.Transformation.mapValue (SimplicialPresheaf.Transformation.ofAction _ _) d
    simp only [SimplicialPresheaf.Transformation.mapValue_ofAction]
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro z
    refine Quot.inductionOn z ?_
    rintro ⟨x, h, v⟩
    change Quot.mk (Balance i K.presheaf d n) ⟨x, h, (component (a ≫ b) x).app n v⟩ =
      Quot.mk _ ⟨x, h, (component b x).app n ((component a x).app n v)⟩
    rw [component_comp]
    rfl

private theorem extend_act (i : B ⟶ D) (F : SimplicialPresheafDiagram B) {x y : D}
    {n : SimplexCategoryᵒᵖ} (f : H x y n) (v : Coend i F.presheaf y n) :
    act ((extend i).obj F).presheaf f v = coendAct i F.presheaf f v :=
  extensionObj_act i F.presheaf f v

private theorem extend_component (i : B ⟶ D) {F G : SimplicialPresheafDiagram B}
    (a : F ⟶ G) (d : D) : component ((extend i).map a) d = extensionMapValue i a d :=
  SimplicialPresheaf.Transformation.mapValue_ofAction _ _ _

private def unitValue (i : B ⟶ D) (F : SimplicialPresheaf B) (x : B) :
    F.value x ⟶ coendValue i F (i.obj x) where
  app n := ↾fun v ↦ Quot.mk _ ⟨x, lid (i.obj x) n, v⟩
  naturality m n a := by
    apply ConcreteCategory.hom_ext
    intro v
    change Quot.mk (Balance i F (i.obj x) n) ⟨x, lid (i.obj x) n, (F.value x).map a v⟩ =
      Quot.mk _ ⟨x, (i.obj x ⟶[SSet.{u}] i.obj x).map a (lid (i.obj x) m), (F.value x).map a v⟩
    have hid : (i.obj x ⟶[SSet.{u}] i.obj x).map a (lid (i.obj x) m) = lid (i.obj x) n :=
      ((eId SSet.{u} (i.obj x)).naturality_apply a PUnit.unit).symm
    rw [hid]

private def extensionUnit (i : B ⟶ D) (F : SimplicialPresheafDiagram B) :
    F ⟶ (restrict i).obj ((extend i).obj F) :=
  SimplicialPresheaf.Transformation.ofAction (unitValue i F.presheaf) fun x y ↦ by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    rintro ⟨f, v⟩
    change Quot.mk (Balance i F.presheaf (i.obj x) n) ⟨x, lid (i.obj x) n, act F.presheaf f v⟩ =
      act (restrictionObj i (extensionObj i F.presheaf)) f
        (Quot.mk _ ⟨y, lid (i.obj y) n, v⟩)
    rw [restrictionObj_act, extensionObj_act]
    change _ = Quot.mk (Balance i F.presheaf (i.obj x) n) ⟨y, comp (mapH i f) (lid (i.obj y) n), v⟩
    rw [comp_rid]
    have h := Quot.sound (Balance.step (i := i) (F := F.presheaf) (lid (i.obj x) n) f v)
    change _ = Quot.mk (Balance i F.presheaf (i.obj x) n)
      ⟨y, comp (lid (i.obj x) n) (mapH i f), v⟩ at h
    rw [comp_lid] at h
    exact h

private theorem extensionUnit_component (i : B ⟶ D) (F : SimplicialPresheafDiagram B) (x : B) :
    component (extensionUnit i F) x = unitValue i F.presheaf x :=
  SimplicialPresheaf.Transformation.mapValue_ofAction _ _ _

private def liftAt (i : B ⟶ D) {F : SimplicialPresheafDiagram B} {G : SimplicialPresheafDiagram D}
    (a : F ⟶ (restrict i).obj G) (d : D) (n : SimplexCategoryᵒᵖ) :
    Coend i F.presheaf d n → (G.presheaf.value d).obj n :=
  Quot.lift (fun z ↦ act G.presheaf z.2.1 ((component a z.1).app n z.2.2)) (by
      intro x y h
      cases h with
      | step k f v =>
        dsimp
        rw [mapValue_act, restrict_act, act_comp])

private def liftValue (i : B ⟶ D) {F : SimplicialPresheafDiagram B} {G : SimplicialPresheafDiagram D}
    (a : F ⟶ (restrict i).obj G) (d : D) : coendValue i F.presheaf d ⟶ G.presheaf.value d where
  app n := ↾(liftAt i a d n)
  naturality m n t := by
    apply ConcreteCategory.hom_ext
    intro z
    refine Quot.inductionOn z ?_
    rintro ⟨x, h, v⟩
    change act G.presheaf ((d ⟶[SSet.{u}] i.obj x).map t h)
      ((component a x).app n ((F.presheaf.value x).map t v)) =
        (G.presheaf.value d).map t (act G.presheaf h ((component a x).app m v))
    rw [act_map, (component a x).naturality_apply t v]
    rfl

private def extensionLift (i : B ⟶ D) {F : SimplicialPresheafDiagram B} {G : SimplicialPresheafDiagram D}
    (a : F ⟶ (restrict i).obj G) : (extend i).obj F ⟶ G :=
  SimplicialPresheaf.Transformation.ofAction (liftValue i a) fun d e ↦ by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    rintro ⟨f, z⟩
    change liftAt i a d n (act (extensionObj i F.presheaf) f z) =
      act G.presheaf f (liftAt i a e n z)
    rw [extensionObj_act]
    refine Quot.inductionOn z ?_
    rintro ⟨x, h, v⟩
    change act G.presheaf (comp f h) ((component a x).app n v) =
      act G.presheaf f (act G.presheaf h ((component a x).app n v))
    rw [act_comp]

private theorem extensionLift_component (i : B ⟶ D) {F : SimplicialPresheafDiagram B}
    {G : SimplicialPresheafDiagram D} (a : F ⟶ (restrict i).obj G) (d : D) :
    component (extensionLift i a) d = liftValue i a d :=
  SimplicialPresheaf.Transformation.mapValue_ofAction _ _ _

private def extensionHom (i : B ⟶ D) (F : SimplicialPresheafDiagram B)
    (G : SimplicialPresheafDiagram D) : ((extend i).obj F ⟶ G) ≃ (F ⟶ (restrict i).obj G) where
  toFun a := extensionUnit i F ≫ (restrict i).map a
  invFun := extensionLift i
  left_inv a := by
    apply hom_ext
    intro d
    rw [extensionLift_component]
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro z
    refine Quot.inductionOn z ?_
    rintro ⟨x, h, v⟩
    change act G.presheaf h ((component (extensionUnit i F ≫ (restrict i).map a) x).app n v) =
      (component a d).app n (Quot.mk _ ⟨x, h, v⟩)
    rw [component_comp, extensionUnit_component, restrict_component]
    change act G.presheaf h ((component a (i.obj x)).app n
      (Quot.mk _ ⟨x, lid (i.obj x) n, v⟩)) = _
    rw [← mapValue_act a, extend_act]
    change (component a d).app n (Quot.mk _ ⟨x, comp h (lid (i.obj x) n), v⟩) = _
    rw [comp_rid]
  right_inv a := by
    apply hom_ext
    intro x
    rw [component_comp, extensionUnit_component, restrict_component, extensionLift_component]
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro v
    change act G.presheaf (lid (i.obj x) n) ((component a x).app n v) = _
    rw [act_id]

/-- Enriched extension is left adjoint to actual restriction. -/
def extendAdjunction (i : B ⟶ D) : extend i ⊣ restrict i :=
  Adjunction.mkOfHomEquiv {
    homEquiv := extensionHom i
    homEquiv_naturality_left_symm := fun {F F' G} t a ↦ by
      apply hom_ext
      intro d
      change component (extensionLift i (t ≫ a)) d = component ((extend i).map t ≫ extensionLift i a) d
      rw [extensionLift_component, component_comp, extend_component, extensionLift_component]
      apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      intro z
      refine Quot.inductionOn z ?_
      rintro ⟨x, h, v⟩
      change act G.presheaf h ((component (t ≫ a) x).app n v) =
        act G.presheaf h ((component a x).app n ((component t x).app n v))
      rw [component_comp]
      rfl
    homEquiv_naturality_right := fun a b ↦ by
      change extensionUnit i _ ≫ (restrict i).map (a ≫ b) =
        (extensionUnit i _ ≫ (restrict i).map a) ≫ (restrict i).map b
      rw [Functor.map_comp, Category.assoc] }

end SimplicialPresheafDiagram


section TargetChange

variable {S X Y : SSet.{u}} {B D : SmallSimplicialCategory.{u}}
  (φ : coherentRealization.obj S ⟶ B) (i : B ⟶ D)

open SimplicialPresheaf.Correspondence
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap homMap_comp)

private abbrev coneFree (p : X ⟶ S) (τ : coherentRealization.obj S ⟶ B) :=
  pushout.inl (coherentRealization.map (simplicialJoinInl X (Δ[0] : SSet.{u})))
    (coherentRealization.map p ≫ τ)

set_option backward.isDefEq.respectTransparency false in
private def coneTargetMap (p : X ⟶ S) : coherentRelativeCone p φ ⟶ coherentRelativeCone p (φ ≫ i) :=
  pushout.desc (coneFree p (φ ≫ i)) (i ≫ coherentRelativeConeBase p (φ ≫ i)) (by
    simp only [pushout.condition, Category.assoc, coherentRelativeConeBase])

private theorem coneTargetMap_free (p : X ⟶ S) :
    coneFree p φ ≫ coneTargetMap φ i p = coneFree p (φ ≫ i) :=
  pushout.inl_desc _ _ _

private theorem coneTargetMap_base (p : X ⟶ S) :
    coherentRelativeConeBase p φ ≫ coneTargetMap φ i p = i ≫ coherentRelativeConeBase p (φ ≫ i) :=
  pushout.inr_desc _ _ _

private theorem coneTargetMap_vertex (p : X ⟶ S) :
    (coneTargetMap φ i p).obj (coherentRelativeConeApex p φ) = coherentRelativeConeApex p (φ ≫ i) :=
  congrArg (fun t : _ ⟶ coherentRelativeCone p (φ ≫ i) ↦ t.obj (coherentConeVertex X))
    (coneTargetMap_free φ i p)

private theorem coneTargetMap_old (p : X ⟶ S) (x : B) :
    (coneTargetMap φ i p).obj ((coherentRelativeConeBase p φ).obj x) =
      (coherentRelativeConeBase p (φ ≫ i)).obj (i.obj x) :=
  congrArg (fun t : B ⟶ coherentRelativeCone p (φ ≫ i) ↦ t.obj x) (coneTargetMap_base φ i p)

private abbrev coneTargetComponent (p : X ⟶ S) (x : B) :
    (coherentStraighteningPresheaf p φ).value x ⟶
      (coherentStraighteningPresheaf p (φ ≫ i)).value (i.obj x) :=
  homMap (coneTargetMap φ i p) (coneTargetMap_old φ i p x) (coneTargetMap_vertex φ i p)

set_option backward.isDefEq.respectTransparency false in
private def targetMarkedMapsEquiv (p : X ⟶ S) (G : SimplicialPresheaf D) :
    coherentStraighteningMarkedMaps p (φ ≫ i) G ≃ coherentStraighteningMarkedMapsAlong p φ i G where
  toFun g := ⟨coneTargetMap φ i p ≫ g.val, by
    rw [← Category.assoc, coneTargetMap_base, Category.assoc, g.property.1], by
    change g.val.obj ((coneTargetMap φ i p).obj (coherentRelativeConeApex p φ)) = _
    rw [coneTargetMap_vertex, g.property.2]⟩
  invFun g := ⟨pushout.desc (coneFree p φ ≫ g.val) (inclusion G) (by
    rw [← Category.assoc]
    change ((coherentRealization.map (simplicialJoinInl X (Δ[0] : SSet.{u}))) ≫ coneFree p φ) ≫
      g.val = _
    rw [pushout.condition, Category.assoc]
    change (coherentRealization.map p ≫ φ) ≫ (coherentRelativeConeBase p φ ≫ g.val) = _
    rw [g.property.1]
    simp only [Category.assoc]), pushout.inr_desc _ _ _, by
    change (coneFree p (φ ≫ i) ≫ pushout.desc _ _ _).obj (coherentConeVertex X) = _
    rw [pushout.inl_desc]
    exact g.property.2⟩
  left_inv g := by
    apply Subtype.ext
    apply pushout.hom_ext
    · rw [pushout.inl_desc, ← Category.assoc, coneTargetMap_free]
    · exact (pushout.inr_desc _ _ _).trans g.property.1.symm
  right_inv g := by
    apply Subtype.ext
    apply pushout.hom_ext
    · rw [← Category.assoc, coneTargetMap_free, pushout.inl_desc]
    · rw [← Category.assoc, coneTargetMap_base, Category.assoc, pushout.inr_desc, g.property.1]

private def targetHomEquiv (P : Over S) (G : SimplicialPresheafDiagram D) :
    ((coherentStraighteningFunctor (φ ≫ i)).obj P ⟶ G) ≃
      ((coherentStraighteningFunctor φ).obj P ⟶ (SimplicialPresheafDiagram.restrict i).obj G) :=
  (coherentStraighteningMarkedEquiv P.hom (φ ≫ i) G.presheaf).symm.trans
    ((targetMarkedMapsEquiv φ i P.hom G.presheaf).trans
      ((coherentStraighteningMarkedAlongEquiv P.hom φ i G.presheaf).trans
        (SimplicialPresheafDiagram.restrictionHomEquiv i ((coherentStraighteningFunctor φ).obj P) G)))

set_option backward.isDefEq.respectTransparency false in
private theorem targetHomEquiv_component (P : Over S) {G : SimplicialPresheafDiagram D}
    (a : (coherentStraighteningFunctor (φ ≫ i)).obj P ⟶ G) (x : B) :
    SimplicialPresheafDiagram.component (targetHomEquiv φ i P G a) x =
      coneTargetComponent φ i P.hom x ≫ SimplicialPresheafDiagram.component a (i.obj x) := by
  let g := (coherentStraighteningMarkedEquiv P.hom (φ ≫ i) G.presheaf).symm a
  let g' := targetMarkedMapsEquiv φ i P.hom G.presheaf g
  change SimplicialPresheafDiagram.component
    (SimplicialPresheafDiagram.restrictionHomEquiv i ((coherentStraighteningFunctor φ).obj P) G
      (coherentStraighteningMarkedAlongEquiv P.hom φ i G.presheaf g')) x = _
  rw [SimplicialPresheafDiagram.restrictionHomEquiv_component,
    coherentStraighteningMarkedAlongEquiv_component]
  have h := homMap_comp (F := coneTargetMap φ i P.hom) (G := g.val) (H := g'.val) rfl
    (coneTargetMap_old φ i P.hom x) (coneTargetMap_vertex φ i P.hom)
    (congrArg (fun k : D ⟶ asSCat G.presheaf ↦ k.obj (i.obj x)) g.property.1) g.property.2
    (congrArg (fun k : B ⟶ asSCat G.presheaf ↦ k.obj x) g'.property.1) g'.property.2
  have hg : homMap g.val (congrArg (fun k : D ⟶ asSCat G.presheaf ↦ k.obj (i.obj x)) g.property.1)
      g.property.2 = SimplicialPresheafDiagram.component a (i.obj x) :=
    coherentStraighteningMarkedEquiv_symm_component P.hom (φ ≫ i) G.presheaf a (i.obj x)
  rw [hg] at h
  exact h.symm

private def targetUnit (P : Over S) :
    (coherentStraighteningFunctor φ).obj P ⟶
      (SimplicialPresheafDiagram.restrict i).obj ((coherentStraighteningFunctor (φ ≫ i)).obj P) :=
  targetHomEquiv φ i P _ (𝟙 _)

private theorem targetUnit_component (P : Over S) (x : B) :
    SimplicialPresheafDiagram.component (targetUnit φ i P) x = coneTargetComponent φ i P.hom x := by
  simp only [targetUnit, targetHomEquiv_component, SimplicialPresheafDiagram.component_id]
  exact Category.comp_id _

private def targetComparison (P : Over S) :
    (SimplicialPresheafDiagram.extend i).obj ((coherentStraighteningFunctor φ).obj P) ⟶
      (coherentStraighteningFunctor (φ ≫ i)).obj P :=
  ((SimplicialPresheafDiagram.extendAdjunction i).homEquiv _ _).symm (targetUnit φ i P)

private theorem targetComparison_naturality_right (P : Over S) (G : SimplicialPresheafDiagram D)
    (a : (coherentStraighteningFunctor (φ ≫ i)).obj P ⟶ G) :
    ((SimplicialPresheafDiagram.extendAdjunction i).homEquiv _ _) (targetComparison φ i P ≫ a) =
      targetHomEquiv φ i P G a := by
  rw [Adjunction.homEquiv_naturality_right, targetComparison, Equiv.apply_symm_apply]
  apply SimplicialPresheafDiagram.hom_ext
  intro x
  rw [SimplicialPresheafDiagram.component_comp, targetUnit_component,
    SimplicialPresheafDiagram.restrict_component]
  exact (targetHomEquiv_component φ i P a x).symm

private theorem targetComparison_isIso (P : Over S) : IsIso (targetComparison φ i P) := by
  rw [isIso_iff_coyoneda_map_bijective]
  intro G
  change Function.Bijective (fun a : _ ⟶ G ↦ targetComparison φ i P ≫ a)
  have h : (fun a : _ ⟶ G ↦ targetComparison φ i P ≫ a) =
      (targetHomEquiv φ i P G).trans ((SimplicialPresheafDiagram.extendAdjunction i).homEquiv _ G).symm := by
    funext a
    apply ((SimplicialPresheafDiagram.extendAdjunction i).homEquiv _ G).injective
    change _ = ((SimplicialPresheafDiagram.extendAdjunction i).homEquiv _ G)
      (((SimplicialPresheafDiagram.extendAdjunction i).homEquiv _ G).symm (targetHomEquiv φ i P G a))
    rw [Equiv.apply_symm_apply]
    exact targetComparison_naturality_right φ i P G a
  rw [h]
  exact Equiv.bijective _

set_option backward.isDefEq.respectTransparency false in
private theorem coneTargetMap_naturality {p : X ⟶ S} {q : Y ⟶ S}
    (f : X ⟶ Y) (h : f ≫ q = p) :
    coherentRelativeConeMap f h φ ≫ coneTargetMap φ i q =
      coneTargetMap φ i p ≫ coherentRelativeConeMap f h (φ ≫ i) := by
  apply pushout.hom_ext
  · change coneFree p φ ≫ (coherentRelativeConeMap f h φ ≫ coneTargetMap φ i q) =
        coneFree p φ ≫ (coneTargetMap φ i p ≫ coherentRelativeConeMap f h (φ ≫ i))
    let k := coherentRealization.map (simplicialJoinBifunctor.map (f ×ₘ 𝟙 (Δ[0] : SSet.{u})))
    calc
      _ = (coneFree p φ ≫ coherentRelativeConeMap f h φ) ≫ coneTargetMap φ i q :=
        (Category.assoc _ _ _).symm
      _ = (k ≫ coneFree q φ) ≫ coneTargetMap φ i q :=
        congrArg (fun t : _ ⟶ coherentRelativeCone q φ ↦ t ≫ coneTargetMap φ i q)
          (coherentRelativeConeMap_coneLeg f h φ)
      _ = k ≫ (coneFree q φ ≫ coneTargetMap φ i q) := Category.assoc _ _ _
      _ = k ≫ coneFree q (φ ≫ i) :=
        congrArg (fun t : _ ⟶ coherentRelativeCone q (φ ≫ i) ↦ k ≫ t) (coneTargetMap_free φ i q)
      _ = coneFree p (φ ≫ i) ≫ coherentRelativeConeMap f h (φ ≫ i) :=
        (coherentRelativeConeMap_coneLeg f h (φ ≫ i)).symm
      _ = (coneFree p φ ≫ coneTargetMap φ i p) ≫ coherentRelativeConeMap f h (φ ≫ i) :=
        congrArg (fun t : _ ⟶ coherentRelativeCone p (φ ≫ i) ↦ t ≫ coherentRelativeConeMap f h (φ ≫ i))
          (coneTargetMap_free φ i p).symm
      _ = _ := Category.assoc _ _ _
  · rw [show pushout.inr _ _ = coherentRelativeConeBase p φ by rfl, ← Category.assoc,
      coherentRelativeConeMap_base, coneTargetMap_base, ← Category.assoc, coneTargetMap_base,
      Category.assoc, coherentRelativeConeMap_base]

set_option backward.isDefEq.respectTransparency false in
private theorem targetUnit_naturality {P Q : Over S} (f : P ⟶ Q) :
    (coherentStraighteningFunctor φ).map f ≫ targetUnit φ i Q =
      targetUnit φ i P ≫ (SimplicialPresheafDiagram.restrict i).map
        ((coherentStraighteningFunctor (φ ≫ i)).map f) := by
  apply SimplicialPresheafDiagram.hom_ext
  intro x
  simp only [SimplicialPresheafDiagram.component_comp, targetUnit_component,
    SimplicialPresheafDiagram.restrict_component, coherentStraighteningFunctor_map_component]
  let c := coneTargetMap φ i P.hom ≫ coherentRelativeConeMap f.left (Over.w f) (φ ≫ i)
  let h₁ := congrArg (fun j : B ⟶ coherentRelativeCone Q.hom φ ↦ j.obj x)
    (coherentRelativeConeMap_base f.left (Over.w f) φ)
  let h₂ := congrArg (fun j : D ⟶ coherentRelativeCone Q.hom (φ ≫ i) ↦ j.obj (i.obj x))
    (coherentRelativeConeMap_base f.left (Over.w f) (φ ≫ i))
  let h₃ : c.obj ((coherentRelativeConeBase P.hom φ).obj x) =
      (coherentRelativeConeBase Q.hom (φ ≫ i)).obj (i.obj x) :=
    (congrArg (coherentRelativeConeMap f.left (Over.w f) (φ ≫ i)).obj
      (coneTargetMap_old φ i P.hom x)).trans h₂
  let h₄ : c.obj (coherentRelativeConeApex P.hom φ) = coherentRelativeConeApex Q.hom (φ ≫ i) :=
    (congrArg (coherentRelativeConeMap f.left (Over.w f) (φ ≫ i)).obj
      (coneTargetMap_vertex φ i P.hom)).trans (coherentRelativeConeMap_apex (φ ≫ i) f.left (Over.w f))
  exact (homMap_comp (coneTargetMap_naturality φ i f.left (Over.w f)) h₁
    (coherentRelativeConeMap_apex φ f.left (Over.w f))
    (coneTargetMap_old φ i Q.hom x) (coneTargetMap_vertex φ i Q.hom) h₃ h₄).trans
    (homMap_comp (F := coneTargetMap φ i P.hom)
      (G := coherentRelativeConeMap f.left (Over.w f) (φ ≫ i)) (H := c) rfl
      (coneTargetMap_old φ i P.hom x) (coneTargetMap_vertex φ i P.hom) h₂
      (coherentRelativeConeMap_apex (φ ≫ i) f.left (Over.w f)) h₃ h₄).symm

/-- Straightening along the composite agrees naturally with extension of the original
straightening along the enriched change of indexing category. In the printed
formulation the indexing categories here are the opposites of the two source
categories, and this extension is left adjoint to restriction along their change. -/
def coherentStraighteningTargetChange :
    coherentStraighteningFunctor (φ ≫ i) ≅
      coherentStraighteningFunctor φ ⋙ SimplicialPresheafDiagram.extend i :=
  (NatIso.ofComponents (fun P ↦
    letI := targetComparison_isIso φ i P
    asIso (targetComparison φ i P)) (fun {P Q} f ↦ by
      apply ((SimplicialPresheafDiagram.extendAdjunction i).homEquiv _ _).injective
      change ((SimplicialPresheafDiagram.extendAdjunction i).homEquiv _ _)
        ((SimplicialPresheafDiagram.extend i).map ((coherentStraighteningFunctor φ).map f) ≫
          targetComparison φ i Q) =
        ((SimplicialPresheafDiagram.extendAdjunction i).homEquiv _ _)
          (targetComparison φ i P ≫ (coherentStraighteningFunctor (φ ≫ i)).map f)
      rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
        targetComparison, Equiv.apply_symm_apply, targetComparison, Equiv.apply_symm_apply]
      exact targetUnit_naturality φ i f)).symm

end TargetChange

end
end HigherToposTheory
