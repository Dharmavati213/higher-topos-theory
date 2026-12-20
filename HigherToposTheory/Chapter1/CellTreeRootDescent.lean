module

public import HigherToposTheory.Chapter1.CellTreeBaseChange
public import HigherToposTheory.Chapter1.UnderPushoutCoherence
public import HigherToposTheory.Chapter1.FilteredCobaseChange
import HigherToposTheory.Chapter1.CellTreeSingleVertexExtension
import HigherToposTheory.Chapter1.LowerStageDiagramAssembly
import HigherToposTheory.Chapter1.LowerStageOrderRefinement
public import Mathlib.CategoryTheory.Presentable.LocallyPresentable
import Mathlib.CategoryTheory.Presentable.Directed
import Mathlib.CategoryTheory.Presentable.Dense

/-!
# Descending a small cell tree to a presentable root

[HTT Lemma A.1.5.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=824)
(April 9, 2017, printed pp. 806–807) descends a small cell tree along a filtered
presentation of its root. Stage comparisons retain the actual maps of the
objects. Their pushout descriptions allow the lower stages to be compared at
a common root and assembled using the original vertex order.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace HigherToposTheory.CellTree

universe w v u

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {C : Type u} [Category.{v} C]
  {R Q P : C} {f : R ⟶ Q} {g : Q ⟶ P}
  {J : Type*} [Category J]

/-- A change of root given by its maps on the original objects. -/
structure RootComparison (F : J ⥤ Under R) (G : J ⥤ Under Q) (f : R ⟶ Q) where
  hom : F ⟶ G ⋙ Under.map f
  isPushout (a : J) : IsPushout (F.obj a).hom f (hom.app a).right (G.obj a).hom

namespace RootComparison

variable {F : J ⥤ Under R} {G : J ⥤ Under Q} {H : J ⥤ Under P}
  (p : RootComparison F G f) (q : RootComparison G H g)

abbrev app (a : J) := (p.hom.app a).right

@[reassoc (attr := simp)]
theorem root_app (a : J) : (F.obj a).hom ≫ p.app a = f ≫ (G.obj a).hom :=
  Under.w (p.hom.app a)

@[reassoc]
theorem naturality {a b : J} (k : a ⟶ b) :
    (F.map k).right ≫ p.app b = p.app a ≫ (G.map k).right :=
  congrArg Under.Hom.right (p.hom.naturality k)

def comp : RootComparison F H (f ≫ g) where
  hom :=
    { app := fun a ↦ Under.homMk (p.app a ≫ q.app a) (by simp)
      naturality := fun {a b} k ↦ by
        apply Under.UnderMorphism.ext
        change (F.map k).right ≫ (p.app b ≫ q.app b) =
          (p.app a ≫ q.app a) ≫ (H.map k).right
        rw [p.naturality_assoc, q.naturality, Category.assoc] }
  isPushout a := (p.isPushout a).paste_vert (q.isPushout a)

def refl (F : J ⥤ Under R) : RootComparison F F (𝟙 R) where
  hom :=
    { app := fun _ ↦ Under.homMk (𝟙 _) (by simp)
      naturality := fun {_ _} _ ↦ by apply Under.UnderMorphism.ext; simp }
  isPushout _ := IsPushout.of_id_snd

def congr {f' : R ⟶ Q} (e : f = f') : RootComparison F G f' := e ▸ p

@[simp]
theorem congr_app {f' : R ⟶ Q} (e : f = f') (a : J) : (p.congr e).app a = p.app a := by
  subst f'
  rfl

def whisker {K : Type*} [Category K] (k : K ⥤ J) :
    RootComparison (k ⋙ F) (k ⋙ G) f where
  hom := Functor.whiskerLeft k p.hom
  isPushout a := p.isPushout (k.obj a)

def ofIso {G' : J ⥤ Under R} (e : F ≅ G') : RootComparison F G' (𝟙 R) := by
  exact
    { hom :=
        { app := fun a ↦ Under.homMk (e.hom.app a).right (by simp)
          naturality := fun {_ _} k ↦ by
            apply Under.UnderMorphism.ext
            simpa only [Under.comp_right, Under.homMk_right, Functor.comp_map, Under.map_map_right]
              using congrArg Under.Hom.right (e.hom.naturality k) }
      isPushout := fun a ↦ by
        change IsPushout (F.obj a).hom (𝟙 R) (e.hom.app a).right (G'.obj a).hom
        have : IsIso ((Under.forget R).map (e.hom.app a)) := inferInstance
        exact IsPushout.of_vert_isIso (inl := (Under.forget R).map (e.hom.app a)) ⟨by simp⟩ }

def postIso {G' : J ⥤ Under Q} (e : G ≅ G') : RootComparison F G' f :=
  (p.comp (ofIso e)).congr (Category.comp_id f)

@[simp]
theorem postIso_app {G' : J ⥤ Under Q} (e : G ≅ G') (a : J) :
    (p.postIso e).app a = p.app a ≫ (e.hom.app a).right := by
  unfold postIso
  rw [congr_app]
  rfl

variable [HasPushouts C]

def push (F : J ⥤ Under R) (f : R ⟶ Q) : RootComparison F (F ⋙ Under.pushout f) f where
  hom := Functor.whiskerLeft F (Under.mapPushoutAdj f).unit
  isPushout a := by
    rw [Functor.whiskerLeft_app, Under.mapPushoutAdj_unit_app]
    exact IsPushout.of_hasPushout (F.obj a).hom f

@[reassoc]
theorem pushout_inl_map (f : R ⟶ Q) {U V : Under R} (k : U ⟶ V) :
    pushout.inl U.hom f ≫ ((Under.pushout f).map k).right =
      k.right ≫ pushout.inl V.hom f :=
  pushout.inl_desc _ _ _

def iso : F ⋙ Under.pushout f ≅ G :=
  NatIso.ofComponents
    (fun a ↦ Under.isoMk (p.isPushout a).isoPushout.symm
      ((p.isPushout a).inr_isoPushout_inv))
    (fun {a b} k ↦ by
      apply Under.UnderMorphism.ext
      dsimp only [Under.comp_right, Functor.comp_map, Under.isoMk_hom_right]
      apply pushout.hom_ext (f := (F.obj a).hom) (g := f)
      · change pushout.inl _ _ ≫ ((Under.pushout f).map (F.map k)).right ≫
            (p.isPushout b).isoPushout.inv =
          pushout.inl _ _ ≫ (p.isPushout a).isoPushout.inv ≫ (G.map k).right
        rw [pushout_inl_map_assoc, (p.isPushout b).inl_isoPushout_inv,
          (p.isPushout a).inl_isoPushout_inv_assoc, p.naturality]
      · change ((Under.pushout f).obj (F.obj a)).hom ≫
            (((Under.pushout f).map (F.map k)) ≫
              (Under.isoMk (p.isPushout b).isoPushout.symm
                (p.isPushout b).inr_isoPushout_inv).hom).right =
          ((Under.pushout f).obj (F.obj a)).hom ≫
            ((Under.isoMk (p.isPushout a).isoPushout.symm
                (p.isPushout a).inr_isoPushout_inv).hom ≫ G.map k).right
        rw [Under.w, Under.w])

@[reassoc (attr := simp)]
theorem inl_iso (a : J) :
    pushout.inl (F.obj a).hom f ≫ (p.iso.hom.app a).right = p.app a :=
  (p.isPushout a).inl_isoPushout_inv

def ofPushoutIso (e : F ⋙ Under.pushout f ≅ G) : RootComparison F G f where
  hom :=
    { app := fun a ↦ Under.homMk (pushout.inl (F.obj a).hom f ≫ (e.hom.app a).right)
        (by
          change (F.obj a).hom ≫ (pushout.inl (F.obj a).hom f ≫ (e.hom.app a).right) =
            f ≫ (G.obj a).hom
          erw [pushout.condition_assoc]
          exact congrArg (f ≫ ·) (Under.w (e.hom.app a)))
      naturality := fun {a b} k ↦ by
        apply Under.UnderMorphism.ext
        change (F.map k).right ≫ pushout.inl _ _ ≫ _ = (_ ≫ _) ≫ (G.map k).right
        erw [← pushout_inl_map_assoc f (F.map k), Category.assoc]
        have eq := congrArg Under.Hom.right (e.hom.naturality k)
        exact congrArg (pushout.inl (F.obj a).hom f ≫ ·) eq }
  isPushout a :=
    (IsPushout.of_hasPushout (F.obj a).hom f).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
      ((Under.forget Q).mapIso (e.app a)) (by simp) (by simp)
      (by
        change pushout.inl (F.obj a).hom f ≫ (e.hom.app a).right =
          𝟙 _ ≫ (pushout.inl (F.obj a).hom f ≫ (e.hom.app a).right)
        exact (Category.id_comp _).symm)
      (by exact (Under.w (e.hom.app a)).trans (Category.id_comp _).symm)

/-- Compare a diagram after pushing its root through an intermediate root. -/
def afterPush {h : R ⟶ P} (p : RootComparison F H h) (e : f ≫ g = h) :
    RootComparison (F ⋙ Under.pushout f) H g :=
  ofPushoutIso (((F.associator _ _) ≪≫
    Functor.isoWhiskerLeft F ((Under.pushoutComp f g).symm ≪≫
      UnderPushoutCoherence.pushoutCongr e)) ≪≫ p.iso)

@[reassoc]
theorem inl_afterPush {h : R ⟶ P} (p : RootComparison F H h) (e : f ≫ g = h) (a : J) :
    pushout.inl (F.obj a).hom f ≫ (p.afterPush e).app a = p.app a := by
  change pushout.inl (F.obj a).hom f ≫
      (pushout.inl ((F ⋙ Under.pushout f).obj a).hom g ≫ _) = _
  simp only [Iso.trans_hom, NatTrans.comp_app, Under.comp_right,
    Functor.associator_hom_app, Category.id_comp,
    Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Iso.symm_hom, Category.assoc]
  change pushout.inl (F.obj a).hom f ≫
      pushout.inl (pushout.inr (F.obj a).hom f) g ≫
      ((Under.pushoutComp f g).inv.app (F.obj a)).right ≫
      ((UnderPushoutCoherence.pushoutCongr e).hom.app (F.obj a)).right ≫
      (p.iso.hom.app a).right = _
  calc
    _ = pushout.inl (F.obj a).hom (f ≫ g) ≫ ((Under.pushoutComp f g).hom.app (F.obj a)).right ≫
          ((Under.pushoutComp f g).inv.app (F.obj a)).right ≫
          ((UnderPushoutCoherence.pushoutCongr e).hom.app (F.obj a)).right ≫
          (p.iso.hom.app a).right :=
      by
        simpa only [Category.assoc] using
          (congrArg (fun x ↦ x ≫ ((Under.pushoutComp f g).inv.app (F.obj a)).right ≫
            ((UnderPushoutCoherence.pushoutCongr e).hom.app (F.obj a)).right ≫
            (p.iso.hom.app a).right) (UnderPushoutCoherence.inl_pushoutComp f g (F.obj a))).symm
    _ = _ := by
      let j := (Under.pushoutComp f g).app (F.obj a)
      have id := Under.hom_right_inv_right_assoc j
        (((UnderPushoutCoherence.pushoutCongr e).hom.app (F.obj a)).right ≫ (p.iso.hom.app a).right)
      erw [id, ← Category.assoc, UnderPushoutCoherence.inl_pushoutCongr, inl_iso]


/-- At fixed target root a map out of a root pushout is determined by its original-object leg. -/
theorem push_hom_ext {U : Under R} {V : Under Q}
    {k l : (Under.pushout f).obj U ⟶ V}
    (e : pushout.inl U.hom f ≫ k.right = pushout.inl U.hom f ≫ l.right) : k = l := by
  apply Under.UnderMorphism.ext
  exact pushout.hom_ext e ((Under.w k).trans (Under.w l).symm)

/-- Compare the pushouts of two stages to a common root. -/
def toCommonRoot {k : R ⟶ P} (e : f ≫ g = k) :
    F ⋙ Under.pushout k ≅ G ⋙ Under.pushout g :=
  Functor.isoWhiskerLeft F (UnderPushoutCoherence.pushoutCongr e.symm) ≪≫
    (p.comp (push G g)).iso

@[reassoc]
theorem inl_toCommonRoot {k : R ⟶ P} (e : f ≫ g = k) (a : J) :
    pushout.inl (F.obj a).hom k ≫ ((p.toCommonRoot e).hom.app a).right =
      p.app a ≫ pushout.inl (G.obj a).hom g := by
  change pushout.inl (F.obj a).hom k ≫
    (((UnderPushoutCoherence.pushoutCongr e.symm).hom.app (F.obj a)).right ≫
      ((p.comp (push G g)).iso.hom.app a).right) = _
  erw [← Category.assoc, UnderPushoutCoherence.inl_pushoutCongr, inl_iso]
  change p.app a ≫ ((Under.mapPushoutAdj g).unit.app (G.obj a)).right = _
  rw [Under.mapPushoutAdj_unit_app]
  rfl

section Colimit

variable [HasColimit F] [HasColimit G]

def colimitIso : (Under.pushout f).obj (colimit F) ≅ colimit G :=
  preservesColimitIso (Under.pushout f) F ≪≫ HasColimit.isoOfNatIso p.iso

def colimitMap : (colimit F).right ⟶ (colimit G).right :=
  pushout.inl (colimit F).hom f ≫ p.colimitIso.hom.right

@[reassoc (attr := simp)]
theorem root_colimitMap : (colimit F).hom ≫ p.colimitMap = f ≫ (colimit G).hom := by
  unfold colimitMap
  erw [pushout.condition_assoc]
  exact congrArg (f ≫ ·) (Under.w p.colimitIso.hom)

@[reassoc (attr := simp)]
theorem ι_colimitMap (a : J) :
    (colimit.ι F a).right ≫ p.colimitMap = p.app a ≫ (colimit.ι G a).right := by
  have e : (Under.pushout f).map (colimit.ι F a) ≫ (preservesColimitIso (Under.pushout f) F).hom =
      colimit.ι (F ⋙ Under.pushout f) a := by
    rw [← ι_preservesColimitIso_inv, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  change (colimit.ι F a).right ≫ pushout.inl _ _ ≫
    ((preservesColimitIso (Under.pushout f) F).hom.right ≫ (HasColimit.isoOfNatIso p.iso).hom.right) = _
  have hp : (colimit.ι F a).right ≫ pushout.inl (colimit F).hom f =
      pushout.inl (F.obj a).hom f ≫ ((Under.pushout f).map (colimit.ι F a)).right := by
    exact (pushout_inl_map f (colimit.ι F a)).symm
  rw [← Category.assoc, hp, Category.assoc, ← Category.assoc _ _
    (HasColimit.isoOfNatIso p.iso).hom.right]
  change pushout.inl _ _ ≫ (((Under.pushout f).map (colimit.ι F a) ≫
    (preservesColimitIso (Under.pushout f) F).hom) ≫ (HasColimit.isoOfNatIso p.iso).hom).right = _
  rw [e, HasColimit.ι_isoOfNatIso_hom, Under.comp_right, p.inl_iso_assoc]

theorem colimit_isPushout : IsPushout (colimit F).hom f p.colimitMap (colimit G).hom :=
  (IsPushout.of_hasPushout (colimit F).hom f).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ((Under.forget Q).mapIso p.colimitIso) (by simp) (by simp) (by simp [colimitMap])
    ((Under.w p.colimitIso.hom).trans (Category.id_comp _).symm)

omit [HasPushouts C] in
/-- The root and the original colimit injections jointly determine a map from a
colimit computed under the root, including for the empty diagram. -/
theorem colimit_right_hom_ext {Y : C} {l r : (colimit F).right ⟶ Y}
    (hr : (colimit F).hom ≫ l = (colimit F).hom ≫ r)
    (h : ∀ a, (colimit.ι F a).right ≫ l = (colimit.ι F a).right ≫ r) : l = r := by
  let l' : colimit F ⟶ Under.mk ((colimit F).hom ≫ l) := Under.homMk l rfl
  let r' : colimit F ⟶ Under.mk ((colimit F).hom ≫ l) := Under.homMk r hr.symm
  have eq : l' = r' := colimit.hom_ext (fun a ↦ Under.UnderMorphism.ext (h a))
  exact congrArg Under.Hom.right eq

theorem colimitMap_comp [HasColimit H] :
    p.colimitMap ≫ q.colimitMap = (p.comp q).colimitMap := by
  apply colimit_right_hom_ext
  · simp
  · intro a
    simp only [ι_colimitMap_assoc, ι_colimitMap]
    exact (Category.assoc _ _ _).symm

theorem colimitMap_congr {f' : R ⟶ Q} (q : RootComparison F G f') (eq : f = f')
    (ha : ∀ a, p.app a = q.app a) : p.colimitMap = q.colimitMap := by
  apply colimit_right_hom_ext
  · simp [eq]
  · intro a
    simp [ha]

end Colimit

end RootComparison

section Stages

variable [HasColimitsOfSize.{w,w} C] [HasPushouts C]
  {A : Type w} [PartialOrder A] [WellFoundedLT A] {S : MorphismProperty C}
  {X : C} (T : CellTree S X A) {B E : Set A}

private abbrev inStage (B : Set A) [Fact (IsLowerSet B)] (a : B) : Set.Iio a.val ⥤ B :=
  (show Monotone (fun b : Set.Iio a.val ↦
    (⟨b.val, (Fact.out : IsLowerSet B) b.property.le a.property⟩ : B)) from
      fun _ _ h ↦ h).functor

private abbrev predecessors [Fact (IsLowerSet B)] (F : B ⥤ Under R) (a : B) :=
  inStage B a ⋙ F

private def latch [Fact (IsLowerSet B)] (F : B ⥤ Under R) (a : B) :
    colimit (predecessors F a) ⟶ F.obj a :=
  colimit.desc (predecessors F a) (Cocone.mk (F.obj a) {
    app := fun (b : Set.Iio a.val) ↦ F.map (homOfLE b.property.le)
    naturality := fun {b c} k ↦ by
      change F.map ((inStage B a).map k) ≫ F.map (homOfLE c.property.le) =
        F.map (homOfLE b.property.le) ≫ 𝟙 _
      rw [Category.comp_id, ← F.map_comp]
      rfl })

omit [HasPushouts C] [WellFoundedLT A] in
@[reassoc (attr := simp)]
private theorem ι_latch [Fact (IsLowerSet B)] (F : B ⥤ Under R) (a : B) (b : Set.Iio a.val) :
    colimit.ι (predecessors F a) b ≫ latch F a = F.map (homOfLE b.property.le) :=
  colimit.ι_desc _ _

omit [WellFoundedLT A] in
private theorem latch_naturality [Fact (IsLowerSet B)] {F : B ⥤ Under R} {G : B ⥤ Under Q}
    (p : RootComparison F G f) (a : B) :
    (latch F a).right ≫ p.app a = (p.whisker (inStage B a)).colimitMap ≫ (latch G a).right := by
  apply RootComparison.colimit_right_hom_ext
  · rw [← Category.assoc, Under.w, p.root_app,
      (p.whisker (inStage B a)).root_colimitMap_assoc, Under.w]
  · intro b
    have hF := congrArg Under.Hom.right (ι_latch F a b)
    have hG := congrArg Under.Hom.right (ι_latch G a b)
    simp only [Under.comp_right] at hF hG
    rw [← Category.assoc, hF, RootComparison.ι_colimitMap_assoc]
    exact (p.naturality _).trans (congrArg ((p.whisker (inStage B a)).app b ≫ ·) hG.symm)

/-- The two maps of a cell at a vertex in a lower stage, using its literal predecessors. -/
private structure CellAt (a : A) {L V : Under R} (l : L ⟶ V) where
  attach : T.cellSource a ⟶ (L).right
  cellMap : T.cellTarget a ⟶ V.right
  isPushout : IsPushout (T.cell a) attach cellMap l.right

private abbrev StageCell [Fact (IsLowerSet B)] (F : B ⥤ Under R) (a : B) :=
  CellAt T a.val (latch F a)

namespace CellAt

variable {T} [Fact (IsLowerSet B)] {F : B ⥤ Under R} {G : B ⥤ Under Q} {H : B ⥤ Under P}
  {a : B}

/-- Change the root of a cell along the comparisons of its vertex and latching object. -/
private def push (d : StageCell T F a) (p : RootComparison F G f) : StageCell T G a := by
  let q := p.whisker (inStage B a)
  refine ⟨d.attach ≫ q.colimitMap, d.cellMap ≫ p.app a, ?_⟩
  have sq : IsPushout (latch F a).right q.colimitMap (p.app a) (latch G a).right :=
    IsPushout.of_left (by rw [Under.w (latch F a), Under.w (latch G a)]; exact p.isPushout a)
      (latch_naturality p a) q.colimit_isPushout
  exact d.isPushout.paste_vert sq

omit [HasPushouts C] in
private theorem ext_maps {d e : StageCell T F a} (ha : d.attach = e.attach)
    (hc : d.cellMap = e.cellMap) : d = e := by
  cases d
  cases e
  cases ha
  cases hc
  rfl

private theorem push_comp (d : StageCell T F a) (p : RootComparison F G f)
    (q : RootComparison G H g) :
    (d.push p).push q = d.push (p.comp q) := by
  apply ext_maps
  · change (_ ≫ _) ≫ _ = _ ≫ _
    rw [Category.assoc, RootComparison.colimitMap_comp]
    rfl
  · exact Category.assoc _ _ _

private theorem push_congr (d : StageCell T F a) {f' : R ⟶ Q}
    (p : RootComparison F G f) (q : RootComparison F G f') (eq : f = f')
    (ha : ∀ a, p.app a = q.app a) : d.push p = d.push q := by
  apply ext_maps
  · exact congrArg (d.attach ≫ ·) ((p.whisker _).colimitMap_congr (q.whisker _) eq
      (fun b ↦ ha ((inStage B a).obj b)))
  · exact congrArg (d.cellMap ≫ ·) (ha a)

end CellAt

private def originalCell [Fact (IsLowerSet B)] (a : B) :
    StageCell T (restrict T.diagram B) a :=
  ⟨T.attach a.val, T.cellMap a.val, T.isPushout a.val⟩

/-- An initial portion of the original tree, together with its map to that tree. -/
private structure Stage [Fact (IsLowerSet B)] (r : R ⟶ X) where
  diagram : B ⥤ Under R
  cell (a : B) : StageCell T diagram a
  original : RootComparison diagram (restrict T.diagram B) r
  original_cell (a : B) : (cell a).push original = originalCell T a

namespace Stage

variable {T} [Fact (IsLowerSet B)] [Fact (IsLowerSet E)]
  {r : R ⟶ X} {s : Q ⟶ X} {t : P ⟶ X}
  (D : Stage (B := B) T r) (E' : Stage (B := E) T s)

private structure Transition (i : B ⊆ E) (f : R ⟶ Q) where
  comparison : RootComparison D.diagram (lowerStageInclusion i ⋙ E'.diagram) f
  cell (a : B) : (D.cell a).push comparison = E'.cell ⟨a, i a.property⟩
  original (a : B) : comparison.app a ≫ E'.original.app ⟨a, i a.property⟩ = D.original.app a

private def move (D : Stage (B := B) T r) (e : f ≫ s = r) : Stage (B := B) T s where
  diagram := D.diagram ⋙ Under.pushout f
  cell a := (D.cell a).push (RootComparison.push D.diagram f)
  original := D.original.afterPush e
  original_cell a := by
    rw [CellAt.push_comp]
    refine (CellAt.push_congr _ _ _ e (fun b ↦ ?_)).trans (D.original_cell a)
    change ((Under.mapPushoutAdj f).unit.app (D.diagram.obj b)).right ≫ _ = _
    rw [Under.mapPushoutAdj_unit_app]
    exact D.original.inl_afterPush e b

private def moveTransition (D : Stage (B := B) T r) (e : f ≫ s = r) :
    D.Transition (D.move e) Set.Subset.rfl f where
  comparison := RootComparison.push D.diagram f
  cell _ := rfl
  original a := by
    change ((Under.mapPushoutAdj f).unit.app (D.diagram.obj a)).right ≫ _ = _
    rw [Under.mapPushoutAdj_unit_app]
    exact D.original.inl_afterPush e a

variable {B' : Set A} [Fact (IsLowerSet B')]

private def Transition.comp {D : Stage (B := B) T r} {E' : Stage (B := E) T s}
    {H : Stage (B := B') T t} {i : B ⊆ E} {j : E ⊆ B'}
    (p : Transition D E' i f) (q : Transition E' H j g) :
    Transition D H (i.trans j) (f ≫ g) where
  comparison := p.comparison.comp (q.comparison.whisker (lowerStageInclusion i))
  cell a := by
    rw [← CellAt.push_comp, p.cell]
    exact q.cell ⟨a, i a.property⟩
  original a := by
    change (p.comparison.app a ≫ q.comparison.app ⟨a, i a.property⟩) ≫ _ = _
    rw [Category.assoc, q.original, p.original]

private def Transition.congr {D : Stage (B := B) T r} {E' : Stage (B := E) T s}
    {i : B ⊆ E} {f' : R ⟶ Q} (p : Transition D E' i f) (h : f = f') :
    Transition D E' i f' where
  comparison := p.comparison.congr h
  cell a := (CellAt.push_congr _ _ _ h.symm (p.comparison.congr_app h)).trans (p.cell a)
  original a := (congrArg (· ≫ E'.original.app _) (p.comparison.congr_app h a)).trans (p.original a)

section Glue

variable {I : Type w} [LinearOrder I] [WellFoundedLT I]
  {sets : I → Set A} [∀ i, Fact (IsLowerSet (sets i))] {s : Q ⟶ X}

private structure GlueInput (sets : I → Set A) [∀ i, Fact (IsLowerSet (sets i))]
    (B : Set A) (s : Q ⟶ X) where
  mono : Monotone sets
  inc : ∀ i, sets i ⊆ B
  cover : ∀ b : B, ∃ i, b.val ∈ sets i
  roots : I → C
  legs : ∀ i, roots i ⟶ X
  stage : ∀ i, Stage (B := sets i) T (legs i)
  rootMap : ∀ {i j}, i ≤ j → (roots i ⟶ roots j)
  transition : ∀ {i j} (h : i ≤ j), (stage i).Transition (stage j) (mono h) (rootMap h)
  comp : ∀ {i j k} (h : i ≤ j) (h' : j ≤ k) (b : sets i),
    (transition h).comparison.app b ≫ (transition h').comparison.app ⟨b, mono h b.property⟩ =
      (transition (h.trans h')).comparison.app b
  toRoot : ∀ i, roots i ⟶ Q
  leg_eq i : toRoot i ≫ s = legs i
  compat : ∀ {i j} (h : i ≤ j), rootMap h ≫ toRoot j = toRoot i

namespace GlueInput

private abbrev inside (i : I) : Set B := Subtype.val ⁻¹' sets i

private abbrev insideFunctor (i : I) : inside (B := B) (sets := sets) i ⥤ sets i :=
  (show Monotone (fun a : inside (B := B) (sets := sets) i ↦ (⟨a.val.val, a.property⟩ : sets i))
    from fun _ _ h ↦ h).functor

/-- The lower stages carry the literal order inherited from the original vertices. -/
private def inheritedOrder (d : GlueInput (T := T) sets B s) :
    LowerStageOrderRefinement (inside (B := B) (sets := sets)) where
  monotone _ _ h _ hb := d.mono h hb
  isLower i _ _ h hb := (Fact.out : IsLowerSet (sets i)) h hb
  cover := d.cover
  order _ := inferInstance
  refines h := h
  compatible _ _ _ := Iff.rfl

private def assembly (d : GlueInput (T := T) sets B s) :
    LowerStageDiagram (inside (B := B) (sets := sets)) (Under Q) where
  monotone := d.inheritedOrder.monotone
  isLower := d.inheritedOrder.isLower
  cover := d.inheritedOrder.cover
  diagram i := insideFunctor i ⋙ (d.stage i).diagram ⋙ Under.pushout (d.toRoot i)
  transition := fun {i j} h ↦ Functor.isoWhiskerLeft (insideFunctor i)
    ((d.transition h).comparison.toCommonRoot (d.compat h))
  transition_comp := fun {i j k} h h' a ↦ by
    let b : sets i := ⟨a.val.val, a.property⟩
    let b' : sets j := ⟨b, d.mono h b.property⟩
    let e := (d.transition h).comparison.toCommonRoot (d.compat h)
    let e' := (d.transition h').comparison.toCommonRoot (d.compat h')
    let e'' := (d.transition (h.trans h')).comparison.toCommonRoot (d.compat (h.trans h'))
    change e.hom.app b ≫ e'.hom.app b' = e''.hom.app b
    apply RootComparison.push_hom_ext
    change pushout.inl _ _ ≫ (e.hom.app b).right ≫ (e'.hom.app b').right =
      pushout.inl _ _ ≫ (e''.hom.app b).right
    erw [(d.transition h).comparison.inl_toCommonRoot_assoc (d.compat h) b]
    have h'leg := (d.transition h').comparison.inl_toCommonRoot (d.compat h') b'
    have hleg := (d.transition (h.trans h')).comparison.inl_toCommonRoot (d.compat (h.trans h')) b
    refine (congrArg ((d.transition h).comparison.app b ≫ ·) h'leg).trans ?_
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ pushout.inl _ _) (d.comp h h' b)).trans hleg.symm)


private def assemblyIso (d : GlueInput (T := T) sets B s) (i : I) :
    (d.stage i).diagram ⋙ Under.pushout (d.toRoot i) ≅ lowerStageInclusion (d.inc i) ⋙ d.assembly.assemble :=
  NatIso.ofComponents
    (fun a ↦ ((d.assembly.restrictIso i).app (⟨⟨a, d.inc i a.property⟩, a.property⟩ :
      inside (B := B) (sets := sets) i)).symm)
    (fun {a b} h ↦ (d.assembly.restrictIso i).inv.naturality
      (homOfLE (leOfHom h) : (⟨⟨a, d.inc i a.property⟩, a.property⟩ :
      inside (B := B) (sets := sets) i) ⟶ ⟨⟨b, d.inc i b.property⟩, b.property⟩))

private def comparison (d : GlueInput (T := T) sets B s) (i : I) :
    RootComparison (d.stage i).diagram (lowerStageInclusion (d.inc i) ⋙ d.assembly.assemble) (d.toRoot i) :=
  RootComparison.ofPushoutIso (d.assemblyIso i)

omit [Fact (IsLowerSet B)] in
private theorem comparison_comp (d : GlueInput (T := T) sets B s) {i j} (h : i ≤ j) (a : sets i) :
    (d.transition h).comparison.app a ≫ (d.comparison j).app ⟨a, d.mono h a.property⟩ = (d.comparison i).app a := by
  let b : inside (B := B) (sets := sets) i := ⟨⟨a, d.inc i a.property⟩, a.property⟩
  let b' : inside (B := B) (sets := sets) j := ⟨b.val, d.mono h b.property⟩
  have e := d.assembly.restrictIso_hom_app_transition h b
  have n : (d.assembly.transition h).hom.app b ≫ (d.assembly.restrictIso j).inv.app b' =
      (d.assembly.restrictIso i).inv.app b := by
    apply (cancel_epi ((d.assembly.restrictIso i).hom.app b)).mp
    rw [← Category.assoc, e]
    exact ((d.assembly.restrictIso j).app b').hom_inv_id.trans
      (((d.assembly.restrictIso i).app b).hom_inv_id).symm
  have en := congrArg Under.Hom.right n
  change (d.transition h).comparison.app a ≫
        (pushout.inl ((d.stage j).diagram.obj ⟨a, d.mono h a.property⟩).hom (d.toRoot j) ≫
          ((d.assembly.restrictIso j).inv.app b').right) =
    pushout.inl ((d.stage i).diagram.obj a).hom (d.toRoot i) ≫ ((d.assembly.restrictIso i).inv.app b).right
  erw [← (d.transition h).comparison.inl_toCommonRoot_assoc (d.compat h), ← Under.comp_right, en]

private def original (d : GlueInput (T := T) sets B s) : RootComparison d.assembly.assemble (restrict T.diagram B) s where
  hom :=
    { app := fun a ↦ ((d.stage (d.assembly.first a)).original.afterPush (d.leg_eq (d.assembly.first a))).hom.app
        (⟨a.val, d.assembly.mem_first a⟩ : sets (d.assembly.first a))
      naturality := fun {a b} k ↦ by
        apply Under.UnderMorphism.ext
        let i := d.assembly.first a
        let j := d.assembly.first b
        let h := d.assembly.first_mono (leOfHom k)
        let a' : sets i := ⟨a.val, d.assembly.mem_first a⟩
        let a'' : sets j := ⟨a.val, d.assembly.monotone h a'.property⟩
        let b' : sets j := ⟨b.val, d.assembly.mem_first b⟩
        let t := (d.transition h).comparison.toCommonRoot (d.compat h)
        let L₁ := (d.stage i).original.afterPush (d.leg_eq i)
        let L₂ := (d.stage j).original.afterPush (d.leg_eq j)
        rw [← homOfLE_leOfHom k, d.assembly.assemble_map, Under.comp_right, Under.comp_right, Category.assoc]
        change (t.hom.app a').right ≫
            ((Under.pushout (d.toRoot j)).map ((d.stage j).diagram.map (homOfLE (leOfHom k) : a'' ⟶ b'))).right ≫
              L₂.app b' = L₁.app a' ≫ (T.diagram.map (homOfLE (leOfHom k))).right
        erw [L₂.naturality (homOfLE (leOfHom k) : a'' ⟶ b'), ← Category.assoc]
        congr 1
        change (t.hom.app a' ≫ L₂.hom.app a'').right = (L₁.hom.app a').right
        apply congrArg Under.Hom.right
        apply RootComparison.push_hom_ext
        change pushout.inl _ _ ≫ _ ≫ L₂.app a'' = pushout.inl _ _ ≫ L₁.app a'
        erw [(d.transition h).comparison.inl_toCommonRoot_assoc (d.compat h),
          (d.stage j).original.inl_afterPush (d.leg_eq j), (d.stage i).original.inl_afterPush (d.leg_eq i), (d.transition h).original] }
  isPushout a := ((d.stage (d.assembly.first a)).original.afterPush (d.leg_eq (d.assembly.first a))).isPushout
    ⟨a.val, d.assembly.mem_first a⟩

omit [Fact (IsLowerSet B)] in
private theorem comparison_original (d : GlueInput (T := T) sets B s) (i : I) (a : sets i) :
    (d.comparison i).app a ≫ (d.original).app ⟨a, d.inc i a.property⟩ = (d.stage i).original.app a := by
  let b : B := ⟨a, d.inc i a.property⟩
  let k := d.assembly.first b
  let h := d.assembly.first_le (i := i) (show b ∈ inside (B := B) (sets := sets) i from a.property)
  let b' : sets k := ⟨a.val, d.assembly.mem_first b⟩
  let e := (d.transition h).comparison.toCommonRoot (d.compat h)
  let target : Under Q := (Under.map s).obj (T.diagram.obj a.val)
  let u : (Under.pushout (d.toRoot i)).obj ((d.stage i).diagram.obj a) ⟶ target :=
    ((d.assembly.restrictIso i).inv.app (⟨b, a.property⟩ : inside (B := B) (sets := sets) i)) ≫ (d.original).hom.app b
  have hu : (e.hom.app b') ≫ u = ((d.stage k).original.afterPush (d.leg_eq k)).hom.app b' := by
    change (d.assembly.restrictIso i).hom.app (⟨b, a.property⟩ : inside (B := B) (sets := sets) i) ≫
      (d.assembly.restrictIso i).inv.app _ ≫ (d.original).hom.app b = (d.original).hom.app b
    simp
  let l := ((d.stage i).original.afterPush (d.leg_eq i)).hom.app a
  have hl : (e.hom.app b') ≫ l = (e.hom.app b') ≫ u := by
    rw [hu]
    apply RootComparison.push_hom_ext
    change pushout.inl _ _ ≫ _ ≫ _ = pushout.inl _ _ ≫ _
    erw [(d.transition h).comparison.inl_toCommonRoot_assoc (d.compat h),
      (d.stage i).original.inl_afterPush (d.leg_eq i), (d.stage k).original.inl_afterPush (d.leg_eq k), (d.transition h).original]
  have he : l = u := (cancel_epi (e.hom.app b')).mp hl
  change (pushout.inl ((d.stage i).diagram.obj a).hom (d.toRoot i) ≫
      ((d.assembly.restrictIso i).inv.app (⟨b, a.property⟩ : inside (B := B) (sets := sets) i)).right) ≫
        (d.original.hom.app b).right = _
  erw [Category.assoc]
  change pushout.inl _ _ ≫ u.right = _
  rw [← he]
  exact (d.stage i).original.inl_afterPush (d.leg_eq i) a

private def glued (d : GlueInput (T := T) sets B s) :
    Σ E' : Stage (B := B) T s, ∀ i, (d.stage i).Transition E' (d.inc i) (d.toRoot i) := by
  let cells (b : B) : StageCell T d.assembly.assemble b :=
    ((d.stage (d.assembly.first b)).cell ⟨b.val, d.assembly.mem_first b⟩).push (d.comparison (d.assembly.first b))
  have allCells (i : I) (a : sets i) :
      ((d.stage i).cell a).push (d.comparison i) = cells ⟨a, d.inc i a.property⟩ := by
    let b : B := ⟨a, d.inc i a.property⟩
    let j := d.assembly.first b
    let h := d.assembly.first_le (i := i) (show b ∈ inside (B := B) (sets := sets) i from a.property)
    let a' : sets j := ⟨a.val, d.assembly.mem_first b⟩
    change ((d.stage i).cell a).push (d.comparison i) = ((d.stage j).cell a').push (d.comparison j)
    rw [← (d.transition h).cell a']
    let p := (d.transition h).comparison
    let q := (d.comparison i).whisker (lowerStageInclusion (d.mono h))
    change (((d.stage j).cell a').push p).push q = _
    rw [CellAt.push_comp]
    exact CellAt.push_congr _ _ _ (d.compat h) (d.comparison_comp h)
  refine ⟨⟨d.assembly.assemble, cells, (d.original), ?_⟩, fun i ↦ ⟨d.comparison i, allCells i, ?_⟩⟩
  · intro b
    let a : sets (d.assembly.first b) := ⟨b.val, d.assembly.mem_first b⟩
    change (((d.stage (d.assembly.first b)).cell a).push (d.comparison (d.assembly.first b))).push
      ((d.original).whisker (lowerStageInclusion (d.inc (d.assembly.first b)))) = originalCell T a
    rw [CellAt.push_comp]
    exact (CellAt.push_congr _ _ _ (d.leg_eq _) (d.comparison_original _)).trans
      ((d.stage (d.assembly.first b)).original_cell a)
  · exact d.comparison_original i


end GlueInput

end Glue

section Successor

open ExtensionVertex

variable {B : Set A} [Fact (IsLowerSet B)] {r : R ⟶ X}
  (D : Stage (B := B) T r) {a : A} (ha : a ∉ B) (below : Set.Iio a ⊆ B)

private def support (B : Set A) (a : A) : LowerSet B :=
  ⟨{b | b.val < a}, fun _ _ h hb ↦ lt_of_le_of_lt h hb⟩

private def supportIso : (support (B := B) (a := a)).carrier ≃o Set.Iio a where
  toFun b := ⟨b.val.val, b.property⟩
  invFun b := ⟨⟨b.val, below b.property⟩, b.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

omit [WellFoundedLT A] in
private theorem afterLower (below : Set.Iio a ⊆ B) : IsLowerSet (insert a B) := by
  intro b c h hc
  rcases Set.mem_insert_iff.mp hc with rfl | hc
  · rcases eq_or_lt_of_le h with rfl | h
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (below h)
  · exact Set.mem_insert_of_mem _ ((Fact.out : IsLowerSet B) h hc)



private abbrev insertOld : B ⊆ insert a B := Set.subset_insert a B

private def insertIso : ExtensionVertex (support (B := B) (a := a)) ≃o (insert a B : Set A) := by
  classical
  let e : ExtensionVertex (support (B := B) (a := a)) → (insert a B : Set A)
    | .old b => ⟨b, insertOld b.property⟩
    | .new => ⟨a, Set.mem_insert _ _⟩
  refine OrderIso.ofBijective e ⟨?_, ?_⟩ (fun u v ↦ ?_)
  · intro u v h
    cases u <;> cases v
    · exact congrArg ExtensionVertex.old (Subtype.ext (congrArg (fun z : (insert a B : Set A) ↦ z.val) h))
    · rename_i b
      have he : b.val = a := congrArg Subtype.val h
      exact (ha (he ▸ b.property)).elim
    · rename_i b
      have he : a = b.val := congrArg Subtype.val h
      exact (ha (he.symm ▸ b.property)).elim
    · rfl
  · intro b
    rcases Set.mem_insert_iff.mp b.property with h | h
    · exact ⟨.new, Subtype.ext h.symm⟩
    · exact ⟨.old ⟨b, h⟩, rfl⟩
  · cases u <;> cases v
    · exact Iff.rfl
    · rename_i b
      change b.val ≤ a ↔ b.val < a
      exact (lt_iff_le_and_ne.trans (and_iff_left (fun (h : b.val = a) ↦ ha (h ▸ b.property)))).symm
    · rename_i b
      exact iff_of_false (fun h ↦ ha ((Fact.out : IsLowerSet B) h b.property)) id
    · exact iff_of_true le_rfl le_rfl


private abbrev supportCompare (D : Stage (B := B) T r) (below : Set.Iio a ⊆ B) :
    RootComparison (restrict D.diagram (support (B := B) (a := a)).carrier)
      ((supportIso below).equivalence.functor ⋙ restrict T.diagram (Set.Iio a)) r :=
  D.original.whisker ((show Monotone (Subtype.val : (support (B := B) (a := a)).carrier → B)
    from fun _ _ h ↦ h).functor)

private def supportColimitIso (below : Set.Iio a ⊆ B) :
    colimit ((supportIso below).equivalence.functor ⋙ restrict T.diagram (Set.Iio a)) ≅
      colimit (restrict T.diagram (Set.Iio a)) :=
  HasColimit.isoOfEquivalence (supportIso below).equivalence (Iso.refl _)

private def supportMap (D : Stage (B := B) T r) (below : Set.Iio a ⊆ B) :
    (colimit (restrict D.diagram (support (B := B) (a := a)).carrier)).right ⟶
      (colimit (restrict T.diagram (Set.Iio a))).right :=
  (supportCompare D below).colimitMap ≫ (supportColimitIso (T := T) below).hom.right

private theorem supportPushout (D : Stage (B := B) T r) (below : Set.Iio a ⊆ B) :
    IsPushout (colimit (restrict D.diagram (support (B := B) (a := a)).carrier)).hom r
      (supportMap D below) (colimit (restrict T.diagram (Set.Iio a))).hom :=
  (supportCompare D below).colimit_isPushout.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ((Under.forget X).mapIso (supportColimitIso (T := T) below))
    (by simp) (by simp) (Category.id_comp _).symm
    ((Under.w (supportColimitIso (T := T) below).hom).trans (Category.id_comp _).symm)

@[reassoc]
private theorem ι_supportMap (D : Stage (B := B) T r) (below : Set.Iio a ⊆ B) (b : (support (B := B) (a := a)).carrier) :
    (colimit.ι (restrict D.diagram (support (B := B) (a := a)).carrier) b).right ≫
      supportMap D below =
    D.original.app b.val ≫ (colimit.ι (restrict T.diagram (Set.Iio a)) (supportIso below b)).right := by
  have e := HasColimit.ι_isoOfEquivalence_hom (supportIso below).equivalence
    (Iso.refl ((supportIso below).equivalence.functor ⋙ restrict T.diagram (Set.Iio a))) b
  unfold supportMap supportColimitIso
  rw [RootComparison.ι_colimitMap_assoc]
  have he : colimit.ι ((supportIso below).equivalence.functor ⋙ restrict T.diagram (Set.Iio a)) b ≫
      (supportColimitIso (T := T) below).hom =
        colimit.ι (restrict T.diagram (Set.Iio a)) (supportIso below b) := by
    change _ = colimit.ι (restrict T.diagram (Set.Iio a)) ((supportIso below).equivalence.functor.obj b)
    simpa only [supportColimitIso, Iso.refl_inv, NatTrans.id_app, Category.id_comp] using e
  exact congrArg (fun k ↦ D.original.app b.val ≫ k.right) he

variable (j : T.cellSource a ⟶
  (colimit (restrict D.diagram (support (B := B) (a := a)).carrier)).right)
  (hj : j ≫ supportMap D below = T.attach a)

private abbrev adjoinDiagram (D : Stage (B := B) T r)
    (j : T.cellSource a ⟶ (colimit (restrict D.diagram (support B a).carrier)).right) :
    ExtensionVertex (support B a) ⥤ Under R :=
  extendDiagram (support (B := B) (a := a)) D.diagram (f := T.cell a) j

private abbrev grownDiagram (D : Stage (B := B) T r) (ha : a ∉ B)
    (j : T.cellSource a ⟶ (colimit (restrict D.diagram (support B a).carrier)).right) :
    (insert a B : Set A) ⥤ Under R :=
  (insertIso ha).symm.monotone.functor ⋙ adjoinDiagram D j

private def newMap (D : Stage (B := B) T r) (below : Set.Iio a ⊆ B)
    (j : T.cellSource a ⟶ (colimit (restrict D.diagram (support B a).carrier)).right)
    (hj : j ≫ supportMap D below = T.attach a) :
    (adjoinDiagram D j).obj (.new) ⟶ (Under.map r).obj (T.diagram.obj a) := by
  let c := supportMap D below
  let l := (latchingMap T.diagram a).right
  have comm : T.cell a ≫ T.cellMap a = j ≫ (c ≫ l) := by
    rw [← Category.assoc, hj, (T.isPushout a).w]
  let p := (IsPushout.of_hasPushout (T.cell a) j).desc (T.cellMap a) (c ≫ l) comm
  refine Under.homMk p ?_
  change (_ ≫ pushout.inr (T.cell a) j) ≫ p = r ≫ (T.diagram.obj a).hom
  rw [Category.assoc, IsPushout.inr_desc, ← Category.assoc, (supportPushout D below).w, Category.assoc,
    Under.w]

private theorem newMap_cell (D : Stage (B := B) T r) (below : Set.Iio a ⊆ B)
    (j : T.cellSource a ⟶ (colimit (restrict D.diagram (support B a).carrier)).right)
    (hj : j ≫ supportMap D below = T.attach a) :
    pushout.inl (T.cell a) j ≫ (newMap D below j hj).right = T.cellMap a :=
  (IsPushout.of_hasPushout (T.cell a) j).inl_desc _ _ _

private theorem newMap_latch (D : Stage (B := B) T r) (below : Set.Iio a ⊆ B)
    (j : T.cellSource a ⟶ (colimit (restrict D.diagram (support B a).carrier)).right)
    (hj : j ≫ supportMap D below = T.attach a) :
    pushout.inr (T.cell a) j ≫ (newMap D below j hj).right =
      supportMap D below ≫ (latchingMap T.diagram a).right :=
  (IsPushout.of_hasPushout (T.cell a) j).inr_desc _ _ _

set_option maxHeartbeats 600000 in
private theorem newMap_isPushout (D : Stage (B := B) T r) (below : Set.Iio a ⊆ B)
    (j : T.cellSource a ⟶ (colimit (restrict D.diagram (support B a).carrier)).right)
    (hj : j ≫ supportMap D below = T.attach a) :
    IsPushout ((adjoinDiagram D j).obj (.new)).hom r (newMap D below j hj).right
      (T.diagram.obj a).hom := by
  have sq : IsPushout (pushout.inr (T.cell a) j) (supportMap D below)
      (newMap D below j hj).right (latchingMap T.diagram a).right := by
    apply IsPushout.of_top ?_ (newMap_latch D below j hj) (IsPushout.of_hasPushout (T.cell a) j)
    rw [hj, newMap_cell]
    exact T.isPushout a
  change IsPushout ((colimit (restrict D.diagram (support B a).carrier)).hom ≫
    pushout.inr (T.cell a) j) r (newMap D below j hj).right (T.diagram.obj a).hom
  rw [← Under.w (latchingMap T.diagram a)]
  exact (supportPushout D below).paste_horiz sq

private def adjoinOriginal (D : Stage (B := B) T r) (ha : a ∉ B) (below : Set.Iio a ⊆ B)
    (j : T.cellSource a ⟶ (colimit (restrict D.diagram (support B a).carrier)).right)
    (hj : j ≫ supportMap D below = T.attach a) :
    RootComparison (adjoinDiagram D j) ((insertIso ha).monotone.functor ⋙
      restrict T.diagram (insert a B)) r where
  hom :=
    { app := fun b ↦ match b with
        | .old b => D.original.hom.app b
        | .new => newMap D below j hj
      naturality := fun {b c} k ↦ by
        cases b <;> cases c
        · exact D.original.hom.naturality (homOfLE (leOfHom k))
        · rename_i b
          have hb : b ∈ (support (B := B) (a := a)).carrier := leOfHom k
          apply Under.UnderMorphism.ext
          change ((colimit.ι (restrict D.diagram (support (B := B) (a := a)).carrier) ⟨b, hb⟩).right ≫
              pushout.inr (T.cell a) j) ≫ (newMap D below j hj).right =
            D.original.app b ≫ (T.diagram.map (homOfLE (show b.val ≤ a from hb.le))).right
          rw [Category.assoc, newMap_latch, ι_supportMap_assoc]
          exact congrArg (D.original.app b ≫ ·) (congrArg Under.Hom.right
            (ι_latchingMap T.diagram a (supportIso below ⟨b, hb⟩)))
        · exact (not_new_le_old _ (leOfHom k)).elim
        · rw [Subsingleton.elim k (𝟙 _)]
          simp }
  isPushout b := match b with
    | .old b => D.original.isPushout b
    | .new => newMap_isPushout D below j hj

private def compareReindex {J K : Type w} [PartialOrder J] [PartialOrder K] {Y : C}
    (F : K ⥤ Under Y) {v v' : J ⥤ K} (h : ∀ b, v.obj b = v'.obj b) :
    v ⋙ F ≅ v' ⋙ F :=
  NatIso.ofComponents (fun b ↦ eqToIso (congrArg F.obj (h b))) (fun {b c} k ↦ by
    change F.map (v.map k) ≫ eqToHom (congrArg F.obj (h c)) =
      eqToHom (congrArg F.obj (h b)) ≫ F.map (v'.map k)
    rw [← eqToHom_map F (h c), ← eqToHom_map F (h b), ← F.map_comp, ← F.map_comp]
    exact congrArg F.map (Subsingleton.elim _ _))

private def grownOriginal (D : Stage (B := B) T r) (ha : a ∉ B) (below : Set.Iio a ⊆ B)
    (j : T.cellSource a ⟶ (colimit (restrict D.diagram (support B a).carrier)).right)
    (hj : j ≫ supportMap D below = T.attach a) :
    RootComparison (grownDiagram D ha j) (restrict T.diagram (insert a B)) r :=
  ((adjoinOriginal D ha below j hj).whisker (insertIso ha).symm.monotone.functor).postIso
    (compareReindex (restrict T.diagram (insert a B))
      (v := (insertIso ha).symm.monotone.functor ⋙ (insertIso ha).monotone.functor)
      (v' := 𝟭 _) ((insertIso ha).apply_symm_apply))


private def oldIso (D : Stage (B := B) T r) (ha : a ∉ B)
    (j : T.cellSource a ⟶ (colimit (restrict D.diagram (support B a).carrier)).right) :
    D.diagram ≅ lowerStageInclusion (insertOld (a := a)) ⋙ grownDiagram D ha j :=
  compareReindex (adjoinDiagram D j)
    (v := (show Monotone (ExtensionVertex.old : B → ExtensionVertex (support B a))
      from fun _ _ h ↦ h).functor)
    (v' := lowerStageInclusion insertOld ⋙ (insertIso ha).symm.monotone.functor)
    (fun b ↦ ((insertIso ha).symm_apply_apply (.old b)).symm)

private theorem old_comp (D : Stage (B := B) T r) (ha : a ∉ B) (below : Set.Iio a ⊆ B)
    (j : T.cellSource a ⟶ (colimit (restrict D.diagram (support B a).carrier)).right)
    (hj : j ≫ supportMap D below = T.attach a) (b : B) :
    ((oldIso D ha j).hom.app b).right ≫
      (grownOriginal D ha below j hj).app ⟨b, insertOld b.property⟩ = D.original.app b := by
  rw [grownOriginal, RootComparison.postIso_app]
  let e := insertIso ha
  have h : e.symm (e (.old b)) = .old b := e.symm_apply_apply _
  change (eqToHom (congrArg (adjoinDiagram D j).obj h.symm)).right ≫
    (((adjoinOriginal D ha below j hj).hom.app (e.symm (e (.old b)))).right ≫
      (eqToHom (congrArg (restrict T.diagram (insert a B)).obj (e.apply_symm_apply _))).right) = _
  have w := (adjoinOriginal D ha below j hj).hom.naturality (eqToHom h.symm)
  simp only [eqToHom_map, Functor.comp_obj, Functor.comp_map] at w
  have wr := congrArg Under.Hom.right w
  simp only [Under.comp_right] at wr
  erw [← Category.assoc, wr, Category.assoc]
  simp only [Under.eqToHom_right, eqToHom_trans, eqToHom_refl, Category.comp_id]
  rfl

private abbrev newest : (insert a B : Set A) := ⟨a, Set.mem_insert _ _⟩

private def newIso (D : Stage (B := B) T r) (ha : a ∉ B)
    (j : T.cellSource a ⟶ (colimit (restrict D.diagram (support B a).carrier)).right) :
    (adjoinDiagram D j).obj .new ≅ (grownDiagram D ha j).obj (newest (B := B) (a := a)) :=
  eqToIso (congrArg (adjoinDiagram D j).obj
    ((insertIso ha).symm_apply_apply (.new : ExtensionVertex (support (B := B) (a := a)))).symm)

private theorem new_comp (D : Stage (B := B) T r) (ha : a ∉ B) (below : Set.Iio a ⊆ B)
    (j : T.cellSource a ⟶ (colimit (restrict D.diagram (support B a).carrier)).right)
    (hj : j ≫ supportMap D below = T.attach a) :
    (newIso D ha j).hom.right ≫ (grownOriginal D ha below j hj).app (newest (B := B) (a := a)) =
      (newMap D below j hj).right := by
  rw [grownOriginal, RootComparison.postIso_app]
  let e := insertIso ha
  have h : e.symm (e .new) = .new := e.symm_apply_apply _
  change (eqToHom (congrArg (adjoinDiagram D j).obj h.symm)).right ≫
    (((adjoinOriginal D ha below j hj).hom.app (e.symm (e .new))).right ≫
      (eqToHom (congrArg (restrict T.diagram (insert a B)).obj (e.apply_symm_apply _))).right) = _
  have w := (adjoinOriginal D ha below j hj).hom.naturality (eqToHom h.symm)
  simp only [eqToHom_map, Functor.comp_obj, Functor.comp_map] at w
  have wr := congrArg Under.Hom.right w
  simp only [Under.comp_right] at wr
  erw [← Category.assoc, wr, Category.assoc]
  simp only [Under.eqToHom_right, eqToHom_trans, eqToHom_refl, Category.comp_id]
  rfl

private def newLatchingIso (D : Stage (B := B) T r) (ha : a ∉ B) (below : Set.Iio a ⊆ B)
    (j : T.cellSource a ⟶ (colimit (restrict D.diagram (support B a).carrier)).right) [Fact (IsLowerSet (insert a B))] :
    colimit (restrict D.diagram (support (B := B) (a := a)).carrier) ≅
      colimit (predecessors (grownDiagram D ha j) (newest (B := B) (a := a))) :=
  HasColimit.isoOfEquivalence (supportIso below).equivalence
    (Functor.isoWhiskerLeft
      ((show Monotone (Subtype.val : (support B a).carrier → B) from fun _ _ h ↦ h).functor)
      (oldIso D ha j)).symm

@[reassoc]
private theorem ι_newLatchingIso (D : Stage (B := B) T r) (ha : a ∉ B) (below : Set.Iio a ⊆ B)
    (j : T.cellSource a ⟶ (colimit (restrict D.diagram (support B a).carrier)).right) [Fact (IsLowerSet (insert a B))]
    (b : (support (B := B) (a := a)).carrier) :
    colimit.ι (restrict D.diagram (support (B := B) (a := a)).carrier) b ≫
      (newLatchingIso D ha below j).hom =
    (oldIso D ha j).hom.app b.val ≫
      colimit.ι (predecessors (grownDiagram D ha j) (newest (B := B) (a := a))) (supportIso below b) :=
  HasColimit.ι_isoOfEquivalence_hom _ _ _

private theorem newLatchingIso_latch (D : Stage (B := B) T r) (ha : a ∉ B) (below : Set.Iio a ⊆ B)
    (j : T.cellSource a ⟶ (colimit (restrict D.diagram (support B a).carrier)).right) [Fact (IsLowerSet (insert a B))] :
    (newLatchingIso D ha below j).hom ≫ latch (grownDiagram D ha j) (newest (B := B) (a := a)) =
      Under.homMk (U := colimit (restrict D.diagram (support B a).carrier))
      (V := (adjoinDiagram D j).obj .new) (pushout.inr (T.cell a) j) rfl ≫ (newIso D ha j).hom := by
  apply colimit.hom_ext
  intro b
  rw [ι_newLatchingIso_assoc, ι_latch, ← Category.assoc]
  let e := insertIso ha
  let k : (.old b.val : ExtensionVertex (support (B := B) (a := a))) ⟶ .new := homOfLE b.property
  have w : (adjoinDiagram D j).map k ≫ (newIso D ha j).hom =
      (oldIso D ha j).hom.app b.val ≫ (grownDiagram D ha j).map
        (homOfLE b.property.le : ⟨b.val.val, insertOld b.val.property⟩ ⟶ newest) := by
    let V := adjoinDiagram D j
    let u : e.symm (e (.old b.val)) ⟶ e.symm (e .new) :=
      e.symm.monotone.functor.map (homOfLE b.property.le : e (.old b.val) ⟶ e .new)
    let e₀ := (e.symm_apply_apply (.old b.val)).symm
    let e₁ := (e.symm_apply_apply (.new : ExtensionVertex (support B a))).symm
    change V.map k ≫ eqToHom (congrArg V.obj e₁) = eqToHom (congrArg V.obj e₀) ≫ V.map u
    rw [← eqToHom_map V e₁, ← eqToHom_map V e₀, ← V.map_comp, ← V.map_comp]
    exact congrArg V.map (Subsingleton.elim _ _)
  exact w.symm

private theorem newLatchingIso_original (D : Stage (B := B) T r) (ha : a ∉ B) (below : Set.Iio a ⊆ B)
    (j : T.cellSource a ⟶ (colimit (restrict D.diagram (support B a).carrier)).right)
    (hj : j ≫ supportMap D below = T.attach a) [Fact (IsLowerSet (insert a B))] :
    (newLatchingIso D ha below j).hom.right ≫
      ((grownOriginal D ha below j hj).whisker (inStage _ (newest (B := B) (a := a)))).colimitMap =
      supportMap D below := by
  apply RootComparison.colimit_right_hom_ext
  · rw [← Category.assoc, Under.w, RootComparison.root_colimitMap, (supportPushout D below).w]
    rfl
  · intro b
    have h := congrArg Under.Hom.right (ι_newLatchingIso D ha below j b)
    simp only [Under.comp_right] at h
    rw [← Category.assoc, h, Category.assoc, RootComparison.ι_colimitMap, ← Category.assoc]
    erw [old_comp D ha below j hj, ι_supportMap]
    rfl

private def adjoin (D : Stage (B := B) T r) (ha : a ∉ B) (below : Set.Iio a ⊆ B)
    (j : T.cellSource a ⟶ (colimit (restrict D.diagram (support B a).carrier)).right)
    (hj : j ≫ supportMap D below = T.attach a) [Fact (IsLowerSet (insert a B))] :
    Σ E' : Stage (B := insert a B) T r, D.Transition E' insertOld (𝟙 R) := by
  classical
  let F := grownDiagram D ha j
  let p := RootComparison.ofIso (oldIso D ha j)
  let n : StageCell T F (newest (B := B) (a := a)) := by
    refine ⟨j ≫ (newLatchingIso D ha below j).hom.right,
      pushout.inl (T.cell a) j ≫ (newIso D ha j).hom.right, ?_⟩
    exact (IsPushout.of_hasPushout (T.cell a) j).of_iso (Iso.refl _) (Iso.refl _)
      ((Under.forget R).mapIso (newLatchingIso D ha below j))
      ((Under.forget R).mapIso (newIso D ha j)) (by simp) (by simp) (by simp)
      (congrArg Under.Hom.right (newLatchingIso_latch D ha below j)).symm
  let c (b : (insert a B : Set A)) : StageCell T F b :=
    if h : b.val = a then Eq.mp (congrArg (StageCell T F) (Subtype.ext h : b = newest).symm) n
    else (D.cell ⟨b.val, (Set.mem_insert_iff.mp b.property).resolve_left h⟩).push p
  have cold (b : B) : c ⟨b, insertOld b.property⟩ = (D.cell b).push p := by
    dsimp only [c]
    rw [dite_eq_right (fun (h : b.val = a) ↦ ha (h ▸ b.property))]
  refine ⟨⟨F, c, grownOriginal D ha below j hj, ?_⟩, ⟨p, fun b ↦ (cold b).symm, ?_⟩⟩
  · intro b
    by_cases h : b.val = a
    · have hb : b = newest := Subtype.ext h
      subst b
      have hc : c newest = n := by
        dsimp only [c]
        rw [dite_eq_left (rfl : (newest (B := B) (a := a)).val = a)]
        rfl
      rw [hc]
      change n.push (grownOriginal D ha below j hj) = originalCell T _
      apply CellAt.ext_maps
      · change (j ≫ _) ≫ _ = _
        rw [Category.assoc, newLatchingIso_original D ha below j hj, hj]
        rfl
      · change (pushout.inl _ _ ≫ _) ≫ _ = _
        rw [Category.assoc, new_comp D ha below j hj, newMap_cell]
        rfl
    · let b' : B := ⟨b.val, (Set.mem_insert_iff.mp b.property).resolve_left h⟩
      change (c ⟨b', insertOld b'.property⟩).push _ = originalCell T b
      rw [cold b']
      change ((D.cell b').push p).push
        ((grownOriginal D ha below j hj).whisker (lowerStageInclusion insertOld)) = originalCell T b'
      rw [CellAt.push_comp]
      exact (CellAt.push_congr _ _ _ (Category.id_comp r) (old_comp D ha below j hj)).trans
        (D.original_cell b')
  · exact old_comp D ha below j hj

end Successor


section Presentation

variable {I : Type w} [PartialOrder I] {F : I ⥤ C}
  {leg : F ⟶ (Functor.const I).obj X}
  (hc : IsColimit (Cocone.mk X leg)) (κ : Cardinal.{w}) [Fact κ.IsRegular] [IsCardinalFiltered I κ]
  {B : Set A} [Fact (IsLowerSet B)] {a : A}

private structure ChosenStage (B : Set A) [Fact (IsLowerSet B)] where
  index : I
  stage : Stage (B := B) T (leg.app index)

private abbrev ChosenStage.Link {E : Set A} [Fact (IsLowerSet E)]
    (D : ChosenStage (leg := leg) (T := T) B) (E' : ChosenStage (leg := leg) (T := T) E)
    (h : B ⊆ E) :=
  Σ' p : D.index ≤ E'.index, D.stage.Transition E'.stage h (F.map (homOfLE p))

private abbrev ChosenStage.Link.app {E : Set A} [Fact (IsLowerSet E)]
    {D : ChosenStage (leg := leg) (T := T) B} {E' : ChosenStage (leg := leg) (T := T) E}
    {h : B ⊆ E} (p : D.Link E' h) (b : B) := p.2.comparison.app b

private def ChosenStage.Link.comp {E Z : Set A} [Fact (IsLowerSet E)] [Fact (IsLowerSet Z)]
    {D : ChosenStage (leg := leg) (T := T) B} {E' : ChosenStage (leg := leg) (T := T) E}
    {Z' : ChosenStage (leg := leg) (T := T) Z}
    {h : B ⊆ E} {h' : E ⊆ Z} (p : D.Link E' h) (q : E'.Link Z' h') :
    D.Link Z' (h.trans h') :=
  ⟨p.1.trans q.1, (p.2.comp q.2).congr ((F.map_comp (homOfLE p.1) (homOfLE q.1)).symm)⟩

private theorem ChosenStage.Link.comp_app {E Z : Set A} [Fact (IsLowerSet E)] [Fact (IsLowerSet Z)]
    {D : ChosenStage (leg := leg) (T := T) B} {E' : ChosenStage (leg := leg) (T := T) E}
    {Z' : ChosenStage (leg := leg) (T := T) Z}
    {h : B ⊆ E} {h' : E ⊆ Z} (p : D.Link E' h) (q : E'.Link Z' h') (b : B) :
    (p.comp q).app b = p.app b ≫ q.app ⟨b, h b.property⟩ := by
  change ((p.2.comp q.2).congr _).comparison.app b = _
  change (((p.2.comp q.2).comparison).congr
    (F.map_comp (homOfLE p.1) (homOfLE q.1)).symm).app b = _
  rw [RootComparison.congr_app]
  rfl

private def ChosenStage.Link.refl (D : ChosenStage (leg := leg) (T := T) B) :
    D.Link D Set.Subset.rfl := by
  refine ⟨le_rfl, Transition.congr ?_ (F.map_id D.index).symm⟩
  refine ⟨RootComparison.refl D.stage.diagram, ?_, ?_⟩
  · intro a
    apply CellAt.ext_maps
    · change (_ ≫ (RootComparison.refl D.stage.diagram |>.whisker (inStage B a)).colimitMap) = _
      have e : (RootComparison.refl D.stage.diagram |>.whisker (inStage B a)).colimitMap = 𝟙 _ := by
        apply RootComparison.colimit_right_hom_ext
        · simp
        · intro b
          rw [RootComparison.ι_colimitMap]
          change 𝟙 _ ≫ _ = _ ≫ 𝟙 _
          simp
      rw [e, Category.comp_id]
    · exact Category.comp_id _
  · exact fun a ↦ Category.id_comp _

private theorem ChosenStage.Link.refl_app (D : ChosenStage (leg := leg) (T := T) B) (b : B) :
    (ChosenStage.Link.refl D).app b = 𝟙 _ := by
  unfold ChosenStage.Link.refl ChosenStage.Link.app
  change ((RootComparison.refl D.stage.diagram).congr _).app b = 𝟙 _
  rw [RootComparison.congr_app]
  rfl

/-- The new attaching map factors through an actual pushout on the tail of the
root presentation. Move the preceding tree to that same root before adjoining the cell. -/
private def advance (D : ChosenStage (leg := leg) (T := T) B)
    (ha : a ∉ B) (below : Set.Iio a ⊆ B) [Fact (IsLowerSet (insert a B))]
    (hs : IsCardinalPresentable (T.cellSource a) κ) :
    Σ E' : ChosenStage (leg := leg) (T := T) (insert a B), D.Link E' insertOld := by
  letI := hs
  let i := D.index
  let d := D.stage
  let L := colimit (restrict d.diagram (support B a).carrier)
  let sq := (supportPushout d below).flip
  let factorization := FilteredCobaseChange.exists_factorization L.hom sq κ hc (T.attach a)
  let k := factorization.choose
  let j₀ := factorization.choose_spec.choose
  have hj₀ := factorization.choose_spec.choose_spec
  have hik : i ≤ k.right := leOfHom k.hom
  let f := F.map (homOfLE hik)
  have eq : f ≫ leg.app k.right = leg.app i := (Cocone.mk X leg).w _
  let d' := d.move eq
  let m := d.moveTransition eq
  let p := m.comparison.whisker ((show Monotone (Subtype.val : (support B a).carrier → B)
    from fun _ _ h ↦ h).functor)
  let po := p.colimit_isPushout.flip
  let j := j₀ ≫ po.isoPushout.inv
  have factor : p.colimitMap ≫ supportMap d' below = supportMap d below := by
    apply RootComparison.colimit_right_hom_ext
    · erw [← Category.assoc, p.root_colimitMap, Category.assoc,
        (supportPushout d' below).w, ← Category.assoc, eq, (supportPushout d below).w]
    · intro b
      erw [RootComparison.ι_colimitMap_assoc, ι_supportMap, ← Category.assoc,
        m.original, ι_supportMap]
      rfl
  have hm : po.isoPushout.inv ≫ supportMap d' below = (FilteredCobaseChange.cocone (c := Cocone.mk X leg) L.hom sq).ι.app k := by
    apply pushout.hom_ext
    · erw [← Category.assoc, po.inl_isoPushout_inv, FilteredCobaseChange.inl_cocone]
      exact (supportPushout d' below).w
    · erw [← Category.assoc, po.inr_isoPushout_inv, FilteredCobaseChange.inr_cocone]
      exact factor
  have hj : j ≫ supportMap d' below = T.attach a := by
    dsimp only [j]
    rw [Category.assoc, hm, hj₀]
  let grown := adjoin d' ha below j hj
  refine ⟨⟨k.right, grown.fst⟩, hik, ?_⟩
  exact (m.comp grown.snd).congr (Category.comp_id f)

section Exhaustion

private abbrev VertexOrder (A : Type w) := WellOrderExtension A

private def before (i : VertexOrder A) : Set A := {a | toWellOrderExtension a < i}
private def through (i : VertexOrder A) : Set A := {a | toWellOrderExtension a ≤ i}

private instance (i : VertexOrder A) : Fact (IsLowerSet (before i)) :=
  ⟨fun _ _ h hb ↦ (toWellOrderExtension_strictMono.monotone h).trans_lt hb⟩

private instance (i : VertexOrder A) : Fact (IsLowerSet (through i)) :=
  ⟨fun _ _ h hb ↦ (toWellOrderExtension_strictMono.monotone h).trans hb⟩

private instance : Fact (IsLowerSet (Set.univ : Set A)) := ⟨fun _ _ _ _ ↦ Set.mem_univ _⟩

private theorem through_mono : Monotone (through (A := A)) :=
  fun _ _ h _ ha ↦ ha.trans h

private theorem through_insert (i : VertexOrder A) :
    through i = insert (toWellOrderExtension.symm i) (before i) := by
  ext b
  change toWellOrderExtension b ≤ i ↔ b ∈ insert (toWellOrderExtension.symm i) (before i)
  rw [Set.mem_insert_iff]
  exact le_iff_eq_or_lt.trans
    (or_congr_left (Equiv.eq_symm_apply toWellOrderExtension).symm)

variable (small : HasCardinalLT A κ) (initialIndex : I)
  (hSource : ∀ a, IsCardinalPresentable (T.cellSource a) κ)

private structure History {J : Type w} [LinearOrder J]
    (sets : J → Set A) [∀ j, Fact (IsLowerSet (sets j))] (mono : Monotone sets) where
  stage (j : J) : ChosenStage (leg := leg) (T := T) (sets j)
  link {i j : J} (h : i ≤ j) : (stage i).Link (stage j) (mono h)
  comp {i j k : J} (h : i ≤ j) (h' : j ≤ k) (a : sets i) :
    (link h).app a ≫ (link h').app ⟨a, mono h a.property⟩ = (link (h.trans h')).app a

/-- Choose an upper bound for the earlier indices and assemble their diagrams over it. -/
private def glueAt {J : Type w} [LinearOrder J] [WellFoundedLT J]
    {sets : J → Set A} [∀ j, Fact (IsLowerSet (sets j))] {mono : Monotone sets}
    (H : History (leg := leg) (T := T) sets mono)
    (hJ : HasCardinalLT J κ) (inc : ∀ j, sets j ⊆ B) (cover : ∀ b : B, ∃ j, b.val ∈ sets j) :
    Σ E' : ChosenStage (leg := leg) (T := T) B,
      { links : ∀ i, (H.stage i).Link E' (inc i) // ∀ {i j} (h : i ≤ j) (a : sets i),
        (H.link h).app a ≫ (links j).app ⟨a, mono h a.property⟩ = (links i).app a } := by
  classical
  let k := if IsEmpty J then initialIndex else IsCardinalFiltered.max (fun j ↦ (H.stage j).index) hJ
  have hk (j : J) : (H.stage j).index ≤ k := by
    have hn : ¬ IsEmpty J := fun h ↦ h.false j
    simpa only [k, ite_eq_right hn] using
      leOfHom (IsCardinalFiltered.toMax (fun j ↦ (H.stage j).index) hJ j)
  let p (j : J) := F.map (homOfLE (hk j))
  have eq (j : J) : p j ≫ leg.app k = leg.app (H.stage j).index := (Cocone.mk X leg).w _
  have compat {i j : J} (h : i ≤ j) :
      F.map (homOfLE (H.link h).1) ≫ p j = p i :=
    (F.map_comp _ _).symm
  let input : GlueInput (T := T) sets B (leg.app k) :=
    ⟨mono, inc, cover, fun j ↦ F.obj (H.stage j).index, fun j ↦ leg.app (H.stage j).index,
      fun j ↦ (H.stage j).stage, (fun h ↦ F.map (homOfLE (H.link h).1)),
      (fun h ↦ (H.link h).2), @H.comp, p, eq, @compat⟩
  let E' := input.glued
  refine ⟨⟨k, E'.fst⟩, ⟨fun j ↦ ⟨hk j, ?_⟩, ?_⟩⟩
  · exact E'.snd j
  · exact input.comparison_comp

private abbrev PrefixHistory (i : VertexOrder A) :=
  History (leg := leg) (T := T) (fun j : Set.Iio i ↦ through j.val)
    (fun _ _ h ↦ through_mono h)

private structure Next (i : VertexOrder A) (H : PrefixHistory (T := T) (leg := leg) i) where
  stage : ChosenStage (leg := leg) (T := T) (through i)
  link (j : Set.Iio i) : (H.stage j).Link stage (through_mono j.property.le)
  comp {j k : Set.Iio i} (h : j ≤ k) (a : through j.val) :
    (H.link h).app a ≫ (link k).app ⟨a, through_mono h a.property⟩ = (link j).app a

private def Next.ofSet {i : VertexOrder A} {H : PrefixHistory (T := T) (leg := leg) i}
    {B' : Set A} [Fact (IsLowerSet B')] (eq : B' = through i)
    (D : ChosenStage (T := T) (leg := leg) B') (inc : ∀ j : Set.Iio i, through j.val ⊆ B')
    (links : ∀ j : Set.Iio i, (H.stage j).Link D (inc j))
    (coh : ∀ {j k : Set.Iio i} (h : j ≤ k) (b : through j.val),
      (H.link h).app b ≫ (links k).app ⟨b, through_mono h b.property⟩ = (links j).app b) :
    Next i H := by
  subst B'
  exact ⟨D, links, @coh⟩

private def next (hc : IsColimit (Cocone.mk X leg)) (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalFiltered I κ] (small : HasCardinalLT A κ) (initialIndex : I)
    (hSource : ∀ a, IsCardinalPresentable (T.cellSource a) κ) (i : VertexOrder A) (H : PrefixHistory (T := T) (leg := leg) i) : Next i H := by
  have hj : HasCardinalLT (Set.Iio i) κ :=
    small.of_injective (f := fun j ↦ toWellOrderExtension.symm j.val)
      (fun _ _ h ↦ Subtype.ext (toWellOrderExtension.symm.injective h))
  let G := glueAt κ initialIndex H hj (B := before i)
    (fun j b hb ↦ show toWellOrderExtension b < i from
      (show toWellOrderExtension b ≤ j.val from hb).trans_lt j.property)
    (fun b ↦ ⟨⟨toWellOrderExtension b.val, b.property⟩, by exact le_refl (toWellOrderExtension b.val)⟩)
  let a := toWellOrderExtension.symm i
  have hai : toWellOrderExtension (a : A) = i := toWellOrderExtension.apply_symm_apply _
  have ha : a ∉ before i := fun h ↦ (lt_irrefl i) (hai ▸ h)
  have below : Set.Iio a ⊆ before i := fun b hb ↦ (toWellOrderExtension_strictMono hb).trans_le hai.le
  letI : Fact (IsLowerSet (insert a (before i))) := ⟨afterLower below⟩
  let D := advance hc κ G.fst ha below (hSource a)
  have hs : through i = insert a (before i) := through_insert i
  -- The bundled insert agrees with the literal through-stage subset.
  let linked (j : Set.Iio i) := (G.snd.val j).comp D.snd
  have coh {j k : Set.Iio i} (h : j ≤ k) (b : through j.val) :
      (H.link h).app b ≫ (linked k).app ⟨b, through_mono h b.property⟩ = (linked j).app b := by
    rw [ChosenStage.Link.comp_app, ChosenStage.Link.comp_app, ← Category.assoc,
      G.snd.property h b]
  exact Next.ofSet hs.symm D.fst (fun j ↦
    (show through j.val ⊆ before i from fun b hb ↦
      (show toWellOrderExtension b ≤ j.val from hb).trans_lt j.property).trans insertOld)
    linked @coh

/-- Each recursive value records its own lift and its incoming maps, bundled with their
sources so the well-founded recursion can be defined without assuming compatibility. -/
private structure Entry (i : VertexOrder A) where
  stage : ChosenStage (leg := leg) (T := T) (through i)
  incoming (j : Set.Iio i) : Σ D : ChosenStage (leg := leg) (T := T) (through j.val),
    D.Link stage (through_mono j.property.le)

-- Compatibility of a recursive history with its already computed entries is recorded
-- at the map level. Consequently its links may be reused at every subsequent limit.
private def Valid {i : VertexOrder A}
    (past : ∀ j : Set.Iio i, Option (Entry (T := T) (leg := leg) j.val)) : Prop :=
  ∃ H : PrefixHistory (T := T) (leg := leg) i,
    ∃ E : ∀ j : Set.Iio i, Entry (T := T) (leg := leg) j.val,
      (∀ j, past j = some (E j)) ∧
      (∀ j, (E j).stage = H.stage j) ∧
      ∀ (j k : Set.Iio i) (h : j < k),
        ∃ _p : ((E k).incoming ⟨j, h⟩).1 = H.stage j,
          ∀ a : through j.val, HEq (((E k).incoming ⟨j, h⟩).2.app a) ((H.link h.le).app a)

private def pack {i : VertexOrder A} {H : PrefixHistory (T := T) (leg := leg) i}
    (D : Next i H) : Entry (T := T) (leg := leg) i :=
  ⟨D.stage, fun j ↦ ⟨H.stage j, D.link j⟩⟩

private def iterationStep (hc : IsColimit (Cocone.mk X leg)) (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalFiltered I κ] (small : HasCardinalLT A κ) (initialIndex : I)
    (hSource : ∀ a, IsCardinalPresentable (T.cellSource a) κ) (i : VertexOrder A)
    (past : ∀ j, j < i → Option (Entry (T := T) (leg := leg) j)) :
    Option (Entry (T := T) (leg := leg) i) := by
  classical
  exact if h : Valid (fun j : Set.Iio i ↦ past j.val j.property) then
    some (pack (next hc κ small initialIndex hSource i h.choose))
  else none

private def iterate (hc : IsColimit (Cocone.mk X leg)) (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalFiltered I κ] (small : HasCardinalLT A κ) (initialIndex : I)
    (hSource : ∀ a, IsCardinalPresentable (T.cellSource a) κ) (i : VertexOrder A) : Option (Entry (T := T) (leg := leg) i) :=
  wellFounded_lt.fix (iterationStep hc κ small initialIndex hSource) i

private theorem iterate_eq (i : VertexOrder A) :
    iterate hc κ small initialIndex hSource i = iterationStep hc κ small initialIndex hSource i (fun j _ ↦ iterate hc κ small initialIndex hSource j) :=
  WellFounded.fix_eq _ _ _

private def Entry.incomingFrom {i : VertexOrder A} (E : Entry (T := T) (leg := leg) i)
    (j : Set.Iio i) {D : ChosenStage (T := T) (leg := leg) (through j.val)}
    (eq : (E.incoming j).1 = D) :
    D.Link E.stage (through_mono j.property.le) :=
  eq ▸ (E.incoming j).2

private theorem Entry.incomingFrom_app {i : VertexOrder A} (E : Entry (T := T) (leg := leg) i)
    (j : Set.Iio i) {D : ChosenStage (T := T) (leg := leg) (through j.val)}
    (eq : (E.incoming j).1 = D) (a : through j.val) :
    HEq ((E.incomingFrom j eq).app a) ((E.incoming j).2.app a) := by
  subst D
  rfl

private theorem Entry.app_congr {i : VertexOrder A} {E E' : Entry (T := T) (leg := leg) i}
    (e : E = E') (j : Set.Iio i) (a : through j.val) :
    HEq ((E.incoming j).2.app a) ((E'.incoming j).2.app a) := by
  subst E'
  rfl

omit [HasColimitsOfSize C] [HasPushouts C] in
private theorem comp_congr {U V W U' V' W' : C}
    {f : U ⟶ V} {g : V ⟶ W} {h : U ⟶ W}
    {f' : U' ⟶ V'} {g' : V' ⟶ W'} {h' : U' ⟶ W'}
    (eU : U = U') (eV : V = V') (eW : W = W')
    (ef : HEq f f') (eg : HEq g g') (eh : HEq h h') (eq : f ≫ g = h) :
    f' ≫ g' = h' := by
  subst U' V' W'
  cases eq_of_heq ef
  cases eq_of_heq eg
  cases eq_of_heq eh
  exact eq

private theorem iterate_valid (i : VertexOrder A) :
    ∃ h : Valid (fun j : Set.Iio i ↦ iterate hc κ small initialIndex hSource j.val),
      iterate hc κ small initialIndex hSource i = some (pack (next hc κ small initialIndex hSource i h.choose)) := by
  classical
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    let V (j : Set.Iio i) := (ih j.val j.property).choose
    let N (j : Set.Iio i) := next hc κ small initialIndex hSource j.val (V j).choose
    let E (j : Set.Iio i) := pack (N j)
    have eqs (j : Set.Iio i) : iterate hc κ small initialIndex hSource j.val = some (E j) := (ih j.val j.property).choose_spec
    have old {j k : Set.Iio i} (h : j < k) :
        ((V k).choose_spec.choose ⟨j.val, h⟩) = E j :=
      Option.some.inj (((V k).choose_spec.choose_spec.1 ⟨j.val, h⟩).symm.trans (eqs j))
    have idx {j k : Set.Iio i} (h : j < k) :
        ((V k).choose.stage ⟨j.val, h⟩) = (E j).stage :=
      (((V k).choose_spec.choose_spec.2.1 ⟨j.val, h⟩).symm).trans (congrArg Entry.stage (old h))
    let p {j k : Set.Iio i} (h : j ≤ k) : (E j).stage.Link (E k).stage (through_mono h) := by
      by_cases hlt : j < k
      · exact (E k).incomingFrom ⟨j.val, hlt⟩ (idx hlt)
      · have e : j = k := le_antisymm h (le_of_not_gt hlt)
        subst k
        exact ChosenStage.Link.refl (E j).stage
    have p_app {j k : Set.Iio i} (h : j < k) (a : through j.val) :
        HEq ((p h.le).app a) ((N k).link ⟨j.val, h⟩ |>.app a) := by
      dsimp only [p]
      rw [dite_eq_left h]
      exact (E k).incomingFrom_app ⟨j.val, h⟩ (idx h) a
    have p_refl (j : Set.Iio i) (a : through j.val) : (p (le_refl j)).app a = 𝟙 _ := by
      dsimp only [p]
      rw [dite_eq_right (lt_irrefl j)]
      exact ChosenStage.Link.refl_app (E j).stage a
    have coh {j k l : Set.Iio i} (h : j ≤ k) (h' : k ≤ l) (a : through j.val) :
        (p h).app a ≫ (p h').app ⟨a, through_mono h a.property⟩ = (p (h.trans h')).app a := by
      rcases lt_or_eq_of_le h with hjk | rfl
      · rcases lt_or_eq_of_le h' with hkl | rfl
        · let j' : Set.Iio l.val := ⟨j.val, hjk.trans hkl⟩
          let k' : Set.Iio l.val := ⟨k.val, hkl⟩
          let a' : through k.val := ⟨a, through_mono h a.property⟩
          have e₁ := (V l).choose_spec.choose_spec.2.2 j' k' hjk
          have e₂ : HEq ((N k).link ⟨j.val, hjk⟩ |>.app a)
              (((V l).choose.link (show j' ≤ k' from h)).app a) := by
            exact (Entry.app_congr (old hkl) ⟨j.val, hjk⟩ a).symm.trans (e₁.choose_spec a)
          apply comp_congr
            (congrArg (fun d : ChosenStage (T := T) (leg := leg) (through j.val) ↦
              (d.stage.diagram.obj a).right) (idx (hjk.trans hkl)))
            (congrArg (fun d : ChosenStage (T := T) (leg := leg) (through k.val) ↦
              (d.stage.diagram.obj a').right) (idx hkl)) rfl
            (e₂.symm.trans (p_app hjk a).symm) (p_app hkl a').symm
            (p_app (hjk.trans hkl) a).symm
          exact (N l).comp (show j' ≤ k' from h) a
        · rw [p_refl]
          exact Category.comp_id _
      · simp only [p_refl, Category.id_comp]
    let H : PrefixHistory (T := T) (leg := leg) i := ⟨fun j ↦ (E j).stage, @p, @coh⟩
    have hv : Valid (fun j : Set.Iio i ↦ iterate hc κ small initialIndex hSource j.val) :=
      ⟨H, E, eqs, fun _ ↦ rfl, fun _ _ h ↦ ⟨idx h, fun a ↦ (p_app h a).symm⟩⟩
    refine ⟨hv, ?_⟩
    rw [iterate_eq, iterationStep, dite_eq_left hv]

private def fullHistory (hc : IsColimit (Cocone.mk X leg)) (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalFiltered I κ] (small : HasCardinalLT A κ) (initialIndex : I)
    (hSource : ∀ a, IsCardinalPresentable (T.cellSource a) κ) : History (leg := leg) (T := T) through through_mono := by
  classical
  let V (j : VertexOrder A) := (iterate_valid hc κ small initialIndex hSource j).choose
  let N (j : VertexOrder A) := next hc κ small initialIndex hSource j (V j).choose
  let E (j : VertexOrder A) := pack (N j)
  have eqs (j : VertexOrder A) : iterate hc κ small initialIndex hSource j = some (E j) :=
    (iterate_valid hc κ small initialIndex hSource j).choose_spec
  have old {j k : VertexOrder A} (h : j < k) : (V k).choose_spec.choose ⟨j, h⟩ = E j :=
    Option.some.inj (((V k).choose_spec.choose_spec.1 ⟨j, h⟩).symm.trans (eqs j))
  have idx {j k : VertexOrder A} (h : j < k) : (V k).choose.stage ⟨j, h⟩ = (E j).stage :=
    (((V k).choose_spec.choose_spec.2.1 ⟨j, h⟩).symm).trans (congrArg Entry.stage (old h))
  let p {j k : VertexOrder A} (h : j ≤ k) : (E j).stage.Link (E k).stage (through_mono h) := by
    by_cases hlt : j < k
    · exact (E k).incomingFrom ⟨j, hlt⟩ (idx hlt)
    · have e : j = k := le_antisymm h (le_of_not_gt hlt)
      subst k
      exact ChosenStage.Link.refl (E j).stage
  have p_app {j k : VertexOrder A} (h : j < k) (a : through j) :
      HEq ((p h.le).app a) ((N k).link ⟨j, h⟩ |>.app a) := by
    dsimp only [p]
    rw [dite_eq_left h]
    exact (E k).incomingFrom_app ⟨j, h⟩ (idx h) a
  have p_refl (j : VertexOrder A) (a : through j) : (p (le_refl j)).app a = 𝟙 _ := by
    dsimp only [p]
    rw [dite_eq_right (lt_irrefl j)]
    exact ChosenStage.Link.refl_app (E j).stage a
  refine ⟨fun j ↦ (E j).stage, @p, ?_⟩
  intro j k l h h' a
  rcases lt_or_eq_of_le h with hjk | rfl
  · rcases lt_or_eq_of_le h' with hkl | rfl
    · let j' : Set.Iio l := ⟨j, hjk.trans hkl⟩
      let k' : Set.Iio l := ⟨k, hkl⟩
      let a' : through k := ⟨a, through_mono h a.property⟩
      have e₁ := (V l).choose_spec.choose_spec.2.2 j' k' hjk
      have e₂ : HEq ((N k).link ⟨j, hjk⟩ |>.app a)
          (((V l).choose.link (show j' ≤ k' from h)).app a) := by
        exact (Entry.app_congr (old hkl) ⟨j, hjk⟩ a).symm.trans (e₁.choose_spec a)
      apply comp_congr
        (congrArg (fun d : ChosenStage (T := T) (leg := leg) (through j) ↦
          (d.stage.diagram.obj a).right) (idx (hjk.trans hkl)))
        (congrArg (fun d : ChosenStage (T := T) (leg := leg) (through k) ↦
          (d.stage.diagram.obj a').right) (idx hkl)) rfl
        (e₂.symm.trans (p_app hjk a).symm) (p_app hkl a').symm
        (p_app (hjk.trans hkl) a).symm
      exact (N l).comp (show j' ≤ k' from h) a
    · rw [p_refl]
      exact Category.comp_id _
  · simp only [p_refl, Category.id_comp]

private def finish (hc : IsColimit (Cocone.mk X leg)) (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalFiltered I κ] (small : HasCardinalLT A κ) (initialIndex : I)
    (hSource : ∀ a, IsCardinalPresentable (T.cellSource a) κ) : ChosenStage (T := T) (leg := leg) (Set.univ : Set A) :=
  (glueAt κ initialIndex (fullHistory hc κ small initialIndex hSource)
    (small.of_injective (f := (toWellOrderExtension (α := A)).symm) toWellOrderExtension.symm.injective) (fun _ ↦ Set.subset_univ _)
    (fun b ↦ ⟨toWellOrderExtension b.val, by exact le_refl (toWellOrderExtension b.val)⟩)).fst

end Exhaustion

end Presentation

end Stage

/-- A descent keeps the original indexing order and all generating arrows. The
comparison records the square at each vertex and both original cell maps. -/
structure RootDescent (κ : Cardinal.{w}) [Fact κ.IsRegular] where
  root : C
  rootMap : root ⟶ X
  presentable : IsCardinalPresentable root κ
  diagram : A ⥤ Under root
  attach (a : A) : T.cellSource a ⟶ (colimit (restrict diagram (Set.Iio a))).right
  cellMap (a : A) : T.cellTarget a ⟶ (diagram.obj a).right
  isPushout (a : A) : IsPushout (T.cell a) (attach a) (cellMap a) (latchingMap diagram a).right
  comparison : RootComparison diagram T.diagram rootMap
  attach_eq (a : A) :
    attach a ≫ (comparison.whisker (show Monotone (Subtype.val : Set.Iio a → A)
      from fun _ _ h ↦ h).functor).colimitMap = T.attach a
  cellMap_eq (a : A) : cellMap a ≫ comparison.app a = T.cellMap a

namespace RootDescent

variable {T} {κ : Cardinal.{w}} [Fact κ.IsRegular] (d : T.RootDescent κ)

/-- The descended cell tree uses the literal generators of the original tree. -/
@[expose] def tree : CellTree S d.root A where
  diagram := d.diagram
  cellSource := T.cellSource
  cellTarget := T.cellTarget
  cell := T.cell
  cell_mem := T.cell_mem
  attach := d.attach
  cellMap := d.cellMap
  isPushout := d.isPushout

/-- The actual change of root of the descended diagram identifies with the original. -/
@[expose] def diagramIso : (d.tree.baseChange d.rootMap).diagram ≅ T.diagram :=
  d.comparison.iso

/-- The final comparison over the original root, also available on every restricted diagram. -/
def colimitIso (B : Set A) :
    (Under.pushout d.rootMap).obj (colimit (restrict d.diagram B)) ≅
      colimit (restrict T.diagram B) :=
  (d.comparison.whisker (show Monotone (Subtype.val : B → A) from fun _ _ h ↦ h).functor).colimitIso

@[reassoc]
theorem ι_colimitIso (B : Set A) (b : B) :
    (colimit.ι (restrict d.diagram B) b).right ≫
      pushout.inl (colimit (restrict d.diagram B)).hom d.rootMap ≫ (d.colimitIso B).hom.right =
    d.comparison.app b.val ≫ (colimit.ι (restrict T.diagram B) b).right :=
  RootComparison.ι_colimitMap _ b

/-- The vertex comparison carries the actual cobase-changed cell map to the original cell map. -/
@[reassoc]
theorem cellMap_diagramIso (a : A) :
    ((d.tree.baseChange d.rootMap).cellMap a) ≫ (d.diagramIso.hom.app a).right =
      T.cellMap a := by
  change (d.cellMap a ≫ pushout.inl (d.diagram.obj a).hom d.rootMap) ≫
      (d.comparison.iso.hom.app a).right = _
  rw [Category.assoc, d.comparison.inl_iso, d.cellMap_eq]

/-- The comparison on the actual latching colimits after changing the root. -/
def latchingIso (a : A) :
    colimit (restrict (d.tree.baseChange d.rootMap).diagram (Set.Iio a)) ≅
      colimit (restrict T.diagram (Set.Iio a)) :=
  HasColimit.isoOfNatIso (d.comparison.whisker
    (show Monotone (Subtype.val : Set.Iio a → A) from fun _ _ h ↦ h).functor).iso

/-- The attaching map after the actual root pushout agrees with the original attachment. -/
@[reassoc]
theorem attach_diagramIso (a : A) :
    (d.tree.baseChange d.rootMap).attach a ≫ (d.latchingIso a).hom.right = T.attach a := by
  change (d.attach a ≫ pushout.inl (colimit (restrict d.diagram (Set.Iio a))).hom d.rootMap ≫
    (preservesColimitIso (Under.pushout d.rootMap) (restrict d.diagram (Set.Iio a))).hom.right) ≫
    (d.latchingIso a).hom.right = _
  rw [Category.assoc, Category.assoc]
  exact d.attach_eq a

/-- Comparison of the actual total objects under the original root. -/
def finalIso :
    colimit (restrict (d.tree.baseChange d.rootMap).diagram Set.univ) ≅
      colimit (restrict T.diagram Set.univ) :=
  (d.tree.baseChangeColimitIso d.rootMap Set.univ).symm ≪≫ d.colimitIso Set.univ

end RootDescent

private def chosenRootDescent {I : Type w} [PartialOrder I] {F : I ⥤ C}
    {leg : F ⟶ (Functor.const I).obj X}
    {κ : Cardinal.{w}} [Fact κ.IsRegular]
    (D : Stage.ChosenStage (T := T) (leg := leg) (Set.univ : Set A))
    (hRoot : IsCardinalPresentable (F.obj D.index) κ) : T.RootDescent κ := by
  let e : A ⥤ (Set.univ : Set A) :=
    (show Monotone (fun a : A ↦ (⟨a, Set.mem_univ a⟩ : (Set.univ : Set A))) from fun _ _ h ↦ h).functor
  refine ⟨F.obj D.index, leg.app D.index, hRoot, e ⋙ D.stage.diagram,
    (fun a ↦ (D.stage.cell (e.obj a)).attach), (fun a ↦ (D.stage.cell (e.obj a)).cellMap),
    (fun a ↦ (D.stage.cell (e.obj a)).isPushout), D.stage.original.whisker e, ?_, ?_⟩
  · intro a
    exact congrArg CellAt.attach (D.stage.original_cell (e.obj a))
  · intro a
    exact congrArg CellAt.cellMap (D.stage.original_cell (e.obj a))

set_option maxHeartbeats 1500000 in
/-- Descend along a specified presentation of the original root by a small filtered
poset of presentable objects. The initial index specifies the root of the empty stage. -/
def descendFromPresentation {I : Type w} [PartialOrder I] {F : I ⥤ C}
    {leg : F ⟶ (Functor.const I).obj X} (hc : IsColimit (Cocone.mk X leg))
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [IsCardinalFiltered I κ]
    (small : HasCardinalLT A κ) (initialIndex : I)
    (hRoot : ∀ i, IsCardinalPresentable (F.obj i) κ)
    (hSource : ∀ a, IsCardinalPresentable (T.cellSource a) κ) : T.RootDescent κ := by
  let D := Stage.finish (T := T) hc κ small initialIndex hSource
  exact chosenRootDescent (T := T) D (hRoot D.index)

set_option maxHeartbeats 1000000 in
/-- HTT Lemma A.1.5.11. A κ-small cell tree with κ-presentable generating sources
is the root pushout of a tree with a κ-presentable root. -/
def descendRoot (κ : Cardinal.{w}) [Fact κ.IsRegular] [IsCardinalAccessibleCategory C κ]
    (small : HasCardinalLT A κ)
    (hSource : ∀ a, IsCardinalPresentable (T.cellSource a) κ) : T.RootDescent κ := by
  let q := (isCardinalFilteredGenerator_isCardinalPresentable C κ).exists_colimitsOfShape X
  let J := q.choose
  letI : SmallCategory J := q.choose_spec.choose
  letI : IsCardinalFiltered J κ := q.choose_spec.choose_spec.choose
  let P := Classical.choice q.choose_spec.choose_spec.choose_spec
  let p := IsCardinalFiltered.exists_cardinal_directed J κ
  let I := p.choose
  letI : PartialOrder I := p.choose_spec.choose
  letI : IsCardinalFiltered I κ := p.choose_spec.choose_spec.choose
  let G := p.choose_spec.choose_spec.choose_spec.choose
  letI : G.Final := p.choose_spec.choose_spec.choose_spec.choose_spec
  let p' := P.reindex G
  letI : IsFiltered I := isFiltered_of_isCardinalFiltered I κ
  let i := Classical.choice (IsFiltered.nonempty (C := I))
  exact T.descendFromPresentation p'.isColimit κ small i p'.prop_diag_obj hSource


end Stages

end

end HigherToposTheory.CellTree
