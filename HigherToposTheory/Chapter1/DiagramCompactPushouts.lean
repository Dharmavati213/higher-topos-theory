module

public import HigherToposTheory.Chapter1.GoodCellTreePresentation
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Presentable.Dense
import Mathlib.CategoryTheory.Presentable.LocallyPresentable
import Mathlib.CategoryTheory.Presentable.Limits

/-!
# Descent of pointwise compact pushout presentations

Ordinary specialization of HTT Lemma A.3.3.17. A common source stage
carries the cell attaching maps. Two further simultaneous enlargements
impose the boundary equations and then identity and composition on the
actual component pushouts.
-/

public section

open CategoryTheory Limits MorphismProperty

universe w v u

namespace HigherToposTheory

variable {J : Type w} [SmallCategory J] {A : Type u} [Category.{v} A]
  {κ : Cardinal.{w}} [Fact κ.IsRegular] {S : MorphismProperty A} {F H : J ⥤ A}

/-- Chosen pushout squares in each component of the original transformation. -/
structure PointwisePushouts (f : F ⟶ H) where
  X : J → A
  Y : J → A
  g (j : J) : X j ⟶ Y j
  attach (j : J) : X j ⟶ F.obj j
  cell (j : J) : Y j ⟶ H.obj j
  sq (j : J) : IsPushout (attach j) (g j) (f.app j) (cell j)
  mem (j : J) : compactArrows S κ (g j)

namespace PointwisePushouts

set_option backward.isDefEq.respectTransparency false

variable {f : F ⟶ H} (P : PointwisePushouts (S := S) (κ := κ) f)
  {K : Type w} [SmallCategory K] (D : K ⥤ J ⥤ A) (c : Cocone D)

variable [HasColimitsOfSize.{w,w} A]

include P in
private theorem factorAttachments (hc : IsColimit c) (l : c.pt ≅ F)
    [IsCardinalFiltered K κ] (hJ : HasCardinalLT J κ) :
    ∃ (i : K) (a : ∀ j, P.X j ⟶ (D.obj i).obj j),
      ∀ j, a j ≫ (c.ι.app i).app j ≫ l.hom.app j = P.attach j := by
  have hj (j : J) := isColimitOfPreserves ((evaluation J A).obj j)
    (hc.ofIsoColimit (Cocone.ext l) : IsColimit (c.extend l.hom))
  have ex (j : J) := by
    let : IsCardinalPresentable (P.X j) κ := (P.mem j).2.1
    exact IsCardinalPresentable.exists_hom_of_isColimit κ (hj j) (P.attach j)
  choose i r hr using ex
  let k := IsCardinalFiltered.max i hJ
  let u (j : J) : i j ⟶ k := IsCardinalFiltered.toMax i hJ j
  refine ⟨k, fun j ↦ r j ≫ (D.map (u j)).app j, fun j ↦ ?_⟩
  have eq := NatTrans.congr_app ((c.extend l.hom).w (u j)) j
  exact (Category.assoc _ _ _).trans ((congrArg (r j ≫ ·) eq).trans (hr j))

variable [HasPushouts A] {i₀ : K} (a : ∀ j, P.X j ⟶ (D.obj i₀).obj j)

set_option backward.isDefEq.respectTransparency false in
private abbrev attachAt (i : Under i₀) (j : J) : P.X j ⟶ (D.obj i.right).obj j :=
  a j ≫ (D.map i.hom).app j

omit [HasColimitsOfSize.{w,w} A] [HasPushouts A] in
@[reassoc]
private theorem attachAt_natural {i k : Under i₀} (t : i ⟶ k) (j : J) :
    attachAt P D a i j ≫ (D.map t.right).app j = attachAt P D a k j := by
  simp only [attachAt, Category.assoc, ← NatTrans.comp_app, ← D.map_comp, Under.w]

private noncomputable abbrev pushed (j : J) : Under i₀ ⥤ A where
  obj i := pushout (attachAt P D a i j) (P.g j)
  map t := pushout.desc ((D.map t.right).app j ≫ pushout.inl _ _) (pushout.inr _ _)
    (by rw [← Category.assoc, attachAt_natural, pushout.condition])
  map_id i := by
    apply pushout.hom_ext <;> simp
  map_comp s t := by
    apply pushout.hom_ext <;> simp [D.map_comp]

omit [HasColimitsOfSize.{w,w} A] [HasPushouts A] in
@[reassoc]
private theorem attachAt_toSource (k : Under i₀) (j : J) (l : c.pt ≅ F)
    (ha : ∀ j, a j ≫ (c.ι.app i₀).app j ≫ l.hom.app j = P.attach j) :
    attachAt P D a k j ≫ (c.ι.app k.right).app j ≫ l.hom.app j = P.attach j := by
  have eq := NatTrans.congr_app (c.w k.hom) j
  simp only [NatTrans.comp_app] at eq
  rw [attachAt, Category.assoc, ← Category.assoc ((D.map k.hom).app j), eq, ha]

set_option backward.isDefEq.respectTransparency false in
private noncomputable abbrev pushedCocone (j : J) (l : c.pt ≅ F)
    (ha : ∀ j, a j ≫ (c.ι.app i₀).app j ≫ l.hom.app j = P.attach j) :
    Cocone (pushed P D a j) where
  pt := H.obj j
  ι.app i := pushout.desc ((c.ι.app i.right).app j ≫ l.hom.app j ≫ f.app j) (P.cell j)
    (by
      simpa only [attachAt, Category.assoc] using
        (attachAt_toSource_assoc P D c a i j l ha (f.app j)).trans (P.sq j).w)
  ι.naturality i k t := by
    apply pushout.hom_ext
    · have ht := NatTrans.congr_app (c.w t.right) j
      have he : (D.map t.right).app j ≫ (c.ι.app k.right).app j = (c.ι.app i.right).app j := ht
      simp only [pushout.inl_desc_assoc, pushout.inl_desc, Functor.const_obj_map,
        Category.assoc, reassoc_of% he]
      simp
    · simp [pushed]

private noncomputable abbrev stageLeft (i : Under i₀) (j : J) :=
  pushout.inl (attachAt P D a i j) (P.g j)

private noncomputable abbrev stageRight (i : Under i₀) (j : J) :=
  pushout.inr (attachAt P D a i j) (P.g j)

omit [HasColimitsOfSize.{w,w} A] in
@[reassoc (attr := simp)]
private theorem stageLeft_map {i k : Under i₀} (t : i ⟶ k) (j : J) :
    stageLeft P D a i j ≫ (pushed P D a j).map t =
      (D.map t.right).app j ≫ stageLeft P D a k j := pushout.inl_desc _ _ _

omit [HasColimitsOfSize.{w,w} A] in
@[reassoc (attr := simp)]
private theorem stageRight_map {i k : Under i₀} (t : i ⟶ k) (j : J) :
    stageRight P D a i j ≫ (pushed P D a j).map t =
      stageRight P D a k j := pushout.inr_desc _ _ _

omit [HasColimitsOfSize.{w,w} A] in
@[reassoc (attr := simp)]
private theorem stageLeft_leg (l : c.pt ≅ F)
    (ha : ∀ j, a j ≫ (c.ι.app i₀).app j ≫ l.hom.app j = P.attach j) (i : Under i₀) (j : J) :
    stageLeft P D a i j ≫ (pushedCocone P D c a j l ha).ι.app i =
      (c.ι.app i.right).app j ≫ l.hom.app j ≫ f.app j := pushout.inl_desc _ _ _

omit [HasColimitsOfSize.{w,w} A] in
@[reassoc (attr := simp)]
private theorem stageRight_leg (l : c.pt ≅ F)
    (ha : ∀ j, a j ≫ (c.ι.app i₀).app j ≫ l.hom.app j = P.attach j) (i : Under i₀) (j : J) :
    stageRight P D a i j ≫ (pushedCocone P D c a j l ha).ι.app i = P.cell j :=
  pushout.inr_desc _ _ _

set_option backward.isDefEq.respectTransparency false in
private noncomputable def pushedIsColimit [IsCardinalFiltered K κ] (hc : IsColimit c)
    (j : J) (l : c.pt ≅ F)
    (ha : ∀ j, a j ≫ (c.ι.app i₀).app j ≫ l.hom.app j = P.attach j) :
    IsColimit (pushedCocone P D c a j l ha) := by
  let : IsFiltered K := isFiltered_of_isCardinalFiltered K κ
  let Di := Under.forget i₀ ⋙ D ⋙ (evaluation J A).obj j
  let source := ((evaluation J A).obj j).mapCocone ((c.extend l.hom).whisker (Under.forget i₀))
  have hSource : IsColimit source := isColimitOfPreserves ((evaluation J A).obj j)
    ((Functor.Final.isColimitWhiskerEquiv _ _).symm (hc.ofIsoColimit (Cocone.ext l)))
  let root : Under i₀ := Under.mk (𝟙 i₀)
  let inl (i : Under i₀) := pushout.inl (attachAt P D a i j) (P.g j)
  let inr (i : Under i₀) := pushout.inr (attachAt P D a i j) (P.g j)
  let sourceCocone (s : Cocone (pushed P D a j)) : Cocone Di := {
    pt := s.pt
    ι.app i := inl i ≫ s.ι.app i
    ι.naturality i k t := by
      change (D.map t.right).app j ≫ inl k ≫ s.ι.app k = _ ≫ 𝟙 _
      rw [Category.comp_id, ← s.w t, ← Category.assoc]
      simp only [inl, pushout.inl_desc_assoc] }
  have fixed (s : Cocone (pushed P D a j)) (i : Under i₀) :
      inr i ≫ s.ι.app i = inr root ≫ s.ι.app root := by
    let u : root ⟶ i := Under.homMk i.hom (Category.id_comp _)
    rw [← s.w u, ← Category.assoc]
    simp [pushed, inr]
  let desc (s : Cocone (pushed P D a j)) :=
    (P.sq j).desc (hSource.desc (sourceCocone s)) (inr root ≫ s.ι.app root) (by
      rw [← attachAt_toSource P D c a root j l ha, Category.assoc]
      change attachAt P D a root j ≫ ((source.ι.app root) ≫ hSource.desc (sourceCocone s)) = _
      rw [hSource.fac]
      change attachAt P D a root j ≫ (inl root ≫ s.ι.app root) = _
      rw [← Category.assoc, pushout.condition, Category.assoc])
  refine IsColimit.mk desc (fun s i ↦ ?_) (fun s m hm ↦ ?_)
  · apply pushout.hom_ext
    · change stageLeft P D a i j ≫ ((pushedCocone P D c a j l ha).ι.app i ≫ desc s) =
        inl i ≫ s.ι.app i
      rw [stageLeft_leg_assoc P D c a l ha]
      rw [← Category.assoc ((c.ι.app i.right).app j)]
      have hdesc : f.app j ≫ desc s = hSource.desc (sourceCocone s) :=
        (P.sq j).inl_desc _ _ _
      rw [hdesc]
      exact hSource.fac (sourceCocone s) i
    · change stageRight P D a i j ≫ ((pushedCocone P D c a j l ha).ι.app i ≫ desc s) =
        inr i ≫ s.ι.app i
      rw [stageRight_leg_assoc P D c a l ha]
      exact ((P.sq j).inr_desc _ _ _).trans (fixed s i).symm
  · apply (P.sq j).hom_ext
    · dsimp only [desc]
      rw [(P.sq j).inl_desc]
      apply hSource.hom_ext
      intro i
      rw [hSource.fac]
      change ((c.ι.app i.right).app j ≫ l.hom.app j) ≫ f.app j ≫ m = inl i ≫ s.ι.app i
      rw [← hm i, ← Category.assoc (inl i)]
      simpa only [Category.assoc] using congrArg (· ≫ m) (stageLeft_leg P D c a l ha i j).symm
    · dsimp only [desc]
      rw [(P.sq j).inr_desc, ← hm root, ← Category.assoc]
      exact congrArg (· ≫ m) (stageRight_leg P D c a l ha root j).symm

section Stages

variable (l : c.pt ≅ F)
  (ha : ∀ j, a j ≫ (c.ι.app i₀).app j ≫ l.hom.app j = P.attach j)
  [IsCardinalFiltered K κ]

private abbrev CellMaps (i : Under i₀) :=
  ∀ b : Arrow J, P.Y b.left ⟶ (pushed P D a b.right).obj i

private noncomputable def CellMaps.changeStage {i k : Under i₀} (r : CellMaps P D a i) (t : i ⟶ k) :
    CellMaps P D a k := fun b ↦ r b ≫ (pushed P D a b.right).map t

private def CellMaps.Boundary {i : Under i₀} (r : CellMaps P D a i) : Prop :=
  ∀ b, P.g b.left ≫ r b =
    attachAt P D a i b.left ≫ (D.obj i.right).map b.hom ≫ stageLeft P D a i b.right

private def CellMaps.OverTarget {i : Under i₀} (r : CellMaps P D a i) : Prop :=
  ∀ b, r b ≫ (pushedCocone P D c a b.right l ha).ι.app i = P.cell b.left ≫ H.map b.hom

omit [HasColimitsOfSize.{w,w} A] [IsCardinalFiltered K κ] in
private theorem CellMaps.overTarget_changeStage {i k : Under i₀} {r : CellMaps P D a i}
    (hr : CellMaps.OverTarget P D c a l ha r) (t : i ⟶ k) :
    CellMaps.OverTarget P D c a l ha (CellMaps.changeStage P D a r t) := by
  intro b
  exact (Category.assoc _ _ _).trans
    ((congrArg (r b ≫ ·) ((pushedCocone P D c a b.right l ha).w t)).trans (hr b))

omit [HasColimitsOfSize.{w,w} A] [IsCardinalFiltered K κ] in
private theorem boundary_right_natural {i k : Under i₀} (t : i ⟶ k) (b : Arrow J) :
    (attachAt P D a i b.left ≫ (D.obj i.right).map b.hom ≫ stageLeft P D a i b.right) ≫
        (pushed P D a b.right).map t =
      attachAt P D a k b.left ≫ (D.obj k.right).map b.hom ≫ stageLeft P D a k b.right := by
  calc
    _ = attachAt P D a i b.left ≫ (D.obj i.right).map b.hom ≫
        (stageLeft P D a i b.right ≫ (pushed P D a b.right).map t) := by simp only [Category.assoc]
    _ = _ := by
      rw [stageLeft_map P D a t b.right, (D.map t.right).naturality_assoc b.hom]
      simpa only [attachAt, Category.assoc] using
        attachAt_natural_assoc P D a t b.left ((D.obj k.right).map b.hom ≫ stageLeft P D a k b.right)

omit [HasColimitsOfSize.{w,w} A] [IsCardinalFiltered K κ] in
private theorem CellMaps.boundary_changeStage {i k : Under i₀} {r : CellMaps P D a i}
    (hr : CellMaps.Boundary P D a r) (t : i ⟶ k) :
    CellMaps.Boundary P D a (CellMaps.changeStage P D a r t) := fun b ↦
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (pushed P D a b.right).map t) (hr b)).trans
      (boundary_right_natural P D a t b))

private theorem exists_cellMaps (hc : IsColimit c) (hJ : HasCardinalLT (Arrow J) κ) :
    ∃ (i : Under i₀) (r : CellMaps P D a i), CellMaps.OverTarget P D c a l ha r := by
  let : IsCardinalFiltered (Under i₀) κ := inferInstance
  have ex (b : Arrow J) := by
    let : IsCardinalPresentable (P.Y b.left) κ := (P.mem b.left).2.2
    exact IsCardinalPresentable.exists_hom_of_isColimit κ
      (pushedIsColimit P D c a hc b.right l ha) (P.cell b.left ≫ H.map b.hom)
  choose i r hr using ex
  let k := IsCardinalFiltered.max i hJ
  let t (b : Arrow J) := IsCardinalFiltered.toMax i hJ b
  refine ⟨k, fun b ↦ r b ≫ (pushed P D a b.right).map (t b), fun b ↦ ?_⟩
  exact (Category.assoc _ _ _).trans
    ((congrArg (r b ≫ ·) ((pushedCocone P D c a b.right l ha).w (t b))).trans (hr b))

set_option backward.isDefEq.respectTransparency false in
private theorem exists_boundary (hc : IsColimit c) (hJ : HasCardinalLT (Arrow J) κ)
    {i : Under i₀} {r : CellMaps P D a i} (hr : CellMaps.OverTarget P D c a l ha r) :
    ∃ (k : Under i₀) (t : i ⟶ k), CellMaps.Boundary P D a (CellMaps.changeStage P D a r t) := by
  have ex (b : Arrow J) :
      ∃ (k : Under i₀) (t : i ⟶ k),
        P.g b.left ≫ (CellMaps.changeStage P D a r t) b =
          attachAt P D a k b.left ≫ (D.obj k.right).map b.hom ≫ stageLeft P D a k b.right := by
    let : IsCardinalPresentable (P.X b.left) κ := (P.mem b.left).2.1
    let leg := (pushedCocone P D c a b.right l ha).ι.app i
    have eq : (P.g b.left ≫ r b) ≫ leg =
        (attachAt P D a i b.left ≫ (D.obj i.right).map b.hom ≫ stageLeft P D a i b.right) ≫ leg := by
      let v : D.obj i.right ⟶ F := c.ι.app i.right ≫ l.hom
      calc
        _ = P.g b.left ≫ P.cell b.left ≫ H.map b.hom := by
          rw [Category.assoc]; exact congrArg (P.g b.left ≫ ·) (hr b)
        _ = P.attach b.left ≫ f.app b.left ≫ H.map b.hom :=
          by simpa only [Category.assoc] using (congrArg (· ≫ H.map b.hom) (P.sq b.left).w).symm
        _ = attachAt P D a i b.left ≫ v.app b.left ≫ f.app b.left ≫ H.map b.hom :=
          by simpa only [v, NatTrans.comp_app, attachAt, Category.assoc] using
            (attachAt_toSource_assoc P D c a i b.left l ha (f.app b.left ≫ H.map b.hom)).symm
        _ = attachAt P D a i b.left ≫ (D.obj i.right).map b.hom ≫ v.app b.right ≫ f.app b.right := by
          rw [← f.naturality, v.naturality_assoc]
        _ = _ := by
          simp only [Category.assoc, leg, v, NatTrans.comp_app]
          rw [stageLeft_leg P D c a l ha i b.right]
    obtain ⟨k, t, ht⟩ := IsCardinalPresentable.exists_eq_of_isColimit' κ
      (pushedIsColimit P D c a hc b.right l ha) _ _ eq
    exact ⟨k, t, (Category.assoc _ _ _).symm.trans (ht.trans (boundary_right_natural P D a t b))⟩
  choose k t ht using ex
  obtain ⟨m, v, u, hu⟩ := IsCardinalFiltered.wideSpan t hJ
  refine ⟨m, u, fun b ↦ ?_⟩
  have ee := ht b
  change P.g b.left ≫ (r b ≫ (pushed P D a b.right).map (t b)) = _ at ee
  change P.g b.left ≫ (r b ≫ (pushed P D a b.right).map u) = _
  rw [← hu b, Functor.map_comp, ← Category.assoc (r b), ← Category.assoc, ee,
    boundary_right_natural]

private noncomputable abbrev stageMap {i : Under i₀} {r : CellMaps P D a i}
    (hr : CellMaps.Boundary P D a r) {x y : J} (b : x ⟶ y) :
    (pushed P D a x).obj i ⟶ (pushed P D a y).obj i :=
  pushout.desc ((D.obj i.right).map b ≫ stageLeft P D a i y) (r (Arrow.mk b)) (hr (Arrow.mk b)).symm

omit [HasColimitsOfSize.{w,w} A] [IsCardinalFiltered K κ] in
@[reassoc (attr := simp)]
private theorem left_stageMap {i : Under i₀} {r : CellMaps P D a i}
    (hr : CellMaps.Boundary P D a r) {x y : J} (b : x ⟶ y) :
    stageLeft P D a i x ≫ stageMap P D a hr b =
      (D.obj i.right).map b ≫ stageLeft P D a i y := pushout.inl_desc _ _ _

omit [HasColimitsOfSize.{w,w} A] [IsCardinalFiltered K κ] in
@[reassoc (attr := simp)]
private theorem right_stageMap {i : Under i₀} {r : CellMaps P D a i}
    (hr : CellMaps.Boundary P D a r) {x y : J} (b : x ⟶ y) :
    stageRight P D a i x ≫ stageMap P D a hr b = r (Arrow.mk b) := pushout.inr_desc _ _ _

omit [HasColimitsOfSize.{w,w} A] [IsCardinalFiltered K κ] in
@[reassoc]
private theorem stageMap_leg {i : Under i₀} {r : CellMaps P D a i}
    (hr : CellMaps.Boundary P D a r) (ht : CellMaps.OverTarget P D c a l ha r)
    {x y : J} (b : x ⟶ y) :
    stageMap P D a hr b ≫ (pushedCocone P D c a y l ha).ι.app i =
      (pushedCocone P D c a x l ha).ι.app i ≫ H.map b := by
  apply pushout.hom_ext
  · change stageLeft P D a i x ≫ _ = stageLeft P D a i x ≫ (_ ≫ H.map b)
    rw [left_stageMap_assoc P D a hr, stageLeft_leg_assoc P D c a l ha,
      stageLeft_leg P D c a l ha]
    let v : D.obj i.right ⟶ F := c.ι.app i.right ≫ l.hom
    have eq : (D.obj i.right).map b ≫ v.app y ≫ f.app y = v.app x ≫ f.app x ≫ H.map b := by
      rw [v.naturality_assoc, f.naturality]
    simpa only [v, NatTrans.comp_app, Category.assoc] using eq
  · change stageRight P D a i x ≫ _ = stageRight P D a i x ≫ (_ ≫ H.map b)
    rw [right_stageMap_assoc P D a hr, stageRight_leg_assoc P D c a l ha]
    exact ht (Arrow.mk b)

omit [HasColimitsOfSize.{w,w} A] [IsCardinalFiltered K κ] in
@[reassoc]
private theorem stageMap_transition {i k : Under i₀} {r : CellMaps P D a i}
    (hr : CellMaps.Boundary P D a r) (t : i ⟶ k) {x y : J} (b : x ⟶ y) :
    stageMap P D a hr b ≫ (pushed P D a y).map t =
      (pushed P D a x).map t ≫ stageMap P D a (CellMaps.boundary_changeStage P D a hr t) b := by
  apply pushout.hom_ext
  · change stageLeft P D a i x ≫ _ = stageLeft P D a i x ≫
      ((pushed P D a x).map t ≫ _)
    rw [left_stageMap_assoc P D a hr, stageLeft_map P D a t y,
      stageLeft_map_assoc P D a t x,
      left_stageMap P D a (CellMaps.boundary_changeStage P D a hr t),
      (D.map t.right).naturality_assoc b]
  · change stageRight P D a i x ≫ _ = stageRight P D a i x ≫
      ((pushed P D a x).map t ≫ _)
    rw [right_stageMap_assoc P D a hr, stageRight_map_assoc P D a t x,
      right_stageMap P D a (CellMaps.boundary_changeStage P D a hr t)]
    rfl

private inductive FunctorRelation (J : Type w) [Category.{w} J]
  | unit (x : J)
  | comp {x y z : J} (b : x ⟶ y) (d : y ⟶ z)

private def FunctorRelation.source : FunctorRelation J → J
  | .unit x => x
  | .comp (x := x) _ _ => x

private def FunctorRelation.target : FunctorRelation J → J
  | .unit x => x
  | .comp (z := z) _ _ => z

private theorem FunctorRelation.small (hJ : HasCardinalLT (Arrow J) κ) :
    HasCardinalLT (FunctorRelation J) κ := by
  let e : FunctorRelation J → Arrow J ⊕ (Arrow J × Arrow J)
    | .unit x => .inl (Arrow.mk (𝟙 x))
    | .comp b d => .inr (Arrow.mk b, Arrow.mk d)
  apply ((hasCardinalLT_sum_iff _ _ κ (Fact.out : κ.IsRegular).aleph0_le).mpr
    ⟨hJ, hasCardinalLT_prod (Fact.out : κ.IsRegular).aleph0_le hJ hJ⟩).of_injective e
  intro x y h
  cases x <;> cases y <;> simp only [e, Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr,
    Sum.inr_ne_inl, Prod.mk.injEq] at h
  · cases congrArg Comma.left h; rfl
  · rename_i x y z b d x' y' z' b' d'
    have hx : x = x' := congrArg Comma.left h.1
    have hy : y = y' := congrArg Comma.right h.1
    have hz : z = z' := congrArg Comma.right h.2
    subst x'; subst y'; subst z'
    cases (Arrow.mk_inj _ _).1 h.1
    cases (Arrow.mk_inj _ _).1 h.2
    rfl

set_option backward.isDefEq.respectTransparency false in
private theorem exists_coherent_stage (hc : IsColimit c) (hJ : HasCardinalLT (Arrow J) κ)
    {i : Under i₀} {r : CellMaps P D a i}
    (hr : CellMaps.Boundary P D a r) (ht : CellMaps.OverTarget P D c a l ha r) :
    ∃ (k : Under i₀) (t : i ⟶ k),
      let g := fun {x y : J} (b : x ⟶ y) ↦ stageMap P D a
        (CellMaps.boundary_changeStage P D a hr t) b
      (∀ x, g (𝟙 x) = 𝟙 _) ∧
        ∀ {x y z} (b : x ⟶ y) (d : y ⟶ z), g (b ≫ d) = g b ≫ g d := by
  let p (q : FunctorRelation J) : P.Y q.source ⟶ (pushed P D a q.target).obj i :=
    match q with
    | .unit x => r (Arrow.mk (𝟙 x))
    | .comp b d => r (Arrow.mk (b ≫ d))
  let q' (q : FunctorRelation J) : P.Y q.source ⟶ (pushed P D a q.target).obj i :=
    match q with
    | .unit x => stageRight P D a i x
    | .comp b d => r (Arrow.mk b) ≫ stageMap P D a hr d
  have eq (q : FunctorRelation J) :
      p q ≫ (pushedCocone P D c a q.target l ha).ι.app i =
      q' q ≫ (pushedCocone P D c a q.target l ha).ι.app i := by
    cases q with
    | unit x =>
      let leg : (pushed P D a x).obj i ⟶ H.obj x := (pushedCocone P D c a x l ha).ι.app i
      change r (Arrow.mk (𝟙 x)) ≫ leg = stageRight P D a i x ≫ leg
      rw [stageRight_leg P D c a l ha]
      exact (ht (Arrow.mk (𝟙 x))).trans (by
        change P.cell x ≫ H.map (𝟙 x) = P.cell x
        rw [H.map_id, Category.comp_id])
    | comp b d =>
      rename_i x y z
      let leg (j : J) : (pushed P D a j).obj i ⟶ H.obj j := (pushedCocone P D c a j l ha).ι.app i
      change r (Arrow.mk (b ≫ d)) ≫ leg z = (r (Arrow.mk b) ≫ stageMap P D a hr d) ≫ leg z
      calc
        _ = P.cell x ≫ H.map (b ≫ d) := ht (Arrow.mk (b ≫ d))
        _ = (r (Arrow.mk b) ≫ leg y) ≫ H.map d := by
          have h := ht (Arrow.mk b)
          change r (Arrow.mk b) ≫ leg y = P.cell x ≫ H.map b at h
          rw [h, H.map_comp, Category.assoc]
        _ = _ := by
          rw [Category.assoc, Category.assoc]
          exact congrArg (r (Arrow.mk b) ≫ ·) (stageMap_leg P D c a l ha hr ht d).symm
  have ex (q : FunctorRelation J) := by
    let : IsCardinalPresentable (P.Y q.source) κ := (P.mem q.source).2.2
    exact IsCardinalPresentable.exists_eq_of_isColimit' κ
      (pushedIsColimit P D c a hc q.target l ha) (p q) (q' q) (eq q)
  choose k t he using ex
  obtain ⟨m, v, u, hu⟩ := IsCardinalFiltered.wideSpan t (FunctorRelation.small hJ)
  have imposed (q : FunctorRelation J) :
      p q ≫ (pushed P D a q.target).map u = q' q ≫ (pushed P D a q.target).map u := by
    rw [← hu q, Functor.map_comp, ← Category.assoc, ← Category.assoc, he q]
  let hr' := CellMaps.boundary_changeStage P D a hr u
  refine ⟨m, u, ?_, ?_⟩
  · intro x
    apply pushout.hom_ext
    · change stageLeft P D a m x ≫ stageMap P D a hr' (𝟙 x) = stageLeft P D a m x ≫ 𝟙 _
      calc
        _ = (D.obj m.right).map (𝟙 x) ≫ stageLeft P D a m x := left_stageMap P D a hr' _
        _ = _ := (congrArg (· ≫ stageLeft P D a m x) ((D.obj m.right).map_id x)).trans
          ((Category.id_comp _).trans (Category.comp_id _).symm)
    · change stageRight P D a m x ≫ stageMap P D a hr' (𝟙 x) = stageRight P D a m x ≫ 𝟙 _
      rw [right_stageMap P D a hr', Category.comp_id]
      have hu' := imposed (.unit x)
      change r (Arrow.mk (𝟙 x)) ≫ (pushed P D a x).map u =
        stageRight P D a i x ≫ (pushed P D a x).map u at hu'
      exact hu'.trans (stageRight_map P D a u x)
  · intro x y z b d
    apply pushout.hom_ext
    · change stageLeft P D a m x ≫ stageMap P D a hr' (b ≫ d) =
        stageLeft P D a m x ≫ (stageMap P D a hr' b ≫ stageMap P D a hr' d)
      simp only [left_stageMap P D a hr', left_stageMap_assoc P D a hr', Functor.map_comp, Category.assoc]
    · change stageRight P D a m x ≫ stageMap P D a hr' (b ≫ d) =
        stageRight P D a m x ≫ (stageMap P D a hr' b ≫ stageMap P D a hr' d)
      rw [right_stageMap P D a hr', right_stageMap_assoc P D a hr']
      have hu' := imposed (.comp b d)
      change r (Arrow.mk (b ≫ d)) ≫ (pushed P D a z).map u =
        (r (Arrow.mk b) ≫ stageMap P D a hr d) ≫ (pushed P D a z).map u at hu'
      exact hu'.trans ((Category.assoc _ _ _).trans
        ((congrArg (r (Arrow.mk b) ≫ ·) (stageMap_transition P D a hr u d)).trans
          (Category.assoc _ _ _).symm))

end Stages
end PointwisePushouts

set_option backward.isDefEq.respectTransparency false in
/-- If the given components are pushouts of compact arrows in a class, the
original transformation is a pushout of a single arrow between bounded
diagrams. Each component of that arrow is a pushout of a compact arrow in
the same class. The evaluation hypotheses are supplied by the bounded diagram
rank construction. -/
theorem exists_boundedDiagram_pushout [HasColimitsOfSize.{w,w} A] [LocallySmall.{w} A]
    [IsCardinalAccessibleCategory.{w} (J ⥤ A) κ]
    (hJ : HasCardinalLT (Arrow J) κ)
    (ev : ∀ (D : J ⥤ A), IsCardinalPresentable D κ → ∀ j, IsCardinalPresentable (D.obj j) κ)
    (pres : ∀ (D : J ⥤ A), (∀ j, IsCardinalPresentable (D.obj j) κ) → IsCardinalPresentable D κ)
    (f : F ⟶ H) (hf : ∀ j, (compactArrows S κ).pushouts (f.app j)) :
    ∃ (B C : J ⥤ A) (g : B ⟶ C) (b : B ⟶ F) (d : C ⟶ H),
      IsCardinalPresentable B κ ∧ IsCardinalPresentable C κ ∧
      (∀ j, (compactArrows S κ).pushouts (g.app j)) ∧ IsPushout g b d f := by
  let : HasFiniteColimits A := hasFiniteColimits_of_hasColimitsOfSize A
  have hs (j : J) :
      ∃ (X Y : A) (a : X ⟶ F.obj j) (g : X ⟶ Y) (b : Y ⟶ H.obj j),
        IsPushout a g (f.app j) b ∧ compactArrows S κ g := by
    obtain ⟨X, Y, g, a, b, hg, sq⟩ := hf j
    exact ⟨X, Y, a, g, b, sq, hg⟩
  choose X Y att cell leg hsq hmem using hs
  let P : PointwisePushouts (S := S) (κ := κ) f := ⟨X, Y, cell, att, leg, hsq, hmem⟩
  obtain ⟨K, _, _, ⟨p⟩⟩ :=
    (isCardinalFilteredGenerator_isCardinalPresentable (J ⥤ A) κ).exists_colimitsOfShape F
  let D := p.diag
  let c := p.toColimitPresentation.cocone
  let l : c.pt ≅ F := Iso.refl _
  have hc : IsColimit c := p.toColimitPresentation.isColimit
  obtain ⟨i₀, a, ha⟩ := P.factorAttachments D c hc l (hasCardinalLT_of_hasCardinalLT_arrow hJ)
  obtain ⟨i, r, ht⟩ := P.exists_cellMaps D c a l ha hc hJ
  obtain ⟨k, t, hb⟩ := P.exists_boundary D c a l ha hc hJ ht
  let t₀ := PointwisePushouts.CellMaps.changeStage P D a r t
  let ht₀ := PointwisePushouts.CellMaps.overTarget_changeStage P D c a l ha ht t
  obtain ⟨m, u, hu, hm⟩ := P.exists_coherent_stage D c a l ha hc hJ hb ht₀
  let hr := PointwisePushouts.CellMaps.boundary_changeStage P D a hb u
  let ht' := PointwisePushouts.CellMaps.overTarget_changeStage P D c a l ha ht₀ u
  let C : J ⥤ A :=
    ⟨fun j ↦ (P.pushed D a j).obj m, fun b ↦ P.stageMap D a hr b, hu, hm⟩
  let g : D.obj m.right ⟶ C :=
    ⟨fun j ↦ P.stageLeft D a m j, fun _ _ b ↦ (P.left_stageMap D a hr b).symm⟩
  let d : C ⟶ H :=
    ⟨fun j ↦ (P.pushedCocone D c a j l ha).ι.app m,
      fun _ _ b ↦ P.stageMap_leg D c a l ha hr ht' b⟩
  let b : D.obj m.right ⟶ F := c.ι.app m.right ≫ l.hom
  have hD : IsCardinalPresentable (D.obj m.right) κ := p.prop_diag_obj _
  have hC (j : J) : IsCardinalPresentable (C.obj j) κ := by
    let i (k : WalkingSpan) :
        IsCardinalPresentable ((span (P.attachAt D a m j) (P.g j)).obj k) κ := by
      cases k with
      | none => exact (P.mem j).2.1
      | some k => cases k
                  · exact ev _ hD j
                  · exact (P.mem j).2.2
    exact isCardinalPresentable_of_isColimit _
      (IsPushout.of_hasPushout (P.attachAt D a m j) (P.g j)).isColimit κ
      (hasCardinalLT_of_finite _ κ (Fact.out : κ.IsRegular).aleph0_le)
  refine ⟨_, C, g, b, d, hD, pres C hC, ?_, ?_⟩
  · intro j
    exact (compactArrows S κ).pushouts_mk
      (IsPushout.of_hasPushout (P.attachAt D a m j) (P.g j)) (P.mem j)
  · apply IsPushout.of_forall_isPushout_app
    intro j
    have hb' : P.attachAt D a m j ≫ b.app j = P.attach j := P.attachAt_toSource D c a m j l ha
    have hd' : P.stageRight D a m j ≫ d.app j = P.cell j := P.stageRight_leg D c a l ha m j
    have sq : IsPushout (P.g j) (P.attachAt D a m j ≫ b.app j)
        (P.stageRight D a m j ≫ d.app j) (f.app j) := by
      rw [hb', hd']
      exact (P.sq j).flip
    have comm : g.app j ≫ d.app j = b.app j ≫ f.app j := by
      simpa only [b, NatTrans.comp_app, Category.assoc] using P.stageLeft_leg D c a l ha m j
    exact sq.of_top comm (IsPushout.of_hasPushout (P.attachAt D a m j) (P.g j)).flip

end HigherToposTheory
