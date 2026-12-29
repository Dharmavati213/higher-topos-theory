module

public import HigherToposTheory.Chapter1.RelativeCellAttachmentDiagram
public import HigherToposTheory.Chapter1.CellTreeSaturation

/-!
# Rooted trees of individual relative cells

The strict prefixes of the post-cell diagram have colimit the corresponding
pre-cell cuts. Its total cocone is the specified endpoint of the relative
complex. Both statements use the original cell legs.
-/

public section

open CategoryTheory Limits

universe w v u t

namespace HomotopicalAlgebra.RelativeCellComplex

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {C : Type u} [Category.{v} C] [HasColimitsOfSize.{w,w} C]
  {J : Type w} [LinearOrder J] [OrderBot J] [SuccOrder J] [WellFoundedLT J]
  {α : J → Type t} {A B : (j : J) → α j → C}
  {g : (j : J) → (i : α j) → A j i ⟶ B j i} {X Y : C} {f : X ⟶ Y}
  (c : RelativeCellComplex.{w} g f)

open HigherToposTheory.CellTree

attribute [local instance] blockOrder blockSuccOrder blockWellFoundedLT

local notation "Stage" => {j : J // ¬ IsMax j}
local notation "block" => c.attachmentBlock

private def coarseCellLeg (a : c.Cells) {j : J} (h : a.j < j) :
    B a.j a.i ⟶ c.F.obj j :=
  (c.attachCells a.j a.hj).cell a.k ≫ c.F.map (homOfLE (Order.succ_le_of_lt h))

omit [HasColimitsOfSize C] in
@[reassoc]
private theorem coarseCellLeg_map (a : c.Cells) {j k : J} (h : a.j < j) (hjk : j ≤ k) :
    c.coarseCellLeg a h ≫ c.F.map (homOfLE hjk) =
      c.coarseCellLeg a (h.trans_le hjk) := by
  unfold coarseCellLeg
  rw [Category.assoc, ← c.F.map_comp, homOfLE_comp]

omit [HasColimitsOfSize C] in
private theorem coarseExt {j : J} {Z : C} {p q : c.F.obj j ⟶ Z}
    (hbase : c.coarseBase j ≫ p = c.coarseBase j ≫ q)
    (hcell : ∀ (a : c.Cells) (ha : a.j < j),
      c.coarseCellLeg a ha ≫ p = c.coarseCellLeg a ha ≫ q) : p = q := by
  induction j using SuccOrder.limitRecOn with
  | isMin j hj =>
    obtain rfl := hj.eq_bot
    exact (cancel_epi c.isoBot.inv).mp (by simpa [coarseBase] using hbase)
  | succ j hj ih =>
    apply (c.attachCells j hj).hom_ext
    · apply ih
      · simpa only [c.coarseBase_map_assoc] using hbase
      · intro a ha
        simpa only [c.coarseCellLeg_map_assoc] using hcell a (ha.trans_le (Order.le_succ j))
    · intro k
      have e := hcell ⟨j, hj, k⟩ (Order.lt_succ_of_not_isMax hj)
      rwa [coarseCellLeg, show (homOfLE _ : Order.succ j ⟶ Order.succ j) = 𝟙 _ from rfl,
        c.F.map_id, Category.comp_id] at e
  | isSuccLimit j hj ih =>
    apply (c.F.isColimitOfIsWellOrderContinuous j hj).hom_ext
    intro ⟨k, hk⟩
    apply ih k hk
    · change c.coarseBase k ≫ c.F.map (homOfLE hk.le) ≫ p =
        c.coarseBase k ≫ c.F.map (homOfLE hk.le) ≫ q
      simpa only [c.coarseBase_map_assoc] using hbase
    · intro a ha
      change c.coarseCellLeg a ha ≫ c.F.map (homOfLE hk.le) ≫ p =
        c.coarseCellLeg a ha ≫ c.F.map (homOfLE hk.le) ≫ q
      simpa only [c.coarseCellLeg_map_assoc] using hcell a (ha.trans hk)

variable {K : Set c.Cells} (s : Cocone (restrict c.postCellDiagram K))

private abbrev image (a : c.Cells) (ha : a ∈ K) :=
  c.postCellInclusion a ≫ (s.ι.app ⟨a, ha⟩).right

private structure CoarseLift (j : J) (hj : ∀ a : c.Cells, a.j < j → a ∈ K) where
  hom : c.F.obj j ⟶ s.pt.right
  root : c.coarseBase j ≫ hom = s.pt.hom
  cell (a : c.Cells) (ha : a.j < j) : c.coarseCellLeg a ha ≫ hom = c.image s a (hj a ha)

private theorem CoarseLift.comp {j k : J} {hj hk} (p : c.CoarseLift s j hj)
    (q : c.CoarseLift s k hk) (h : j ≤ k) : c.F.map (homOfLE h) ≫ q.hom = p.hom := by
  apply c.coarseExt
  · rw [c.coarseBase_map_assoc, q.root, p.root]
  · intro a ha
    rw [c.coarseCellLeg_map_assoc, q.cell, p.cell]

private theorem image_naturality {a b : c.Cells} (h : a ≤ b) (ha : a ∈ K) (hb : b ∈ K) :
    c.postCellInclusion a ≫ (c.postCellMap h).right ≫ (s.ι.app ⟨b, hb⟩).right =
      c.image s a ha := by
  change c.postCellInclusion a ≫ ((restrict c.postCellDiagram K).map
    (homOfLE h : (⟨a, ha⟩ : K) ⟶ ⟨b, hb⟩) ≫ s.ι.app ⟨b, hb⟩).right = _
  exact congrArg (fun u ↦ c.postCellInclusion a ≫ Under.Hom.right u)
    (s.w (homOfLE h : (⟨a, ha⟩ : K) ⟶ ⟨b, hb⟩))

private theorem CoarseLift.toPostCell {b : c.Cells} (hb : b ∈ K) {h}
    (p : c.CoarseLift s b.j h) :
    (block ⟨b.j, b.hj⟩).partialBase ((block ⟨b.j, b.hj⟩).cellsBefore (c.postCellCut b)) ≫
      (s.ι.app ⟨b, hb⟩).right = p.hom := by
  apply c.coarseExt
  · have hw := Under.w (s.ι.app ⟨b, hb⟩)
    exact (Category.assoc _ _ _).symm.trans (hw.trans p.root.symm)
  · intro a ha
    rw [p.cell]
    have hw := c.image_naturality s (c.cells_le_of_stage_lt ha) (h a ha) hb
    rw [c.postCellMap_across ha, acrossBlocks_right] at hw
    simp only [Category.assoc] at hw
    unfold coarseCellLeg
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (· ≫ _) (c.postCellInclusion_blockToNext a).symm).trans ?_
    exact (Category.assoc _ _ _).trans hw

private def coarseLift (j : J) (hj : ∀ a : c.Cells, a.j < j → a ∈ K) :
    c.CoarseLift s j hj := by
  induction j using SuccOrder.limitRecOn with
  | isMin j h =>
    obtain rfl := h.eq_bot
    refine ⟨c.isoBot.hom ≫ s.pt.hom, by simp [coarseBase], ?_⟩
    intro a ha
    exact (not_lt_of_ge bot_le ha).elim
  | succ j h ih =>
    let p := ih (fun a ha ↦ hj a (ha.trans_le (Order.le_succ j)))
    let b := c.attachCells j h
    let values (k : b.ι) := c.image s ⟨j, h, k⟩ (hj _ (Order.lt_succ_of_not_isMax h))
    have hv (k : b.ι) : b.attachingMap k ≫ p.hom = g j (b.π k) ≫ values k := by
      let a : c.Cells := ⟨j, h, k⟩
      let ha := hj a (Order.lt_succ_of_not_isMax h)
      rw [← p.toPostCell c s ha]
      change b.attachingMap k ≫ b.partialBase (b.cellsBefore (c.postCellCut a)) ≫
        (s.ι.app ⟨a, ha⟩).right = _
      simpa only [values, a, image, postCellInclusion, Category.assoc] using
        (b.partialBase_comm_assoc
          (b.cellsBefore (c.postCellCut a)) ⟨k, b.coe_mem_cellsBefore_succ k⟩
          (s.ι.app ⟨a, ha⟩).right)
    refine ⟨b.desc p.hom values hv, ?_, ?_⟩
    · rw [← c.coarseBase_map (Order.le_succ j), Category.assoc]
      exact (congrArg (c.coarseBase j ≫ ·) (b.comp_desc _ _ _)).trans p.root
    · intro a ha
      rcases lt_or_eq_of_le ((Order.lt_succ_iff_of_not_isMax h).1 ha) with hlt | heq
      · rw [← c.coarseCellLeg_map a hlt (Order.le_succ j), Category.assoc]
        exact (congrArg (c.coarseCellLeg a hlt ≫ ·) (b.comp_desc _ _ _)).trans (p.cell a hlt)
      · obtain ⟨_, h', k⟩ := a
        dsimp at heq
        subst heq
        rw [coarseCellLeg]
        erw [c.F.map_id, Category.comp_id]
        exact b.cell_comp_desc p.hom values hv k
  | isSuccLimit j h ih =>
    let p (k : Set.Iio j) := ih k.val k.property (fun a ha ↦ hj a (ha.trans k.property))
    let cs : Cocone ((Set.principalSegIio j).monotone.functor ⋙ c.F) :=
      ⟨s.pt.right, {
        app := fun k ↦ (p k).hom
        naturality := fun k l m ↦ ((p k).comp c s (p l) (leOfHom m)).trans
          (Category.comp_id _).symm }⟩
    let cl := c.F.isColimitOfIsWellOrderContinuous j h
    have fac (k : Set.Iio j) : c.F.map (homOfLE k.property.le) ≫ cl.desc cs = (p k).hom :=
      cl.fac cs k
    refine ⟨cl.desc cs, ?_, ?_⟩
    · let k : Set.Iio j := ⟨⊥, h.bot_lt⟩
      rw [← c.coarseBase_map k.property.le, Category.assoc, fac]
      exact (p k).root
    · intro a ha
      let k : Set.Iio j := ⟨Order.succ a.j, h.succ_lt_iff.mpr ha⟩
      rw [coarseCellLeg, Category.assoc]
      refine (congrArg ((c.attachCells a.j a.hj).cell a.k ≫ ·) (fac k)).trans ?_
      have e := (p k).cell a (Order.lt_succ_of_not_isMax a.hj)
      rw [coarseCellLeg] at e
      erw [c.F.map_id, Category.comp_id] at e
      exact e

omit [HasColimitsOfSize C] in
private theorem beforePost_le {b : c.Cells}
    (k : (block ⟨b.j, b.hj⟩).cellsBefore (c.postCellCut b)) : k.val ≤ b.k := by
  have h : ((k.val : (block ⟨b.j, b.hj⟩).ι) : WithTop (block ⟨b.j, b.hj⟩).ι) <
      Order.succ (↑b.k) := k.property
  exact WithTop.coe_le_coe.mp ((Order.lt_succ_iff_of_not_isMax
    (not_isMax_of_lt (WithTop.coe_lt_top b.k))).1 h)

private theorem postCellInclusion_blockMap {s' : Stage} {a : (block s').ι}
    {q : WithTop (block s').ι} (h : Order.succ (↑a : WithTop (block s').ι) ≤ q) :
    c.postCellInclusion ⟨s'.val, s'.property, a⟩ ≫ (c.blockMap s' h).right =
      (block s').partialCell ((block s').cellsBefore q)
        ⟨a, (block s').cellsBefore.monotone h ((block s').coe_mem_cellsBefore_succ a)⟩ := by
  rw [blockMap_right, AttachCells.wellOrderedDiagram_map]
  exact (block s').partialCell_transition _ _

/-- The arrow from a post-cell object to a later coarse stage. -/
private def postToCoarse (a : c.Cells) {j : J} (ha : a.j < j) :
    (c.postCellDiagram.obj a).right ⟶ c.F.obj j :=
  c.blockToNext ⟨a.j, a.hj⟩ (c.postCellCut a) ≫ c.F.map (homOfLE (Order.succ_le_of_lt ha))

@[reassoc]
private theorem postCellInclusion_postToCoarse (a : c.Cells) {j : J} (ha : a.j < j) :
    c.postCellInclusion a ≫ c.postToCoarse a ha = c.coarseCellLeg a ha := by
  unfold postToCoarse coarseCellLeg
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (c.postCellInclusion_blockToNext a))

private theorem CoarseLift.onPostCell (hK : IsLowerSet K) {b : c.Cells} {j : J} (hb : b.j < j) {h}
    (p : c.CoarseLift s j h) :
    c.postToCoarse b hb ≫ p.hom = (s.ι.app ⟨b, h b hb⟩).right := by
  let sb : Stage := ⟨b.j, b.hj⟩
  let R := (block sb).cellsBefore (c.postCellCut b)
  let pb := c.coarseLift s b.j (fun a ha ↦ h a (ha.trans hb))
  apply ((block sb).partialAttachCells R).hom_ext
  · change (block sb).partialBase R ≫ c.postToCoarse b hb ≫ p.hom =
      (block sb).partialBase R ≫ (s.ι.app ⟨b, h b hb⟩).right
    rw [pb.toPostCell c s (h b hb)]
    unfold postToCoarse
    simp only [Category.assoc]
    erw [c.partialBase_blockToNext_assoc, ← Category.assoc, ← c.F.map_comp, homOfLE_comp]
    exact pb.comp c s p hb.le
  · intro k
    let a : c.Cells := ⟨b.j, b.hj, k.val⟩
    have hab : a ≤ b := c.cells_le_same_stage (c.beforePost_le k)
    have ha : a ∈ K := hK hab (h b hb)
    have hcut := Order.succ_mono (WithTop.coe_le_coe.mpr (c.beforePost_le k))
    have hl := c.postCellInclusion_blockMap (s' := sb) (a := k.val) hcut
    change (block sb).partialCell R k ≫ c.postToCoarse b hb ≫ p.hom =
      (block sb).partialCell R k ≫ (s.ι.app ⟨b, h b hb⟩).right
    rw [← hl, Category.assoc, Category.assoc]
    have hpost : (c.blockMap sb hcut).right ≫ c.postToCoarse b hb = c.postToCoarse a hb := by
      exact c.blockMap_right_blockToNext_assoc sb hcut _
    erw [reassoc_of% hpost, c.postCellInclusion_postToCoarse_assoc, p.cell a hb]
    rw [← c.postCellMap_within (c.beforePost_le k)]
    exact (c.image_naturality s hab ha (h b hb)).symm

set_option maxHeartbeats 700000 in
/-- The total post-cell cocone is colimiting at the original target. -/
def postCellIsColimit : IsColimit c.postCellCocone := by
  let asUniv (s : Cocone c.postCellDiagram) : Cocone (restrict c.postCellDiagram Set.univ) :=
    s.whisker (show ↥(Set.univ : Set c.Cells) ⥤ c.Cells from
      (show Monotone ((↑) : ↥(Set.univ : Set c.Cells) → c.Cells) from fun _ _ h ↦ h).functor)
  let p (s : Cocone c.postCellDiagram) (j : J) :=
    c.coarseLift (asUniv s) j (fun _ _ ↦ Set.mem_univ _)
  let cs (s : Cocone c.postCellDiagram) : Cocone c.F :=
    ⟨s.pt.right, {
      app := fun j ↦ (p s j).hom
      naturality := fun j k h ↦ ((p s j).comp c (asUniv s) (p s k) (leOfHom h)).trans
        (Category.comp_id _).symm }⟩
  let desc (s : Cocone c.postCellDiagram) : Under.mk f ⟶ s.pt :=
    Under.homMk (c.isColimit.desc (cs s)) (by
      calc
        f ≫ c.isColimit.desc (cs s) =
            (c.coarseBase ⊥ ≫ c.incl.app ⊥) ≫ c.isColimit.desc (cs s) :=
          congrArg (· ≫ _) (c.coarseBase_incl ⊥).symm
        _ = c.coarseBase ⊥ ≫ (p s ⊥).hom :=
          (Category.assoc _ _ _).trans (congrArg (c.coarseBase ⊥ ≫ ·) (c.isColimit.fac (cs s) ⊥))
        _ = _ := (p s ⊥).root)
  have fac (s : Cocone c.postCellDiagram) (b : c.Cells) :
      c.postCellCocone.ι.app b ≫ desc s = s.ι.app b := by
    apply Under.UnderMorphism.ext
    change (c.postCellCocone.ι.app b).right ≫ c.isColimit.desc (cs s) = (s.ι.app b).right
    rw [c.postCellCocone_ι_right, Category.assoc, c.isColimit.fac]
    have h := (p s (Order.succ b.j)).onPostCell c (asUniv s) isLowerSet_univ
      (Order.lt_succ_of_not_isMax b.hj) (b := b)
    unfold postToCoarse at h
    erw [c.F.map_id, Category.comp_id] at h
    exact h
  refine IsColimit.mk desc fac (fun s m hm ↦ ?_)
  apply Under.UnderMorphism.ext
  apply c.hom_ext
  · exact (Under.w m).trans (Under.w (desc s)).symm
  · intro a
    rw [← c.postCellInclusion_comp_cocone a]
    simpa only [Under.comp_right, Category.assoc] using
      congrArg (fun u ↦ c.postCellInclusion a ≫ Under.Hom.right u) ((hm a).trans (fac s a).symm)


omit [HasColimitsOfSize C] in
private theorem cells_stage_mono {a b : c.Cells} (h : a ≤ b) : a.j ≤ b.j := by
  rcases Sigma.Lex.le_def.mp (show c.cellsSigmaEquiv a ≤ c.cellsSigmaEquiv b from h) with
    h | ⟨h, _⟩
  · exact h.le
  · exact (congrArg Subtype.val h).le

omit [HasColimitsOfSize C] in
private theorem cells_lt_within {s' : Stage} {a b : (block s').ι}
    (h : (⟨s'.val, s'.property, a⟩ : c.Cells) < ⟨s'.val, s'.property, b⟩) : a < b := by
  rcases Sigma.Lex.lt_def.mp (show c.cellsSigmaEquiv _ < c.cellsSigmaEquiv _ from h) with
    hlt | ⟨heq, hlt⟩
  · exact (lt_irrefl _ hlt).elim
  · have : heq = rfl := Subsingleton.elim _ _
    rw [this] at hlt
    exact hlt

omit [HasColimitsOfSize C] in
private theorem cells_lt_same_stage {s' : Stage} {a b : (block s').ι} (h : a < b) :
    (⟨s'.val, s'.property, a⟩ : c.Cells) < ⟨s'.val, s'.property, b⟩ :=
  Sigma.Lex.right _ _ h

/-- The cut before the specified original cell. -/
abbrev preCellObj (b : c.Cells) : Under X :=
  c.blockObj ⟨b.j, b.hj⟩ (↑(b.k : (block ⟨b.j, b.hj⟩).ι))

private def preCellLeg {a b : c.Cells} (h : a < b) : c.postCellObj a ⟶ c.preCellObj b := by
  by_cases hs : a.j < b.j
  · exact c.acrossBlocks ⟨a.j, a.hj⟩ ⟨b.j, b.hj⟩ hs _ _
  · have eq := c.cells_stage_eq_of_le_of_not_lt h.le hs
    rcases a with ⟨i, hi, a⟩
    rcases b with ⟨j, hj, b⟩
    obtain rfl : i = j := eq
    exact c.blockMap ⟨i, hi⟩ (Order.succ_le_of_lt (WithTop.coe_lt_coe.mpr
      (c.cells_lt_within (s' := ⟨i, hi⟩) h)))

private theorem preCellLeg_across {a b : c.Cells} (h : a < b) (hs : a.j < b.j) :
    c.preCellLeg h = c.acrossBlocks ⟨a.j, a.hj⟩ ⟨b.j, b.hj⟩ hs _ _ := dite_eq_left hs

private theorem preCellLeg_within {s' : Stage} {a b : (block s').ι} (h : a < b) :
    c.preCellLeg (c.cells_lt_same_stage h) =
      c.blockMap s' (Order.succ_le_of_lt (WithTop.coe_lt_coe.mpr h)) := by
  unfold preCellLeg
  rw [dite_eq_right (lt_irrefl s'.val)]

private theorem preCellLeg_naturality {a b d : c.Cells} (hab : a ≤ b) (hbd : b < d) :
    c.postCellMap hab ≫ c.preCellLeg hbd = c.preCellLeg (hab.trans_lt hbd) := by
  rcases lt_or_eq_of_le (c.cells_stage_mono hbd.le) with hbd' | hbd'
  · have had := (c.cells_stage_mono hab).trans_lt hbd'
    rw [c.preCellLeg_across hbd hbd', c.preCellLeg_across _ had]
    apply Under.UnderMorphism.ext
    rcases lt_or_eq_of_le (c.cells_stage_mono hab) with hab' | hab'
    · rw [c.postCellMap_across hab']
      simp only [Under.comp_right, acrossBlocks_right, Category.assoc,
        partialBase_blockToNext_assoc, ← c.F.map_comp_assoc, homOfLE_comp]
    · rcases a with ⟨i, hi, a⟩
      rcases b with ⟨j, hj, b⟩
      obtain rfl : i = j := hab'
      rw [c.postCellMap_within (c.within_le_of_cells_le (s := ⟨i, hi⟩) hab)]
      simp only [Under.comp_right, acrossBlocks_right, blockMap_right_blockToNext_assoc]
  · rcases b with ⟨j, hj, b⟩
    rcases d with ⟨k, hk, d⟩
    obtain rfl : j = k := hbd'
    rw [c.preCellLeg_within (c.cells_lt_within (s' := ⟨j, hj⟩) hbd)]
    apply Under.UnderMorphism.ext
    rcases lt_or_eq_of_le (c.cells_stage_mono hab) with hab' | hab'
    · have had : a.j < ({ j := j, hj := hk, k := d } : c.Cells).j := hab'
      rw [c.postCellMap_across hab', c.preCellLeg_across (hab.trans_lt hbd) had]
      simp only [Under.comp_right, acrossBlocks_right, Category.assoc,
        partialBase_blockMap_right]
    · rcases a with ⟨i, hi, a⟩
      obtain rfl : i = j := hab'
      rw [c.postCellMap_within (c.within_le_of_cells_le (s := ⟨i, hi⟩) hab),
        c.preCellLeg_within (c.cells_lt_within (s' := ⟨i, hi⟩) (hab.trans_lt hbd))]
      simp only [Under.comp_right, blockMap_right, ← Functor.map_comp, homOfLE_comp]

/-- The canonical pre-cell cocone on all earlier original cells. -/
def preCellCocone (b : c.Cells) : Cocone (restrict c.postCellDiagram (Set.Iio b)) where
  pt := c.preCellObj b
  ι :=
    { app := fun a ↦ c.preCellLeg a.property
      naturality := fun _ d h ↦ (c.preCellLeg_naturality (leOfHom h) d.property).trans
        (Category.comp_id _).symm }

/-- The specified pushout from the pre-cell cut to the post-cell cut. -/
private abbrev preToPost (b : c.Cells) : c.preCellObj b ⟶ c.postCellDiagram.obj b :=
  c.blockMap ⟨b.j, b.hj⟩ (Order.le_succ _)

private theorem preCellLeg_preToPost {a b : c.Cells} (h : a < b) :
    c.preCellLeg h ≫ c.preToPost b = c.postCellDiagram.map (homOfLE h.le) := by
  rcases lt_or_eq_of_le (c.cells_stage_mono h.le) with hs | hs
  · rw [c.preCellLeg_across h hs, c.postCellDiagram_map_homOfLE, c.postCellMap_across hs]
    apply Under.UnderMorphism.ext
    simp only [Under.comp_right, acrossBlocks_right, Category.assoc, partialBase_blockMap_right]
  · rcases a with ⟨i, hi, a⟩
    rcases b with ⟨j, hj, b⟩
    obtain rfl : i = j := hs
    rw [c.preCellLeg_within (c.cells_lt_within (s' := ⟨i, hi⟩) h),
      c.postCellDiagram_map_homOfLE,
      c.postCellMap_within (c.within_le_of_cells_le (s := ⟨i, hi⟩) h.le)]
    apply Under.UnderMorphism.ext
    simp only [Under.comp_right, blockMap_right, ← Functor.map_comp, homOfLE_comp]

private abbrev beforeBlock (b : c.Cells) :=
  (block ⟨b.j, b.hj⟩).cellsBefore (↑(b.k : (block ⟨b.j, b.hj⟩).ι))

omit [HasColimitsOfSize C] in
private theorem mem_beforeBlock {b : c.Cells} (k : c.beforeBlock b) :
    (⟨b.j, b.hj, k.val⟩ : c.Cells) < b :=
  c.cells_lt_same_stage (WithTop.coe_lt_coe.mp k.property)

private theorem preCellGenLeg {b : c.Cells} (k : c.beforeBlock b) :
    c.postCellInclusion ⟨b.j, b.hj, k.val⟩ ≫ (c.preCellLeg (c.mem_beforeBlock k)).right =
      (block ⟨b.j, b.hj⟩).partialCell (c.beforeBlock b) k := by
  rw [c.preCellLeg_within (WithTop.coe_lt_coe.mp k.property)]
  exact c.postCellInclusion_blockMap (s' := ⟨b.j, b.hj⟩) (a := k.val) (q := ↑b.k) _

section CutDescent

variable (b : c.Cells) (s : Cocone (restrict c.postCellDiagram (Set.Iio b)))

private abbrev earlierCoarseLift :=
  c.coarseLift s b.j (fun _ h ↦ c.cells_le_of_stage_lt h |>.lt_of_ne
    (fun eq ↦ h.ne (congrArg Cells.j eq)))

private def preCellDesc : (c.preCellObj b).right ⟶ s.pt.right := by
  let q := c.earlierCoarseLift b s
  let B := block ⟨b.j, b.hj⟩
  let v (k : c.beforeBlock b) := c.image s ⟨b.j, b.hj, k.val⟩ (c.mem_beforeBlock k)
  refine (B.partialAttachCells (c.beforeBlock b)).desc q.hom v (fun k ↦ ?_)
  rw [AttachCells.partialAttachCells_attachingMap]
  let a : c.Cells := ⟨b.j, b.hj, k.val⟩
  let ha := c.mem_beforeBlock k
  rw [← q.toPostCell c s ha]
  exact B.partialBase_comm_assoc (B.cellsBefore (c.postCellCut a))
    ⟨k.val, B.coe_mem_cellsBefore_succ k.val⟩ (s.ι.app ⟨a, ha⟩).right

@[reassoc]
private theorem partialBase_preCellDesc :
    (block ⟨b.j, b.hj⟩).partialBase (c.beforeBlock b) ≫ c.preCellDesc b s =
      (c.earlierCoarseLift b s).hom :=
  by unfold preCellDesc; exact AttachCells.comp_desc _ _ _ _

@[reassoc]
private theorem partialCell_preCellDesc (k : c.beforeBlock b) :
    (block ⟨b.j, b.hj⟩).partialCell (c.beforeBlock b) k ≫ c.preCellDesc b s =
      c.image s ⟨b.j, b.hj, k.val⟩ (c.mem_beforeBlock k) :=
  by unfold preCellDesc; exact AttachCells.cell_comp_desc _ _ _ _ _

end CutDescent

variable (b : c.Cells) in
set_option maxHeartbeats 700000 in
/-- The pre-cell cut is the actual strict-prefix colimit, including when the
prefix is empty. -/
def preCellIsColimit : IsColimit (c.preCellCocone b) := by
  let desc (s : Cocone (restrict c.postCellDiagram (Set.Iio b))) :
      c.preCellObj b ⟶ s.pt :=
    Under.homMk (c.preCellDesc b s) (by
      change (c.coarseBase b.j ≫ (block ⟨b.j, b.hj⟩).partialBase (c.beforeBlock b)) ≫
        c.preCellDesc b s = _
      rw [Category.assoc, c.partialBase_preCellDesc]
      exact (c.earlierCoarseLift b s).root)
  refine IsColimit.mk desc (fun s a ↦ ?_) (fun s p hp ↦ ?_)
  · apply Under.UnderMorphism.ext
    have ha := a.property
    rcases lt_or_eq_of_le (c.cells_stage_mono ha.le) with h | h
    · change (c.preCellLeg a.property).right ≫ c.preCellDesc b s = (s.ι.app a).right
      rw [c.preCellLeg_across a.property h, acrossBlocks_right,
        Category.assoc, Category.assoc, c.partialBase_preCellDesc]
      exact (Category.assoc _ _ _).symm.trans
        ((c.earlierCoarseLift b s).onPostCell c s (IsLowerSet.Iio b) h)
    · rcases a with ⟨⟨i, hi, a⟩, ha⟩
      rcases b with ⟨j, hj, b⟩
      obtain rfl : i = j := h
      let sb : Stage := ⟨i, hi⟩
      have hab := c.cells_lt_within (s' := sb) ha
      let q := Order.succ (↑a : WithTop (block sb).ι)
      have hcut : q ≤ ↑b := Order.succ_le_of_lt (WithTop.coe_lt_coe.mpr hab)
      change (c.preCellLeg ha).right ≫ c.preCellDesc _ s =
        (s.ι.app ⟨⟨i, hi, a⟩, ha⟩).right
      rw [c.preCellLeg_within hab]
      apply ((block sb).partialAttachCells ((block sb).cellsBefore q)).hom_ext
      · change (block sb).partialBase _ ≫ (c.blockMap sb hcut).right ≫ _ =
          (block sb).partialBase _ ≫ _
        rw [c.partialBase_blockMap_right_assoc]
        exact (c.partialBase_preCellDesc ⟨i, hj, b⟩ s).trans
          ((c.earlierCoarseLift _ s).toPostCell c s ha).symm
      · intro k
        let a' : c.Cells := ⟨i, hi, a⟩
        have hxa := c.cells_le_same_stage (c.beforePost_le (b := a') k)
        have hxb := hxa.trans_lt ha
        let k' : c.beforeBlock ⟨i, hi, b⟩ := ⟨k, (block sb).cellsBefore.monotone hcut k.property⟩
        change (block sb).partialCell _ k ≫ (c.blockMap sb hcut).right ≫ _ =
          (block sb).partialCell _ k ≫ _
        rw [blockMap_right, AttachCells.wellOrderedDiagram_map,
          AttachCells.partialCell_transition_assoc]
        change (block sb).partialCell _ k' ≫ c.preCellDesc _ s = _
        erw [c.partialCell_preCellDesc ⟨i, hj, b⟩ s k']
        have hl := c.postCellInclusion_blockMap (s' := sb) (a := k.val)
          (Order.succ_mono (WithTop.coe_le_coe.mpr (c.beforePost_le (b := a') k)))
        rw [← hl, Category.assoc, ← c.postCellMap_within (c.beforePost_le (b := a') k)]
        exact (c.image_naturality s hxa hxb ha).symm
  · apply Under.UnderMorphism.ext
    apply ((block ⟨b.j, b.hj⟩).partialAttachCells (c.beforeBlock b)).hom_ext
    · change (block ⟨b.j, b.hj⟩).partialBase _ ≫ p.right =
        (block ⟨b.j, b.hj⟩).partialBase _ ≫ c.preCellDesc b s
      rw [c.partialBase_preCellDesc]
      apply c.coarseExt
      · exact ((Category.assoc _ _ _).symm.trans (Under.w p)).trans
          (c.earlierCoarseLift b s).root.symm
      · intro a ha
        have hab : a < b := lt_of_le_of_ne (c.cells_le_of_stage_lt ha)
          (fun eq ↦ ha.ne (congrArg Cells.j eq))
        rw [(c.earlierCoarseLift b s).cell]
        have hh := congrArg (fun u ↦ c.postCellInclusion a ≫ Under.Hom.right u)
          (hp ⟨a, hab⟩)
        change c.postCellInclusion a ≫ (c.preCellLeg hab).right ≫ p.right = _ at hh
        rw [c.preCellLeg_across hab ha, acrossBlocks_right] at hh
        unfold coarseCellLeg
        let l := c.blockToNext ⟨a.j, a.hj⟩ (c.postCellCut a)
        have hl : c.postCellInclusion a ≫ l = (block ⟨a.j, a.hj⟩).cell a.k :=
          c.postCellInclusion_blockToNext a
        let rest := c.F.map (homOfLE (Order.succ_le_of_lt ha)) ≫
          (block ⟨b.j, b.hj⟩).partialBase (c.beforeBlock b) ≫ p.right
        exact ((Category.assoc _ _ _).trans
          (congrArg (· ≫ rest) hl.symm)).trans (by simpa only [rest, Category.assoc] using hh)
    · intro k
      change (block ⟨b.j, b.hj⟩).partialCell (c.beforeBlock b) k ≫ p.right =
        (block ⟨b.j, b.hj⟩).partialCell (c.beforeBlock b) k ≫ c.preCellDesc b s
      erw [c.partialCell_preCellDesc, ← c.preCellGenLeg k, Category.assoc]
      exact congrArg (fun u ↦ c.postCellInclusion ⟨b.j, b.hj, k.val⟩ ≫ u.right)
        (hp ⟨_, c.mem_beforeBlock k⟩)

open MorphismProperty in
/-- Regard a relative complex as a linear tree on its original individual cells. -/
def cellTree (S : MorphismProperty C) (hs : ∀ a : c.Cells, S (g a.j a.i)) :
    HigherToposTheory.CellTree S X c.Cells where
  diagram := c.postCellDiagram
  cellSource a := A a.j a.i
  cellTarget a := B a.j a.i
  cell a := g a.j a.i
  cell_mem := hs
  attach a := (block ⟨a.j, a.hj⟩).attachingMap a.k ≫
    (block ⟨a.j, a.hj⟩).partialBase (c.beforeBlock a) ≫
      ((colimit.isColimit _).coconePointUniqueUpToIso (c.preCellIsColimit a)).inv.right
  cellMap := c.postCellInclusion
  isPushout a := by
    let iso := (colimit.isColimit _).coconePointUniqueUpToIso (c.preCellIsColimit a)
    have hm : latchingMap c.postCellDiagram a = iso.hom ≫ c.preToPost a := by
      apply colimit.hom_ext
      intro b
      rw [ι_latchingMap, ← Category.assoc, colimit.comp_coconePointUniqueUpToIso_hom]
      exact (c.preCellLeg_preToPost b.property).symm
    rw [hm, Under.comp_right]
    exact ((block ⟨a.j, a.hj⟩).wellOrderedDiagram_isPushout_succ a.k).of_iso
      (Iso.refl _) (Iso.refl _) ((Under.forget X).mapIso iso.symm) (Iso.refl _)
      (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]; rfl)
      (by simp only [Iso.refl_hom, Category.id_comp, Category.assoc]; rfl)
      (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]; rfl)
      (by simp)

end

end HomotopicalAlgebra.RelativeCellComplex
