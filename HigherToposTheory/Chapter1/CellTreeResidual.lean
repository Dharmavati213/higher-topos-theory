module

public import HigherToposTheory.Chapter1.CellTreeSaturation
import all HigherToposTheory.Chapter1.CellTreeSaturation

/-!
# Residual cell trees

[HTT Remark A.1.5.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=818)
(April 2017, printed p. 800). Taking a lower subtree as the new root leaves the
same generating cells at the remaining vertices.
-/

@[expose] public section

open CategoryTheory Limits

universe w v u

namespace HigherToposTheory.CellTree

variable {C : Type u} [Category.{v} C] [HasColimitsOfSize.{w,w} C]
  {A : Type w} [PartialOrder A] {X : C}

/-- The lower set contributing to a residual vertex. -/
abbrev residualStage (B : Set A) (a : A) : Set A := B ∪ Set.Iic a

variable (F : A ⥤ Under X) (B : Set A)

/-- The residual diagram at a vertex outside `B`, with the structural map from
the original colimit of `B` to the colimit of `B ∪ Iic a`. -/
noncomputable abbrev residualDiagram : ↥(Bᶜ) ⥤ Under (colimit (restrict F B)).right where
  obj a := Under.mk (inclusion F (Set.subset_union_left : B ⊆ residualStage B a)).right
  map {a b} f :=
    Under.homMk (inclusion F (Set.union_subset_union Set.Subset.rfl
      (Set.Iic_subset_Iic.mpr (leOfHom f)) : residualStage B a ⊆ residualStage B b)).right (by
        change (inclusion F _).right ≫ (inclusion F _).right = (inclusion F _).right
        rw [← Under.comp_right, inclusion_comp])
  map_id a := by
    apply Under.UnderMorphism.ext
    change (inclusion F (Set.Subset.rfl : residualStage B a ⊆ residualStage B a)).right = 𝟙 _
    rw [inclusion_refl, Under.id_right]
  map_comp f g := by
    apply Under.UnderMorphism.ext
    change (inclusion F _).right = (inclusion F _).right ≫ (inclusion F _).right
    rw [← Under.comp_right, inclusion_comp]

variable {B} {E : Set A} (hBE : B ⊆ E) (hE : IsLowerSet E)
  (hB : IsLowerSet B)

include hBE hE in
/-- A residual stage lies in any lower set containing its base and its vertex. -/
theorem residualStage_subset {a : A} (ha : a ∈ E) : residualStage B a ⊆ E :=
  Set.union_subset hBE (fun _ hb ↦ hE hb ha)

/-- The canonical cocone on the residual vertices belonging to a larger lower
set `E`. Its point is the original colimit of `E` under the colimit of `B`. -/
noncomputable abbrev residualCocone {R : Set ↥(Bᶜ)} (hR : ∀ j : ↥(Bᶜ), j ∈ R ↔ j.val ∈ E) :
    Cocone (restrict (residualDiagram F B) R) where
  pt := Under.mk (inclusion F hBE).right
  ι :=
    { app j := Under.homMk
        (show (colimit (restrict F (residualStage B j.val.val))).right ⟶
          (colimit (restrict F E)).right from
          (inclusion F (residualStage_subset hBE hE ((hR _).mp j.property))).right)
        (by
          change (inclusion F _).right ≫ (inclusion F _).right = (inclusion F hBE).right
          rw [← Under.comp_right, inclusion_comp])
      naturality i j f := by
        apply Under.UnderMorphism.ext
        change (inclusion F _).right ≫ (inclusion F _).right = (inclusion F _).right ≫ 𝟙 _
        rw [Category.comp_id, ← Under.comp_right, inclusion_comp] }

/-- Restricting to residual vertices in a lower set still computes its original
colimit, now with its canonical map from the colimit of the base. -/
noncomputable def isColimit_residualCocone {R : Set ↥(Bᶜ)}
    (hR : ∀ j : ↥(Bᶜ), j ∈ R ↔ j.val ∈ E) :
    IsColimit (residualCocone F hBE hE hR) := by
  classical
  let liftIndex (b : E) (hb : b.val ∉ B) : R :=
    ⟨⟨b.val, hb⟩, (hR _).mpr b.property⟩
  let stagePoint (b : E) : residualStage B b.val :=
    ⟨b.val, Or.inr le_rfl⟩
  let leg (s : Cocone (restrict (residualDiagram F B) R))
      (b : E) : (F.obj b.val).right ⟶ s.pt.right :=
    if hb : b.val ∈ B then (colimit.ι (restrict F B) ⟨b.val, hb⟩).right ≫ s.pt.hom
    else (colimit.ι (restrict F (residualStage B b.val)) (stagePoint b)).right ≫
      (s.ι.app (liftIndex b hb)).right
  have leg_eq (s : Cocone (restrict (residualDiagram F B) R))
      (b : E) (j : R) (hb : b.val ∈ residualStage B j.val.val) :
      leg s b = (colimit.ι (restrict F (residualStage B j.val.val)) ⟨b.val, hb⟩).right ≫
        (s.ι.app j).right := by
    by_cases h : b.val ∈ B
    · have hj := Under.w (s.ι.app j)
      change (inclusion F (Set.subset_union_left : B ⊆ residualStage B j.val.val)).right ≫
        (s.ι.app j).right = s.pt.hom at hj
      simp only [leg, dite_eq_left h]
      rw [← hj, ← Category.assoc, ← Under.comp_right, ι_inclusion]
    · have hle : b.val ≤ j.val.val := hb.resolve_left h
      have hj := congrArg (fun k ↦ k.right) (s.w (homOfLE hle : liftIndex b h ⟶ j))
      change (inclusion F (Set.union_subset_union Set.Subset.rfl
        (Set.Iic_subset_Iic.mpr hle) : residualStage B b.val ⊆ residualStage B j.val.val)).right ≫
        (s.ι.app j).right = (s.ι.app (liftIndex b h)).right at hj
      simp only [leg, dite_eq_right h]
      rw [← hj, ← Category.assoc, ← Under.comp_right, ι_inclusion]
  let extend (s : Cocone (restrict (residualDiagram F B) R)) : Cocone (restrict F E) :=
    { pt := Under.mk ((colimit (restrict F B)).hom ≫ s.pt.hom)
      ι :=
        { app b := Under.homMk (leg s b) (by
            by_cases h : b.val ∈ B
            · simp only [leg, dite_eq_left h, Under.w_assoc]
              rfl
            · simp only [leg, dite_eq_right h]
              change ((restrict F (residualStage B b.val)).obj (stagePoint b)).hom ≫
                (colimit.ι (restrict F (residualStage B b.val)) (stagePoint b)).right ≫
                  (s.ι.app (liftIndex b h)).right =
                (colimit (restrict F B)).hom ≫ s.pt.hom
              rw [Under.w_assoc (colimit.ι (restrict F (residualStage B b.val)) (stagePoint b))]
              have hj := Under.w (s.ι.app (liftIndex b h))
              change (inclusion F (Set.subset_union_left : B ⊆ residualStage B b.val)).right ≫
                (s.ι.app (liftIndex b h)).right = s.pt.hom at hj
              rw [← Under.w_assoc (inclusion F (Set.subset_union_left :
                B ⊆ residualStage B b.val)), hj])
          naturality i j f := by
            apply Under.UnderMorphism.ext
            have hij : i.val ≤ j.val := leOfHom f
            change (F.map (homOfLE hij)).right ≫ leg s j = leg s i ≫ 𝟙 _
            rw [Category.comp_id]
            by_cases h : j.val ∈ B
            · simp only [leg, dite_eq_left h, dite_eq_left (hB hij h)]
              rw [← Category.assoc, ← Under.comp_right]
              rw [show F.map (homOfLE hij) ≫ colimit.ι (restrict F B) ⟨j.val, h⟩ =
                colimit.ι (restrict F B) ⟨i.val, hB hij h⟩
                from colimit.w (restrict F B) (homOfLE hij :
                  (⟨i.val, hB hij h⟩ : B) ⟶ ⟨j.val, h⟩)]
            · rw [leg_eq s j (liftIndex j h) (Or.inr le_rfl),
                leg_eq s i (liftIndex j h) (Or.inr hij)]
              dsimp only [liftIndex]
              rw [← Category.assoc, ← Under.comp_right]
              rw [show F.map (homOfLE hij) ≫ colimit.ι
                  (restrict F (residualStage B j.val)) ⟨j.val, Or.inr le_rfl⟩ =
                colimit.ι (restrict F (residualStage B j.val)) ⟨i.val, Or.inr hij⟩ from
                colimit.w (restrict F (residualStage B j.val)) (homOfLE hij :
                  (⟨i.val, Or.inr hij⟩ : residualStage B j.val) ⟶ ⟨j.val, Or.inr le_rfl⟩)] } }
  let desc (s : Cocone (restrict (residualDiagram F B) R)) :
      (residualCocone F hBE hE hR).pt ⟶ s.pt :=
    Under.homMk (colimit.desc (restrict F E) (extend s)).right (by
      have h : inclusion F hBE ≫ colimit.desc (restrict F E) (extend s) =
          Under.homMk s.pt.hom (by rfl) := by
        apply colimit.hom_ext
        intro b
        rw [ι_inclusion_assoc, colimit.ι_desc]
        apply Under.UnderMorphism.ext
        change leg s ⟨b.val, hBE b.property⟩ = (colimit.ι (restrict F B) b).right ≫ s.pt.hom
        simp only [leg, dite_eq_left b.property]
      exact congrArg (fun k ↦ k.right) h)
  refine IsColimit.mk desc (fun s j ↦ ?_) (fun s f hf ↦ ?_)
  · apply Under.UnderMorphism.ext
    change (inclusion F (residualStage_subset hBE hE ((hR _).mp j.property))).right ≫
      (colimit.desc (restrict F E) (extend s)).right = (s.ι.app j).right
    · let inc := residualStage_subset hBE hE ((hR j.val).mp j.property)
      have h : inclusion F inc ≫ colimit.desc (restrict F E) (extend s) =
          Under.homMk (X := X) (s.ι.app j).right (by
            change (colimit (restrict F (residualStage B j.val.val))).hom ≫
              (s.ι.app j).right = _
            have hj := Under.w (s.ι.app j)
            change (inclusion F (Set.subset_union_left :
              B ⊆ residualStage B j.val.val)).right ≫ (s.ι.app j).right = s.pt.hom at hj
            rw [← Under.w_assoc (inclusion F (Set.subset_union_left :
              B ⊆ residualStage B j.val.val)), hj]
            rfl) := by
        apply colimit.hom_ext
        intro b
        rw [ι_inclusion_assoc, colimit.ι_desc]
        apply Under.UnderMorphism.ext
        change leg s ⟨b.val, inc b.property⟩ = _
        rw [leg_eq s _ j b.property]
        rfl
      exact congrArg (fun k ↦ k.right) h
  · apply Under.UnderMorphism.ext
    let f' : colimit (restrict F E) ⟶ (extend s).pt :=
      Under.homMk f.right (by
        have hr := Under.w f
        change (inclusion F hBE).right ≫ f.right = s.pt.hom at hr
        rw [← Under.w_assoc (inclusion F hBE), hr]
        rfl)
    have h : f' = colimit.desc (restrict F E) (extend s) := by
      apply colimit.hom_ext
      intro b
      rw [colimit.ι_desc]
      apply Under.UnderMorphism.ext
      change (colimit.ι (restrict F E) b).right ≫ f.right = leg s b
      by_cases hb : b.val ∈ B
      · have hr := Under.w f
        change (inclusion F hBE).right ≫ f.right = s.pt.hom at hr
        simp only [leg, dite_eq_left hb]
        rw [← hr, ← Category.assoc, ← Under.comp_right, ι_inclusion]
      · let j := liftIndex b hb
        have h := congrArg (fun k ↦ k.right) (hf j)
        change (inclusion F (residualStage_subset hBE hE ((hR _).mp j.property))).right ≫
          f.right = (s.ι.app j).right at h
        rw [leg_eq s b j (Or.inr le_rfl), ← h]
        dsimp only [j, liftIndex]
        rw [← Category.assoc, ← Under.comp_right, ι_inclusion]
    exact congrArg (fun k ↦ k.right) h

section Latching

include hB in
/-- The union of the base and the strict predecessor set is a lower set. -/
theorem isLowerSet_residualStrictStage (a : A) : IsLowerSet (B ∪ Set.Iio a) := by
  intro i j hij hj
  rcases hj with hj | hj
  · exact Or.inl (hB hij hj)
  · exact Or.inr (lt_of_le_of_lt hij hj)

/-- The actual cocone on the strict residual predecessors of `a`, with point
the original colimit on `B ∪ Iio a`. -/
noncomputable abbrev residualLatchingCocone (a : ↥(Bᶜ)) :
    Cocone (restrict (residualDiagram F B) (Set.Iio a)) :=
  residualCocone F (E := B ∪ Set.Iio a.val) Set.subset_union_left
    (isLowerSet_residualStrictStage hB a.val) (fun j ↦
      ⟨fun h ↦ Or.inr h, fun h ↦ h.resolve_left j.property⟩)

/-- The chosen residual latching object is isomorphic to the displayed original
colimit through the actual vertex inclusions. -/
noncomputable def residualLatchingIso (a : ↥(Bᶜ)) :
    colimit (restrict (residualDiagram F B) (Set.Iio a)) ≅
      (residualLatchingCocone F hB a).pt :=
  colimit.isoColimitCocone ⟨residualLatchingCocone F hB a,
    isColimit_residualCocone F Set.subset_union_left (isLowerSet_residualStrictStage hB a.val) hB _⟩

/-- Every vertex from the strict stage belongs to the stage with its top vertex. -/
theorem strictStage_subset_stage (a : A) :
    B ∪ Set.Iio a ⊆ residualStage B a :=
  Set.union_subset_union Set.Subset.rfl (fun _ h ↦ h.le)

/-- Under the latching comparison, the latching map is induced by the inclusion
`B ∪ Iio a ⊆ B ∪ Iic a`. -/
theorem residualLatchingMap_right (a : ↥(Bᶜ)) :
    (latchingMap (residualDiagram F B) a).right =
      (residualLatchingIso F hB a).hom.right ≫
        (inclusion F (strictStage_subset_stage (B := B) a.val)).right := by
  let incl : (residualLatchingCocone F hB a).pt ⟶ (residualDiagram F B).obj a :=
    Under.homMk (inclusion F (strictStage_subset_stage (B := B) a.val)).right (by
      change (inclusion F _).right ≫ (inclusion F _).right = (inclusion F _).right
      rw [← Under.comp_right, inclusion_comp])
  change _ = ((residualLatchingIso F hB a).hom ≫ incl).right
  apply congrArg Under.Hom.right
  apply colimit.hom_ext
  intro j
  rw [ι_latchingMap, ← Category.assoc]
  have hj : colimit.ι _ j ≫ (residualLatchingIso F hB a).hom =
      (residualLatchingCocone F hB a).ι.app j :=
    colimit.isoColimitCocone_ι_hom _ j
  rw [hj]
  apply Under.UnderMorphism.ext
  change (inclusion F _).right = (inclusion F _).right ≫ (inclusion F _).right
  rw [← Under.comp_right, inclusion_comp]

end Latching

section Tree

variable [WellFoundedLT A] {S : MorphismProperty C} (T : CellTree S X A)

omit [WellFoundedLT A] in
private theorem insert_strictStage (a : A) :
    insert a (B ∪ Set.Iio a) = residualStage B a := by
  ext b
  simp only [Set.mem_insert_iff, Set.mem_union, residualStage, Set.mem_Iic, Set.mem_Iio]
  constructor
  · rintro (rfl | hb | hb)
    · exact Or.inr le_rfl
    · exact Or.inl hb
    · exact Or.inr hb.le
  · rintro (hb | hb)
    · exact Or.inr (Or.inl hb)
    · rcases lt_or_eq_of_le hb with hlt | he
      · exact Or.inr (Or.inr hlt)
      · exact Or.inl he

/-- HTT Remark A.1.5.5. The residual tree across a lower subset has the
original generating morphism at every remaining vertex. -/
noncomputable def residual :
    CellTree S (colimit (restrict T.diagram B)).right ↥(Bᶜ) where
  diagram := residualDiagram T.diagram B
  cellSource a := T.cellSource a.val
  cellTarget a := T.cellTarget a.val
  cell a := T.cell a.val
  cell_mem a := T.cell_mem a.val
  attach a := T.attach a.val ≫
    (inclusion T.diagram (Set.subset_union_right : Set.Iio a.val ⊆ B ∪ Set.Iio a.val)).right ≫
      (residualLatchingIso T.diagram hB a).inv.right
  cellMap a := T.cellMap a.val ≫
    (colimit.ι (restrict T.diagram (residualStage B a.val)) ⟨a.val, Or.inr le_rfl⟩).right
  isPushout a := by
    let E := B ∪ Set.Iio a.val
    have ha : a.val ∉ E := fun h ↦ h.elim a.property (lt_irrefl _)
    have hpred : Set.Iio a.val ⊆ E := Set.subset_union_right
    have h := (T.isPushout a.val).paste_vert
      ((isPushout_adjoin T.diagram (isLowerSet_residualStrictStage hB a.val) ha hpred).map (Under.forget X))
    have he : insert a.val E = residualStage B a.val := insert_strictStage a.val
    let e : colimit (restrict T.diagram (insert a.val E)) ≅
        colimit (restrict T.diagram (residualStage B a.val)) :=
      { hom := inclusion T.diagram he.le
        inv := inclusion T.diagram he.ge
        hom_inv_id := by rw [inclusion_comp, inclusion_refl]
        inv_hom_id := by rw [inclusion_comp, inclusion_refl] }
    refine h.of_iso (Iso.refl _) (Iso.refl _)
      ((Under.forget _).mapIso (residualLatchingIso T.diagram hB a).symm)
      ((Under.forget X).mapIso e) (by simp) ?_ ?_ ?_
    · simp [Category.assoc]
    · change (T.cellMap a.val ≫ (colimit.ι (restrict T.diagram (insert a.val E))
        ⟨a.val, Set.mem_insert _ _⟩).right) ≫ e.hom.right =
        𝟙 _ ≫ (T.cellMap a.val ≫
          (colimit.ι (restrict T.diagram (residualStage B a.val)) ⟨a.val, Or.inr le_rfl⟩).right)
      rw [Category.id_comp, Category.assoc, ← Under.comp_right]
      rw [show e.hom = inclusion T.diagram he.le from rfl, ι_inclusion]
    · change (inclusion T.diagram (Set.subset_insert a.val E)).right ≫ e.hom.right =
        (residualLatchingIso T.diagram hB a).inv.right ≫ (latchingMap (residualDiagram T.diagram B) a).right
      rw [residualLatchingMap_right T.diagram hB, ← Under.comp_right]
      change (inclusion T.diagram (Set.subset_insert a.val E) ≫ inclusion T.diagram he.le).right =
        (residualLatchingIso T.diagram hB a).inv.right ≫
          (residualLatchingIso T.diagram hB a).hom.right ≫
            (inclusion T.diagram (strictStage_subset_stage a.val)).right
      have hi : (residualLatchingIso T.diagram hB a).inv.right ≫
          (residualLatchingIso T.diagram hB a).hom.right = 𝟙 _ := by
        rw [← Under.comp_right, Iso.inv_hom_id, Under.id_right]
      rw [← Category.assoc (residualLatchingIso T.diagram hB a).inv.right, hi,
        Category.id_comp, inclusion_comp]

end Tree

end HigherToposTheory.CellTree
