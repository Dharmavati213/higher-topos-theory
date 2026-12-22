module

public import HigherToposTheory.Chapter1.CellTreeSaturation
public import Mathlib.AlgebraicTopology.ModelCategory.Opposite
public import Mathlib.CategoryTheory.Limits.Opposites

/-!
# Weak equivalences of ordinal diagrams

[HTT Corollary A.2.9.25](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=864)
(April 9, 2017, printed p. 846, PDF p. 864).

A well-ordered indexing type presents the stages strictly below an ordinal.
To compare direct diagrams, factor the two maps to the target together at
each stage. Both maps into the middle diagram then have cofibrant relative
latching maps. Induction on the stages turns these into trivial cofibrations
when the original comparison is a pointwise weak equivalence. Lifting
against fibrations shows that the two colimit maps to the middle diagram
are trivial cofibrations. Two-out-of-three proves the result on the given
colimit map. Opposition gives the statement on the actual inverse limit.
-/

public section

open CategoryTheory CategoryTheory.Functor Limits HomotopicalAlgebra MorphismProperty
open scoped Classical

universe w v u

namespace HigherToposTheory.OrdinalDiagram

set_option backward.isDefEq.respectTransparency false

private theorem exists_compatible_sections {A : Type w} [LinearOrder A] [WellFoundedLT A]
    (P : A → Type*) (restrict : ∀ {a b}, b < a → P a → P b)
    (extend : ∀ (a) (s : ∀ b, b < a → P b),
      (∀ b c (hc : c < a) (hbc : b < c),
        restrict hbc (s c hc) = s b (hbc.trans hc)) →
      {x : P a // ∀ b (hb : b < a), restrict hb x = s b hb}) :
    ∃ s : ∀ a, P a, ∀ a b (hb : b < a), restrict hb (s a) = s b := by
  classical
  let Valid (a : A) (s : ∀ b, b < a → Option (P b)) :=
    ∃ t : ∀ b, b < a → P b, (∀ b hb, s b hb = some (t b hb)) ∧
      ∀ b c (hc : c < a) (hbc : b < c), restrict hbc (t c hc) = t b (hbc.trans hc)
  let step (a : A) (s : ∀ b, b < a → Option (P b)) : Option (P a) :=
    if h : Valid a s then some (extend a h.choose h.choose_spec.2).val else none
  let wf : WellFounded ((· < ·) : A → A → Prop) := wellFounded_lt
  let s := wf.fix step
  have good (a : A) : ∃ x : P a, s a = some x ∧
      ∀ b (hb : b < a), s b = some (restrict hb x) := by
    apply wf.induction a
    intro c ih
    have hs : Valid c (fun b _ ↦ s b) := by
      refine ⟨fun b hb ↦ (ih b hb).choose, fun b hb ↦ (ih b hb).choose_spec.1, ?_⟩
      intro b d hd hbd
      exact Option.some.inj (((ih d hd).choose_spec.2 b hbd).symm.trans
        (ih b (hbd.trans hd)).choose_spec.1)
    refine ⟨(extend c hs.choose hs.choose_spec.2).val, ?_, ?_⟩
    · change wf.fix step c = _
      rw [WellFounded.fix_eq]
      exact dite_eq_left hs
    · intro b hb
      rw [(extend c hs.choose hs.choose_spec.2).property b hb]
      exact hs.choose_spec.1 b hb
  exact ⟨fun a ↦ (good a).choose, fun a b hb ↦ Option.some.inj
    (((good a).choose_spec.2 b hb).symm.trans (good b).choose_spec.1)⟩

variable {A : Type w} [LinearOrder A] [WellFoundedLT A]
variable {C : Type u} [Category.{v} C] [HasColimitsOfSize.{w,w} C] [ModelCategory C]

private noncomputable def lowerMap {F G : A ⥤ C} (η : F ⟶ G) (a : A) :
    colimit (CellTree.restrict F (Set.Iio a)) ⟶ colimit (CellTree.restrict G (Set.Iio a)) :=
  colim.map (whiskerLeft _ η)

omit [WellFoundedLT A] [ModelCategory C] in
private theorem lower_square {F G : A ⥤ C} (η : F ⟶ G) (a : A) :
    CellTree.latchingMap F a ≫ η.app a = lowerMap η a ≫ CellTree.latchingMap G a := by
  apply colimit.hom_ext
  intro b
  simp [lowerMap, η.naturality]

omit [WellFoundedLT A] [ModelCategory C] in
@[reassoc (attr := simp)]
private theorem ι_lowerMap {F G : A ⥤ C} (η : F ⟶ G) (a : A) (b : Set.Iio a) :
    colimit.ι (CellTree.restrict F (Set.Iio a)) b ≫ lowerMap η a =
      η.app b ≫ colimit.ι (CellTree.restrict G (Set.Iio a)) b :=
  ι_colimMap (whiskerLeft _ η) b

private noncomputable def relativeLatching {F G : A ⥤ C} (η : F ⟶ G) (a : A) :
    pushout (CellTree.latchingMap F a) (lowerMap η a) ⟶ G.obj a :=
  pushout.desc (η.app a) (CellTree.latchingMap G a) (lower_square η a)

omit [WellFoundedLT A] in
@[reassoc (attr := simp)]
private theorem inl_relativeLatching {F G : A ⥤ C} (η : F ⟶ G) (a : A) :
    pushout.inl _ _ ≫ relativeLatching η a = η.app a := by simp [relativeLatching]

omit [WellFoundedLT A] in
@[reassoc (attr := simp)]
private theorem inr_relativeLatching {F G : A ⥤ C} (η : F ⟶ G) (a : A) :
    pushout.inr _ _ ≫ relativeLatching η a = CellTree.latchingMap G a := by
  simp [relativeLatching]

/-- A lift defined on an inclusive prefix, including its two equations on all legs. -/
private structure PrefixLift {F G : A ⥤ C} (η : F ⟶ G)
    (t : Cocone F) (b : Cocone G) (p : t.pt ⟶ b.pt) (a : A) where
  family : ∀ (c : A), c ≤ a → (G.obj c ⟶ t.pt)
  naturality : ∀ c d (hcd : c ≤ d) (hd : d ≤ a),
    G.map (homOfLE hcd) ≫ family d hd = family c (hcd.trans hd)
  left : ∀ c (hc : c ≤ a), η.app c ≫ family c hc = t.ι.app c
  right : ∀ c (hc : c ≤ a), family c hc ≫ p = b.ι.app c

private def PrefixLift.restrict {F G : A ⥤ C} {η : F ⟶ G}
    {t : Cocone F} {b : Cocone G} {p : t.pt ⟶ b.pt}
    {a c : A} (h : c < a) (s : PrefixLift η t b p a) :
    PrefixLift η t b p c where
  family d hd := s.family d (hd.trans h.le)
  naturality d e hde he := s.naturality d e hde (he.trans h.le)
  left d hd := s.left d (hd.trans h.le)
  right d hd := s.right d (hd.trans h.le)

private theorem colimitMap_hasLiftingProperty {F G : A ⥤ C} (η : F ⟶ G)
    {X Y : C} (p : X ⟶ Y) (h : ∀ a, HasLiftingProperty (relativeLatching η a) p) :
    HasLiftingProperty (colimMap η) p := by
  classical
  constructor
  intro f g square
  let t : Cocone F := Cocone.mk X ((colimit.cocone F).ι ≫ (Functor.const A).map f)
  let b : Cocone G := Cocone.mk Y ((colimit.cocone G).ι ≫ (Functor.const A).map g)
  have comm (a : A) : t.ι.app a ≫ p = η.app a ≫ b.ι.app a := by
    change (colimit.ι F a ≫ f) ≫ p = η.app a ≫ colimit.ι G a ≫ g
    rw [Category.assoc, square.w, ← Category.assoc]
    simpa only [Category.assoc] using ι_colimMap_assoc η a g
  have extend (a : A) (s : ∀ c, c < a → PrefixLift η t b p c)
      (hs : ∀ c d (hd : d < a) (hcd : c < d),
        (s d hd).restrict hcd = s c (hcd.trans hd)) :
      {x : PrefixLift η t b p a // ∀ c (hc : c < a), x.restrict hc = s c hc} := by
    have eqLeg (c d : A) (hd : d < a) (hcd : c ≤ d) :
        (s d hd).family c hcd = (s c (hcd.trans_lt hd)).family c le_rfl := by
      rcases hcd.eq_or_lt with rfl | hlt
      · rfl
      · exact congrArg (fun z : PrefixLift η t b p c ↦ z.family c le_rfl) (hs c d hd hlt)
    let u : Cocone (CellTree.restrict G (Set.Iio a)) := Cocone.mk t.pt
      { app := fun c ↦ (s c c.property).family c le_rfl
        naturality := fun c d k ↦ by
          change G.map (homOfLE (leOfHom k)) ≫ (s d d.property).family d le_rfl =
            (s c c.property).family c le_rfl ≫ 𝟙 _
          rw [Category.comp_id, (s d d.property).naturality c d _ le_rfl, eqLeg] }
    let pred := colimit.desc _ u
    have eqPred (c : Set.Iio a) :
        colimit.ι _ c ≫ pred = (s c c.property).family c le_rfl :=
      colimit.ι_desc _ _
    have agree : CellTree.latchingMap F a ≫ t.ι.app a = lowerMap η a ≫ pred := by
      apply colimit.hom_ext
      intro c
      simp only [CellTree.ι_latchingMap_assoc, ι_lowerMap_assoc, eqPred]
      change F.map (homOfLE c.property.le) ≫ t.ι.app a =
        η.app c ≫ (s c c.property).family c le_rfl
      rw [(s c c.property).left c le_rfl]
      exact Cocone.w t _
    let k := pushout.desc (t.ι.app a) pred agree
    have w : CommSq k (relativeLatching η a) p (b.ι.app a) := by
      constructor
      apply pushout.hom_ext
      · simpa [k] using comm a
      · suffices pred ≫ p = CellTree.latchingMap G a ≫ b.ι.app a by
          simpa [k] using this
        apply colimit.hom_ext
        intro c
        simp only [reassoc_of% eqPred, CellTree.ι_latchingMap_assoc]
        rw [(s c c.property).right c le_rfl]
        exact (Cocone.w b _).symm
    let := h a
    let l := w.lift
    let family (c : A) (hc : c ≤ a) : G.obj c ⟶ t.pt :=
      if hca : c < a then (s c hca).family c le_rfl
      else eqToHom (congrArg G.obj (hc.eq_or_lt.resolve_right hca)) ≫ l
    have family_lt (c : A) (hc : c < a) : family c hc.le = (s c hc).family c le_rfl := by
      simp [family, hc]
    have family_top : family a le_rfl = l := by simp [family]
    have leftTop : η.app a ≫ l = t.ι.app a := by
      have hf := congrArg (pushout.inl _ _ ≫ ·) w.fac_left
      simpa only [Category.assoc, inl_relativeLatching_assoc, pushout.inl_desc, l, k] using hf
    have transition (c : A) (hc : c < a) :
        G.map (homOfLE hc.le) ≫ l = (s c hc).family c le_rfl := by
      have hf := congrArg ((colimit.ι (CellTree.restrict G (Set.Iio a)) ⟨c, hc⟩ ≫
        pushout.inr (CellTree.latchingMap F a) (lowerMap η a)) ≫ ·) w.fac_left
      simpa only [Category.assoc, inr_relativeLatching_assoc, CellTree.ι_latchingMap_assoc,
        pushout.inr_desc, eqPred, l, k] using hf
    let next : PrefixLift η t b p a :=
      { family := family
        naturality := fun c d hcd hd ↦ by
          rcases hd.eq_or_lt with rfl | hl
          · rcases hcd.eq_or_lt with rfl | hc
            · simp [family_top]
            · rw [family_top, family_lt c hc]
              exact transition c hc
          · rw [family_lt d hl, family_lt c (hcd.trans_lt hl),
              (s d hl).naturality c d hcd le_rfl, eqLeg]
        left := fun c hc ↦ by
          rcases hc.eq_or_lt with rfl | hl
          · rw [family_top]; exact leftTop
          · rw [family_lt c hl]; exact (s c hl).left c le_rfl
        right := fun c hc ↦ by
          rcases hc.eq_or_lt with rfl | hl
          · rw [family_top]; exact w.fac_right
          · rw [family_lt c hl]; exact (s c hl).right c le_rfl }
    refine ⟨next, fun c hc ↦ ?_⟩
    apply PrefixLift.mk.injEq .. |>.mpr
    funext d hd
    change family d (hd.trans hc.le) = _
    rw [family_lt d (hd.trans_lt hc)]
    exact (eqLeg d c hc hd).symm
  obtain ⟨s, hs⟩ := exists_compatible_sections (PrefixLift η t b p)
    (fun h z ↦ z.restrict h) extend
  let liftCone : Cocone G :=
    Cocone.mk X
      { app := fun a ↦ (s a).family a le_rfl
        naturality := fun c d k ↦ by
          let hcd := leOfHom k
          change G.map k ≫ (s d).family d le_rfl = (s c).family c le_rfl ≫ 𝟙 X
          rw [Category.comp_id]
          have hEq : k = homOfLE hcd := Subsingleton.elim _ _
          rw [hEq, (s d).naturality c d hcd le_rfl]
          rcases hcd.eq_or_lt with rfl | hl
          · rfl
          · exact congrArg (fun z : PrefixLift η t b p c ↦ z.family c le_rfl) (hs d c hl) }
  refine ⟨⟨{ l := colimit.desc _ liftCone, fac_left := ?_, fac_right := ?_ }⟩⟩
  · apply colimit.hom_ext
    intro c
    simpa [liftCone, t] using (s c).left c le_rfl
  · apply colimit.hom_ext
    intro c
    simpa [liftCone, b] using (s c).right c le_rfl


/-- The local data of a simultaneous factorization of two maps, with the
incoming arrows stored together with their sources. -/
private structure FactorStage (F G : A ⥤ C) (a : A) where
  obj : C
  left : F.obj a ⟶ obj
  right : G.obj a ⟶ obj
  out : obj ⟶ G.obj a
  incoming : ∀ _b : Set.Iio a, Σ X : C, (X ⟶ obj)

private def factorArrow {F G : A ⥤ C} {a b : A} (h : a < b)
    (x : FactorStage F G a) (y : FactorStage F G b)
    (he : x.obj = (y.incoming ⟨a, h⟩).1) : x.obj ⟶ y.obj :=
  eqToHom he ≫ (y.incoming ⟨a, h⟩).2

/-- Coherence of all the data indexed by a linearly ordered subdiagram. -/
private structure FactorCoherent {F G : A ⥤ C} {I : Type w} [LinearOrder I]
    (e : I ↪o A) (s : ∀ i, FactorStage F G (e i)) : Prop where
  source : ∀ i j (h : i < j), (s i).obj = ((s j).incoming ⟨e i, e.strictMono h⟩).1
  comp : ∀ i j k (hij : i < j) (hjk : j < k),
    factorArrow (e.strictMono hij) (s i) (s j) (source i j hij) ≫
      factorArrow (e.strictMono hjk) (s j) (s k) (source j k hjk) =
    factorArrow (e.strictMono (hij.trans hjk)) (s i) (s k) (source i k (hij.trans hjk))
  left : ∀ i j (h : i < j),
    F.map (homOfLE (e.monotone h.le)) ≫ (s j).left =
      (s i).left ≫ factorArrow (e.strictMono h) (s i) (s j) (source i j h)
  right : ∀ i j (h : i < j),
    G.map (homOfLE (e.monotone h.le)) ≫ (s j).right =
      (s i).right ≫ factorArrow (e.strictMono h) (s i) (s j) (source i j h)
  out : ∀ i j (h : i < j),
    factorArrow (e.strictMono h) (s i) (s j) (source i j h) ≫ (s j).out =
      (s i).out ≫ G.map (homOfLE (e.monotone h.le))

private abbrev FactorCoherent.diagram {F G : A ⥤ C} {I : Type w} [LinearOrder I]
    {e : I ↪o A} {s : ∀ i, FactorStage F G (e i)} (v : FactorCoherent e s) : I ⥤ C where
  obj i := (s i).obj
  map {i j} f := if h : i < j then factorArrow (e.strictMono h) (s i) (s j) (v.source i j h)
    else eqToHom (congrArg (fun k ↦ (s k).obj) ((leOfHom f).eq_or_lt.resolve_right h))
  map_id i := by simp
  map_comp {i j k} f g := by
    rcases (leOfHom f).eq_or_lt with rfl | hf
    · have e : f = 𝟙 _ := Subsingleton.elim _ _
      subst f
      rw [Category.id_comp]
      simp
    rcases (leOfHom g).eq_or_lt with rfl | hg
    · have e : g = 𝟙 _ := Subsingleton.elim _ _
      subst g
      rw [Category.comp_id]
      simp
    simpa only [dite_eq_left hf, dite_eq_left hg, dite_eq_left (hf.trans hg)] using
      (v.comp i j k hf hg).symm

omit [WellFoundedLT A] [HasColimitsOfSize.{w,w} C] [ModelCategory C] in
private theorem FactorCoherent.map_lt {F G : A ⥤ C} {I : Type w} [LinearOrder I]
    {e : I ↪o A} {s : ∀ i, FactorStage F G (e i)} (v : FactorCoherent e s)
    {i j : I} (h : i < j) :
    v.diagram.map (homOfLE h.le) = factorArrow (e.strictMono h) (s i) (s j) (v.source i j h) :=
  dite_eq_left h

private abbrev FactorCoherent.leftNat {F G : A ⥤ C} {I : Type w} [LinearOrder I]
    {e : I ↪o A} {s : ∀ i, FactorStage F G (e i)} (v : FactorCoherent e s) :
    e.monotone.functor ⋙ F ⟶ v.diagram where
  app i := (s i).left
  naturality i j f := by
    rcases (leOfHom f).eq_or_lt with rfl | h
    · rw [show f = 𝟙 i from Subsingleton.elim _ _]
      simp [FactorCoherent.diagram]
    change _ = (s i).left ≫ v.diagram.map (homOfLE h.le)
    rw [v.map_lt h]
    exact v.left i j h

private abbrev FactorCoherent.rightNat {F G : A ⥤ C} {I : Type w} [LinearOrder I]
    {e : I ↪o A} {s : ∀ i, FactorStage F G (e i)} (v : FactorCoherent e s) :
    e.monotone.functor ⋙ G ⟶ v.diagram where
  app i := (s i).right
  naturality i j f := by
    rcases (leOfHom f).eq_or_lt with rfl | h
    · rw [show f = 𝟙 i from Subsingleton.elim _ _]
      simp [FactorCoherent.diagram]
    change _ = (s i).right ≫ v.diagram.map (homOfLE h.le)
    rw [v.map_lt h]
    exact v.right i j h

private abbrev FactorCoherent.outNat {F G : A ⥤ C} {I : Type w} [LinearOrder I]
    {e : I ↪o A} {s : ∀ i, FactorStage F G (e i)} (v : FactorCoherent e s) :
    v.diagram ⟶ e.monotone.functor ⋙ G where
  app i := (s i).out
  naturality i j f := by
    rcases (leOfHom f).eq_or_lt with rfl | h
    · rw [show f = 𝟙 i from Subsingleton.elim _ _]
      simp [FactorCoherent.diagram]
    change v.diagram.map (homOfLE h.le) ≫ _ = _
    rw [v.map_lt h]
    exact v.out i j h

private abbrev predEmbedding (a : A) : Set.Iio a ↪o A where
  toFun := Subtype.val
  inj' := Subtype.val_injective
  map_rel_iff' := Iff.rfl

private noncomputable def FactorCoherent.coneLeg {F G : A ⥤ C} {a : A}
    {s : ∀ i : Set.Iio a, FactorStage F G i} (v : FactorCoherent (predEmbedding a) s) :
    colimit v.diagram ⟶ G.obj a :=
  colimMap v.outNat ≫ CellTree.latchingMap G a

private structure FactorBoundary {F G : A ⥤ C} (η : F ⟶ G) {a : A}
    (s : ∀ i : Set.Iio a, FactorStage F G i) : Prop where
  coherent : FactorCoherent (predEmbedding a) s
  facLeft : ∀ b, (s b).left ≫ (s b).out = η.app b
  facRight : ∀ b, (s b).right ≫ (s b).out = 𝟙 (G.obj b)

private noncomputable abbrev FactorBoundary.leftPushout {F G : A ⥤ C} {η : F ⟶ G}
    {a : A} {s : ∀ i : Set.Iio a, FactorStage F G i} (v : FactorBoundary η s) :=
  pushout (CellTree.latchingMap F a) (colimMap v.coherent.leftNat)

private noncomputable abbrev FactorBoundary.rightPushout {F G : A ⥤ C} {η : F ⟶ G}
    {a : A} {s : ∀ i : Set.Iio a, FactorStage F G i} (v : FactorBoundary η s) :=
  pushout (CellTree.latchingMap G a) (colimMap v.coherent.rightNat)

private noncomputable abbrev FactorBoundary.leftLeg {F G : A ⥤ C} {η : F ⟶ G}
    {a : A} {s : ∀ i : Set.Iio a, FactorStage F G i} (v : FactorBoundary η s) :
    colimit v.coherent.diagram ⟶ v.leftPushout := pushout.inr _ _

private noncomputable abbrev FactorBoundary.rightLeg {F G : A ⥤ C} {η : F ⟶ G}
    {a : A} {s : ∀ i : Set.Iio a, FactorStage F G i} (v : FactorBoundary η s) :
    colimit v.coherent.diagram ⟶ v.rightPushout := pushout.inr _ _

private noncomputable def FactorBoundary.source {F G : A ⥤ C} {η : F ⟶ G}
    {a : A} {s : ∀ i : Set.Iio a, FactorStage F G i} (v : FactorBoundary η s) :
    pushout v.leftLeg v.rightLeg ⟶ G.obj a := by
  let c := v.coherent.coneLeg
  have leftComm :
      CellTree.latchingMap F a ≫ η.app a = colimMap v.coherent.leftNat ≫ c := by
    apply colimit.hom_ext
    intro b
    simp only [CellTree.ι_latchingMap_assoc, ι_colimMap_assoc, c,
      FactorCoherent.coneLeg, FactorCoherent.leftNat, FactorCoherent.outNat]
    rw [← Category.assoc ((s b).left), v.facLeft b, CellTree.ι_latchingMap]
    exact η.naturality _
  have rightComm :
      CellTree.latchingMap G a ≫ 𝟙 (G.obj a) = colimMap v.coherent.rightNat ≫ c := by
    apply colimit.hom_ext
    intro b
    simp only [CellTree.ι_latchingMap_assoc, ι_colimMap_assoc, c,
      FactorCoherent.coneLeg, FactorCoherent.rightNat, FactorCoherent.outNat]
    rw [← Category.assoc ((s b).right), v.facRight b, Category.id_comp,
      CellTree.ι_latchingMap, Category.comp_id]
  exact pushout.desc (pushout.desc (η.app a) c leftComm) (pushout.desc (𝟙 _) c rightComm)
    (by simp only [pushout.inr_desc])

private noncomputable def FactorBoundary.factor {F G : A ⥤ C} {η : F ⟶ G}
    {a : A} {s : ∀ i : Set.Iio a, FactorStage F G i} (v : FactorBoundary η s) :=
  factorizationData (cofibrations C) (trivialFibrations C) v.source

private noncomputable abbrev FactorBoundary.intoLeft {F G : A ⥤ C} {η : F ⟶ G}
    {a : A} {s : ∀ i : Set.Iio a, FactorStage F G i} (v : FactorBoundary η s) :
    v.leftPushout ⟶ v.factor.Z := pushout.inl _ _ ≫ v.factor.i

private noncomputable abbrev FactorBoundary.intoRight {F G : A ⥤ C} {η : F ⟶ G}
    {a : A} {s : ∀ i : Set.Iio a, FactorStage F G i} (v : FactorBoundary η s) :
    v.rightPushout ⟶ v.factor.Z := pushout.inr _ _ ≫ v.factor.i

private noncomputable def FactorBoundary.next {F G : A ⥤ C} {η : F ⟶ G}
    {a : A} {s : ∀ i : Set.Iio a, FactorStage F G i} (v : FactorBoundary η s) :
    FactorStage F G a where
  obj := v.factor.Z
  left := pushout.inl _ _ ≫ v.intoLeft
  right := pushout.inl _ _ ≫ v.intoRight
  out := v.factor.p
  incoming b := ⟨(s b).obj, colimit.ι v.coherent.diagram b ≫ v.leftLeg ≫ v.intoLeft⟩

omit [WellFoundedLT A] in
private theorem FactorBoundary.left_fac {F G : A ⥤ C} {η : F ⟶ G}
    {a : A} {s : ∀ i : Set.Iio a, FactorStage F G i} (v : FactorBoundary η s) :
    v.next.left ≫ v.next.out = η.app a := by
  simp only [FactorBoundary.next, Category.assoc, MapFactorizationData.fac,
    FactorBoundary.source, pushout.inl_desc]

omit [WellFoundedLT A] in
private theorem FactorBoundary.right_fac {F G : A ⥤ C} {η : F ⟶ G}
    {a : A} {s : ∀ i : Set.Iio a, FactorStage F G i} (v : FactorBoundary η s) :
    v.next.right ≫ v.next.out = 𝟙 (G.obj a) := by
  simp only [FactorBoundary.next, Category.assoc, MapFactorizationData.fac,
    FactorBoundary.source, pushout.inl_desc, pushout.inr_desc]

omit [WellFoundedLT A] in
private theorem FactorBoundary.incoming_eq {F G : A ⥤ C} {η : F ⟶ G}
    {a : A} {s : ∀ i : Set.Iio a, FactorStage F G i} (v : FactorBoundary η s)
    (b : Set.Iio a) :
    (v.next.incoming b).2 = colimit.ι v.coherent.diagram b ≫ v.rightLeg ≫ v.intoRight := by
  change _ ≫ v.leftLeg ≫ pushout.inl _ _ ≫ v.factor.i =
    _ ≫ v.rightLeg ≫ pushout.inr _ _ ≫ v.factor.i
  rw [pushout.condition_assoc]

omit [WellFoundedLT A] in
private theorem FactorBoundary.natLeft {F G : A ⥤ C} {η : F ⟶ G}
    {a : A} {s : ∀ i : Set.Iio a, FactorStage F G i} (v : FactorBoundary η s)
    (b : Set.Iio a) :
    F.map (homOfLE b.property.le) ≫ v.next.left = (s b).left ≫ (v.next.incoming b).2 := by
  change F.map _ ≫ pushout.inl _ _ ≫ v.intoLeft =
    (s b).left ≫ colimit.ι v.coherent.diagram b ≫ v.leftLeg ≫ v.intoLeft
  rw [← ι_colimMap_assoc v.coherent.leftNat b, ← pushout.condition_assoc,
    CellTree.ι_latchingMap_assoc]

omit [WellFoundedLT A] in
private theorem FactorBoundary.natRight {F G : A ⥤ C} {η : F ⟶ G}
    {a : A} {s : ∀ i : Set.Iio a, FactorStage F G i} (v : FactorBoundary η s)
    (b : Set.Iio a) :
    G.map (homOfLE b.property.le) ≫ v.next.right = (s b).right ≫ (v.next.incoming b).2 := by
  rw [v.incoming_eq b]
  change G.map _ ≫ pushout.inl _ _ ≫ v.intoRight =
    (s b).right ≫ colimit.ι v.coherent.diagram b ≫ v.rightLeg ≫ v.intoRight
  rw [← ι_colimMap_assoc v.coherent.rightNat b, ← pushout.condition_assoc,
    CellTree.ι_latchingMap_assoc]

omit [WellFoundedLT A] in
private theorem FactorBoundary.natOut {F G : A ⥤ C} {η : F ⟶ G}
    {a : A} {s : ∀ i : Set.Iio a, FactorStage F G i} (v : FactorBoundary η s)
    (b : Set.Iio a) :
    (v.next.incoming b).2 ≫ v.next.out = (s b).out ≫ G.map (homOfLE b.property.le) := by
  simp only [FactorBoundary.next, FactorBoundary.source, Category.assoc,
    MapFactorizationData.fac, pushout.inl_desc, pushout.inr_desc, FactorCoherent.coneLeg,
    ι_colimMap_assoc, CellTree.ι_latchingMap]

private def FactorStage.default {F G : A ⥤ C} (η : F ⟶ G) (a : A) : FactorStage F G a where
  obj := G.obj a
  left := η.app a
  right := 𝟙 _
  out := 𝟙 _
  incoming b := ⟨G.obj b, G.map (homOfLE b.property.le)⟩

private noncomputable def factors {F G : A ⥤ C} (η : F ⟶ G) (a : A) : FactorStage F G a :=
  (show WellFounded ((· < ·) : A → A → Prop) from wellFounded_lt).fix
    (fun j old ↦
      if h : FactorBoundary η (fun b : Set.Iio j ↦ old b b.property)
      then h.next else FactorStage.default η j) a

private theorem factors_eq {F G : A ⥤ C} (η : F ⟶ G) (a : A)
    (h : FactorBoundary η (fun b : Set.Iio a ↦ factors η b)) :
    factors η a = h.next := by
  unfold factors at ⊢
  rw [WellFounded.fix_eq]
  exact dite_eq_left h

omit [WellFoundedLT A] in
/-- Earlier factorization stages determine the strict predecessor diagram. -/
private theorem coherent_of_built {F G : A ⥤ C} (η : F ⟶ G)
    (s : ∀ a, FactorStage F G a) {I : Type w} [LinearOrder I] (e : I ↪o A)
    (built : ∀ j, ∃ v : FactorBoundary η (fun b : Set.Iio (e j) ↦ s b),
      s (e j) = v.next) : FactorCoherent e (fun i ↦ s (e i)) := by
  have source (i j : I) (h : i < j) :
      (s (e i)).obj = ((s (e j)).incoming ⟨e i, e.strictMono h⟩).1 := by
    obtain ⟨v, hv⟩ := built j
    rw [hv]
    rfl
  refine ⟨source, ?_, ?_, ?_, ?_⟩
  · intro i j k hij hjk
    obtain ⟨v, hv⟩ := built k
    have aux (z : FactorStage F G (e k)) (hz : z = v.next)
        (hj : (s (e j)).obj = (z.incoming ⟨e j, e.strictMono hjk⟩).1)
        (hi : (s (e i)).obj = (z.incoming ⟨e i, e.strictMono (hij.trans hjk)⟩).1) :
        factorArrow (e.strictMono hij) _ _ (source i j hij) ≫
          factorArrow (e.strictMono hjk) _ z hj =
          factorArrow (e.strictMono (hij.trans hjk)) _ z hi := by
      subst z
      let i' : Set.Iio (e k) := ⟨e i, e.strictMono (hij.trans hjk)⟩
      let j' : Set.Iio (e k) := ⟨e j, e.strictMono hjk⟩
      have hh : i' < j' := e.strictMono hij
      have w := colimit.w_assoc v.coherent.diagram (homOfLE hh.le)
        (v.leftLeg ≫ v.intoLeft)
      rw [v.coherent.map_lt hh] at w
      simp only [factorArrow, FactorBoundary.next, eqToHom_refl, Category.id_comp]
      change factorArrow (e.strictMono hij) (s (e i)) (s (e j)) (source i j hij) ≫
          (colimit.ι v.coherent.diagram j' ≫ v.leftLeg ≫ v.intoLeft) =
          colimit.ι v.coherent.diagram i' ≫ v.leftLeg ≫ v.intoLeft
      exact w
    exact aux _ hv _ _
  · intro i j hij
    obtain ⟨v, hv⟩ := built j
    have aux (z : FactorStage F G (e j)) (hz : z = v.next)
        (hi : (s (e i)).obj = (z.incoming ⟨e i, e.strictMono hij⟩).1) :
        F.map (homOfLE (e.monotone hij.le)) ≫ z.left =
          (s (e i)).left ≫ factorArrow (e.strictMono hij) _ z hi := by
      subst z
      simpa only [factorArrow, FactorBoundary.next, eqToHom_refl, Category.id_comp] using
        v.natLeft ⟨e i, e.strictMono hij⟩
    exact aux _ hv _
  · intro i j hij
    obtain ⟨v, hv⟩ := built j
    have aux (z : FactorStage F G (e j)) (hz : z = v.next)
        (hi : (s (e i)).obj = (z.incoming ⟨e i, e.strictMono hij⟩).1) :
        G.map (homOfLE (e.monotone hij.le)) ≫ z.right =
          (s (e i)).right ≫ factorArrow (e.strictMono hij) _ z hi := by
      subst z
      simpa only [factorArrow, FactorBoundary.next, eqToHom_refl, Category.id_comp] using
        v.natRight ⟨e i, e.strictMono hij⟩
    exact aux _ hv _
  · intro i j hij
    obtain ⟨v, hv⟩ := built j
    have aux (z : FactorStage F G (e j)) (hz : z = v.next)
        (hi : (s (e i)).obj = (z.incoming ⟨e i, e.strictMono hij⟩).1) :
        factorArrow (e.strictMono hij) _ z hi ≫ z.out =
          (s (e i)).out ≫ G.map (homOfLE (e.monotone hij.le)) := by
      subst z
      simpa only [factorArrow, FactorBoundary.next, eqToHom_refl, Category.id_comp] using
        v.natOut ⟨e i, e.strictMono hij⟩
    exact aux _ hv _

private theorem factors_built {F G : A ⥤ C} (η : F ⟶ G) (a : A) :
    ∃ v : FactorBoundary η (fun b : Set.Iio a ↦ factors η b), factors η a = v.next := by
  have wf : WellFounded ((· < ·) : A → A → Prop) := wellFounded_lt
  apply wf.induction a
  intro j ih
  have v : FactorBoundary η (fun b : Set.Iio j ↦ factors η b) := by
    refine ⟨coherent_of_built η (factors η) (predEmbedding j) (fun b ↦ ih b b.property), ?_, ?_⟩
    · intro b
      obtain ⟨v, hv⟩ := ih b b.property
      rw [hv]
      exact v.left_fac
    · intro b
      obtain ⟨v, hv⟩ := ih b b.property
      rw [hv]
      exact v.right_fac
  exact ⟨v, factors_eq η j v⟩

omit [WellFoundedLT A] in
private theorem FactorBoundary.cofLeft {F G : A ⥤ C} {η : F ⟶ G}
    {a : A} {s : ∀ i : Set.Iio a, FactorStage F G i} (v : FactorBoundary η s)
    (hG : Cofibration (CellTree.latchingMap G a)) : Cofibration v.intoLeft := by
  have hj : (cofibrations C) v.rightLeg :=
    (cofibrations C).of_isPushout (IsPushout.of_hasPushout _ _).flip hG.mem
  have hi : (cofibrations C) (pushout.inl v.leftLeg v.rightLeg) :=
    (cofibrations C).of_isPushout (IsPushout.of_hasPushout _ _) hj
  exact (cofibration_iff _).2 ((cofibrations C).comp_mem _ _ hi v.factor.hi)

omit [WellFoundedLT A] in
private theorem FactorBoundary.cofRight {F G : A ⥤ C} {η : F ⟶ G}
    {a : A} {s : ∀ i : Set.Iio a, FactorStage F G i} (v : FactorBoundary η s)
    (hF : Cofibration (CellTree.latchingMap F a)) : Cofibration v.intoRight := by
  have hi : (cofibrations C) v.leftLeg :=
    (cofibrations C).of_isPushout (IsPushout.of_hasPushout _ _).flip hF.mem
  have hj : (cofibrations C) (pushout.inr v.leftLeg v.rightLeg) :=
    (cofibrations C).of_isPushout (IsPushout.of_hasPushout _ _).flip hi
  exact (cofibration_iff _).2 ((cofibrations C).comp_mem _ _ hj v.factor.hi)

private theorem exists_comparison_factorization {F G : A ⥤ C} (η : F ⟶ G)
    (hF : ∀ a, Cofibration (CellTree.latchingMap F a))
    (hG : ∀ a, Cofibration (CellTree.latchingMap G a)) :
    ∃ (H : A ⥤ C) (i : F ⟶ H) (j : G ⟶ H) (p : H ⟶ G),
      i ≫ p = η ∧ j ≫ p = 𝟙 G ∧ (∀ a, WeakEquivalence (p.app a)) ∧
        (∀ a, Cofibration (relativeLatching i a)) ∧ (∀ a, Cofibration (relativeLatching j a)) := by
  let v := coherent_of_built η (factors η) (OrderIso.refl A).toOrderEmbedding (factors_built η)
  let H := v.diagram
  let i : F ⟶ H := v.leftNat
  let j : G ⟶ H := v.rightNat
  let p : H ⟶ G := v.outNat
  have fac (a : A) :
      i.app a ≫ p.app a = η.app a ∧ j.app a ≫ p.app a = 𝟙 _ ∧
      WeakEquivalence (p.app a) := by
    obtain ⟨q, hq⟩ := factors_built η a
    have aux (x : FactorStage F G a) (hx : x = q.next) :
        x.left ≫ x.out = η.app a ∧ x.right ≫ x.out = 𝟙 _ ∧ WeakEquivalence x.out := by
      subst x
      exact ⟨q.left_fac, q.right_fac, (weakEquivalence_iff _).2 q.factor.hp.2⟩
    exact aux _ hq
  have cofibrant (a : A) :
      Cofibration (relativeLatching i a) ∧ Cofibration (relativeLatching j a) := by
    obtain ⟨q, hq⟩ := factors_built η a
    let e : H.obj a ≅ q.next.obj := eqToIso (congrArg FactorStage.obj hq)
    have comparison (b : Set.Iio a) :
        H.map (homOfLE b.property.le) ≫ e.hom = (q.next.incoming b).2 := by
      have hb := v.source b a b.property
      have aux (x : FactorStage F G a) (hx : (factors η b).obj = (x.incoming b).1)
          (hx' : x = q.next) :
          factorArrow b.property (factors η b) x hx ≫ eqToHom (congrArg FactorStage.obj hx') =
            (q.next.incoming b).2 := by
        subst x
        simp [factorArrow]
      exact (congrArg (· ≫ e.hom) (v.map_lt b.property)).trans (aux _ hb hq)
    have hleft : i.app a ≫ e.hom = q.next.left := by
      have aux (x : FactorStage F G a) (hx : x = q.next) :
          x.left ≫ eqToHom (congrArg FactorStage.obj hx) = q.next.left := by
        subst x
        simp
      exact aux _ hq
    have hright : j.app a ≫ e.hom = q.next.right := by
      have aux (x : FactorStage F G a) (hx : x = q.next) :
          x.right ≫ eqToHom (congrArg FactorStage.obj hx) = q.next.right := by
        subst x
        simp
      exact aux _ hq
    have hlatch : CellTree.latchingMap H a ≫ e.hom = q.leftLeg ≫ q.intoLeft := by
      apply colimit.hom_ext
      intro b
      rw [CellTree.ι_latchingMap_assoc, comparison]
      rfl
    have hratch : CellTree.latchingMap H a ≫ e.hom = q.rightLeg ≫ q.intoRight := by
      apply colimit.hom_ext
      intro b
      rw [CellTree.ι_latchingMap_assoc, comparison, q.incoming_eq]
      rfl
    have leftComparison : relativeLatching i a ≫ e.hom = q.intoLeft := by
      apply pushout.hom_ext
      · rw [inl_relativeLatching_assoc, hleft]
        rfl
      · rw [inr_relativeLatching_assoc, hlatch]
        rfl
    have rightComparison : relativeLatching j a ≫ e.hom = q.intoRight := by
      apply pushout.hom_ext
      · rw [inl_relativeLatching_assoc, hright]
        rfl
      · rw [inr_relativeLatching_assoc, hratch]
        rfl
    constructor
    · rw [cofibration_iff, ← (cofibrations C).cancel_right_of_respectsIso _ e.hom,
        leftComparison]
      exact (q.cofLeft (hG a)).mem
    · rw [cofibration_iff, ← (cofibrations C).cancel_right_of_respectsIso _ e.hom,
        rightComparison]
      exact (q.cofRight (hF a)).mem
  exact ⟨H, i, j, p, NatTrans.ext (funext (fun a ↦ (fac a).1)),
    NatTrans.ext (funext (fun a ↦ (fac a).2.1)), fun a ↦ (fac a).2.2,
    fun a ↦ (cofibrant a).1, fun a ↦ (cofibrant a).2⟩


private def nestedPred (a : A) (b : Set.Iio a) : Set.Iio b ≃o Set.Iio b.val where
  toFun c := ⟨c.val.val, c.property⟩
  invFun c := ⟨⟨c, c.property.trans b.property⟩, c.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private noncomputable def nestedColimit (F : A ⥤ C) (a : A) (b : Set.Iio a) :
    colimit (CellTree.restrict (CellTree.restrict F (Set.Iio a)) (Set.Iio b)) ≅
      colimit (CellTree.restrict F (Set.Iio b.val)) :=
  HasColimit.isoOfEquivalence (nestedPred a b).equivalence (Iso.refl _)

omit [WellFoundedLT A] [ModelCategory C] in
@[reassoc (attr := simp)]
private theorem ι_nestedColimit (F : A ⥤ C) (a : A) (b : Set.Iio a) (c : Set.Iio b) :
    colimit.ι (CellTree.restrict (CellTree.restrict F (Set.Iio a)) (Set.Iio b)) c ≫
      (nestedColimit F a b).hom = colimit.ι (CellTree.restrict F (Set.Iio b.val)) ((nestedPred a b) c) := by
  rw [nestedColimit, HasColimit.ι_isoOfEquivalence_hom]
  exact Category.id_comp _

omit [WellFoundedLT A] in
private theorem restriction_trivialLatching {F G : A ⥤ C} (η : F ⟶ G)
    (a : A) (b : Set.Iio a) (h : trivialCofibrations C (relativeLatching η b.val)) :
    trivialCofibrations C
      (relativeLatching (whiskerLeft (predEmbedding a).monotone.functor η) b) := by
  let B := Set.Iio a
  let j := whiskerLeft (predEmbedding a).monotone.functor η
  let eF := nestedColimit F a b
  let eG := nestedColimit G a b
  have hF : CellTree.latchingMap (CellTree.restrict F B) b ≫ 𝟙 _ =
      eF.hom ≫ CellTree.latchingMap F b.val := by
    apply colimit.hom_ext
    intro c
    rw [CellTree.ι_latchingMap_assoc, Category.comp_id, ι_nestedColimit_assoc, CellTree.ι_latchingMap]
    rfl
  have hη : lowerMap j b ≫ eG.hom = eF.hom ≫ lowerMap η b.val := by
    apply colimit.hom_ext
    intro c
    rw [ι_lowerMap_assoc, ι_nestedColimit, ι_nestedColimit_assoc, ι_lowerMap]
    rfl
  let m := pushout.map _ _ _ _ (𝟙 (F.obj b.val)) eG.hom eF.hom hF hη
  let : IsIso m := by dsimp only [m]; infer_instance
  have he : m ≫ relativeLatching η b.val = relativeLatching j b := by
    apply pushout.hom_ext
    · simp only [m, pushout.map, pushout.inl_desc_assoc, Category.id_comp,
        inl_relativeLatching]
      rfl
    · simp only [m, pushout.map, pushout.inr_desc_assoc, Category.assoc,
        inr_relativeLatching]
      apply colimit.hom_ext
      intro c
      dsimp only [eG]
      rw [ι_nestedColimit_assoc, CellTree.ι_latchingMap, CellTree.ι_latchingMap]
      rfl
  rw [← he]
  exact (trivialCofibrations C).comp_mem _ _ (of_isIso _ m) h

private theorem colimit_trivial_of_relative {F G : A ⥤ C} (η : F ⟶ G)
    (h : ∀ a, trivialCofibrations C (relativeLatching η a)) :
    trivialCofibrations C (colimMap η) := by
  rw [← fibrations_llp]
  intro X Y p hp
  apply colimitMap_hasLiftingProperty
  intro a
  have ha := h a
  rw [← fibrations_llp] at ha
  exact ha p hp

private theorem relative_trivial_of_pointwise {F G : A ⥤ C} (η : F ⟶ G)
    (hC : ∀ a, Cofibration (relativeLatching η a))
    (hW : ∀ a, WeakEquivalence (η.app a)) :
    ∀ a, trivialCofibrations C (relativeLatching η a) := by
  have wf : WellFounded ((· < ·) : A → A → Prop) := wellFounded_lt
  intro a
  apply wf.induction a
  intro b ih
  have hLower : trivialCofibrations C (lowerMap η b) :=
    colimit_trivial_of_relative (whiskerLeft (predEmbedding b).monotone.functor η)
      (fun c ↦ restriction_trivialLatching η b c (ih c c.property))
  have hLeg : trivialCofibrations C
      (pushout.inl (CellTree.latchingMap F b) (lowerMap η b)) :=
    (trivialCofibrations C).of_isPushout (IsPushout.of_hasPushout _ _) hLower
  let : WeakEquivalence (pushout.inl (CellTree.latchingMap F b) (lowerMap η b)) :=
    (weakEquivalence_iff _).2 hLeg.2
  let := hW b
  have hRel : WeakEquivalence (relativeLatching η b) :=
    weakEquivalence_of_precomp_of_fac (inl_relativeLatching η b)
  exact ⟨(hC b).mem, hRel.mem⟩

/-- HTT Corollary A.2.9.25(1). The colimit map is induced by the given
pointwise weak equivalence of latching-cofibrant diagrams. -/
theorem weakEquivalence_colimitMap {F G : A ⥤ C} (η : F ⟶ G)
    (hF : ∀ a, Cofibration (CellTree.latchingMap F a))
    (hG : ∀ a, Cofibration (CellTree.latchingMap G a))
    (hη : ∀ a, WeakEquivalence (η.app a)) : WeakEquivalence (colimMap η) := by
  obtain ⟨H, i, j, p, hi, hj, hp, hCi, hCj⟩ := exists_comparison_factorization η hF hG
  have hWi (a : A) : WeakEquivalence (i.app a) := by
    let := hη a
    let := hp a
    exact weakEquivalence_of_postcomp_of_fac (congrArg (fun z : F ⟶ G ↦ z.app a) hi)
  have hWj (a : A) : WeakEquivalence (j.app a) := by
    let := hp a
    have e : j.app a ≫ p.app a = 𝟙 (G.obj a) := congrArg (fun z : G ⟶ G ↦ z.app a) hj
    exact weakEquivalence_of_postcomp_of_fac e
  let : WeakEquivalence (colimMap i) := (weakEquivalence_iff _).2
    (colimit_trivial_of_relative i (relative_trivial_of_pointwise i hCi hWi)).2
  let : WeakEquivalence (colimMap j) := (weakEquivalence_iff _).2
    (colimit_trivial_of_relative j (relative_trivial_of_pointwise j hCj hWj)).2
  have eqj : colimMap j ≫ colimMap p = 𝟙 (colimit G) := by
    change colim.map j ≫ colim.map p = _
    rw [← Functor.map_comp, hj]
    exact colim.map_id G
  let : WeakEquivalence (colimMap p) := weakEquivalence_of_precomp_of_fac eqj
  have eqi : colimMap i ≫ colimMap p = colimMap η := by
    change colim.map i ≫ colim.map p = colim.map η
    rw [← Functor.map_comp, hi]
  rw [← eqi]
  infer_instance


section InverseDiagrams

open Opposite

variable [HasLimitsOfSize.{w,w} C]

/-- The inverse subdiagram at the strict predecessors of `a`. -/
abbrev predecessors (F : Aᵒᵖ ⥤ C) (a : A) : (Set.Iio a)ᵒᵖ ⥤ C :=
  (show Monotone ((↑) : Set.Iio a → A) from fun _ _ h ↦ h).functor.op ⋙ F

/-- The canonical comparison from the value at `a` to its strict predecessor limit. -/
noncomputable def matchingMap (F : Aᵒᵖ ⥤ C) (a : A) :
    F.obj (op a) ⟶ limit (predecessors F a) :=
  limit.lift _ (Cone.mk _ {
    app := fun b : (Set.Iio a)ᵒᵖ ↦ F.map (homOfLE b.unop.property.le).op
    naturality := fun b c f ↦ by
      change 𝟙 _ ≫ F.map (homOfLE c.unop.property.le).op =
        F.map (homOfLE b.unop.property.le).op ≫ F.map (homOfLE (leOfHom f.unop)).op
      rw [Category.id_comp, ← Functor.map_comp]
      rfl })

omit [WellFoundedLT A] [ModelCategory C] [HasColimitsOfSize.{w,w} C] in
@[reassoc (attr := simp)]
theorem matchingMap_π (F : Aᵒᵖ ⥤ C) (a : A) (b : (Set.Iio a)ᵒᵖ) :
    matchingMap F a ≫ limit.π (predecessors F a) b =
      F.map (homOfLE b.unop.property.le).op :=
  limit.lift_π _ _

omit [WellFoundedLT A] [HasColimitsOfSize.{w,w} C] in
private theorem cofibration_latching_rightOp (F : Aᵒᵖ ⥤ C) (a : A)
    (h : Fibration (matchingMap F a)) :
    Cofibration (CellTree.latchingMap F.rightOp a) := by
  let e := colimitRightOpIsoUnopLimit (predecessors F a)
  have he : CellTree.latchingMap F.rightOp a = e.hom ≫ (matchingMap F a).op := by
    apply colimit.hom_ext
    intro b
    rw [CellTree.ι_latchingMap]
    change _ = colimit.ι (predecessors F a).rightOp b ≫
      (colimitRightOpIsoUnopLimit (predecessors F a)).hom ≫ (matchingMap F a).op
    rw [ι_comp_colimitRightOpIsoUnopLimit_hom_assoc, ← op_comp, matchingMap_π]
    rfl
  let : Cofibration (matchingMap F a).op := (cofibration_op_iff _).2 h
  rw [he]
  infer_instance

omit [HasColimitsOfSize.{w,w} C] in
/-- HTT Corollary A.2.9.25(2), on the limit map of the given inverse diagrams. -/
theorem weakEquivalence_limitMap {F G : Aᵒᵖ ⥤ C} (η : F ⟶ G)
    (hF : ∀ a, Fibration (matchingMap F a)) (hG : ∀ a, Fibration (matchingMap G a))
    (hη : ∀ a, WeakEquivalence (η.app a)) : WeakEquivalence (limMap η) := by
  let eF := colimitRightOpIsoUnopLimit F
  let eG := colimitRightOpIsoUnopLimit G
  have he : colimMap η.rightOp ≫ eF.hom = eG.hom ≫ (limMap η).op := by
    apply colimit.hom_ext
    intro a
    rw [ι_colimMap_assoc, ι_comp_colimitRightOpIsoUnopLimit_hom,
      ι_comp_colimitRightOpIsoUnopLimit_hom_assoc]
    change (η.app (op a)).op ≫ (limit.π F (op a)).op = _
    rw [← op_comp, ← op_comp, limMap_π]
  let : WeakEquivalence (colimMap η.rightOp) :=
    weakEquivalence_colimitMap η.rightOp
      (fun a ↦ cofibration_latching_rightOp G a (hG a))
      (fun a ↦ cofibration_latching_rightOp F a (hF a))
      (fun a ↦ (weakEquivalences_op_iff _).2 (hη (op a)))
  let : WeakEquivalence (colimMap η.rightOp ≫ eF.hom) := inferInstance
  let : WeakEquivalence (eG.hom ≫ (limMap η).op) := he ▸ ‹_›
  exact (weakEquivalences_op_iff _).1 (weakEquivalence_of_precomp eG.hom _)

end InverseDiagrams

end HigherToposTheory.OrdinalDiagram
