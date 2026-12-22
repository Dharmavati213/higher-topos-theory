module

public import HigherToposTheory.Chapter3.OrdinaryIsofibration
public import Mathlib.AlgebraicTopology.ModelCategory.Basic
public import Mathlib.CategoryTheory.Category.Cat.Colimit
public import Mathlib.CategoryTheory.Category.Cat.Limit

/-!
# The ordinary model structure on Cat (HTT Remark A.3.2.8)

The two factorizations use a full reindexing over a sum of object types and the
isomorphism comma category. Both are built with Mathlib's induced category.
-/

@[expose] public section

namespace HigherToposTheory.OrdinaryCat

open CategoryTheory HomotopicalAlgebra

universe u

/-- The weak equivalences are the fully faithful and essentially surjective functors. -/
def equivalences : MorphismProperty Cat.{u, u} := fun _ _ F => F.toFunctor.IsEquivalence

/-- The fibrations are the ordinary isofibrations of Definition A.3.2.7. -/
def isofibrations : MorphismProperty Cat.{u, u} := fun _ _ F => IsIsofibration F.toFunctor

/-- The cofibrations are the functors injective on objects. -/
def objectInjections : MorphismProperty Cat.{u, u} := fun _ _ F =>
  Function.Injective F.toFunctor.obj

instance : equivalences.{u}.HasTwoOutOfThreeProperty where
  comp_mem f g hf hg := by
    let : f.toFunctor.IsEquivalence := hf
    let : g.toFunctor.IsEquivalence := hg
    change (f.toFunctor ⋙ g.toFunctor).IsEquivalence
    infer_instance
  of_postcomp f g hg hfg := by
    let : g.toFunctor.IsEquivalence := hg
    let : (f.toFunctor ⋙ g.toFunctor).IsEquivalence := hfg
    exact Functor.isEquivalence_of_comp_right f.toFunctor g.toFunctor
  of_precomp f g hf hfg := by
    let : f.toFunctor.IsEquivalence := hf
    let : (f.toFunctor ⋙ g.toFunctor).IsEquivalence := hfg
    exact Functor.isEquivalence_of_comp_left f.toFunctor g.toFunctor

private theorem strictSurjective {C D : Cat.{u, u}} {F : C ⟶ D}
    (h : (isofibrations ⊓ equivalences) F) : Function.Surjective F.toFunctor.obj := by
  let : F.toFunctor.IsEquivalence := h.2
  intro y
  obtain ⟨x, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := F.toFunctor) y
  obtain ⟨x', hx', _, _⟩ := h.1 x y e
  exact ⟨x', hx'⟩

private theorem isIsofibration_of_surjective {C D : Type*} [Category* C] [Category* D]
    {F : C ⥤ D} (ff : F.FullyFaithful) (hs : Function.Surjective F.obj) :
    IsIsofibration F := by
  intro x y e
  obtain ⟨x', rfl⟩ := hs y
  exact ⟨x', rfl, ff.preimageIso e, by simp⟩

section Factorizations

variable {C D : Cat.{u, u}} (F : C ⟶ D)

private def sumProjection : C ⊕ D → D := Sum.elim F.toFunctor.obj id

private def enlarge : C ⥤ InducedCategory D (sumProjection F) where
  obj := Sum.inl
  map f := InducedCategory.homMk (F.toFunctor.map f)
  map_id x := InducedCategory.hom_ext (F.toFunctor.map_id x)
  map_comp f g := InducedCategory.hom_ext (F.toFunctor.map_comp f g)

instance : MorphismProperty.HasFactorization objectInjections.{u}
    (isofibrations ⊓ equivalences) where
  nonempty_mapFactorizationData F := by
    let p := inducedFunctor (sumProjection F)
    have hs : Function.Surjective p.obj := fun y => ⟨Sum.inr y, rfl⟩
    exact ⟨{
      Z := Cat.of (InducedCategory _ (sumProjection F))
      i := (enlarge F).toCatHom
      p := p.toCatHom
      fac := Cat.ext (Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl))
      hi := Sum.inl_injective
      hp := ⟨isIsofibration_of_surjective (fullyFaithfulInducedFunctor _) hs,
        { faithful := (fullyFaithfulInducedFunctor (sumProjection F)).faithful
          full := (fullyFaithfulInducedFunctor (sumProjection F)).full
          essSurj := ⟨fun y => ⟨Sum.inr y, ⟨Iso.refl y⟩⟩⟩ }⟩ }⟩

/-- An object of the isomorphism comma category consists of an object of each category
and an isomorphism from the image of the first to the second. -/
private structure PathObject where
  source : C
  target : D
  iso : F.toFunctor.obj source ≅ target

private abbrev Path := InducedCategory C (PathObject.source (F := F))

private def pathInclusion : C ⥤ Path F where
  obj x := ⟨x, F.toFunctor.obj x, Iso.refl _⟩
  map f := ⟨f⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private def pathProjection : Path F ⥤ D where
  obj x := x.target
  map {x y} f := x.iso.inv ≫ F.toFunctor.map f.hom ≫ y.iso.hom
  map_id x := by simp
  map_comp f g := by simp

instance : MorphismProperty.HasFactorization (objectInjections.{u} ⊓ equivalences)
    isofibrations where
  nonempty_mapFactorizationData F := by
    let ff : (pathInclusion F).FullyFaithful := { preimage := fun f => f.hom }
    refine ⟨{
      Z := Cat.of (Path F)
      i := (pathInclusion F).toCatHom
      p := (pathProjection F).toCatHom
      fac := Cat.ext (Functor.hext (fun _ => rfl) (fun _ _ f => by
        change (𝟙 _ ≫ F.toFunctor.map f ≫ 𝟙 _) ≍ F.toFunctor.map f
        simp))
      hi := ⟨fun _ _ h => congrArg PathObject.source h, ?_⟩
      hp := ?_ }⟩
    · exact {
        full := ff.full
        faithful := ff.faithful
        essSurj := ⟨fun x => ⟨x.source, ⟨InducedCategory.isoMk (Iso.refl _)⟩⟩⟩ }
    · intro x y e
      change x.target ≅ y at e
      refine ⟨⟨x.source, y, x.iso ≪≫ e⟩, rfl, InducedCategory.isoMk (Iso.refl _), ?_⟩
      change (x.iso.inv ≫ F.toFunctor.map (𝟙 _) ≫ (x.iso ≪≫ e).hom) ≫ 𝟙 _ = e.hom
      rw [F.toFunctor.map_id x.source, Category.id_comp, Category.comp_id]
      change x.iso.inv ≫ x.iso.hom ≫ e.hom = e.hom
      rw [Iso.inv_hom_id_assoc]

end Factorizations

section Lifting

variable {A B X Y : Cat.{u, u}} {i : A ⟶ B} {p : X ⟶ Y} {f : A ⟶ X} {g : B ⟶ Y}

/-- Extend a dependent choice on the image of an injection. -/
private theorem extendChoices {α β : Type*} {j : α → β} (hj : Function.Injective j)
    {P : β → Type*} (onImage : ∀ a, P (j a)) (everywhere : ∀ b, Nonempty (P b)) :
    ∃ c : ∀ b, P b, ∀ a, c (j a) = onImage a := by
  classical
  let c (b : β) : P b :=
    if h : ∃ a, j a = b then h.choose_spec ▸ onImage h.choose
    else Classical.choice (everywhere b)
  refine ⟨c, fun a => ?_⟩
  have h : ∃ a', j a' = j a := ⟨a, rfl⟩
  have transport (a' : α) (ha' : j a' = j a) :
      (ha' ▸ onImage a' : P (j a)) = onImage a := by
    have : a' = a := hj ha'
    subst a'
    rfl
  rw [show c (j a) = (h.choose_spec ▸ onImage h.choose) from dite_eq_left h]
  exact transport _ _

private theorem liftAgainstTrivialFibration (hi : objectInjections i)
    (hp : (isofibrations ⊓ equivalences) p) : HasLiftingProperty i p := by
  let : p.toFunctor.IsEquivalence := hp.2
  let ff := Functor.FullyFaithful.ofFullyFaithful p.toFunctor
  constructor
  intro f g sq
  have w : i.toFunctor ⋙ g.toFunctor = f.toFunctor ⋙ p.toFunctor :=
    congrArg Cat.Hom.toFunctor sq.w.symm
  have wobj (a : A) : g.toFunctor.obj (i.toFunctor.obj a) = p.toFunctor.obj (f.toFunctor.obj a) :=
    Functor.congr_obj w a
  obtain ⟨c, hc⟩ := extendChoices hi
    (P := fun b => {x : X // p.toFunctor.obj x = g.toFunctor.obj b})
    (fun a => ⟨f.toFunctor.obj a, (wobj a).symm⟩)
    (fun b => let ⟨x, hx⟩ := strictSurjective hp (g.toFunctor.obj b); ⟨⟨x, hx⟩⟩)
  let l : B ⥤ X := {
    obj b := (c b).val
    map {b b'} k := ff.preimage (eqToHom (c b).property ≫ g.toFunctor.map k ≫
      eqToHom (c b').property.symm)
    map_id b := ff.map_injective (by simp)
    map_comp k k' := ff.map_injective (by simp) }
  have hl : l ⋙ p.toFunctor = g.toFunctor :=
    CategoryTheory.Functor.ext (fun b => (c b).property) (fun _ _ _ => ff.map_preimage _)
  have hobj (a : A) : l.obj (i.toFunctor.obj a) = f.toFunctor.obj a :=
    congrArg Subtype.val (hc a)
  refine ⟨⟨{ l := l.toCatHom, fac_right := Cat.ext hl, fac_left := Cat.ext ?_ }⟩⟩
  refine CategoryTheory.Functor.ext hobj ?_
  intro a a' k
  apply ff.map_injective
  change p.toFunctor.map (l.map (i.toFunctor.map k)) = _
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  exact (Functor.congr_hom hl (i.toFunctor.map k)).trans (by
    change _ ≫ (i.toFunctor ⋙ g.toFunctor).map k ≫ _ = _
    rw [Functor.congr_hom w k]
    simp)

/-- The chosen input, output and isomorphisms at one object of a lifting problem. -/
private structure LiftObject (i : A ⟶ B) (p : X ⟶ Y) (f : A ⟶ X) (g : B ⟶ Y) (b : B) where
  input : A
  inputIso : i.toFunctor.obj input ≅ b
  output : X
  outputIso : f.toFunctor.obj input ≅ output
  endpoint : p.toFunctor.obj output = g.toFunctor.obj b

private def liftMap (ff : i.toFunctor.FullyFaithful) {b b' : B}
    (c : LiftObject i p f g b) (c' : LiftObject i p f g b') (k : b ⟶ b') :
    c.output ⟶ c'.output :=
  c.outputIso.inv ≫
    f.toFunctor.map (ff.preimage (c.inputIso.hom ≫ k ≫ c'.inputIso.inv)) ≫
    c'.outputIso.hom

private theorem liftTrivialCofibration (hi : (objectInjections ⊓ equivalences) i)
    (hp : isofibrations p) : HasLiftingProperty i p := by
  let : i.toFunctor.IsEquivalence := hi.2
  let ff := Functor.FullyFaithful.ofFullyFaithful i.toFunctor
  constructor
  intro f g sq
  have w : i.toFunctor ⋙ g.toFunctor = f.toFunctor ⋙ p.toFunctor :=
    congrArg Cat.Hom.toFunctor sq.w.symm
  have wobj (a : A) : g.toFunctor.obj (i.toFunctor.obj a) = p.toFunctor.obj (f.toFunctor.obj a) :=
    Functor.congr_obj w a
  let compatible {b : B} (c : LiftObject i p f g b) : Prop :=
    p.toFunctor.map c.outputIso.hom ≫ eqToHom c.endpoint =
      eqToHom (wobj c.input).symm ≫ g.toFunctor.map c.inputIso.hom
  let onImage (a : A) : {c : LiftObject i p f g (i.toFunctor.obj a) // compatible c} :=
    ⟨⟨a, Iso.refl _, f.toFunctor.obj a, Iso.refl _, (wobj a).symm⟩, by simp [compatible]⟩
  have existsChoice (b : B) : Nonempty {c : LiftObject i p f g b // compatible c} := by
    obtain ⟨a, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage i.toFunctor b
    let eY : p.toFunctor.obj (f.toFunctor.obj a) ≅ g.toFunctor.obj b :=
      eqToIso (wobj a).symm ≪≫ g.toFunctor.mapIso e
    obtain ⟨x, hx, t, ht⟩ := hp (f.toFunctor.obj a) (g.toFunctor.obj b) eY
    exact ⟨⟨⟨a, e, x, t, hx⟩, ht⟩⟩
  obtain ⟨c, hc⟩ := extendChoices hi.1 onImage existsChoice
  let d (b : B) := (c b).val
  let l : B ⥤ X := {
    obj b := (d b).output
    map {b b'} k := liftMap ff (d b) (d b') k
    map_id b := by simp [liftMap]
    map_comp {b b' b''} k k' := by
      have h : ff.preimage ((d b).inputIso.hom ≫ (k ≫ k') ≫ (d b'').inputIso.inv) =
          ff.preimage ((d b).inputIso.hom ≫ k ≫ (d b').inputIso.inv) ≫
          ff.preimage ((d b').inputIso.hom ≫ k' ≫ (d b'').inputIso.inv) := by
        apply ff.map_injective
        simp
      dsimp only [liftMap]
      rw [h]
      simp }
  refine ⟨⟨{ l := l.toCatHom, fac_left := Cat.ext ?_, fac_right := Cat.ext ?_ }⟩⟩
  · refine Functor.hext (fun a => congrArg (fun m => m.val.output) (hc a)) ?_
    intro a a' k
    have compare (s : LiftObject i p f g (i.toFunctor.obj a))
        (t : LiftObject i p f g (i.toFunctor.obj a'))
        (hs : s = (onImage a).val) (ht : t = (onImage a').val) :
        liftMap ff s t (i.toFunctor.map k) ≍ f.toFunctor.map k := by
      subst s t
      change (𝟙 _ ≫ f.toFunctor.map (ff.preimage (𝟙 _ ≫ i.toFunctor.map k ≫ 𝟙 _)) ≫
        𝟙 _) ≍ f.toFunctor.map k
      simp
    exact compare _ _ (congrArg Subtype.val (hc a)) (congrArg Subtype.val (hc a'))
  · refine CategoryTheory.Functor.ext (fun b => (d b).endpoint) ?_
    intro b b' k
    change p.toFunctor.map (liftMap ff (d b) (d b') k) = _
    have rightHom {b : B} (s : LiftObject i p f g b) (hs : compatible s) :
        p.toFunctor.map s.outputIso.hom = eqToHom (wobj s.input).symm ≫
          g.toFunctor.map s.inputIso.hom ≫ eqToHom s.endpoint.symm := by
      rw [← cancel_mono (eqToHom s.endpoint), hs]
      simp
    have leftHom {b : B} (s : LiftObject i p f g b) (hs : compatible s) :
        p.toFunctor.map s.outputIso.inv = eqToHom s.endpoint ≫
          g.toFunctor.map s.inputIso.inv ≫ eqToHom (wobj s.input) := by
      rw [← cancel_mono (p.toFunctor.map s.outputIso.hom)]
      calc
        _ = 𝟙 _ := by rw [← p.toFunctor.map_comp, Iso.inv_hom_id, p.toFunctor.map_id]
        _ = _ := by
          rw [rightHom s hs]
          simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
            ← g.toFunctor.map_comp_assoc, Iso.inv_hom_id, g.toFunctor.map_id]
          simp
    rw [liftMap, Functor.map_comp, Functor.map_comp, leftHom _ (c b).property,
      rightHom _ (c b').property]
    have hw := Functor.congr_hom w.symm
      (ff.preimage ((d b).inputIso.hom ≫ k ≫ (d b').inputIso.inv))
    dsimp only [Functor.comp_map] at hw
    rw [hw, ff.map_preimage]
    simp [d]

end Lifting

section Retracts

variable {A B X Y : Cat.{u, u}} {f : A ⟶ B} {g : X ⟶ Y}
    (h : RetractArrow f g)

private theorem retractLeft :
    h.i.left.toFunctor ⋙ h.r.left.toFunctor = 𝟭 A :=
  congrArg Cat.Hom.toFunctor h.retract_left

private theorem retractRight :
    h.i.right.toFunctor ⋙ h.r.right.toFunctor = 𝟭 B :=
  congrArg Cat.Hom.toFunctor h.retract_right

private theorem inclusionSquare :
    h.i.left.toFunctor ⋙ g.toFunctor = f.toFunctor ⋙ h.i.right.toFunctor :=
  congrArg Cat.Hom.toFunctor h.i_w

private theorem retractionSquare :
    g.toFunctor ⋙ h.r.right.toFunctor = h.r.left.toFunctor ⋙ f.toFunctor :=
  congrArg Cat.Hom.toFunctor h.r_w.symm

instance : objectInjections.{u}.IsStableUnderRetracts where
  of_retract h hg := by
    intro x y e
    have hi := Functor.congr_obj (retractLeft h)
    have hw := Functor.congr_obj (inclusionSquare h)
    have he := (hw x).trans ((congrArg h.i.right.toFunctor.obj e).trans (hw y).symm)
    have hiObj := congrArg h.r.left.toFunctor.obj (hg he)
    exact ((hi x).symm.trans hiObj).trans (hi y)

instance : equivalences.{u}.IsStableUnderRetracts where
  of_retract {_ _ _ _ f g} h hg := by
    let : g.toFunctor.IsEquivalence := hg
    let left := h.i.left.toFunctor
    let right := h.i.right.toFunctor
    let backLeft := h.r.left.toFunctor
    let backRight := h.r.right.toFunctor
    have wi : left ⋙ g.toFunctor = f.toFunctor ⋙ right := inclusionSquare h
    have wr : g.toFunctor ⋙ backRight = backLeft ⋙ f.toFunctor := retractionSquare h
    have wl : left ⋙ backLeft = 𝟭 _ := retractLeft h
    have wb : right ⋙ backRight = 𝟭 _ := retractRight h
    refine { faithful := ⟨?_⟩, full := ⟨?_⟩, essSurj := ⟨?_⟩ }
    · intro x y k l hk
      have hmap : left.map k = left.map l := by
        apply g.toFunctor.map_injective
        change (left ⋙ g.toFunctor).map k = (left ⋙ g.toFunctor).map l
        rw [wi]
        exact congrArg right.map hk
      have hm : (left ⋙ backLeft).map k = (left ⋙ backLeft).map l :=
        congrArg backLeft.map hmap
      rwa [wl] at hm
    · intro x y k
      let ff := Functor.FullyFaithful.ofFullyFaithful g.toFunctor
      let e (a : _) := Functor.congr_obj wi a
      let q := ff.preimage (eqToHom (e x) ≫ right.map k ≫ eqToHom (e y).symm)
      let a (z : _) := Functor.congr_obj wl z
      refine ⟨eqToHom (a x).symm ≫ backLeft.map q ≫ eqToHom (a y), ?_⟩
      simp only [Functor.map_comp, eqToHom_map]
      have hq := Functor.congr_hom wr.symm q
      dsimp only [Functor.comp_map] at hq
      rw [hq, ff.map_preimage, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
      have hk := Functor.congr_hom wb k
      dsimp only [Functor.comp_map] at hk
      rw [hk]
      simp
    · intro y
      obtain ⟨x, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage g.toFunctor (right.obj y)
      exact ⟨backLeft.obj x, ⟨eqToIso (Functor.congr_obj wr x).symm ≪≫
        backRight.mapIso e ≪≫ eqToIso (Functor.congr_obj wb y)⟩⟩

instance : isofibrations.{u}.IsStableUnderRetracts where
  of_retract {_ _ _ _ f g} h hg := by
    let left := h.i.left.toFunctor
    let right := h.i.right.toFunctor
    let backLeft := h.r.left.toFunctor
    let backRight := h.r.right.toFunctor
    have wi : left ⋙ g.toFunctor = f.toFunctor ⋙ right := inclusionSquare h
    have wr : g.toFunctor ⋙ backRight = backLeft ⋙ f.toFunctor := retractionSquare h
    have wl : left ⋙ backLeft = 𝟭 _ := retractLeft h
    have wb : right ⋙ backRight = 𝟭 _ := retractRight h
    intro x y e
    let eY := eqToIso (Functor.congr_obj wi x) ≪≫ right.mapIso e
    obtain ⟨z, hz, t, ht⟩ := hg (left.obj x) (right.obj y) eY
    have endpoint : f.toFunctor.obj (backLeft.obj z) = y :=
      (Functor.congr_obj wr z).symm.trans
        ((congrArg backRight.obj hz).trans (Functor.congr_obj wb y))
    refine ⟨backLeft.obj z, endpoint,
      eqToIso (Functor.congr_obj wl x).symm ≪≫ backLeft.mapIso t, ?_⟩
    simp only [Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom, Functor.map_comp, eqToHom_map]
    have ht' := congrArg backRight.map ht
    simp only [Functor.map_comp, eqToHom_map, eY, Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom]
      at ht'
    have hw := Functor.congr_hom wr.symm t.hom
    rw [Functor.comp_map] at hw
    rw [hw]
    simp only [Functor.comp_map, Category.assoc]
    rw [show eqToHom (Functor.congr_obj wr.symm z).symm ≫ eqToHom endpoint =
      eqToHom (congrArg backRight.obj hz) ≫ eqToHom (Functor.congr_obj wb y) by simp]
    rw [← Category.assoc (backRight.map (g.toFunctor.map t.hom)), ht']
    have he := Functor.congr_hom wb e.hom
    dsimp only [Functor.comp_map] at he
    rw [he]
    simp

end Retracts

instance : MorphismProperty.IsWeakFactorizationSystem objectInjections.{u}
    (isofibrations ⊓ equivalences) :=
  MorphismProperty.IsWeakFactorizationSystem.mk' _ _ (fun _ _ => liftAgainstTrivialFibration)

instance : MorphismProperty.IsWeakFactorizationSystem (objectInjections.{u} ⊓ equivalences)
    isofibrations :=
  MorphismProperty.IsWeakFactorizationSystem.mk' _ _ (fun _ _ => liftTrivialCofibration)

/-- The folk model structure on the ordinary category of small categories. It can be installed
locally when using the model-category API. -/
@[implicit_reducible]
def modelCategory : ModelCategory Cat.{u, u} := by
  letI : CategoryWithFibrations Cat.{u, u} := ⟨isofibrations⟩
  letI : CategoryWithCofibrations Cat.{u, u} := ⟨objectInjections⟩
  letI : CategoryWithWeakEquivalences Cat.{u, u} := ⟨equivalences⟩
  letI : (weakEquivalences Cat.{u, u}).HasTwoOutOfThreeProperty :=
    inferInstanceAs equivalences.HasTwoOutOfThreeProperty
  letI : MorphismProperty.IsWeakFactorizationSystem (cofibrations Cat.{u, u})
      (trivialFibrations Cat.{u, u}) :=
    inferInstanceAs (MorphismProperty.IsWeakFactorizationSystem objectInjections
      (isofibrations ⊓ equivalences))
  letI : MorphismProperty.IsWeakFactorizationSystem (trivialCofibrations Cat.{u, u})
      (fibrations Cat.{u, u}) :=
    inferInstanceAs (MorphismProperty.IsWeakFactorizationSystem
      (objectInjections ⊓ equivalences) isofibrations)
  exact ModelCategory.mk' _

@[simp]
theorem modelCategory_weakEquivalences :
    @weakEquivalences Cat.{u, u} _ modelCategory.categoryWithWeakEquivalences = equivalences := rfl

@[simp]
theorem modelCategory_fibrations :
    @fibrations Cat.{u, u} _ modelCategory.categoryWithFibrations = isofibrations := rfl

@[simp]
theorem modelCategory_cofibrations :
    @cofibrations Cat.{u, u} _ modelCategory.categoryWithCofibrations = objectInjections := rfl

end HigherToposTheory.OrdinaryCat
