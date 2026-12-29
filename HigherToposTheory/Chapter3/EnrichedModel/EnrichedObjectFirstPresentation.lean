module

public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedHomHomotopyLimits
public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedCoproducts
public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedHomLimits
public import Mathlib.CategoryTheory.SmallObject.Basic
public import Mathlib.CategoryTheory.MorphismProperty.RetractArgument

/-!
# Object-first presentations of enriched cofibrations

The object-first presentation step in the proof of
[HTT Theorem A.3.2.24](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=885),
April 2017, printed pp. 867–868. The general enriched presentation uses the
actual A.3.2.4 generators. The object-label argument is the general form of
the simplicial construction in Shared #862.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra MonoidalCategory MorphismProperty

namespace HigherToposTheory.EnrichedModel.ObjectFirst

noncomputable section

universe w u

attribute [local instance] enrichedCategory
set_option backward.isDefEq.respectTransparency false

section ObjectLabels

variable {V : Type u} [Category.{w} V] [MonoidalCategory V]
  {A X Y : EnrichedCat.{w,u,w} V} {J : Type w}

/-- Pull back the enrichment of `X` along the chosen object labels. -/
def onLabels (s : J → X) : EnrichedCat.{w,u,w} V :=
  @EnrichedCat.of V _ _ J
    { Hom x y := s x ⟶[V] s y
      id x := eId V (s x)
      comp x y z := eComp V (s x) (s y) (s z)
      id_comp x y := e_id_comp V (s x) (s y)
      comp_id x y := e_comp_id V (s x) (s y)
      assoc t x y z := e_assoc V (s t) (s x) (s y) (s z) }

/-- The comparison uses the chosen object function and the identity on each Hom. -/
def reindexComparison (s : J → X) : onLabels s ⟶ X where
  obj := s
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp x y z := by
    change eComp V (s x) (s y) (s z) ≫ 𝟙 _ =
      (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp V (s x) (s y) (s z)
    simp

/-- Factor an enriched functor through its specified labels. -/
def intoLabels (s : J → X) (a : A ⟶ X) (l : A → J) (h : a.obj = s ∘ l) :
    A ⟶ onLabels s where
  obj := l
  map x y := FilteredEnrichedColimits.mapHom a (congrFun h x) (congrFun h y)
  map_id x := FilteredEnrichedColimits.mapHom_id a (congrFun h x)
  map_comp x y z := FilteredEnrichedColimits.mapHom_eComp a (congrFun h x) (congrFun h y) (congrFun h z)

@[simp, reassoc]
theorem intoLabels_forget (s : J → X) (a : A ⟶ X) (l : A → J) (h : a.obj = s ∘ l) :
    intoLabels s a l h ≫ reindexComparison s = a := by
  refine EnrichedFunctor.ext V (fun x ↦ (congrFun h x).symm) ?_
  intro x y
  change (FilteredEnrichedColimits.mapHom a (congrFun h x) (congrFun h y) ≫ 𝟙 _) ≫
    FilteredEnrichedColimits.castHom (congrFun h x).symm (congrFun h y).symm = a.map x y
  rw [Category.comp_id, FilteredEnrichedColimits.mapHom_transport]
  exact FilteredEnrichedColimits.mapHom_rfl a x y

/-- Two functors into the reindexed enrichment agree if their labels and comparisons agree. -/
theorem labels_ext (s : J → X) {f g : A ⟶ onLabels s}
    (o : ∀ x, f.obj x = g.obj x)
    (h : f ≫ reindexComparison s = g ≫ reindexComparison s) : f = g := by
  refine EnrichedFunctor.ext V o ?_
  intro x y
  have hm := mapHom_congr h (congrArg s (o x)) (congrArg s (o y)) rfl rfl
  rw [FilteredEnrichedColimits.mapHom_rfl] at hm
  change (f.map x y ≫ 𝟙 _) ≫ FilteredEnrichedColimits.castHom (C := X) (congrArg s (o x)) (congrArg s (o y)) =
    g.map x y ≫ 𝟙 _ at hm
  simp only [Category.comp_id] at hm
  exact hm

/-- Keep the labels fixed and apply the original functor on every Hom. -/
def onLabelMap (s : J → X) (p : X ⟶ Y) : onLabels s ⟶ onLabels (p.obj ∘ s) where
  obj := id
  map x y := p.map (s x) (s y)
  map_id x := p.map_id (s x)
  map_comp x y z := p.map_comp (s x) (s y) (s z)

@[reassoc]
theorem onLabelMap_forget (s : J → X) (p : X ⟶ Y) :
    onLabelMap s p ≫ reindexComparison (p.obj ∘ s) = reindexComparison s ≫ p := by
  refine EnrichedFunctor.ext V (fun _ ↦ rfl) ?_
  intro x y
  change (p.map (s x) (s y) ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _ ≫ p.map (s x) (s y)
  simp

end ObjectLabels

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [HasInitial V]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]

variable {I : Type w} {S T : I → V}

/-- The Hom cells are the actual walking-arrow maps for the base generators. -/
abbrev homCell (g : ∀ t, S t ⟶ T t) (t : I) := walkingArrowMap.{w,w,u} (g t)

abbrev homCells (g : ∀ t, S t ⟶ T t) := ofHoms (homCell g)

/-- The exact mixed family of Proposition A.3.2.4 contains the add-object map. -/
abbrev mixedGenerators (g : ∀ t, S t ⟶ T t) :=
  ofHoms (enrichedGenerator.{w,w,u} S T g)

private theorem homCells_le (g : ∀ t, S t ⟶ T t) :
    homCells g ≤ mixedGenerators g := by
  rintro _ _ _ ⟨t⟩
  exact ⟨some t⟩

/-- The lifting test on walking cells is exactly the test on the original Hom maps. -/
theorem homCells_rlp (g : ∀ t, S t ⟶ T t) {X Y : EnrichedCat.{w,u,w} V} (p : X ⟶ Y) :
    (homCells g).rlp p ↔ ∀ x y : X, (ofHoms g).rlp (p.map x y) := by
  constructor
  · intro hp x y K L f hf
    obtain ⟨t, ht⟩ := (ofHoms_iff g f).mp hf
    have ht' := lifts_on_hom_of_lifts_walkingArrow p (g t) (hp _ ⟨t⟩) x y
    exact (HasLiftingProperty.iff_of_arrow_iso_left (eqToIso ht.symm) _).1 ht'
  · intro hp A B cell hcell
    obtain ⟨t, ht⟩ := (ofHoms_iff (homCell g) cell).mp hcell
    have ht' : HasLiftingProperty (homCell g t) p :=
      walkingArrow_lifting_of_hom_lifting (g t) p (fun x y ↦ hp x y _ ⟨t⟩)
    exact (HasLiftingProperty.iff_of_arrow_iso_left (eqToIso ht.symm) _).1 ht'

omit [HasInitial V]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)] in
private theorem addObject_lifting_of_surjective {X Y : EnrichedCat.{w,u,w} V} (p : X ⟶ Y)
    (hp : Function.Surjective p.obj) : HasLiftingProperty (addObject V) p := by
  refine ⟨?_⟩
  intro a b sq
  obtain ⟨x, hx⟩ := hp (b.obj PUnit.unit)
  let k := selectObject V x
  refine CommSq.HasLift.mk' { l := k, fac_left := ?_, fac_right := point_ext' hx }
  exact EnrichedFunctor.ext V (fun z ↦ z.elim) (fun z _ ↦ z.elim)

/-- The mixed generating right class also requires surjectivity on original objects. -/
theorem mixedGenerators_rlp (g : ∀ t, S t ⟶ T t) {X Y : EnrichedCat.{w,u,w} V} (p : X ⟶ Y) :
    (mixedGenerators g).rlp p ↔
      Function.Surjective p.obj ∧ ∀ x y : X, (ofHoms g).rlp (p.map x y) := by
  constructor
  · intro hp
    exact ⟨surjective_of_lifts_addObject V p (hp _ ⟨none⟩),
      (homCells_rlp g p).1 (fun _ _ f hf ↦ hp f (homCells_le g _ hf))⟩
  · rintro ⟨hs, hh⟩ A B f hf
    obtain ⟨t, ht⟩ := (ofHoms_iff (enrichedGenerator.{w,w,u} S T g) f).mp hf
    have hl : HasLiftingProperty (enrichedGenerator.{w,w,u} S T g t) p := by
      cases t with
      | none => exact addObject_lifting_of_surjective p hs
      | some t => exact (homCells_rlp g p).2 hh _ ⟨t⟩
    exact (HasLiftingProperty.iff_of_arrow_iso_left (eqToIso ht.symm) _).1 hl

variable {A B : EnrichedCat.{w,u,w} V} (G : A ⟶ B)

/-- The actual target objects missed by the given map. -/
abbrev Missing := {b : B // b ∉ Set.range G.obj}

/-- The old category and an enriched point for each missing target object. -/
abbrev objectFamily : Option (Missing G) → EnrichedCat.{w,u,w} V
  | none => A
  | some _ => point V

/-- The literal chosen coproduct that adjoins all of the missing objects. -/
abbrev adjoined := EnrichedCoproducts.obj (objectFamily G)

abbrev old : A ⟶ adjoined G := EnrichedCoproducts.ι (objectFamily G) none

abbrev newPoint (b : Missing G) : point V ⟶ adjoined G :=
  EnrichedCoproducts.ι (objectFamily G) (some b)

/-- This is the original enriched coproduct, indexed by the old summand and the missing objects. -/
def adjoinedIsCoproduct :
    IsColimit (Cofan.mk (adjoined G) (EnrichedCoproducts.ι (objectFamily G))) :=
  EnrichedCoproducts.cofanIsColimit (objectFamily G)

/-- The comparison to the given target keeps the old map and selects each new label. -/
def remaining : adjoined G ⟶ B :=
  EnrichedCoproducts.desc (objectFamily G) (fun | none => G | some b => selectObject V b.val)

@[reassoc (attr := simp)] theorem old_remaining : old G ≫ remaining G = G :=
  EnrichedCoproducts.ι_desc _ _ none

@[reassoc (attr := simp)] theorem newPoint_remaining (b : Missing G) :
    newPoint G b ≫ remaining G = selectObject V b.val :=
  EnrichedCoproducts.ι_desc _ _ (some b)

private theorem adjoined_hom_ext {X : EnrichedCat.{w,u,w} V} {f g : adjoined G ⟶ X}
    (hold : old G ≫ f = old G ≫ g) (hnew : ∀ b, newPoint G b ≫ f = newPoint G b ≫ g) : f = g :=
  EnrichedCoproducts.hom_ext _ (fun | none => hold | some b => hnew b)

private theorem remaining_bijective_of_injective (hG : Function.Injective G.obj) :
    Function.Bijective (remaining G).obj := by
  refine ⟨?_, ?_⟩
  · rintro ⟨i,x⟩ ⟨j,y⟩ h
    cases i with
    | none =>
      cases j with
      | none => exact congrArg (fun z : A ↦ (⟨none,z⟩ : adjoined G)) (hG h)
      | some b => exact (b.property ⟨x,h⟩).elim
    | some a =>
      cases j with
      | none => exact (a.property ⟨y,h.symm⟩).elim
      | some b =>
        have e : a = b := Subtype.ext h
        subst b
        exact congrArg (fun z : PUnit.{w + 1} ↦ (⟨some a,z⟩ : adjoined G)) (Subsingleton.elim _ _)
  · intro b
    by_cases hb : b ∈ Set.range G.obj
    · obtain ⟨a, ha⟩ := hb
      exact ⟨(old G).obj a, ha⟩
    · exact ⟨(newPoint G ⟨b,hb⟩).obj PUnit.unit, rfl⟩

private theorem old_mixedLeft (g : ∀ t, S t ⟶ T t) :
    (mixedGenerators g).rlp.llp (old G) := by
  intro X Y p hp
  have hs := ((mixedGenerators_rlp g p).1 hp).1
  refine ⟨?_⟩
  intro a b sq
  let x (t : Missing G) := (hs (b.obj ((newPoint G t).obj PUnit.unit))).choose
  let k := EnrichedCoproducts.desc (objectFamily G) (fun | none => a | some t => selectObject V (x t))
  have hk : old G ≫ k = a := EnrichedCoproducts.ι_desc _ _ none
  refine CommSq.HasLift.mk' { l := k, fac_left := hk, fac_right := adjoined_hom_ext G ?_ ?_ }
  · rw [← Category.assoc, hk]
    exact sq.w
  · intro t
    have ht : newPoint G t ≫ k = selectObject V (x t) := EnrichedCoproducts.ι_desc _ _ (some t)
    rw [← Category.assoc, ht]
    exact point_ext' (hs _).choose_spec

private theorem prescribedLift (g : ∀ t, S t ⟶ T t)
    (hG : (mixedGenerators g).rlp.llp G)
    {X Y : EnrichedCat.{w,u,w} V} {a : A ⟶ X} {p : X ⟶ Y} {d : B ⟶ Y}
    (sq : CommSq a G p d) (hp : ∀ x y : X, (ofHoms g).rlp (p.map x y)) (s : B → X)
    (hs : ∀ x, s (G.obj x) = a.obj x) (hd : ∀ y, p.obj (s y) = d.obj y) :
    ∃ l : sq.LiftStruct, l.l.obj = s := by
  let a' := intoLabels s a G.obj (funext fun x ↦ (hs x).symm)
  let d' := intoLabels (p.obj ∘ s) d id (funext fun y ↦ (hd y).symm)
  let p' := onLabelMap s p
  have hp' : (mixedGenerators g).rlp p' :=
    (mixedGenerators_rlp g p').2 ⟨fun y ↦ ⟨y,rfl⟩, fun x y ↦ hp (s x) (s y)⟩
  have sq' : CommSq a' G p' d' := by
    constructor
    apply labels_ext (p.obj ∘ s) (f := a' ≫ p') (g := G ≫ d') (fun _ ↦ rfl)
    rw [Category.assoc, onLabelMap_forget, ← Category.assoc a', intoLabels_forget, sq.w,
      Category.assoc, intoLabels_forget]
  obtain ⟨l⟩ := ((hG p' hp').sq_hasLift sq').exists_lift
  have hl (y : B) : l.l.obj y = y := congrArg (fun t : B ⟶ onLabels (p.obj ∘ s) ↦ t.obj y) l.fac_right
  refine ⟨⟨l.l ≫ reindexComparison s, ?_, ?_⟩, funext fun y ↦ congrArg s (hl y)⟩
  · rw [← Category.assoc, l.fac_left, intoLabels_forget]
  · rw [Category.assoc, ← onLabelMap_forget, ← Category.assoc, l.fac_right, intoLabels_forget]

private theorem mixedLeft_objects_injective (g : ∀ t, S t ⟶ T t)
    (hG : (mixedGenerators g).rlp.llp G) : Function.Injective G.obj := by
  let s : A ⊕ B → B := Sum.elim G.obj id
  let p := reindexComparison s
  have hp : (mixedGenerators g).rlp p := (mixedGenerators_rlp g p).2
    ⟨fun y ↦ ⟨Sum.inr y,rfl⟩, fun _ _ ↦ rlp_of_isIso _ (𝟙 _)⟩
  let a := intoLabels s G Sum.inl rfl
  let sq : CommSq a G p (𝟙 B) := ⟨(intoLabels_forget ..).trans (Category.comp_id G).symm⟩
  obtain ⟨l⟩ := ((hG p hp).sq_hasLift sq).exists_lift
  have hl (x : A) : l.l.obj (G.obj x) = Sum.inl x :=
    congrArg (fun t : A ⟶ onLabels s ↦ t.obj x) l.fac_left
  exact fun x y e ↦ Sum.inl.inj ((hl x).symm.trans ((congrArg l.l.obj e).trans (hl y)))

/-- The Hom-cell left class preserves the original set of objects up to the
bijection given by the actual map. -/
theorem homCells_left_obj_bijective (g : ∀ t, S t ⟶ T t)
    (hG : (homCells g).rlp.llp G) : Function.Bijective G.obj := by
  have h : (mixedGenerators g).rlp.llp G :=
    (antitone_llp (antitone_rlp (homCells_le g)) _) hG
  refine ⟨mixedLeft_objects_injective G g h, ?_⟩
  let p := reindexComparison G.obj
  have hp : (homCells g).rlp p := (homCells_rlp g p).2 fun _ _ ↦ rlp_of_isIso _ (𝟙 _)
  let a := intoLabels G.obj G id rfl
  let sq : CommSq a G p (𝟙 B) := ⟨(intoLabels_forget ..).trans (Category.comp_id G).symm⟩
  obtain ⟨l⟩ := ((hG p hp).sq_hasLift sq).exists_lift
  exact fun b ↦ ⟨l.l.obj b, congrArg (fun F : B ⟶ B ↦ F.obj b) l.fac_right⟩

/-- After adjoining the missing targets, the remaining map lifts against all
original Hom tests, even when the right map misses objects. -/
private theorem remaining_homLeft (g : ∀ t, S t ⟶ T t)
    (hG : (mixedGenerators g).rlp.llp G) : (homCells g).rlp.llp (remaining G) := by
  intro X Y p hp
  refine ⟨?_⟩
  intro a d sq
  have hBij := remaining_bijective_of_injective G (mixedLeft_objects_injective G g hG)
  let s (b : B) := a.obj ((hBij.2 b).choose)
  have hs (z : adjoined G) : s ((remaining G).obj z) = a.obj z :=
    congrArg a.obj (hBij.1 (((hBij.2 ((remaining G).obj z)).choose_spec)))
  have w : CommSq (old G ≫ a) G p d := ⟨by rw [Category.assoc, sq.w, old_remaining_assoc]⟩
  have hb (b : B) : p.obj (s b) = d.obj b := by
    obtain ⟨z, rfl⟩ := hBij.2 b
    rw [hs]
    exact congrArg (fun t : adjoined G ⟶ Y ↦ t.obj z) sq.w
  obtain ⟨z,hz⟩ := prescribedLift G g hG w ((homCells_rlp g p).1 hp) s
    (fun x ↦ hs ((old G).obj x)) hb
  refine CommSq.HasLift.mk' ⟨z.l, adjoined_hom_ext G ?_ ?_, z.fac_right⟩
  · rw [old_remaining_assoc]
    exact z.fac_left
  · intro b
    rw [← Category.assoc, newPoint_remaining]
    exact point_ext' ((congrFun hz b.val).trans (hs ((newPoint G b).obj PUnit.unit)))

variable [ModelCategory (EnrichedCat.{w,u,w} V)]

private theorem mixedLeft_iff_cofibration (g : ∀ t, S t ⟶ T t)
    (hE : cofibrations (EnrichedCat.{w,u,w} V) = weakSaturation.{w} (mixedGenerators g)) :
    (mixedGenerators g).rlp.llp G ↔ Cofibration G := by
  rw [cofibration_iff, ← trivialFibrations_llp, ← cofibrations_rlp, hE, rlp_weakSaturation]

/-- The old leg and the remaining map are cofibrations in the original model.
The remaining map is bijective on objects and belongs to the Hom-cell left class. -/
theorem objectFirst_factorization (g : ∀ t, S t ⟶ T t)
    (hE : cofibrations (EnrichedCat.{w,u,w} V) = weakSaturation.{w} (mixedGenerators g))
    [Cofibration G] : Cofibration (old G) ∧ Cofibration (remaining G) ∧
      Function.Bijective (remaining G).obj ∧ (homCells g).rlp.llp (remaining G) := by
  have hG := (mixedLeft_iff_cofibration G g hE).2 inferInstance
  have h := remaining_homLeft G g hG
  refine ⟨(mixedLeft_iff_cofibration (old G) g hE).1 (old_mixedLeft G g), ?_,
     homCells_left_obj_bijective (remaining G) g h, h⟩
  exact (mixedLeft_iff_cofibration (remaining G) g hE).1
    ((antitone_llp (antitone_rlp (homCells_le g)) _) h)

omit [ModelCategory (EnrichedCat.{w,u,w} V)] in
private theorem homCells_hasSmallObjectArgument (g : ∀ t, S t ⟶ T t)
    [IsLocallyPresentable.{w} (EnrichedCat.{w,u,w} V)] :
    HasSmallObjectArgument.{w} (homCells g) := by
  let : IsSmall.{w} (homCells g) := isSmall_ofHoms _
  obtain ⟨κ, hκ, hS⟩ := ObjectProperty.le_isCardinalPresentable.{w}
    (ObjectProperty.ofObj (fun t : I ↦ walkingArrow.{w,w,u} (S t)))
  have : Nonempty κ.ord.ToType := Cardinal.nonempty_ord_toType hκ.out.ne_zero
  let : OrderBot κ.ord.ToType := WellFoundedLT.toOrderBot _
  refine ⟨⟨κ, hκ, inferInstance, { preservesColimit := ?_ }⟩⟩
  intro X Y X' Y' f hf k c
  obtain ⟨t⟩ := hf
  let : IsCardinalPresentable (walkingArrow.{w,w,u} (S t)) κ := hS _ ⟨t⟩
  let := preservesColimitsOfShape_of_isCardinalPresentable
    (walkingArrow.{w,w,u} (S t)) κ κ.ord.ToType
  infer_instance

open CategoryTheory.SmallObject

/-- The complete object-first presentation step in HTT A.3.2.24. The old map
first adjoins precisely the missing target objects. The remaining map is a
retract under this very coproduct of a relative complex on only the original
walking Hom generators. Both original legs and the bottom-stage map are kept. -/
theorem objectFirst_presentation (g : ∀ t, S t ⟶ T t)
    (hE : cofibrations (EnrichedCat.{w,u,w} V) = weakSaturation.{w} (mixedGenerators g))
    [Cofibration G] [IsLocallyPresentable.{w} (EnrichedCat.{w,u,w} V)] :
    Cofibration (old G) ∧ Cofibration (remaining G) ∧ Function.Bijective (remaining G).obj ∧
    ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular) (_ : OrderBot κ.ord.ToType)
      (D : EnrichedCat.{w,u,w} V) (k : adjoined G ⟶ D)
      (c : RelativeCellComplex.{w} (fun _ : κ.ord.ToType ↦ homCell g) k)
      (r : RetractArrow (remaining G) k),
      r.i.left = 𝟙 (adjoined G) ∧ r.r.left = 𝟙 (adjoined G) ∧
      k ≫ r.r.right = remaining G ∧ (homCells g).rlp r.r.right ∧
      Function.Bijective k.obj ∧ Function.Bijective r.r.right.obj ∧
      c.incl.app ⊥ ≫ r.r.right = c.isoBot.hom ≫ remaining G ∧
      old G ≫ k ≫ r.r.right = G ∧
      ∀ b : Missing G, newPoint G b ≫ k ≫ r.r.right = selectObject V b.val := by
  obtain ⟨hOld, hRemaining, hBij, hLeft⟩ := objectFirst_factorization G g hE
  obtain ⟨κ, hκ, hbot, hSmall⟩ := (homCells_hasSmallObjectArgument g).exists_cardinal
  let Q := homCells g
  let k := ιObj Q κ (remaining G)
  let f := πObj Q κ (remaining G)
  let c₀ := relativeCellComplexιObj Q κ (remaining G)
  have cell (a : Q.toSet) : ∃ t, Arrow.mk (Q.homFamily a) = Arrow.mk (homCell g t) :=
    (ofHoms_iff (homCell g) _).1 a.property
  let c : RelativeCellComplex.{w} (fun _ : κ.ord.ToType ↦ homCell g) k :=
    { toTransfiniteCompositionOfShape := c₀.toTransfiniteCompositionOfShape
      attachCells j hj := (c₀.attachCells j hj).reindexCellTypes (homCell g)
        (fun a ↦ (cell a).choose) (fun a ↦ eqToIso (cell a).choose_spec) }
  have hProj : k ≫ f = remaining G := ιObj_πObj Q κ (remaining G)
  have hR := rlp_πObj Q κ (remaining G)
  let := hLeft f hR
  let r := RetractArrow.ofLeftLiftingProperty hProj
  have hKB : Function.Bijective k.obj := homCells_left_obj_bijective k g (llp_rlp_ιObj Q κ (remaining G))
  have hKF : Function.Bijective (f.obj ∘ k.obj) := by
    change Function.Bijective (k ≫ f).obj
    rw [hProj]
    exact hBij
  have hFB : Function.Bijective f.obj := (Function.Bijective.of_comp_iff _ hKB).mp hKF
  have hBottom : c.incl.app ⊥ = c.isoBot.hom ≫ k := by
    have h := congrArg (c.isoBot.hom ≫ ·) c.fac
    simpa only [Iso.hom_inv_id_assoc] using h
  refine ⟨hOld, hRemaining, hBij, κ, hκ, hbot, _, k, c, r, rfl, rfl, hProj, hR, hKB, hFB, ?_, ?_, ?_⟩
  · change c.incl.app ⊥ ≫ f = _
    rw [hBottom, Category.assoc, hProj]
  · change old G ≫ k ≫ f = _
    rw [hProj, old_remaining]
  · intro b
    change newPoint G b ≫ k ≫ f = _
    rw [hProj, newPoint_remaining]

end

end HigherToposTheory.EnrichedModel.ObjectFirst
