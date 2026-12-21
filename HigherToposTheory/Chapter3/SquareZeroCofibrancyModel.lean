module
public import HigherToposTheory.Chapter1.WeakSaturationMinimality

public import Mathlib.AlgebraicTopology.ModelCategory.IsCofibrant
public import Mathlib.AlgebraicTopology.ModelCategory.Basic
public import Mathlib.CategoryTheory.Limits.Over
public import Mathlib.CategoryTheory.Limits.Types.Coproducts
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import Mathlib.CategoryTheory.MorphismProperty.IsSmall
public import Mathlib.CategoryTheory.Presentable.Type
public import Mathlib.CategoryTheory.Presentable.Adjunction

/-!
# The model category of sets times sets under two points

This is the model-category part of the set-based specialization of Harpaz's
[square-zero example](https://mathoverflow.net/a/243418) for HTT A.3.2.17.
Both factors use injections, surjections, and all maps as cofibrations,
fibrations, and weak equivalences, respectively.
-/

public section

universe u

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra

namespace HigherToposTheory.SquareZeroCofibrancy

/-- The two distinguished points, in the universe of sets being used. -/
abbrev Two : Type u := ULift.{u} Bool

/-- Sets equipped with two distinguished points that may coincide. -/
abbrev Base := Under (Two : Type u)

/-- The category supporting the square-zero example. -/
abbrev Counterexample := Type u × Base.{u}

/-- The literal initial object of the coslice. -/
abbrev baseZero : Base.{u} := Under.mk (𝟙 (Two : Type u))

/-- The literal initial object of the product. -/
abbrev productZero : Counterexample.{u} := (PEmpty, baseZero)

section ProductLimits

universe v w
variable {C D : Type*} [Category* C] [Category* D] {J : Type v} [Category.{w} J]

private noncomputable def productLimitCone (F : J ⥤ C × D)
    [HasLimit (F ⋙ CategoryTheory.Prod.fst C D)] [HasLimit (F ⋙ CategoryTheory.Prod.snd C D)] :
    LimitCone F where
  cone :=
    { pt := (limit (F ⋙ CategoryTheory.Prod.fst C D), limit (F ⋙ CategoryTheory.Prod.snd C D))
      π :=
        { app j := (limit.π (F ⋙ CategoryTheory.Prod.fst C D) j,
                    limit.π (F ⋙ CategoryTheory.Prod.snd C D) j)
          naturality i j f := by
            apply Prod.ext
            · change 𝟙 _ ≫ limit.π (F ⋙ CategoryTheory.Prod.fst C D) j = _
              rw [Category.id_comp]
              exact (limit.w (F ⋙ CategoryTheory.Prod.fst C D) f).symm
            · change 𝟙 _ ≫ limit.π (F ⋙ CategoryTheory.Prod.snd C D) j = _
              rw [Category.id_comp]
              exact (limit.w (F ⋙ CategoryTheory.Prod.snd C D) f).symm } }
  isLimit :=
    { lift s := (limit.lift _ ((CategoryTheory.Prod.fst C D).mapCone s),
                 limit.lift _ ((CategoryTheory.Prod.snd C D).mapCone s))
      fac s j := Prod.ext (limit.lift_π ((CategoryTheory.Prod.fst C D).mapCone s) j)
        (limit.lift_π ((CategoryTheory.Prod.snd C D).mapCone s) j)
      uniq s m h := Prod.ext (limit.hom_ext (fun j ↦
        (congrArg Prod.fst (h j)).trans (limit.lift_π ((CategoryTheory.Prod.fst C D).mapCone s) j).symm))
        (limit.hom_ext (fun j ↦
          (congrArg Prod.snd (h j)).trans (limit.lift_π ((CategoryTheory.Prod.snd C D).mapCone s) j).symm)) }

private noncomputable def productColimitCocone (F : J ⥤ C × D)
    [HasColimit (F ⋙ CategoryTheory.Prod.fst C D)]
    [HasColimit (F ⋙ CategoryTheory.Prod.snd C D)] : ColimitCocone F where
  cocone :=
    { pt := (colimit (F ⋙ CategoryTheory.Prod.fst C D), colimit (F ⋙ CategoryTheory.Prod.snd C D))
      ι :=
        { app j := (colimit.ι (F ⋙ CategoryTheory.Prod.fst C D) j,
                    colimit.ι (F ⋙ CategoryTheory.Prod.snd C D) j)
          naturality i j f := by
            apply Prod.ext
            · change _ = colimit.ι (F ⋙ CategoryTheory.Prod.fst C D) i ≫ 𝟙 _
              rw [Category.comp_id]
              exact colimit.w (F ⋙ CategoryTheory.Prod.fst C D) f
            · change _ = colimit.ι (F ⋙ CategoryTheory.Prod.snd C D) i ≫ 𝟙 _
              rw [Category.comp_id]
              exact colimit.w (F ⋙ CategoryTheory.Prod.snd C D) f } }
  isColimit :=
    { desc s := (colimit.desc _ ((CategoryTheory.Prod.fst C D).mapCocone s),
                 colimit.desc _ ((CategoryTheory.Prod.snd C D).mapCocone s))
      fac s j := Prod.ext (colimit.ι_desc ((CategoryTheory.Prod.fst C D).mapCocone s) j)
        (colimit.ι_desc ((CategoryTheory.Prod.snd C D).mapCocone s) j)
      uniq s m h := Prod.ext (colimit.hom_ext (fun j ↦
        (congrArg Prod.fst (h j)).trans (colimit.ι_desc ((CategoryTheory.Prod.fst C D).mapCocone s) j).symm))
        (colimit.hom_ext (fun j ↦
          (congrArg Prod.snd (h j)).trans (colimit.ι_desc ((CategoryTheory.Prod.snd C D).mapCocone s) j).symm)) }

/-- Small limits on the actual product category, computed componentwise. -/
scoped instance productHasLimits : HasLimitsOfSize.{u, u} Counterexample.{u} where
  has_limits_of_shape _ _ :=
    ⟨fun F ↦ ⟨⟨productLimitCone F⟩⟩⟩

/-- Small colimits on the actual product category, computed componentwise. -/
scoped instance productHasColimits : HasColimitsOfSize.{u, u} Counterexample.{u} where
  has_colimits_of_shape _ _ :=
    ⟨fun F ↦ ⟨⟨productColimitCocone F⟩⟩⟩

end ProductLimits

theorem type_lifting {A B X Y : Type u} (i : A ⟶ B) (p : X ⟶ Y)
    (hi : Mono i) (hp : Epi p) : HasLiftingProperty i p := by
  classical
  let hinj := (mono_iff_injective _).1 hi
  let hsurj := (epi_iff_surjective _).1 hp
  constructor
  intro f g sq
  let l : B ⟶ X := ↾fun b ↦ if h : ∃ a, i a = b then f h.choose else (hsurj (g b)).choose
  refine ⟨⟨{ l := l, fac_left := ?_, fac_right := ?_ }⟩⟩
  · ext a
    change l (i a) = f a
    have h : ∃ a', i a' = i a := ⟨a, rfl⟩
    exact (dite_eq_left h).trans (congrArg (fun x ↦ f x) (hinj h.choose_spec))
  · ext b
    change p (l b) = g b
    by_cases h : ∃ a, i a = b
    · change p (if h : ∃ a, i a = b then f h.choose else (hsurj (g b)).choose) = g b
      rw [dite_eq_left h]
      exact (ConcreteCategory.congr_hom sq.w h.choose).trans
        (congrArg (fun x ↦ g x) h.choose_spec)
    · change p (if h : ∃ a, i a = b then f h.choose else (hsurj (g b)).choose) = g b
      rw [dite_eq_right h]
      exact (hsurj (g b)).choose_spec

theorem under_lifting {S : Type u} {A B X Y : Under S}
    (i : A ⟶ B) (p : X ⟶ Y) (hi : Mono i.right) (hp : Epi p.right) :
    HasLiftingProperty i p := by
  constructor
  intro f g sq
  let sq' : CommSq f.right i.right p.right g.right := sq.map (Under.forget S)
  have := type_lifting i.right p.right hi hp
  have := HasLiftingProperty.sq_hasLift sq'
  exact ⟨⟨{
    l := Under.homMk sq'.lift (by rw [← Under.w i, Category.assoc, sq'.fac_left, Under.w f])
    fac_left := Under.UnderMorphism.ext sq'.fac_left
    fac_right := Under.UnderMorphism.ext sq'.fac_right }⟩⟩

theorem product_lifting {C D : Type*} [Category* C] [Category* D]
    {A B X Y : C × D} (i : A ⟶ B) (p : X ⟶ Y)
    (h₁ : HasLiftingProperty i.1 p.1) (h₂ : HasLiftingProperty i.2 p.2) :
    HasLiftingProperty i p := by
  constructor
  intro f g sq
  let sq₁ : CommSq f.1 i.1 p.1 g.1 := sq.map (CategoryTheory.Prod.fst C D)
  let sq₂ : CommSq f.2 i.2 p.2 g.2 := sq.map (CategoryTheory.Prod.snd C D)
  have := HasLiftingProperty.sq_hasLift sq₁
  have := HasLiftingProperty.sq_hasLift sq₂
  exact ⟨⟨{ l := (sq₁.lift, sq₂.lift)
            fac_left := Prod.ext sq₁.fac_left sq₂.fac_left
            fac_right := Prod.ext sq₁.fac_right sq₂.fac_right }⟩⟩

local instance type_factorization :
    (monomorphisms (Type u)).HasFactorization (epimorphisms (Type u)) where
  nonempty_mapFactorizationData {X Y} f := ⟨{
    Z := X ⊕ Y
    i := ↾Sum.inl
    p := ↾Sum.elim f id
    fac := rfl
    hi := (mono_iff_injective _).2 Sum.inl_injective
    hp := (epi_iff_surjective _).2 (fun y ↦ ⟨Sum.inr y, rfl⟩) }⟩

abbrev underMono (S : Type u) : MorphismProperty (Under S) :=
  (monomorphisms (Type u)).inverseImage (Under.forget S)

abbrev underEpi (S : Type u) : MorphismProperty (Under S) :=
  (epimorphisms (Type u)).inverseImage (Under.forget S)

local instance under_factorization (S : Type u) : (underMono S).HasFactorization (underEpi S) where
  nonempty_mapFactorizationData {X Y} f := by
    let d := factorizationData (monomorphisms _) (epimorphisms _) f.right
    exact ⟨{
      Z := Under.mk (X.hom ≫ d.i)
      i := Under.homMk d.i rfl
      p := Under.homMk d.p (by change (X.hom ≫ d.i) ≫ d.p = Y.hom; rw [Category.assoc, d.fac, Under.w f])
      fac := Under.UnderMorphism.ext d.fac
      hi := d.hi
      hp := d.hp }⟩

abbrev productMono : MorphismProperty Counterexample.{u} :=
  (monomorphisms (Type u)).inverseImage (CategoryTheory.Prod.fst _ _) ⊓
    (underMono Two).inverseImage (CategoryTheory.Prod.snd _ _)

abbrev productEpi : MorphismProperty Counterexample.{u} :=
  (epimorphisms (Type u)).inverseImage (CategoryTheory.Prod.fst _ _) ⊓
    (underEpi Two).inverseImage (CategoryTheory.Prod.snd _ _)

local instance product_factorization : productMono.{u}.HasFactorization productEpi.{u} where
  nonempty_mapFactorizationData {X Y} f := by
    let d₁ := factorizationData (monomorphisms _) (epimorphisms _) f.1
    let d₂ := factorizationData (underMono Two) (underEpi Two) f.2
    exact ⟨{
      Z := (d₁.Z, d₂.Z)
      i := (d₁.i, d₂.i)
      p := (d₁.p, d₂.p)
      fac := Prod.ext d₁.fac d₂.fac
      hi := ⟨d₁.hi, d₂.hi⟩
      hp := ⟨d₁.hp, d₂.hp⟩ }⟩

@[expose, instance_reducible]
def modelFromWFS (C : Type*) [Category* C] [HasFiniteLimits C] [HasFiniteColimits C]
    (L R : MorphismProperty C) [IsWeakFactorizationSystem L R] : ModelCategory C := by
  letI : CategoryWithCofibrations C := ⟨L⟩
  letI : CategoryWithFibrations C := ⟨R⟩
  letI : CategoryWithWeakEquivalences C := ⟨⊤⟩
  letI : (weakEquivalences C).HasTwoOutOfThreeProperty :=
    inferInstanceAs ((⊤ : MorphismProperty C).HasTwoOutOfThreeProperty)
  letI : IsWeakFactorizationSystem (cofibrations C) (trivialFibrations C) := by
    change IsWeakFactorizationSystem L (R ⊓ ⊤)
    simpa only [inf_top_eq] using (inferInstance : IsWeakFactorizationSystem L R)
  letI : IsWeakFactorizationSystem (trivialCofibrations C) (fibrations C) := by
    change IsWeakFactorizationSystem (L ⊓ ⊤) R
    simpa only [inf_top_eq] using (inferInstance : IsWeakFactorizationSystem L R)
  exact ModelCategory.mk' C

/-- Sets with the injection-surjection model structure and every map weak. -/
scoped instance typeModel : ModelCategory (Type u) := by
  letI : IsWeakFactorizationSystem (monomorphisms (Type u)) (epimorphisms (Type u)) :=
    .mk' _ _ type_lifting
  exact modelFromWFS (Type u) (monomorphisms _) (epimorphisms _)

/-- The injection-surjection model structure on sets under S. -/
scoped instance underModel (S : Type u) : ModelCategory (Under S) := by
  letI : IsWeakFactorizationSystem (underMono S) (underEpi S) :=
    .mk' _ _ under_lifting
  exact modelFromWFS (Under S) (underMono S) (underEpi S)

/-- The componentwise model structure on the product. -/
scoped instance productModel : ModelCategory Counterexample.{u} := by
  letI : IsWeakFactorizationSystem productMono.{u} productEpi.{u} :=
    .mk' _ _ (fun i p hi hp ↦
      product_lifting i p (type_lifting i.1 p.1 hi.1 hp.1)
        (under_lifting i.2 p.2 hi.2 hp.2))
  exact modelFromWFS Counterexample.{u} productMono.{u} productEpi.{u}


theorem type_cofibration_iff {X Y : Type u} (f : X ⟶ Y) :
    Cofibration f ↔ Function.Injective f :=
  (cofibration_iff f).trans (mono_iff_injective f)

theorem type_fibration_iff {X Y : Type u} (f : X ⟶ Y) :
    Fibration f ↔ Function.Surjective f :=
  (fibration_iff f).trans (epi_iff_surjective f)

theorem under_cofibration_iff {S : Type u} {X Y : Under S} (f : X ⟶ Y) :
    Cofibration f ↔ Function.Injective f.right :=
  (cofibration_iff f).trans (mono_iff_injective f.right)

theorem under_fibration_iff {S : Type u} {X Y : Under S} (f : X ⟶ Y) :
    Fibration f ↔ Function.Surjective f.right :=
  (fibration_iff f).trans (epi_iff_surjective f.right)

theorem product_cofibration_iff {X Y : Counterexample.{u}} (f : X ⟶ Y) :
    Cofibration f ↔ Function.Injective f.1 ∧ Function.Injective f.2.right :=
  (cofibration_iff f).trans (and_congr (mono_iff_injective f.1) (mono_iff_injective f.2.right))

theorem product_fibration_iff {X Y : Counterexample.{u}} (f : X ⟶ Y) :
    Fibration f ↔ Function.Surjective f.1 ∧ Function.Surjective f.2.right :=
  (fibration_iff f).trans (and_congr (epi_iff_surjective f.1) (epi_iff_surjective f.2.right))

theorem type_weakEquivalences : weakEquivalences (Type u) = ⊤ := rfl

theorem under_weakEquivalences (S : Type u) : weakEquivalences (Under S) = ⊤ := rfl

theorem product_weakEquivalences : weakEquivalences Counterexample.{u} = ⊤ := rfl

/-- A product map is a cofibration exactly when it lifts against the product fibrations. -/
theorem product_cofibration_iff_llp {X Y : Counterexample.{u}} (f : X ⟶ Y) :
    Cofibration f ↔ (fibrations Counterexample.{u}).llp f := by
  rw [cofibration_iff, llp_eq_of_wfs (trivialCofibrations _) (fibrations _)]
  change cofibrations Counterexample.{u} f ↔
    (cofibrations Counterexample.{u} ⊓ weakEquivalences Counterexample.{u}) f
  rw [product_weakEquivalences, inf_top_eq]

/-- A coslice injection has the left lifting property against a coslice surjection. -/
theorem under_hasLiftingProperty {S : Type u} {A B X Y : Under S}
    (i : A ⟶ B) (p : X ⟶ Y) (hi : Function.Injective i.right)
    (hp : Function.Surjective p.right) : HasLiftingProperty i p :=
  under_lifting i p ((mono_iff_injective _).2 hi) ((epi_iff_surjective _).2 hp)

theorem under_cofibration_iff_mono {S : Type u} {X Y : Under S} (f : X ⟶ Y) :
    Cofibration f ↔ Mono f := by
  rw [under_cofibration_iff, ← mono_iff_injective]
  exact ⟨fun _ ↦ Under.mono_of_mono_right f, fun _ ↦ Under.mono_right_of_mono f⟩

private theorem mono_product_iff {C D : Type*} [Category* C] [Category* D]
    {X Y : C × D} (f : X ⟶ Y) : Mono f ↔ Mono f.1 ∧ Mono f.2 := by
  constructor
  · intro hf
    constructor
    · constructor
      intro W g h e
      have eq : (CategoryTheory.Prod.mkHom g (𝟙 X.2) : (W, X.2) ⟶ X) =
          CategoryTheory.Prod.mkHom h (𝟙 X.2) :=
        (cancel_mono f).1 (Prod.ext e rfl)
      exact congrArg Prod.fst eq
    · constructor
      intro W g h e
      have eq : (CategoryTheory.Prod.mkHom (𝟙 X.1) g : (X.1, W) ⟶ X) =
          CategoryTheory.Prod.mkHom (𝟙 X.1) h :=
        (cancel_mono f).1 (Prod.ext rfl e)
      exact congrArg Prod.snd eq
  · rintro ⟨h₁, h₂⟩
    constructor
    intro W g h e
    exact Prod.ext ((cancel_mono f.1).1 (congrArg Prod.fst e))
      ((cancel_mono f.2).1 (congrArg Prod.snd e))

/-- The cofibrations in the product model are exactly the monomorphisms. -/
theorem cofibration_iff_mono {X Y : Counterexample.{u}} (f : X ⟶ Y) :
    Cofibration f ↔ Mono f := by
  rw [product_cofibration_iff, mono_product_iff, mono_iff_injective,
    ← under_cofibration_iff_mono, under_cofibration_iff]

/-- The actual categorical binary product of two cofibrations is a cofibration. -/
theorem cofibration_prod_map {W X Y Z : Counterexample.{u}}
    (f : W ⟶ Y) (g : X ⟶ Z) [Cofibration f] [Cofibration g] :
    Cofibration (Limits.prod.map f g) := by
  let := (cofibration_iff_mono f).1 ‹_›
  let := (cofibration_iff_mono g).1 ‹_›
  exact (cofibration_iff_mono _).2 inferInstance

/-- Cofibrations are closed under arbitrary small Cartesian products. -/
theorem cofibration_pi_map {ι : Type u} {X Y : ι → Counterexample.{u}}
    (f : ∀ i, X i ⟶ Y i) [∀ i, Cofibration (f i)] :
    Cofibration (Limits.Pi.map f) := by
  let (i : ι) : Mono (f i) := (cofibration_iff_mono _).1 inferInstance
  exact (cofibration_iff_mono _).2 inferInstance

/-- The two distinguished points are sent to the same point. -/
abbrev fold : Two.{u} ⟶ (PUnit : Type u) := ↾fun _ ↦ PUnit.unit

/-- The object with empty set coordinate and coinciding distinguished points. -/
abbrev foldObject : Counterexample.{u} := (PEmpty, Under.mk fold)

/-- The initial map in the displayed coordinates is identity and fold. -/
def foldInitialMap : productZero.{u} ⟶ foldObject.{u} :=
  (𝟙 _, Under.homMk fold (Category.id_comp _))

/-- The literal pair consisting of the empty identity and the fold is not a cofibration. -/
theorem foldInitialMap_not_cofibration : ¬ Cofibration foldInitialMap.{u} := by
  intro h
  have hinj := ((product_cofibration_iff _).1 h).2
  have he : (ULift.up false : Two.{u}) = ULift.up true := hinj rfl
  exact Bool.false_ne_true (congrArg ULift.down he)


/-- The singleton set used for the free-point generators. -/
abbrev Point : Type u := PUnit

/-- The free set under S on one fresh point. -/
noncomputable abbrev underPoint (S : Type u) : Under S := (Under.costar S).obj Point

/-- The empty-set inclusion into the singleton. -/
def typeGenerator : (PEmpty : Type u) ⟶ Point := ↾PEmpty.elim

/-- The undercategory map adjoining one free point. -/
noncomputable def underGenerator (S : Type u) :
    Under.mk (𝟙 S) ⟶ underPoint S :=
  Under.mkIdInitial.to _

/-- The two free-point objects of the product, with the other coordinate initial. -/
noncomputable def productPoint : Bool → Counterexample.{u}
  | false => (Point, baseZero)
  | true => (PEmpty, underPoint Two)

/-- The two arrows that adjoin a free point in just one coordinate. -/
noncomputable def productGenerator : ∀ b, productZero.{u} ⟶ productPoint b
  | false => (typeGenerator, 𝟙 _)
  | true => (𝟙 _, underGenerator Two)

private theorem lifting_from_initial_iff {C : Type*} [Category* C] {O G X Y : C}
    (hO : IsInitial O) (i : O ⟶ G) (p : X ⟶ Y) :
    HasLiftingProperty i p ↔ Function.Surjective (fun f : G ⟶ X ↦ f ≫ p) := by
  constructor
  · intro hp g
    have sq : CommSq (hO.to X) i p g := ⟨hO.hom_ext _ _⟩
    exact ⟨sq.lift, sq.fac_right⟩
  · intro hp
    constructor
    intro f g sq
    obtain ⟨l, hl⟩ := hp g
    exact ⟨⟨{ l := l, fac_left := hO.hom_ext _ _, fac_right := hl }⟩⟩

private theorem typePoint_postcomp_iff {X Y : Type u} (f : X ⟶ Y) :
    Function.Surjective (fun g : Point ⟶ X ↦ g ≫ f) ↔ Function.Surjective f := by
  constructor
  · intro h y
    obtain ⟨g, hg⟩ := h (homOfElement y)
    exact ⟨g PUnit.unit, ConcreteCategory.congr_hom hg PUnit.unit⟩
  · intro h g
    obtain ⟨x, hx⟩ := h (g PUnit.unit)
    refine ⟨homOfElement x, ?_⟩
    ext ⟨⟩
    exact hx

private theorem underPoint_postcomp_iff {S : Type u} {X Y : Under S} (f : X ⟶ Y) :
    Function.Surjective (fun g : underPoint S ⟶ X ↦ g ≫ f) ↔
      Function.Surjective f.right := by
  let adj := Under.costarAdjForget S
  rw [← typePoint_postcomp_iff]
  constructor
  · intro h g
    obtain ⟨k, hk⟩ := h ((adj.homEquiv Point Y).symm g)
    refine ⟨adj.homEquiv Point X k, ?_⟩
    simpa only [Equiv.apply_symm_apply, adj.homEquiv_naturality_right, Under.forget_obj, Under.forget_map] using
      congrArg (adj.homEquiv Point Y) hk
  · intro h g
    obtain ⟨k, hk⟩ := h (adj.homEquiv Point Y g)
    refine ⟨(adj.homEquiv Point X).symm k, (adj.homEquiv Point Y).injective ?_⟩
    simpa only [Equiv.apply_symm_apply, adj.homEquiv_naturality_right, Under.forget_obj, Under.forget_map] using hk

private noncomputable abbrev typeInitial : IsInitial (PEmpty : Type u) := Types.isInitialPEmpty

private noncomputable def baseInitial : IsInitial baseZero.{u} := Under.mkIdInitial

/-- The empty set paired with the identity under two points is initial. -/
noncomputable def productZeroIsInitial : IsInitial productZero.{u} :=
  IsInitial.ofUniqueHom (fun X ↦ (typeInitial.to X.1, baseInitial.to X.2))
    (fun _ _ ↦ Prod.ext (typeInitial.hom_ext _ _) (baseInitial.hom_ext _ _))

/-- The fold object fails cofibrancy at its actual initial map. -/
theorem fold_not_cofibrant : ¬ IsCofibrant foldObject.{u} :=
  fun h ↦ foldInitialMap_not_cofibration
    ((isCofibrant_iff_of_isInitial foldInitialMap productZeroIsInitial).1 h)

private theorem productPoint_postcomp_iff {X Y : Counterexample.{u}} (f : X ⟶ Y) :
    (∀ b, Function.Surjective (fun g : productPoint b ⟶ X ↦ g ≫ f)) ↔
      Function.Surjective f.1 ∧ Function.Surjective f.2.right := by
  rw [← typePoint_postcomp_iff, ← underPoint_postcomp_iff]
  constructor
  · intro h
    constructor
    · intro g
      obtain ⟨k, hk⟩ := h false (g, baseInitial.to Y.2)
      exact ⟨k.1, congrArg Prod.fst hk⟩
    · intro g
      obtain ⟨k, hk⟩ := h true (typeInitial.to Y.1, g)
      exact ⟨k.2, congrArg Prod.snd hk⟩
  · rintro ⟨h₁, h₂⟩ b
    cases b
    · intro g
      obtain ⟨k, hk⟩ := h₁ g.1
      exact ⟨(k, baseInitial.to X.2), Prod.ext hk (baseInitial.hom_ext _ _)⟩
    · intro g
      obtain ⟨k, hk⟩ := h₂ g.2
      exact ⟨(typeInitial.to X.1, k), Prod.ext (typeInitial.hom_ext _ _) hk⟩

/-- The free-point generator detects all fibrations of sets. -/
theorem typeGenerator_rlp :
    (ofHoms (fun _ : Unit ↦ typeGenerator.{u})).rlp = fibrations (Type u) := by
  ext X Y f
  rw [rlp_ofHoms_iff_hasLiftingProperty Unit, lifting_from_initial_iff typeInitial,
    typePoint_postcomp_iff, ← type_fibration_iff, fibration_iff]

/-- The free-point generator detects all fibrations in the coslice. -/
theorem underGenerator_rlp (S : Type u) :
    (ofHoms (fun _ : Unit ↦ underGenerator S)).rlp = fibrations (Under S) := by
  ext X Y f
  rw [rlp_ofHoms_iff_hasLiftingProperty Unit, lifting_from_initial_iff Under.mkIdInitial,
    underPoint_postcomp_iff, ← under_fibration_iff, fibration_iff]

/-- The two coordinate generators detect all fibrations in the product. -/
theorem productGenerator_rlp :
    (ofHoms productGenerator.{u}).rlp = fibrations Counterexample.{u} := by
  ext X Y f
  rw [← fibration_iff, product_fibration_iff, ← productPoint_postcomp_iff]
  constructor
  · intro h b
    exact (lifting_from_initial_iff productZeroIsInitial _ f).1 (h _ (ofHoms.mk b))
  · intro h A B i hi
    cases hi with
    | mk b => exact (lifting_from_initial_iff productZeroIsInitial _ f).2 (h b)


section Presentability

open Cardinal
attribute [local instance] fact_isRegular_aleph0

private theorem point_presentable : IsCardinalPresentable (Point : Type u) (ℵ₀ : Cardinal.{u}) :=
  (Types.isCardinalPresentable_iff _).2 (hasCardinalLT_of_finite _ _ le_rfl)

private theorem underPoint_presentable (S : Type u) :
    IsCardinalPresentable (underPoint S) (ℵ₀ : Cardinal.{u}) := by
  have : IsCardinalPresentable (Point : Type u) ℵ₀ := point_presentable
  have : (Under.forget S).IsCardinalAccessible (ℵ₀ : Cardinal.{u}) :=
    ⟨fun J _ _ ↦ by
      have := isFiltered_of_isCardinalFiltered J (ℵ₀ : Cardinal.{u})
      have : IsConnected J := IsFiltered.isConnected J
      infer_instance⟩
  exact (Under.costarAdjForget S).isCardinalPresentable_leftAdjoint_obj _ _

private theorem typePoint_separates {X Y : Type u} {f g : X ⟶ Y}
    (h : ∀ k : Point ⟶ X, k ≫ f = k ≫ g) : f = g := by
  ext x
  exact ConcreteCategory.congr_hom (h (homOfElement x)) PUnit.unit

private theorem underPoint_separates {S : Type u} {X Y : Under S} {f g : X ⟶ Y}
    (h : ∀ k : underPoint S ⟶ X, k ≫ f = k ≫ g) : f = g := by
  apply Under.UnderMorphism.ext
  apply typePoint_separates
  intro k
  let adj := Under.costarAdjForget S
  simpa only [adj.homEquiv_naturality_right, Equiv.apply_symm_apply,
    Under.forget_obj, Under.forget_map] using
    congrArg (adj.homEquiv Point Y) (h ((adj.homEquiv Point X).symm k))

private theorem underPoint_strongGenerator (S : Type u) :
    (ObjectProperty.singleton (underPoint S)).IsStrongGenerator := by
  rw [ObjectProperty.isStrongGenerator_iff]
  constructor
  · intro X Y f g h
    exact underPoint_separates (fun k ↦ h _ ⟨()⟩ k)
  · intro X Y f hf h
    have hsurj := (underPoint_postcomp_iff f).1 (h _ ⟨()⟩)
    have : IsIso ((Under.forget S).map f) :=
      (isIso_iff_bijective f.right).2
        ⟨(mono_iff_injective _).1 (Under.mono_right_of_mono f), hsurj⟩
    exact isIso_of_reflects_iso f (Under.forget S)

/-- Sets under S are locally finitely presentable, using the free point as a strong generator. -/
scoped instance underLocallyFinitelyPresentable (S : Type u) :
    IsLocallyFinitelyPresentable.{u} (Under S) := by
  change IsCardinalLocallyPresentable _ (ℵ₀ : Cardinal.{u})
  rw [IsCardinalLocallyPresentable.iff_exists_isStrongGenerator]
  refine ⟨ObjectProperty.singleton (underPoint S), inferInstance, underPoint_strongGenerator S, ?_⟩
  rw [ObjectProperty.singleton_le_iff, isCardinalPresentable_iff]
  exact underPoint_presentable S

private noncomputable def firstPointAdj :
    CategoryTheory.Prod.sectL (Type u) baseZero.{u} ⊣
      CategoryTheory.Prod.fst (Type u) Base.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ Y ↦
        { toFun := Prod.fst
          invFun := fun f ↦ (f, baseInitial.to Y.2)
          left_inv := fun _ ↦ Prod.ext rfl (baseInitial.hom_ext _ _)
          right_inv := fun _ ↦ rfl }
      homEquiv_naturality_left_symm := fun _ _ ↦ Prod.ext rfl (baseInitial.hom_ext _ _)
      homEquiv_naturality_right := fun _ _ ↦ rfl }

private noncomputable def secondPointAdj :
    CategoryTheory.Prod.sectR (PEmpty : Type u) Base.{u} ⊣
      CategoryTheory.Prod.snd (Type u) Base.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ Y ↦
        { toFun := Prod.snd
          invFun := fun f ↦ (typeInitial.to Y.1, f)
          left_inv := fun _ ↦ Prod.ext (typeInitial.hom_ext _ _) rfl
          right_inv := fun _ ↦ rfl }
      homEquiv_naturality_left_symm := fun _ _ ↦ Prod.ext (typeInitial.hom_ext _ _) rfl
      homEquiv_naturality_right := fun _ _ ↦ rfl }

local instance firstProjectionAccessible :
    (CategoryTheory.Prod.fst (Type u) Base.{u}).IsCardinalAccessible (ℵ₀ : Cardinal.{u}) where
  preservesColimitOfShape _ _ _ :=
    ⟨fun {F} ↦ preservesColimit_of_preserves_colimit_cocone
      (productColimitCocone F).isColimit (colimit.isColimit _)⟩

local instance secondProjectionAccessible :
    (CategoryTheory.Prod.snd (Type u) Base.{u}).IsCardinalAccessible (ℵ₀ : Cardinal.{u}) where
  preservesColimitOfShape _ _ _ :=
    ⟨fun {F} ↦ preservesColimit_of_preserves_colimit_cocone
      (productColimitCocone F).isColimit (colimit.isColimit _)⟩

private theorem productPoint_presentable (b : Bool) :
    IsCardinalPresentable (productPoint b : Counterexample.{u}) (ℵ₀ : Cardinal.{u}) := by
  cases b
  · have : IsCardinalPresentable (Point : Type u) ℵ₀ := point_presentable
    exact firstPointAdj.isCardinalPresentable_leftAdjoint_obj _ Point
  · have : IsCardinalPresentable (underPoint Two.{u}) (ℵ₀ : Cardinal.{u}) :=
      underPoint_presentable _
    exact secondPointAdj.isCardinalPresentable_leftAdjoint_obj _ (underPoint Two)

private theorem productPoint_strongGenerator :
    (ObjectProperty.ofObj productPoint.{u}).IsStrongGenerator := by
  rw [ObjectProperty.isStrongGenerator_iff]
  constructor
  · intro X Y f g h
    refine Prod.ext (typePoint_separates fun k ↦ ?_) (underPoint_separates fun k ↦ ?_)
    · exact congrArg Prod.fst (h _ ⟨false⟩ (k, baseInitial.to X.2))
    · exact congrArg Prod.snd (h _ ⟨true⟩ (typeInitial.to X.1, k))
  · intro X Y f hf h
    have hinj := (product_cofibration_iff f).1 ((cofibration_iff_mono f).2 hf)
    have hsurj := (productPoint_postcomp_iff f).1 (fun b ↦ h _ ⟨b⟩)
    have : IsIso ((Under.forget Two).map f.2) :=
      (isIso_iff_bijective f.2.right).2 ⟨hinj.2, hsurj.2⟩
    exact (isIso_prod_iff (Type u) Base).2 ⟨(isIso_iff_bijective f.1).2 ⟨hinj.1, hsurj.1⟩,
      isIso_of_reflects_iso f.2 (Under.forget Two)⟩

/-- The product is locally finitely presentable using the two free-point objects. -/
scoped instance productLocallyFinitelyPresentable :
    IsLocallyFinitelyPresentable.{u} Counterexample.{u} := by
  change IsCardinalLocallyPresentable _ (ℵ₀ : Cardinal.{u})
  rw [IsCardinalLocallyPresentable.iff_exists_isStrongGenerator]
  refine ⟨_, inferInstance, productPoint_strongGenerator, ?_⟩
  rw [ObjectProperty.ofObj_le_iff]
  exact productPoint_presentable

/-- The coslice is locally presentable at the regular cardinal ℵ₀. -/
scoped instance underLocallyPresentable (S : Type u) : IsLocallyPresentable.{u} (Under S) where
  exists_cardinal := ⟨ℵ₀, fact_isRegular_aleph0, underLocallyFinitelyPresentable S⟩

/-- The product is locally presentable at the regular cardinal ℵ₀. -/
scoped instance productLocallyPresentable : IsLocallyPresentable.{u} Counterexample.{u} where
  exists_cardinal := ⟨ℵ₀, fact_isRegular_aleph0, productLocallyFinitelyPresentable⟩

end Presentability

section Generation
local instance generatorIndexSmall (ι : Type) : Small.{u} ι := small_lift.{0, u} ι

private theorem generated_cofibrations {C : Type*} [Category* C] [ModelCategory C]
    [IsLocallyPresentable.{u} C] (G : MorphismProperty C) [IsSmall.{u} G]
    (hG : G.rlp = fibrations C) (hW : weakEquivalences C = ⊤) :
    cofibrations C = weakSaturation.{u} G ∧ trivialCofibrations C = weakSaturation.{u} G := by
  have h : trivialCofibrations C = cofibrations C := by
    change cofibrations C ⊓ weakEquivalences C = _
    rw [hW, inf_top_eq]
  have hg : weakSaturation.{u} G = trivialCofibrations C := by
    rw [weakSaturation_eq_llp_rlp_of_isLocallyPresentable, hG,
      llp_eq_of_wfs (trivialCofibrations C) (fibrations C)]
  exact ⟨h.symm.trans hg.symm, hg.symm⟩

/-- The single free-point map generates both cofibration classes on sets. -/
theorem type_generated :
    cofibrations (Type u) = weakSaturation.{u} (ofHoms (fun _ : Unit ↦ typeGenerator.{u})) ∧
    trivialCofibrations (Type u) =
      weakSaturation.{u} (ofHoms (fun _ : Unit ↦ typeGenerator.{u})) :=
  generated_cofibrations _ typeGenerator_rlp type_weakEquivalences

/-- The single free-point map generates both cofibration classes on the coslice. -/
theorem under_generated (S : Type u) :
    cofibrations (Under S) = weakSaturation.{u} (ofHoms (fun _ : Unit ↦ underGenerator S)) ∧
    trivialCofibrations (Under S) =
      weakSaturation.{u} (ofHoms (fun _ : Unit ↦ underGenerator S)) :=
  generated_cofibrations _ (underGenerator_rlp S) (under_weakEquivalences S)

/-- The two coordinate maps generate both cofibration classes on the product. -/
theorem product_generated :
    cofibrations Counterexample.{u} = weakSaturation.{u} (ofHoms productGenerator.{u}) ∧
    trivialCofibrations Counterexample.{u} = weakSaturation.{u} (ofHoms productGenerator.{u}) :=
  generated_cofibrations _ productGenerator_rlp product_weakEquivalences

/-- The locally finitely presentable product has both cofibration classes generated by
the same small family. In particular the actual model category is combinatorial. -/
theorem product_combinatorial :
    IsLocallyFinitelyPresentable.{u} Counterexample.{u} ∧
      ∃ (G : MorphismProperty Counterexample.{u}) (_ : IsSmall.{u} G),
        cofibrations Counterexample.{u} = weakSaturation.{u} G ∧
        trivialCofibrations Counterexample.{u} = weakSaturation.{u} G :=
  ⟨productLocallyFinitelyPresentable, ofHoms productGenerator.{u}, inferInstance, product_generated⟩

end Generation

/-- The underlying model category of the witness fails all-object cofibrancy. -/
theorem not_all_cofibrant : ¬ (∀ X : Counterexample.{u}, IsCofibrant X) :=
  fun h ↦ fold_not_cofibrant (h foldObject)

end HigherToposTheory.SquareZeroCofibrancy
