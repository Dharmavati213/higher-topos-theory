module

public import Mathlib.CategoryTheory.Groupoid.Grpd.Basic
public import Mathlib.CategoryTheory.IsoCat
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Yoneda

/-!
# Groupoid objects in sets

HTT Example 6.1.2.1, April 9, 2017, printed p. 536
([PDF p. 554](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=554)).
We use the description immediately preceding the example, as a presheaf of
small groupoids with representable object and total-arrow presheaves.
-/

public section

universe u

open CategoryTheory Opposite

namespace HigherToposTheory
namespace GroupoidObjectsInSets

/-- The set of all arrows, including their source and target. -/
abbrev TotalArrow (G : Grpd.{u, u}) := Σ x y : G, x ⟶ y

/-- The total-arrow functor on small groupoids. -/
@[expose]
def arrows : Grpd.{u, u} ⥤ Type u where
  obj G := TotalArrow G
  map F := ↾fun ⟨x, y, f⟩ ↦ ⟨F.obj x, F.obj y, F.map f⟩
  map_id G := by
    apply ConcreteCategory.hom_ext
    intro a
    rcases a with ⟨x, y, f⟩
    rfl
  map_comp F H := by
    apply ConcreteCategory.hom_ext
    intro a
    rcases a with ⟨x, y, f⟩
    rfl

/-- Both literal underlying presheaves must be representable. -/
@[expose]
def IsGroupoidObject (F : (Type u)ᵒᵖ ⥤ Grpd.{u, u}) : Prop :=
  (F ⋙ Grpd.objects).IsRepresentable ∧ (F ⋙ arrows).IsRepresentable

/-- At the probe set `A`, the constant groupoid `G` takes the form of
`A`-indexed families, with pointwise arrows and reindexing along maps of sets. -/
@[expose]
def families (G : Grpd.{u, u}) : (Type u)ᵒᵖ ⥤ Grpd.{u, u} where
  obj A := Grpd.of (A.unop → G)
  map f := Pi.comap (fun _ ↦ G) f.unop

/-- Postcompose a family by a functor of its values. -/
@[expose]
def familyMap {G H : Grpd.{u, u}} (f : G ⟶ H) : families G ⟶ families H where
  app A := Functor.pi (fun _ : A.unop ↦ f)
  naturality := by intros; rfl

private abbrev Point : Type u := PUnit.{u + 1}

/-- The map from the singleton with value `a`. -/
@[expose]
def point {A : Type u} (a : A) : PUnit.{u + 1} ⟶ A := ↾fun _ ↦ a

/-- Evaluate a groupoid presheaf at a singleton. -/
abbrev atPoint (F : (Type u)ᵒᵖ ⥤ Grpd.{u, u}) : Grpd.{u, u} :=
  F.obj (op PUnit.{u + 1})

/-- Restrict each object and arrow along every point of the probe set. -/
@[expose]
def evaluation (F : (Type u)ᵒᵖ ⥤ Grpd.{u, u}) : F ⟶ families (atPoint F) where
  app A := Functor.pi' (fun a : A.unop ↦ F.map (point a).op)
  naturality {A B} f := by
    change F.map f ⋙ Functor.pi' (fun b : B.unop ↦ F.map (point b).op) =
      Functor.pi' (fun a : A.unop ↦ F.map (point a).op) ⋙
        Pi.comap (fun _ ↦ atPoint F) f.unop
    apply Functor.pi_ext
    intro b
    change F.map f ⋙ F.map (point b).op = F.map (point (f.unop b)).op
    exact (F.map_comp f _).symm.trans (congrArg F.map rfl)

theorem evaluation_obj (F : (Type u)ᵒᵖ ⥤ Grpd.{u, u}) (A : (Type u)ᵒᵖ)
    (x : F.obj A) (a : A.unop) :
    ((evaluation F).app A).obj x a = (F.map (point a).op).obj x := by
  unfold evaluation
  rfl

theorem evaluation_map (F : (Type u)ᵒᵖ ⥤ Grpd.{u, u}) (A : (Type u)ᵒᵖ)
    {x y : F.obj A} (f : x ⟶ y) (a : A.unop) :
    ((evaluation F).app A).map f a = (F.map (point a).op).map f := by
  unfold evaluation
  rfl

/-- The comparison to families commutes with natural transformations of presheaves. -/
theorem evaluation_natural {F H : (Type u)ᵒᵖ ⥤ Grpd.{u, u}} (η : F ⟶ H) :
    evaluation F ≫ familyMap (η.app (op PUnit.{u + 1})) = η ≫ evaluation H := by
  apply NatTrans.ext
  funext A
  apply Functor.pi_ext
  intro a
  exact η.naturality (point a).op

private theorem points_bijective {P : (Type u)ᵒᵖ ⥤ Type u} {R : Type u}
    (e : P.RepresentableBy R) (A : Type u) :
    Function.Bijective (fun x : P.obj (op A) ↦ fun a : A ↦ P.map (point a).op x) := by
  let ePoint : (Point ⟶ R) ≃ R := TypeCat.homEquiv.trans (Equiv.punitArrowEquiv R)
  let equiv : P.obj (op A) ≃ (A → P.obj (op Point)) :=
    e.homEquiv.symm.trans (TypeCat.homEquiv.trans
      (Equiv.piCongrRight fun _ ↦ ePoint.symm.trans e.homEquiv))
  convert equiv.bijective using 1
  funext x a
  change P.map (point a).op x = e.homEquiv (point a ≫ e.homEquiv.symm x)
  rw [e.homEquiv_comp, Equiv.apply_symm_apply]

/-- An arrow of families is a family of arrows, including both endpoints. -/
@[expose]
def arrowFamiliesEquiv (A : Type u) (G : Grpd.{u, u}) :
    TotalArrow (Grpd.of (A → G)) ≃ (A → TotalArrow G) where
  toFun f a := ⟨f.1 a, f.2.1 a, f.2.2 a⟩
  invFun f := ⟨fun a ↦ (f a).1, fun a ↦ (f a).2.1, fun a ↦ (f a).2.2⟩
  left_inv := by rintro ⟨x, y, f⟩; rfl
  right_inv := by
    intro f
    funext a
    change ⟨(f a).1, (f a).2.1, (f a).2.2⟩ = f a
    rcases f a with ⟨x, y, g⟩
    rfl

/-- The actual object set of `G` represents objects of its family presheaf. -/
@[expose]
def families_objectsRepresentedBy (G : Grpd.{u, u}) :
    (families G ⋙ Grpd.objects).RepresentableBy G where
  homEquiv := TypeCat.homEquiv
  homEquiv_comp := by intros; rfl

/-- The actual total-arrow set of `G` represents arrows of its family presheaf. -/
@[expose]
def families_arrowsRepresentedBy (G : Grpd.{u, u}) :
    (families G ⋙ arrows).RepresentableBy (TotalArrow G) where
  homEquiv := TypeCat.homEquiv.trans (arrowFamiliesEquiv _ G).symm
  homEquiv_comp := by intros; rfl

/-- Families in any small groupoid form a groupoid object of sets. -/
theorem families_isGroupoidObject (G : Grpd.{u, u}) : IsGroupoidObject (families G) :=
  ⟨(families_objectsRepresentedBy G).isRepresentable,
    (families_arrowsRepresentedBy G).isRepresentable⟩

private theorem functor_isIso {G H : Grpd.{u, u}} (f : G ⟶ H)
    (hobj : Function.Bijective f.obj) (harr : Function.Bijective (arrows.map f)) :
    f.IsIso where
  faithful := ⟨by
    intro x y g h eq
    have e : (⟨x, y, g⟩ : TotalArrow G) = ⟨x, y, h⟩ := harr.injective (by
      change (⟨f.obj x, f.obj y, f.map g⟩ : TotalArrow H) =
        ⟨f.obj x, f.obj y, f.map h⟩
      rw [eq])
    simpa only [Sigma.mk.inj_iff, heq_eq_eq, true_and] using e⟩
  full := ⟨by
    intro x y g
    obtain ⟨⟨x', y', h⟩, eq⟩ := harr.surjective ⟨f.obj x, f.obj y, g⟩
    have hx : x' = x := hobj.injective (congrArg Sigma.fst eq)
    subst x'
    have hy : y' = y := hobj.injective (congrArg (fun t : TotalArrow H ↦ t.2.1) eq)
    subst y'
    change (⟨f.obj x, f.obj y, f.map h⟩ : TotalArrow H) = ⟨f.obj x, f.obj y, g⟩ at eq
    exact ⟨h, by simpa only [Sigma.mk.inj_iff, heq_eq_eq, true_and] using eq⟩⟩
  bijective_obj := hobj

/-- The pointwise evaluation functor at any probe is an isomorphism of categories. -/
theorem evaluation_isIso {F : (Type u)ᵒᵖ ⥤ Grpd.{u, u}}
    (hF : IsGroupoidObject F) (A : Type u) : ((evaluation F).app (op A)).IsIso := by
  obtain ⟨O, ⟨eO⟩⟩ := hF.1.has_representation
  obtain ⟨M, ⟨eM⟩⟩ := hF.2.has_representation
  apply functor_isIso _ (points_bijective eO A)
  exact (arrowFamiliesEquiv A (atPoint F)).symm.bijective.comp (points_bijective eM A)

/-- For a groupoid object in sets, evaluation at the points of each set is
a natural isomorphism to the families in the groupoid at the singleton. -/
@[expose]
noncomputable def evaluationIso {F : (Type u)ᵒᵖ ⥤ Grpd.{u, u}} (hF : IsGroupoidObject F) :
    F ≅ families (atPoint F) :=
  NatIso.ofComponents (fun A ↦
    letI := evaluation_isIso hF A.unop
    let e := ((evaluation F).app A).asIsomorphism
    { hom := e.functor
      inv := e.inverse
      hom_inv_id := e.unit_eq.symm
      inv_hom_id := e.counit_eq }) (fun f ↦ (evaluation F).naturality f)

theorem evaluationIso_hom {F : (Type u)ᵒᵖ ⥤ Grpd.{u, u}} (hF : IsGroupoidObject F) :
    (evaluationIso hF).hom = evaluation F := by
  unfold evaluationIso
  rfl

/-- The family presheaf evaluated at a singleton recovers the original groupoid. -/
@[expose]
def atPointFamiliesIso (G : Grpd.{u, u}) : atPoint (families G) ≅ G where
  hom := Pi.eval (fun _ : PUnit.{u + 1} ↦ G) PUnit.unit
  inv := Functor.pi' (fun _ : PUnit.{u + 1} ↦ 𝟭 G)
  hom_inv_id := by
    apply Functor.pi_ext
    intro a
    cases a
    rfl
  inv_hom_id := by rfl

/-- The full subcategory cut out by the two representability hypotheses. -/
abbrev GroupoidObject :=
  ObjectProperty.FullSubcategory
    (IsGroupoidObject : ObjectProperty ((Type u)ᵒᵖ ⥤ Grpd.{u, u}))

/-- Regard a groupoid as its groupoid object of families. -/
@[expose]
def asGroupoidObject : Grpd.{u, u} ⥤ GroupoidObject.{u} where
  obj G := ⟨families G, families_isGroupoidObject G⟩
  map f := ObjectProperty.homMk (familyMap f)

/-- Evaluate a groupoid object of sets at the singleton. -/
@[expose]
def groupoidAtPoint : GroupoidObject.{u} ⥤ Grpd.{u, u} where
  obj F := atPoint F.obj
  map η := η.hom.app (op PUnit.{u + 1})

/-- HTT Example 6.1.2.1. Groupoid objects of sets are equivalent to small
groupoids by taking families and evaluating at the singleton. -/
@[expose]
noncomputable def groupoidsEquivGroupoidObjects : Grpd.{u, u} ≌ GroupoidObject.{u} :=
  CategoryTheory.Equivalence.mk asGroupoidObject groupoidAtPoint
    (NatIso.ofComponents (fun G ↦ (atPointFamiliesIso G).symm) (by intros; rfl))
    (NatIso.ofComponents
      (fun F ↦ ObjectProperty.isoMk IsGroupoidObject (evaluationIso F.property).symm)
      (by
        intro F H η
        apply ObjectProperty.hom_ext IsGroupoidObject
        change familyMap (η.hom.app (op PUnit.{u + 1})) ≫ (evaluationIso H.property).inv =
          (evaluationIso F.property).inv ≫ η.hom
        rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, evaluationIso_hom,
          evaluationIso_hom]
        exact evaluation_natural η.hom))

end GroupoidObjectsInSets
end HigherToposTheory
