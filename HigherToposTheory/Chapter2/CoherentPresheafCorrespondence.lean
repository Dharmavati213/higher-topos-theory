module

public import HigherToposTheory.Chapter2.CoherentUnstraighteningFiber
public import Mathlib.CategoryTheory.Enriched.Opposite
public import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment

/-!
# The one-apex correspondence of a simplicial presheaf

An enriched simplicial presheaf supplies the forward Hom to the apex of a
one-apex simplicial correspondence. Composition from the old base into the
apex is the evaluation of the presheaf action. This is the correspondence
used in [IAS HTT §2.2.1, pp. 73–74](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=91).
The coherent slice gives the strict fiber of the resulting representer,
as in [Remark 2.2.2.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=95).
-/

public section

open CategoryTheory BraidedCategory EnrichedCategory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd toUnit)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- A simplicial presheaf on the old base, valued in the cartesian closed
self-enrichment of simplicial sets. -/
abbrev SimplicialPresheaf (B : SmallSimplicialCategory.{u}) :=
  @EnrichedFunctor SSet.{u} _ _ Bᵒᵖ _ SSet.{u} (MonoidalClosed.enrichedCategorySelf SSet.{u})

namespace SimplicialPresheaf

local instance (priority := 2000) : EnrichedCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedCategorySelf SSet.{u}

variable {B : SmallSimplicialCategory.{u}} (F : SimplicialPresheaf B)

/-- The actual presheaf value at an object of the original old category. -/
abbrev value (b : B) : SSet.{u} := F.obj (op b)

private abbrev evaluation (x y : B) : F.value y ⊗ (x ⟶[SSet.{u}] y) ⟶ F.value x :=
  MonoidalClosed.uncurry (F.map (op y) (op x))

/-- The action of the original forward Hom on the contravariant presheaf. -/
@[expose] def action (x y : B) : (x ⟶[SSet.{u}] y) ⊗ F.value y ⟶ F.value x :=
  (β_ _ _).hom ≫ MonoidalClosed.uncurry (F.map (op y) (op x))

private theorem evaluation_id (x : B) :
    F.value x ◁ eId SSet.{u} x ≫ F.evaluation x x = (ρ_ (F.value x)).hom := by
  have hid := F.map_id (op x)
  change eId SSet.{u} x ≫ F.map (op x) (op x) = MonoidalClosed.id (F.value x) at hid
  have h := congrArg (fun f ↦ MonoidalClosed.uncurry f) hid
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.id_eq, MonoidalClosed.uncurry_curry] at h
  exact h

/-- Composing with the old enriched identity gives the original presheaf value. -/
theorem action_id (x : B) :
    (λ_ (F.value x)).inv ≫ eId SSet.{u} x ▷ F.value x ≫ F.action x x = 𝟙 (F.value x) := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro v
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (F.evaluation_id x) d) ⟨v, PUnit.unit⟩

private theorem evaluation_comp (x y z : B) :
    F.value z ◁ ((β_ (y ⟶[SSet.{u}] z) (x ⟶[SSet.{u}] y)).hom ≫ eComp SSet.{u} x y z) ≫
        F.evaluation x z =
      F.value z ◁ (F.map (op z) (op y) ⊗ₘ F.map (op y) (op x)) ≫
        MonoidalClosed.compTranspose (F.value z) (F.value y) (F.value x) := by
  have hcomp := F.map_comp (op z) (op y) (op x)
  change ((β_ _ _).hom ≫ eComp SSet.{u} x y z) ≫ F.map (op z) (op x) =
    (F.map (op z) (op y) ⊗ₘ F.map (op y) (op x)) ≫
      MonoidalClosed.comp (F.value z) (F.value y) (F.value x) at hcomp
  have h := congrArg (fun f ↦ MonoidalClosed.uncurry f) hcomp
  simp only [MonoidalClosed.uncurry_natural_left, MonoidalClosed.comp_eq,
    MonoidalClosed.uncurry_curry] at h
  exact h

/-- The mixed action respects the original composition in the old category. -/
theorem action_comp (x y z : B) :
    (α_ (x ⟶[SSet.{u}] y) (y ⟶[SSet.{u}] z) (F.value z)).inv ≫
        eComp SSet.{u} x y z ▷ F.value z ≫ F.action x z =
      (x ⟶[SSet.{u}] y) ◁ F.action y z ≫ F.action x y := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨f, g, v⟩
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (F.evaluation_comp x y z) d) ⟨v, g, f⟩

/-- A transformation satisfying naturality on the actual simplicial Hom in
every degree, expressed by the unit-graded enriched naturality condition. -/
abbrev Transformation (G : SimplicialPresheaf B) :=
  GradedNatTrans ((Center.ofBraided SSet.{u}).obj (𝟙_ SSet.{u})) F G

namespace Transformation

variable {F} {G : SimplicialPresheaf B} (α : F.Transformation G)

/-- The component on the original presheaf value. -/
abbrev mapValue (x : B) : F.value x ⟶ G.value x :=
  MonoidalClosed.uncurry' (α.app (op x))

/-- Naturality intertwines the actual mixed compositions in the two correspondences. -/
theorem action_naturality (x y : B) :
    F.action x y ≫ mapValue α x =
      (x ⟶[SSet.{u}] y) ◁ mapValue α y ≫ G.action x y := by
  have h := α.naturality (op y) (op x)
  change (β_ (𝟙_ SSet.{u}) (x ⟶[SSet.{u}] y)).hom ≫
      (F.map (op y) (op x) ⊗ₘ α.app (op x)) ≫
        MonoidalClosed.comp (F.value y) (F.value x) (G.value x) =
      (α.app (op y) ⊗ₘ G.map (op y) (op x)) ≫
        MonoidalClosed.comp (F.value y) (G.value y) (G.value x) at h
  have h' := congrArg (fun f ↦ MonoidalClosed.uncurry f) h
  simp only [MonoidalClosed.uncurry_natural_left, MonoidalClosed.comp_eq,
    MonoidalClosed.uncurry_curry] at h'
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨g, v⟩
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h' d) ⟨v, PUnit.unit, g⟩

end Transformation

/-- The objects of the correspondence are the original base objects and one new apex. -/
@[expose] def Correspondence (_F : SimplicialPresheaf B) : Type u := Option B

namespace Correspondence

/-- An original old-base object in the correspondence. -/
abbrev old (x : B) : F.Correspondence := some x

/-- The new apex in the correspondence. -/
abbrev apex : F.Correspondence := none

/-- The four Homs determined by the old block and the presheaf. -/
@[expose] def hom (x y : F.Correspondence) : SSet.{u} :=
  match x, y with
  | .some x, .some y => x ⟶[SSet.{u}] y
  | .some x, .none => F.value x
  | .none, .some _ => (⊥ : (𝟙_ SSet.{u}).Subcomplex)
  | .none, .none => 𝟙_ SSet.{u}

/-- Composition is the original old composition or the actual presheaf action.
The unit acts at the apex, and reverse Homs are initial. -/
@[expose] def composition (x y z : F.Correspondence) :
    (hom F x y ⊗ hom F y z) ⟶ hom F x z :=
  match x, y, z with
  | .some x, .some y, .some z => eComp SSet.{u} x y z
  | .some x, .some y, .none => F.action x y
  | .some _, .none, .some _ => snd _ _ ≫ Subcomplex.isInitialBot.to _
  | .some _, .none, .none => fst _ _
  | .none, .some _, .some _ => fst _ _
  | .none, .some _, .none => toUnit _
  | .none, .none, .some _ => snd _ _
  | .none, .none, .none => fst _ _

private theorem emptyHom_elim {d : SimplexCategoryᵒᵖ}
    (v : ((⊥ : (𝟙_ SSet.{u}).Subcomplex) : SSet.{u}).obj d) : False := v.property

/-- The actual one-apex enriched category, with the old Homs and the specified presheaf. -/
instance enrichedCategory : EnrichedCategory SSet.{u} F.Correspondence where
  Hom := hom F
  id := fun x ↦ match x with
    | .some x => eId SSet.{u} x
    | .none => 𝟙 _
  comp := composition F
  id_comp
    | none, none => by
      apply NatTrans.ext
      funext d
      apply ConcreteCategory.hom_ext
      rintro ⟨⟩
      rfl
    | none, some _ => by
      apply NatTrans.ext
      funext d
      apply ConcreteCategory.hom_ext
      intro v
      exact (emptyHom_elim v).elim
    | some x, none => F.action_id x
    | some x, some y => e_id_comp SSet.{u} x y
  comp_id
    | none, none => by
      apply NatTrans.ext
      funext d
      apply ConcreteCategory.hom_ext
      intro v
      rfl
    | none, some _ => by
      apply NatTrans.ext
      funext d
      apply ConcreteCategory.hom_ext
      intro v
      exact (emptyHom_elim v).elim
    | some _, none => by
      apply NatTrans.ext
      funext d
      apply ConcreteCategory.hom_ext
      intro v
      rfl
    | some x, some y => e_comp_id SSet.{u} x y
  assoc := by
    intro w x y z
    cases w <;> cases x <;> cases y <;> cases z
    case some.some.some.some w x y z => exact e_assoc SSet.{u} w x y z
    case some.some.some.none w x y => exact F.action_comp w x y
    all_goals
      apply NatTrans.ext
      funext d
      apply ConcreteCategory.hom_ext
      rintro ⟨f, g, h⟩
    all_goals first
      | rfl
      | exact (emptyHom_elim f).elim
      | exact (emptyHom_elim g).elim
      | exact (emptyHom_elim h).elim

/-- The actual small simplicial category of the one-apex correspondence. -/
abbrev asSCat : SmallSimplicialCategory.{u} :=
  EnrichedCat.of SSet.{u} F.Correspondence

/-- Inclusion of the original old block, with identity map on each Hom. -/
@[expose] def inclusion : B ⟶ asSCat F where
  obj := old F
  map x y := 𝟙 (x ⟶[SSet.{u}] y)
  map_id _ := Category.comp_id _
  map_comp x y z := by
    change eComp SSet.{u} x y z ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp SSet.{u} x y z
    rw [Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp]

/-- The forward Hom to the apex is the original presheaf value. -/
abbrev forwardHomIso (x : B) :
    (old F x ⟶[SSet.{u}] apex F) ≅ F.value x := Iso.refl _

/-- The original action is composition from an old Hom with the forward Hom to the apex. -/
theorem forwardHom_action (x y : B) :
    eComp SSet.{u} (old F x) (old F y) (apex F) = F.action x y := rfl

/-- The reverse Hom from the apex to an original object is initial. -/
def reverseHomIsInitial (x : B) : IsInitial (apex F ⟶[SSet.{u}] old F x) :=
  Subcomplex.isInitialBot

/-- The endomorphism simplicial set of the apex is terminal. -/
def apexHomIsTerminal : IsTerminal (apex F ⟶[SSet.{u}] apex F) :=
  CartesianMonoidalCategory.isTerminalTensorUnit

section

variable {F} {G : SimplicialPresheaf B} (α : F.Transformation G)

/-- An enriched transformation induces a functor of the original correspondences.
It fixes the old object labels and the apex, and uses the component on each forward Hom. -/
@[expose] def map : asSCat F ⟶ asSCat G where
  obj x := x
  map x y := match x, y with
    | .some x, .some y => 𝟙 (x ⟶[SSet.{u}] y)
    | .some x, .none => Transformation.mapValue α x
    | .none, .some _ => 𝟙 _
    | .none, .none => 𝟙 _
  map_id := by
    intro x
    cases x <;> exact Category.comp_id _
  map_comp := by
    intro x y z
    cases x <;> cases y <;> cases z
    case some.some.none x y =>
      change F.action x y ≫ Transformation.mapValue α x =
        (𝟙 (x ⟶[SSet.{u}] y) ⊗ₘ Transformation.mapValue α y) ≫ G.action x y
      rw [id_tensorHom]
      exact Transformation.action_naturality α x y
    all_goals
      apply NatTrans.ext
      funext d
      apply ConcreteCategory.hom_ext
      rintro ⟨f, g⟩
      rfl

/-- The induced correspondence map restricts to the original inclusion of the old base. -/
theorem inclusion_map : inclusion F ≫ map α = inclusion G := by
  apply EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl)
  intro x y
  change (𝟙 (x ⟶[SSet.{u}] y) ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _
  simp only [Category.comp_id]

/-- The induced correspondence map sends the actual appended apex to the appended apex. -/
theorem map_apex : (map α).obj (apex F) = apex G := rfl

/-- On the forward Hom the induced map is the original transformation component. -/
theorem map_forwardHom (x : B) :
    (map α).map (old F x) (apex F) = Transformation.mapValue α x := rfl

end

end Correspondence

open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSingular)

variable {S : SSet.{u}}

/-- The coherent slice representer for the actual correspondence of `F`. -/
@[expose] def unstraightening (φ : coherentRealization.obj S ⟶ B) : Over S :=
  coherentUnstraightening (φ ≫ Correspondence.inclusion F) (Correspondence.apex F)

/-- The strict pullback at a vertex of the original simplicial base. -/
abbrev unstraighteningFiber (φ : coherentRealization.obj S ⟶ B) (s : S _⦋0⦌) : SSet.{u} :=
  pullback (F.unstraightening φ).hom (SSet.const s : Δ[0] ⟶ S)

/-- The strict fiber is the Q-singular of the presheaf evaluated at the original vertex.
This identification has no fibrancy hypothesis. -/
@[expose] def unstraighteningFiberIso (φ : coherentRealization.obj S ⟶ B) (s : S _⦋0⦌) :
    F.unstraighteningFiber φ s ≅
      (rightMappingSingular coherentRealizationObjectsIso).obj
        (F.value (coherentUnstraighteningLabel φ s)) :=
  coherentUnstraighteningFiberIso (φ ≫ Correspondence.inclusion F) (Correspondence.apex F) s

/-- The actual canonical map from the original presheaf value to the strict fiber. -/
def unstraighteningFiberComparison (φ : coherentRealization.obj S ⟶ B) (s : S _⦋0⦌) :
    F.value (coherentUnstraighteningLabel φ s) ⟶ F.unstraighteningFiber φ s :=
  coherentUnstraighteningFiberComparison (φ ≫ Correspondence.inclusion F) (Correspondence.apex F) s

/-- In the strict-fiber presentation the comparison is the mate of the actual Q maximum projection. -/
theorem unstraighteningFiberComparison_comp_iso (φ : coherentRealization.obj S ⟶ B)
    (s : S _⦋0⦌) :
    F.unstraighteningFiberComparison φ s ≫ (F.unstraighteningFiberIso φ s).hom =
      (coherentRightMappingAdjunction.homEquiv _ _) (coherentRightMappingProjection.app _) :=
  coherentUnstraighteningFiberComparison_comp_iso
    (φ ≫ Correspondence.inclusion F) (Correspondence.apex F) s

/-- The actual canonical map has a simplicial homotopy inverse whenever the selected
presheaf value is Kan. -/
theorem unstraighteningFiberComparison_homotopyInverse (φ : coherentRealization.obj S ⟶ B)
    (s : S _⦋0⦌) [(F.value (coherentUnstraighteningLabel φ s)).KanComplex] :
    HasSimplicialHomotopyInverse (F.unstraighteningFiberComparison φ s) := by
  let : (coherentUnstraighteningLabel (φ ≫ Correspondence.inclusion F) s ⟶[SSet.{u}]
      Correspondence.apex F).KanComplex := ‹(F.value (coherentUnstraighteningLabel φ s)).KanComplex›
  exact coherentUnstraighteningFiberComparison_homotopyInverse
    (φ ≫ Correspondence.inclusion F) (Correspondence.apex F) s

end SimplicialPresheaf

end
end HigherToposTheory
