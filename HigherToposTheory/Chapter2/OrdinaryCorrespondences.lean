module

public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Products.Basic
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin

/-!
# Ordinary correspondences and their collages

[HTT Fact 2.3.1.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=115)
(April 2017, printed pp. 96–97) describes a correspondence by a category over
`[1]`. The collage and fiber constructions below retain the actual mixed homs,
composition, and functors to the ordinal.
-/

@[expose] public section

open CategoryTheory Opposite

universe u v w

namespace HigherToposTheory.OrdinaryCorrespondence

variable {C : Type v} {D : Type w} [Category.{u} C] [Category.{u} D]

/-- An ordinary correspondence in the variance of HTT §2.3.1. -/
abbrev Correspondence (C : Type v) (D : Type w) [Category.{u} C] [Category.{u} D] :=
  Cᵒᵖ × D ⥤ Type u

variable (M : Correspondence C D)

/-- The object set of the collage is the disjoint union of the two categories. -/
def Collage (_ : Correspondence C D) : Type (max v w) := C ⊕ D

/-- The four hom cases of the ordinary collage. -/
abbrev CollageHom (a b : Collage M) : Type u :=
  match a, b with
  | .inl x, .inl y => x ⟶ y
  | .inr x, .inr y => x ⟶ y
  | .inl x, .inr y => M.obj (op x, y)
  | .inr _, .inl _ => PEmpty

def collageId (a : Collage M) : CollageHom M a a :=
  match a with
  | .inl x => 𝟙 x
  | .inr y => 𝟙 y

/-- Precomposition on a mixed hom. -/
def leftAction {x y : C} {z : D} (f : x ⟶ y) (m : M.obj (op y, z)) : M.obj (op x, z) :=
  M.map (show (op y, z) ⟶ (op x, z) from (f.op, 𝟙 z)) m

/-- Postcomposition on a mixed hom. -/
def rightAction {x : C} {y z : D} (m : M.obj (op x, y)) (g : y ⟶ z) : M.obj (op x, z) :=
  M.map (show (op x, y) ⟶ (op x, z) from (𝟙 (op x), g)) m

def collageComp {a b c : Collage M} :
    CollageHom M a b → CollageHom M b c → CollageHom M a c :=
  match a, b, c with
  | .inl _, .inl _, .inl _ => fun f g => f ≫ g
  | .inr _, .inr _, .inr _ => fun f g => f ≫ g
  | .inl _, .inl _, .inr _ => fun f g => leftAction M f g
  | .inl _, .inr _, .inr _ => fun f g => rightAction M f g
  | .inl _, .inr _, .inl _ => fun _ g => PEmpty.elim g
  | .inr _, .inl _, .inl _ => fun f _ => PEmpty.elim f
  | .inr _, .inl _, .inr _ => fun f _ => PEmpty.elim f
  | .inr _, .inr _, .inl _ => fun _ g => PEmpty.elim g

instance : Category.{u} (Collage M) where
  Hom := CollageHom M
  id := collageId M
  comp := collageComp M
  id_comp := by
    rintro (a | a) (b | b) f
    · exact Category.id_comp f
    · change leftAction M (𝟙 a) f = f
      change M.obj (op a, b) at f
      change (M.map (𝟙 (op a, b))) f = f
      rw [M.map_id]
      rfl
    · exact PEmpty.elim f
    · exact Category.id_comp f
  comp_id := by
    rintro (a | a) (b | b) f
    · exact Category.comp_id f
    · change rightAction M f (𝟙 b) = f
      change M.obj (op a, b) at f
      change (M.map (𝟙 (op a, b))) f = f
      rw [M.map_id]
      rfl
    · exact PEmpty.elim f
    · exact Category.comp_id f
  assoc := by
    rintro (a | a) (b | b) (c | c) (d | d) f g h
    all_goals try exact PEmpty.elim f
    all_goals try exact PEmpty.elim g
    all_goals try exact PEmpty.elim h
    · exact Category.assoc f g h
    · change leftAction M (f ≫ g) h = leftAction M f (leftAction M g h)
      dsimp only [leftAction]
      rw [← types_comp_apply, ← M.map_comp]
      simp
    · change rightAction M (leftAction M f g) h = leftAction M f (rightAction M g h)
      dsimp only [rightAction, leftAction]
      rw [← types_comp_apply, ← M.map_comp, ← types_comp_apply, ← M.map_comp]
      simp
    · change rightAction M (rightAction M f g) h = rightAction M f (g ≫ h)
      dsimp only [rightAction]
      rw [← types_comp_apply, ← M.map_comp]
      simp
    · exact Category.assoc f g h

/-- The projection sends the left and right objects to the corresponding
vertices of the ordinary ordinal `[1]`. -/
def projection : Collage M ⥤ Fin 2 where
  obj := fun a => match a with
    | .inl _ => 0
    | .inr _ => 1
  map := by
    rintro (a | a) (b | b) f
    · exact 𝟙 0
    · exact homOfLE (show (0 : Fin 2) ≤ 1 by decide)
    · exact PEmpty.elim f
    · exact 𝟙 1
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- The full fiber over a specified vertex of `[1]`. -/
abbrev Fiber {E : Type v} [Category.{u} E] (p : E ⥤ Fin 2) (i : Fin 2) :=
  (show ObjectProperty E from fun x => p.obj x = i).FullSubcategory

section Reconstruction

variable {E : Type v} [Category.{u} E] (p : E ⥤ Fin 2)

/-- The correspondence recovered from the mixed homs of a category over `[1]`.
Its actions are actual precomposition and postcomposition in that category. -/
def mixedHom : Correspondence (Fiber p 0) (Fiber p 1) where
  obj xy := xy.1.unop.obj ⟶ xy.2.obj
  map f := TypeCat.ofHom fun m => f.1.unop.hom ≫ m ≫ f.2.hom
  map_id _ := by ext; simp
  map_comp _ _ := by ext; simp [Category.assoc]

/-- A morphism going from fiber `1` to fiber `0` would give `1 ≤ 0`. -/
theorem noBackwardHom (x : Fiber p 1) (y : Fiber p 0) (f : x.obj ⟶ y.obj) : False := by
  have h := leOfHom (p.map f)
  rw [x.property, y.property] at h
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) h

/-- The reconstruction sends an object to its original object and a morphism
to its original underlying morphism, in each of the three possible cases. -/
def reconstruct : Collage (mixedHom p) ⥤ E where
  obj := fun x => match x with
    | .inl a => a.obj
    | .inr a => a.obj
  map := by
    rintro (a | a) (b | b) f
    · exact f.hom
    · exact f
    · exact PEmpty.elim f
    · exact f.hom
  map_id := by rintro (a | a) <;> rfl
  map_comp := by
    rintro (a | a) (b | b) (c | c) f g
    all_goals try exact PEmpty.elim f
    all_goals try exact PEmpty.elim g
    · rfl
    · change b.obj ⟶ c.obj at g
      change f.hom ≫ g ≫ 𝟙 c.obj = f.hom ≫ g
      rw [Category.comp_id]
    · change a.obj ⟶ b.obj at f
      change 𝟙 a.obj ≫ f ≫ g.hom = f ≫ g.hom
      rw [Category.id_comp]
    · rfl

/-- The reconstruction is fully faithful on the actual homs. -/
def reconstructFullyFaithful : (reconstruct p).FullyFaithful where
  preimage := by
    rintro (a | a) (b | b) f
    · exact ObjectProperty.homMk f
    · exact f
    · exact (noBackwardHom p a b f).elim
    · exact ObjectProperty.homMk f
  map_preimage := by
    rintro (a | a) (b | b) f
    all_goals try rfl
    exact (noBackwardHom p a b f).elim
  preimage_map := by
    rintro (a | a) (b | b) f
    all_goals try rfl
    exact PEmpty.elim f

/-- The reconstructed collage is equivalent to the original category. -/
noncomputable def reconstructEquivalence : Collage (mixedHom p) ≌ E := by
  letI := (reconstructFullyFaithful p).full
  letI := (reconstructFullyFaithful p).faithful
  letI : (reconstruct p).EssSurj := ⟨fun x => by
    generalize h : p.obj x = i
    fin_cases i
    · exact ⟨Sum.inl ⟨x, h⟩, ⟨Iso.refl x⟩⟩
    · exact ⟨Sum.inr ⟨x, h⟩, ⟨Iso.refl x⟩⟩⟩
  letI : (reconstruct p).IsEquivalence := {}
  exact (reconstruct p).asEquivalence

/-- The reconstruction equivalence lies over `[1]`. Its object equation is
the defining fiber equality, and `[1]` is thin. -/
noncomputable def reconstructOver :
    (reconstructEquivalence p).functor ⋙ p ≅ projection (mixedHom p) :=
  NatIso.ofComponents (fun x => match x with
    | .inl a => eqToIso a.property
    | .inr a => eqToIso a.property) (fun _ => Subsingleton.elim _ _)

end Reconstruction

/-- The inclusion of the left category into the actual zero fiber. -/
def leftFiber : C ⥤ Fiber (projection M) 0 where
  obj x := ⟨Sum.inl x, rfl⟩
  map f := ObjectProperty.homMk f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The inclusion of the right category into the actual one fiber. -/
def rightFiber : D ⥤ Fiber (projection M) 1 where
  obj x := ⟨Sum.inr x, rfl⟩
  map f := ObjectProperty.homMk f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The zero fiber recovers the original source category. -/
noncomputable def leftFiberEquivalence : C ≌ Fiber (projection M) 0 := by
  let h : (leftFiber M).FullyFaithful := { preimage := fun f => f.hom }
  letI := h.full
  letI := h.faithful
  letI : (leftFiber M).EssSurj := ⟨by
    rintro ⟨a | a, h⟩
    · exact ⟨a, ⟨Iso.refl _⟩⟩
    · exact (by decide : (1 : Fin 2) ≠ 0) h |>.elim⟩
  letI : (leftFiber M).IsEquivalence := {}
  exact (leftFiber M).asEquivalence

/-- The one fiber recovers the original target category. -/
noncomputable def rightFiberEquivalence : D ≌ Fiber (projection M) 1 := by
  let h : (rightFiber M).FullyFaithful := { preimage := fun f => f.hom }
  letI := h.full
  letI := h.faithful
  letI : (rightFiber M).EssSurj := ⟨by
    rintro ⟨a | a, h⟩
    · exact (by decide : (0 : Fin 2) ≠ 1) h |>.elim
    · exact ⟨a, ⟨Iso.refl _⟩⟩⟩
  letI : (rightFiber M).IsEquivalence := {}
  exact (rightFiber M).asEquivalence

/-- The mixed homs, transported along the fiber inclusions, recover the
original correspondence as a functor, including both composition actions. -/
noncomputable def recoverCorrespondence :
    (leftFiberEquivalence M).functor.op.prod (rightFiberEquivalence M).functor ⋙
      mixedHom (projection M) ≅ M :=
  NatIso.ofComponents (fun x => Iso.refl (M.obj x)) (by
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨f, g⟩
    ext m
    change M.obj (a, b) at m
    change a ⟶ c at f
    change b ⟶ d at g
    change leftAction M f.unop (rightAction M m g) = M.map (f, g) m
    dsimp only [leftAction, rightAction]
    rw [← types_comp_apply, ← M.map_comp]
    simp)

end HigherToposTheory.OrdinaryCorrespondence
