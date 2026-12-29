module

public import HigherToposTheory.Chapter3.MarkedCofibrations

/-!
# Marking adjunctions over a simplicial set

For any simplicial set `S`, forgetting the marking over `S` has both adjoints. Minimal marking
is the left adjoint, with structure map to `S♯` given by the canonical map `S♭ ⟶ S♯`. Maximal
marking is the right adjoint. This gives the underlying adjunctions and preservation of
cofibrations used in HTT Propositions 3.1.5.3 and 3.1.5.6 (April 9, 2017 edition, printed
pp. 165–168, [PDF pp. 183–186](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=183)).
-/

@[expose] public section

open CategoryTheory
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSSet

variable (S : SSet.{u})

/-- The minimal marking on a simplicial set over `S`. -/
def flatOver : Over S ⥤ MarkedSSetOver S :=
  Over.post flat ⋙ Over.map (flatToSharp.app S)

/-- The underlying simplicial set over `S` of a marked simplicial set over `S`. -/
def forgetOver : MarkedSSetOver S ⥤ Over S :=
  Over.post forget

/-- The maximal marking on a simplicial set over `S`. -/
def sharpOver : Over S ⥤ MarkedSSetOver S :=
  Over.post sharp

/-- The ordinary adjunction `F₀ ⊣ G₀` of HTT Proposition 3.1.5.3. -/
def flatOverAdjunction : flatOver S ⊣ forgetOver S :=
  Over.postAdjunctionRight (Y := sharp.obj S) flatAdjunction

/-- The ordinary adjunction `F₂ ⊣ G₂` of HTT Proposition 3.1.5.6. -/
def sharpOverAdjunction : forgetOver S ⊣ sharpOver S :=
  (Over.postAdjunctionRight sharpAdjunction).ofNatIsoLeft
    (Functor.isoWhiskerLeft (forgetOver S) (Over.mapId S) ≪≫ Functor.rightUnitor (forgetOver S))

@[simp]
theorem flatOverAdjunction_unit_left (A : Over S) :
    ((flatOverAdjunction S).unit.app A).left = 𝟙 A.left :=
  rfl

@[simp]
theorem flatOverAdjunction_counit_hom (X : MarkedSSetOver S) :
    ((flatOverAdjunction S).counit.app X).left.hom = 𝟙 X.left.obj :=
  rfl

@[simp]
theorem sharpOverAdjunction_unit_hom (X : MarkedSSetOver S) :
    ((sharpOverAdjunction S).unit.app X).left.hom = 𝟙 X.left.obj := by
  change 𝟙 X.left.obj ≫ 𝟙 X.left.obj = 𝟙 X.left.obj
  simp

@[simp]
theorem sharpOverAdjunction_counit_left (A : Over S) :
    ((sharpOverAdjunction S).counit.app A).left = 𝟙 A.left := by
  change 𝟙 A.left ≫ 𝟙 A.left = 𝟙 A.left
  simp

/-- The counit of forgetting and maximally marking is an isomorphism over every base. -/
instance isIso_sharpOverAdjunction_counit_app (A : Over S) :
    IsIso ((sharpOverAdjunction S).counit.app A) := by
  let : IsIso ((Over.forget S).map ((sharpOverAdjunction S).counit.app A)) := by
    change IsIso (((sharpOverAdjunction S).counit.app A).left)
    rw [sharpOverAdjunction_counit_left]
    exact inferInstanceAs (IsIso (𝟙 A.left))
  exact isIso_of_reflects_iso _ (Over.forget S)

/-- The maximal-marking unit is an isomorphism exactly for an already maximally marked diagram. -/
theorem isIso_sharpOverAdjunction_unit_app_iff (X : MarkedSSetOver S) :
    IsIso ((sharpOverAdjunction S).unit.app X) ↔
      ∀ e : (Δ[1] : SSet.{u}) ⟶ X.left.obj, e ∈ X.left.marked := by
  let η := (sharpOverAdjunction S).unit.app X
  have hη : η.left.hom = 𝟙 X.left.obj := sharpOverAdjunction_unit_hom S X
  constructor
  · intro h e
    have hComp := congrArg (fun f ↦ f.left.hom) (IsIso.hom_inv_id η)
    change η.left.hom ≫ (inv η).left.hom = 𝟙 X.left.obj at hComp
    have hInv : (inv η).left.hom = 𝟙 X.left.obj := by
      rw [hη] at hComp
      exact (Category.id_comp _).symm.trans hComp
    have hmarked := (inv η).left.map_mem (mem_sharp_marked _ e)
    change e ≫ (inv η).left.hom ∈ X.left.marked at hmarked
    rw [hInv, Category.comp_id] at hmarked
    exact hmarked
  · intro h
    let ρ : (sharpOver S).obj ((forgetOver S).obj X) ⟶ X := Over.homMk
      { hom := 𝟙 X.left.obj
        map_mem := fun _ ↦ by simpa only [Category.comp_id] using h _ } (by
          apply hom_ext
          exact Category.id_comp _)
    refine ⟨ρ, ?_, ?_⟩
    · apply Over.OverMorphism.ext (hom_ext _)
      change η.left.hom ≫ 𝟙 X.left.obj = 𝟙 X.left.obj
      rw [hη]
      exact Category.comp_id (𝟙 X.left.obj)
    · apply Over.OverMorphism.ext (hom_ext _)
      change 𝟙 X.left.obj ≫ η.left.hom = 𝟙 X.left.obj
      rw [hη]
      exact Category.id_comp (𝟙 X.left.obj)

/-- Minimal marking of a simplicial monomorphism over `S` is a marked cofibration. -/
theorem cofibrations_flatOver_map {A B : Over S} (i : A ⟶ B) [Mono i] :
    cofibrations ((flatOver S).map i).left :=
  (cofibrations_iff _).2 (inferInstanceAs (Mono i.left))

/-- Forgetting the marking of a cofibration over `S` gives a simplicial monomorphism. -/
theorem mono_forgetOver_map {X Y : MarkedSSetOver S} (i : X ⟶ Y) (hi : cofibrations i.left) :
    Mono ((forgetOver S).map i) :=
  Over.mono_of_mono_left _ (hk := (cofibrations_iff _).1 hi)

end HigherToposTheory.MarkedSSet
