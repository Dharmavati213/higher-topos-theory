import HigherToposTheory.Chapter2.CovariantModelStructure

/-!
Narrow-import API checks for HTT Definition 2.1.4.2, Remark 2.1.4.3,
Example 2.1.4.4, Definition 2.1.4.5, Lemma 2.1.4.6 and Proposition 2.1.4.9. Run with
`lake env lean -DwarningAsError=true tests/CovariantModelStructureImports.lean`
after building the Book.
-/

open CategoryTheory Limits MorphismProperty Opposite HigherToposTheory
open scoped Simplicial

universe u

namespace CovariantModelStructureImportTests

noncomputable section

/-! Definition 2.1.4.2: both cones are actual pushouts along the cone inclusions. -/

example {X S : SSet.{u}} (f : X ⟶ S) :
    simplicialRelativeLeftCone f = pushout (simplicialLeftConeDiagram.app X) f :=
  rfl

example {X S : SSet.{u}} (f : X ⟶ S) :
    simplicialRelativeRightCone f = pushout (simplicialRightConeDiagram.app X) f :=
  rfl

example {X S : SSet.{u}} (f : X ⟶ S) :
    simplicialJoinInr (Δ[0] : SSet.{u}) X ≫ simplicialRelativeLeftConeLeg f =
      f ≫ simplicialRelativeLeftConeBase f :=
  pushout.condition

/-! Remark 2.1.4.3. -/

example {X S : SSet.{u}} (f : X ⟶ S) : Mono (simplicialRelativeLeftConeBase f) :=
  inferInstance

example {X S : SSet.{u}} (f : X ⟶ S) :
    simplicialRelativeLeftConeApex f ∉
      Set.range ((simplicialRelativeLeftConeBase f).app (op ⦋0⦌)) :=
  simplicialRelativeLeftConeApex_notMem_range f

example {X S : SSet.{u}} (f : X ⟶ S) (v : (simplicialRelativeLeftCone f) _⦋0⦌)
    (hv : v ∉ Set.range ((simplicialRelativeLeftConeBase f).app (op ⦋0⦌))) :
    v = simplicialRelativeLeftConeApex f :=
  eq_simplicialRelativeLeftConeApex_of_notMem_range f hv

/-! Example 2.1.4.4. -/

example (S : SSet.{u}) :
    simplicialRelativeLeftConeLeg (𝟙 S) ≫ (simplicialRelativeLeftConeIdIso S).hom = 𝟙 _ :=
  simplicialRelativeLeftConeLeg_idIso_hom S

example (S : SSet.{u}) :
    pushout.inr (simplicialJoinInl S (Δ[0] : SSet.{u})) (𝟙 S) ≫
      (simplicialRelativeRightConeIdIso S).hom = simplicialRightConeDiagram.app S :=
  simplicialRelativeRightConeBase_idIso_hom S

/-! Definition 2.1.4.5 and functoriality of the left cone over `S`. -/

example {S : SSet.{u}} {X Y : Over S} (f : X ⟶ Y) :
    (simplicialRelativeLeftConeFunctor S).map f =
      simplicialRelativeLeftConeMap f.left (Over.w f) :=
  simplicialRelativeLeftConeFunctor_map f

example {S : SSet.{u}} {X Y : Over S} (f : X ⟶ Y) :
    simplicialRelativeLeftConeBase X.hom ≫ (simplicialRelativeLeftConeFunctor S).map f =
      simplicialRelativeLeftConeBase Y.hom :=
  simplicialRelativeLeftConeBase_map f.left (Over.w f)

example {S : SSet.{u}} {X Y : Over S} (f : X ⟶ Y) :
    covariantCofibrations S f ↔ Mono f.left :=
  covariantCofibrations_iff f

example {S : SSet.{u}} {X Y : Over S} (f : X ⟶ Y) :
    covariantHEquivalences S f ↔
      SimplicialMap.IsCategoricalEquivalence (simplicialRelativeLeftConeMap f.left (Over.w f)) :=
  covariantHEquivalences_iff f

example {S : SSet.{u}} {X Y : Over S} (p : X ⟶ Y) :
    covariantHFibrations S p ↔ ∀ ⦃A B : Over S⦄ (i : A ⟶ B), covariantCofibrations S i →
      covariantHEquivalences S i → HasLiftingProperty i p :=
  covariantHFibrations_iff p

example {S : SSet.{u}} {X Y : Over S} (f : X ⟶ Y) :
    covariantEquivalences S f ↔
      SSet.categoricalEquivalences (simplicialRelativeLeftConeMap f.left (Over.w f)) :=
  covariantEquivalences_iff f

example {S : SSet.{u}} {X Y : Over S} (p : X ⟶ Y) :
    covariantFibrations S p ↔ ∀ ⦃A B : Over S⦄ (i : A ⟶ B), covariantCofibrations S i →
      covariantEquivalences S i → HasLiftingProperty i p :=
  covariantFibrations_iff p

/-! Lemma 2.1.4.6. -/

example {S : SSet.{u}} {X Y : Over S} (f : X ⟶ Y) (hf : IsLeftAnodyne f.left) :
    covariantHEquivalences S f :=
  covariantHEquivalences_of_isLeftAnodyne f hf

example {S : SSet.{u}} {X Y : Over S} (f : X ⟶ Y) (hf : IsLeftAnodyne f.left) :
    covariantEquivalences S f :=
  covariantEquivalences_of_isLeftAnodyne f hf

example {X Y S : SSet.{u}} {f : X ⟶ S} {g : Y ⟶ S} (i : X ⟶ Y) (hi : i ≫ g = f)
    (h : IsLeftAnodyne i) : SSet.innerAnodyneExtensions (simplicialRelativeLeftConeMap i hi) :=
  innerAnodyneExtensions_simplicialRelativeLeftConeMap i hi h

/-! Proposition 2.1.4.9. -/

example {A B : SSet.{u}} {f : A ⟶ B} (hf : IsLeftAnodyne f) : Mono f :=
  mono_of_isLeftAnodyne hf

example {A B : SSet.{u}} {f : A ⟶ B} (hf : IsRightAnodyne f) : Mono f :=
  mono_of_isRightAnodyne hf

example {S A B : SSet.{u}} (i : A ⟶ B) {X Y : Over S} (p : X ⟶ Y)
    (h : ∀ g : B ⟶ S, HasLiftingProperty (Over.homMk i rfl : Over.mk (i ≫ g) ⟶ Over.mk g) p) :
    HasLiftingProperty i p.left :=
  hasLiftingProperty_left_of_forall_over i p h

example {S : SSet.{u}} {X Y : Over S} (p : X ⟶ Y)
    (h : ∀ ⦃A B : Over S⦄ (i : A ⟶ B), IsLeftAnodyne i.left → HasLiftingProperty i p) :
    IsLeftFibration p.left :=
  isLeftFibration_left_of_forall_isLeftAnodyne p h

example {S : SSet.{u}} {X Y : Over S} (f : X ⟶ Y) (hf : IsLeftAnodyne f.left) :
    (covariantCofibrations S ⊓ covariantHEquivalences S) f :=
  covariantCofibrations_inf_covariantHEquivalences_of_isLeftAnodyne f hf

example {S : SSet.{u}} {X Y : Over S} {p : X ⟶ Y} (hp : covariantHFibrations S p) :
    IsLeftFibration p.left :=
  isLeftFibration_of_covariantHFibrations hp

example {S : SSet.{u}} {X : Over S} (t : X ⟶ Over.mk (𝟙 S))
    (ht : covariantHFibrations S t) : IsLeftFibration X.hom :=
  isLeftFibration_hom_of_covariantHFibrations t ht

end

end CovariantModelStructureImportTests
