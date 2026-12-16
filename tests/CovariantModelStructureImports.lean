import HigherToposTheory.Chapter2.CovariantModelStructure

/-!
Narrow-import API checks for HTT Definition 2.1.4.2, Remark 2.1.4.3,
Example 2.1.4.4, Definition 2.1.4.5 and Lemma 2.1.4.6. Run with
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

end

end CovariantModelStructureImportTests
