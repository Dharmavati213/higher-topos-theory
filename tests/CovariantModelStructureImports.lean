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

/-! Example 2.1.4.4. -/

/-! Definition 2.1.4.5 and functoriality of the left cone over `S`. -/

example {S : SSet.{u}} {X Y : Over S} (f : X ⟶ Y) :
    simplicialRelativeLeftConeBase X.hom ≫ (simplicialRelativeLeftConeFunctor S).map f =
      simplicialRelativeLeftConeBase Y.hom :=
  simplicialRelativeLeftConeBase_map f.left (Over.w f)

/-! Lemma 2.1.4.6. -/

/-! Proposition 2.1.4.9. -/

end

end CovariantModelStructureImportTests

example : List Lean.Name := [
  ``HigherToposTheory.simplicialRelativeLeftConeApex_notMem_range,
  ``HigherToposTheory.eq_simplicialRelativeLeftConeApex_of_notMem_range,
  ``HigherToposTheory.simplicialRelativeLeftConeLeg_idIso_hom,
  ``HigherToposTheory.simplicialRelativeRightConeBase_idIso_hom,
  ``HigherToposTheory.simplicialRelativeLeftConeFunctor_map,
  ``HigherToposTheory.covariantCofibrations_iff,
  ``HigherToposTheory.covariantHEquivalences_iff,
  ``HigherToposTheory.covariantHFibrations_iff,
  ``HigherToposTheory.covariantEquivalences_iff,
  ``HigherToposTheory.covariantFibrations_iff,
  ``HigherToposTheory.covariantHEquivalences_of_isLeftAnodyne,
  ``HigherToposTheory.covariantEquivalences_of_isLeftAnodyne,
  ``HigherToposTheory.innerAnodyneExtensions_simplicialRelativeLeftConeMap,
  ``HigherToposTheory.mono_of_isLeftAnodyne,
  ``HigherToposTheory.hasLiftingProperty_left_of_forall_over,
  ``HigherToposTheory.isLeftFibration_left_of_forall_isLeftAnodyne,
  ``HigherToposTheory.covariantCofibrations_inf_covariantHEquivalences_of_isLeftAnodyne,
  ``HigherToposTheory.isLeftFibration_of_covariantHFibrations,
  ``HigherToposTheory.isLeftFibration_hom_of_covariantHFibrations]
