module

import HigherToposTheory.Chapter1.DiagramModelMorphismClasses
import Mathlib.CategoryTheory.Limits.Lattice
import Mathlib.Data.Fintype.Order

/-! A transformation from the constant bottom diagram to the identity diagram on the
two-element chain. The model structure makes every map a weak equivalence and a
cofibration, with only isomorphisms as fibrations. -/

open CategoryTheory HomotopicalAlgebra HigherToposTheory

namespace HigherToposTheoryExamples

local instance : ModelCategory Bool := by
  letI : CategoryWithCofibrations Bool := ⟨⊤⟩
  letI : CategoryWithFibrations Bool := ⟨MorphismProperty.isomorphisms Bool⟩
  letI : CategoryWithWeakEquivalences Bool := ⟨⊤⟩
  have factor : MorphismProperty.HasFactorization (⊤ : MorphismProperty Bool)
      (MorphismProperty.isomorphisms Bool) :=
    ⟨fun {_ Y} f ↦ ⟨{
      Z := Y
      i := f
      p := 𝟙 Y
      hi := trivial
      hp := by change IsIso (𝟙 Y); infer_instance }⟩⟩
  exact {
    cm2 := by
      change (⊤ : MorphismProperty Bool).HasTwoOutOfThreeProperty
      infer_instance
    cm3a := ⟨by intros; trivial⟩
    cm3b := by
      change (MorphismProperty.isomorphisms Bool).IsStableUnderRetracts
      infer_instance
    cm3c := ⟨by intros; trivial⟩
    cm4a _ p _ _ hp := by
      have : IsIso p := hp.mem
      infer_instance
    cm4b _ p _ hp _ := by
      have : IsIso p := hp.mem
      infer_instance
    cm5a := by
      change MorphismProperty.HasFactorization ((⊤ : MorphismProperty Bool) ⊓ ⊤)
        (MorphismProperty.isomorphisms Bool)
      simpa only [inf_top_eq] using factor
    cm5b := by
      change MorphismProperty.HasFactorization ⊤ (MorphismProperty.isomorphisms Bool ⊓ ⊤)
      simpa only [inf_top_eq] using factor }

private abbrev bottomDiagram : Bool ⥤ Bool := (Functor.const Bool).obj false

private def bottomToIdentity : bottomDiagram ⟶ 𝟭 Bool where
  app j := homOfLE (by cases j <;> decide)
  naturality _ _ _ := Subsingleton.elim _ _

example : injectiveCofibrations Bool Bool bottomToIdentity ∧
    diagramWeakEquivalences Bool Bool bottomToIdentity ∧
    projectiveCofibrations Bool Bool bottomToIdentity ∧
    ¬ projectiveFibrations Bool Bool bottomToIdentity ∧
    ¬ injectiveFibrations Bool Bool bottomToIdentity := by
  have hCof : injectiveCofibrations Bool Bool bottomToIdentity :=
    (injectiveCofibrations_iff bottomToIdentity).mpr (fun _ ↦ ⟨trivial⟩)
  have hWeak : diagramWeakEquivalences Bool Bool bottomToIdentity :=
    (diagramWeakEquivalences_iff bottomToIdentity).mpr (fun _ ↦ ⟨trivial⟩)
  have hNoReverse : ((𝟭 Bool).obj true ⟶ bottomDiagram.obj true) → False :=
    fun f ↦ (by decide : ¬ true ≤ false) (leOfHom f)
  refine ⟨hCof, hWeak, (projectiveCofibrations_iff bottomToIdentity).mpr ?_, ?_, ?_⟩
  · intro X Y p hp _
    have : IsIso p := (NatTrans.isIso_iff_isIso_app p).mpr fun j ↦
      ((projectiveFibrations_iff p).mp hp j).mem
    infer_instance
  · intro h
    have : IsIso (bottomToIdentity.app true) :=
      ((projectiveFibrations_iff bottomToIdentity).mp h true).mem
    exact hNoReverse (inv (bottomToIdentity.app true))
  · intro h
    have := (injectiveFibrations_iff bottomToIdentity).mp h bottomToIdentity hCof hWeak
    let sq : CommSq (𝟙 bottomDiagram) bottomToIdentity bottomToIdentity (𝟙 (𝟭 Bool)) :=
      ⟨by simp⟩
    exact hNoReverse (sq.lift.app true)

end HigherToposTheoryExamples
