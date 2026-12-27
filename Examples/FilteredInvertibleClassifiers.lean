module

import HigherToposTheory.Chapter3.EnrichedModel.FilteredInvertibleClassifiers
import HigherToposTheory.Chapter3.EnrichedModel.TrivialExcellentModelCategory
import Mathlib.CategoryTheory.Limits.Shapes.Preorder.Fin
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Presentable.Type

/-!
# A classifier that acquires an inverse at the second stage

The first stage is the walking arrow in sets. The second is the walking
isomorphism. A localized inverse can appear at the second stage only.
-/

open CategoryTheory Limits ConcreteCategory Opposite MonoidalCategory HomotopicalAlgebra
  MorphismProperty
open HigherToposTheory HigherToposTheory.EnrichedModel

namespace FilteredInvertibleClassifiersExamples

noncomputable section

attribute [local instance] enrichedCategory trivialModelStructure

local instance : (weakEquivalences (Type)).IsMonoidal := weakEquivalences_isMonoidal_trivial _
local instance : Fact Cardinal.aleph0.{0}.IsRegular := Cardinal.fact_isRegular_aleph0

private abbrev A := EnrichedCat.{0, 1, 0} (Type)
private abbrev arrow : A := walkingArrow (𝟙_ (Type))
private abbrev inclusion : arrow ⟶ walkingIsomorphism (Type) := walkingArrowToIsomorphism (Type)
private abbrev diagram : Fin 2 ⥤ A := ComposableArrows.mk₁ inclusion
private abbrev apex := coconeOfDiagramTerminal (Fin.isTerminalLast 1) diagram
private abbrev edge : arrow ⟶ diagram.obj 0 := 𝟙 _

private theorem localPointsAccessible :
    (localizedPoints (𝟙_ (Type))).IsCardinalAccessible Cardinal.aleph0 := by
  let Q := (weakEquivalences (Type)).Q
  have := Functor.IsLocalization.for_id (weakEquivalences (Type))
    (trivialModelStructure_weakEquivalences (Type)).le
  let e := Localization.compUniqFunctor (𝟭 (Type)) Q (weakEquivalences (Type))
  let : Q.Full := Functor.Full.of_iso e
  let : Q.Faithful := Functor.Faithful.of_iso e
  let hQ := Functor.FullyFaithful.ofFullyFaithful Q
  let : IsCardinalPresentable (𝟙_ (Type)) Cardinal.aleph0 :=
    ((hasCardinalLT_aleph0_iff (PUnit : Type)).2 inferInstance).isCardinalPresentable
  let iso : coyoneda.obj (op (𝟙_ (Type))) ≅ localizedPoints (𝟙_ (Type)) :=
    NatIso.ofComponents (fun Y ↦
      (hQ.homEquiv.trans (shrinkLocalizedHom (𝟙_ (Type)) Y)).toIso) (by
      intro Y Z f
      apply ConcreteCategory.hom_ext
      intro a
      change shrinkLocalizedHom (𝟙_ (Type)) Z (Q.map (a ≫ f)) =
        shrinkLocalizedHom (𝟙_ (Type)) Z
          ((shrinkLocalizedHom (𝟙_ (Type)) Y).symm
            (shrinkLocalizedHom (𝟙_ (Type)) Y (Q.map a)) ≫ Q.map f)
      rw [Equiv.symm_apply_apply, Q.map_comp])
  exact Functor.isCardinalAccessible_of_natIso iso Cardinal.aleph0

private theorem initialEdge_not_invertible : ¬ IsIso (localizedClassifiedEdge edge) := by
  intro h
  have hn : IsEnrichedEquivalence (homotopyBase (Type))
      (edge.map WalkingArrow.Obj.source WalkingArrow.Obj.target) := h
  obtain ⟨g, _, _⟩ := exists_strictInverse_of_isEnrichedEquivalence _ hn
  exact (Types.initialIso.hom (g PUnit.unit)).elim

/-- The actual classifier and its inverse require the second stage. -/
example :
    ∃ (k : Fin 2) (u : 0 ⟶ k), k = 1 ∧ IsIso (localizedClassifiedEdge (edge ≫ diagram.map u)) := by
  let := localPointsAccessible
  let excellent := isExcellentModelCategory_trivial (Type)
  let := excellent.preservesColimits_tensorLeft
  let := excellent.preservesColimits_tensorRight
  let : IsCardinalFiltered (Fin 2) Cardinal.aleph0 :=
    (Fin.isTerminalLast 1).isCardinalFiltered Cardinal.aleph0
  let : IsIso (localizedClassifiedEdge (edge ≫ apex.ι.app 0)) := by
    have h : edge ≫ apex.ι.app 0 = inclusion := by
      rw [Category.id_comp]
      rfl
    rw [h]
    exact isIso_localizedClassifiedEdge_walkingArrowToIsomorphism
  obtain ⟨k, u, h⟩ := exists_invertibleClassifier_at_stage (κ := Cardinal.aleph0)
    (colimitOfDiagramTerminal (Fin.isTerminalLast 1) diagram) 0 edge
  refine ⟨k, u, ?_, h⟩
  fin_cases k
  · exact False.elim (initialEdge_not_invertible (by
      rw [Subsingleton.elim u (𝟙 (0 : Fin 2)), diagram.map_id, Category.comp_id] at h
      exact h))
  · decide

end

end FilteredInvertibleClassifiersExamples
