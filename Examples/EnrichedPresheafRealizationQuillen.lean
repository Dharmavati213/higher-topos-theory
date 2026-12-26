module

import HigherToposTheory.Chapter5.EnrichedPresheafRealizationQuillen
import HigherToposTheory.Chapter1.EnrichedModelCategories
import HigherToposTheory.Chapter1.CartesianKanMonoidalModel
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
import Mathlib.CategoryTheory.Monoidal.Closed.Braided

/-!
The two-object simplicial category of `Examples/EnrichedPresheafWeightedRealization.lean`:
`Map(0, 1) = Δ[1]`, the point as the endomorphisms of each object and `Map(1, 0)` empty. The
enriched functor `g = Map(0, -)` sends `0` to the point and `1` to `Δ[1]`. Its Hom object
`Map(0, 1)` is not discrete, so the enriched structure of `L_g` and `R_g` is not determined by
their actions on vertices.

* The self-enrichment of simplicial sets has the cotensors needed for the enriched adjunction
  `realizationObjectAdjunction`, so `L_g ⊣ R_g` is an enriched adjunction here.
* Every simplicial set is Kan–Quillen cofibrant and simplicial sets form a simplicial model
  category, so the hypotheses of `exists_projectiveModel_isQuillenAdjunction_realizationAdjunction`
  hold: `L_g ⊣ R_g` is a Quillen adjunction for the projective model structure on simplicial
  presheaves.
-/

noncomputable section

open CategoryTheory Category Limits MonoidalCategory Opposite HomotopicalAlgebra
open scoped MonoidalClosed Simplicial
open HigherToposTheory HigherToposTheory.EnrichedPresheafWeightedRealization

namespace EnrichedPresheafRealizationQuillenExamples

private inductive Obj
  | zero
  | one

open Obj

private abbrev E : SSet.{0} := (SimplicialObject.const (Type 0)).obj PEmpty

private def Hom (x y : Obj) : SSet.{0} :=
  match x, y with
  | zero, zero => 𝟙_ SSet
  | one, one => 𝟙_ SSet
  | zero, one => Δ[1]
  | one, zero => E

private def idMap (x : Obj) : 𝟙_ SSet.{0} ⟶ Hom x x :=
  match x with
  | zero => 𝟙 _
  | one => 𝟙 _

private def compMap (x y z : Obj) : Hom x y ⊗ Hom y z ⟶ Hom x z :=
  match x, y, z with
  | zero, zero, zero => (λ_ _).hom
  | zero, zero, one => (λ_ _).hom
  | zero, one, zero => CartesianMonoidalCategory.toUnit _
  | zero, one, one => (ρ_ _).hom
  | one, zero, zero => (ρ_ _).hom
  | one, zero, one => CartesianMonoidalCategory.toUnit _
  | one, one, zero => (λ_ _).hom
  | one, one, one => (λ_ _).hom

private instance : EnrichedCategory SSet.{0} Obj where
  Hom := Hom
  id := idMap
  comp := compMap
  id_comp x y := by
    cases x <;> cases y <;>
    · apply SSet.hom_ext
      intro n
      apply ConcreteCategory.hom_ext
      intro t
      rfl
  comp_id x y := by
    cases x <;> cases y <;>
    · apply SSet.hom_ext
      intro n
      apply ConcreteCategory.hom_ext
      intro t
      rfl
  assoc w x y z := by
    cases w <;> cases x <;> cases y <;> cases z <;>
    · apply SSet.hom_ext
      intro n
      apply ConcreteCategory.hom_ext
      rintro ⟨a, b, c⟩
      first | rfl | (exact PEmpty.elim a) | (exact PEmpty.elim b)

attribute [local instance high] MonoidalClosed.enrichedCategorySelf
  MonoidalClosed.enrichedOrdinaryCategorySelf

/-- The enriched functor `Map(0, -)`: the point at `0` and `Δ[1]` at `1`. -/
private abbrev g : EnrichedFunctor SSet.{0} Obj SSet.{0} := enrichedHomOutOf zero

private abbrev T : EnrichedTensors SSet.{0} SSet.{0} := selfEnrichedTensors SSet.{0}

/-- `L_g ⊣ R_g` is an enriched adjunction, with the self-cotensors of simplicial sets. -/
private def enrichedAdjunction :
    SplitUniverseQuillen.ObjectPresentation.Adjunction
      (realizationEnriched T g (selfEnrichedCotensors fun _ ↦ inferInstance))
      (coefficientEnriched g) :=
  realizationObjectAdjunction T g (selfEnrichedCotensors fun _ ↦ inferInstance)

/-- The enriched action of `L_g` on the non-discrete Hom object `Map(Map(-, 0), Map(-, 1))`
agrees on unit-graded elements with its action on maps. -/
private theorem enrichedAction_vertex (f : representable (V := SSet.{0}) zero ⟶ representable one) :
    eHomEquiv SSet.{0} f ≫
        (realizationEnriched T g (selfEnrichedCotensors fun _ ↦ inferInstance)).map _ _ =
      eHomEquiv SSet.{0} ((realizationFunctor T g).map f) :=
  eHomEquiv_realizationMap T g _ f

/-- All simplicial sets are Kan–Quillen cofibrant. -/
private theorem isCofibrant_sSet (K : SSet.{0}) :
    letI := kanQuillenModelCategory.{0}
    IsCofibrant K := by
  let := kanQuillenModelCategory.{0}
  rw [isCofibrant_iff, cofibration_iff, SSet.modelCategoryQuillen.cofibrations_eq]
  exact (initialIsInitial (C := SSet.{0})).mono_from (initial.to K)

/-- The weighted realization along `g` is a Quillen adjunction for the projective model
structure on simplicial presheaves on the two-object category. -/
private theorem quillen :
    letI := kanQuillenModelCategory.{0}
    ∃ _ : ModelCategory (EnrichedPresheaf SSet.{0} Obj),
      cofibrations (EnrichedPresheaf SSet.{0} Obj) = EnrichedFunctorCategory.projectiveCofibrations ∧
      weakEquivalences (EnrichedPresheaf SSet.{0} Obj) =
        EnrichedFunctorCategory.diagramWeakEquivalences ∧
      fibrations (EnrichedPresheaf SSet.{0} Obj) = EnrichedFunctorCategory.projectiveFibrations ∧
      IsQuillenAdjunction (realizationAdjunction T g) := by
  let := kanQuillenModelCategory.{0}
  have := kanQuillen_isMonoidalModelCategory.{0}
  exact exists_projectiveModel_isQuillenAdjunction_realizationAdjunction
    (isEnrichedModelCategory_iff_isSimplicialModelCategory.1 isEnrichedModelCategory_self) T g
    (fun c ↦ isCofibrant_sSet (g.obj c))

end EnrichedPresheafRealizationQuillenExamples
