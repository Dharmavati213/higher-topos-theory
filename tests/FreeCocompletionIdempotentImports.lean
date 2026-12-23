module

import HigherToposTheory.Chapter5.FreeCocompletionIdempotent

/-!
Narrow-import regression test for `HigherToposTheory.Chapter5.FreeCocompletionIdempotent`.
Verifies that every public declaration and exposed definition is usable with no extra imports.
-/

open CategoryTheory SSet HigherToposTheory
open LeanFormalizations.Quasicategories (Idem)

universe u v w

example (𝒦 : ObjectProperty SSet.{v}) (C : SSet.{v}) :
    colimitDiagramsIndexedBy 𝒦 C = { d | 𝒦 d.1 ∧ IsColimitDiagram d.2 } := rfl

example (𝒦 𝒦' : ObjectProperty SSet.{v}) {C P : SSet.{v}} (j : C ⟶ P) :
    IsRelativeFreeCocompletion 𝒦 𝒦' j =
      IsFreeCocompletion 𝒦' (colimitDiagramsIndexedBy 𝒦 C) j := rfl

example (𝒦 : ObjectProperty SSet.{v}) {C D : SSet.{v}} (f : C ⟶ D) :
    CarriesToColimits (colimitDiagramsIndexedBy 𝒦 C) f ↔ PreservesColimitsIndexedBy 𝒦 f :=
  carriesToColimits_colimitDiagramsIndexedBy_iff f

example (𝒦 : ObjectProperty SSet.{v}) (C D : SSet.{v}) [D.Quasicategory] :
    functorsCarryingToColimits (colimitDiagramsIndexedBy 𝒦 C) D =
      functorsPreservingColimits 𝒦 C D :=
  functorsCarryingToColimits_colimitDiagramsIndexedBy 𝒦 C D

example (𝒦 𝒦' : ObjectProperty SSet.{v}) {C P : SSet.{v}} {j : C ⟶ P}
    (h : IsRelativeFreeCocompletion 𝒦 𝒦' j) : PreservesColimitsIndexedBy 𝒦 j :=
  h.preservesColimits

example (C : SSet.{v}) :
    colimitDiagramsIndexedBy (⊥ : ObjectProperty SSet.{v}) C = ∅ :=
  colimitDiagramsIndexedBy_bot C

example {𝒦' : ObjectProperty SSet.{v}} {C P : SSet.{v}} (j : C ⟶ P) :
    IsRelativeFreeCocompletion (⊥ : ObjectProperty SSet.{v}) 𝒦' j ↔
      IsFreeCocompletion 𝒦' ∅ j :=
  isRelativeFreeCocompletion_bot_iff j

example (A : SSet.{u}) :
    IsRelativeFreeCocompletion (⊥ : ObjectProperty SSet.{max (u + 1) w})
      smallShapes.{u, max (u + 1) w} (PresheafAmbient.yoneda.{u, w} A) :=
  isRelativeFreeCocompletion_yoneda.{u, w} A

example (A : SSet.{u}) :
    IsRelativeFreeCocompletion (⊥ : ObjectProperty SSet.{u + 1})
      smallShapes.{u, u + 1} (printedYonedaEmbedding A) :=
  isRelativeFreeCocompletion_printedYonedaEmbedding A

example (A : SSet.{u}) {P : SSet.{max (u + 1) w}}
    (j : PresheafAmbient.ambientLift.{u, w}.obj ((SSet.uliftFunctor.{u + 1, u}).obj A) ⟶ P) :
    IsRelativeFreeCocompletion (⊥ : ObjectProperty SSet.{max (u + 1) w})
        smallShapes.{u, max (u + 1) w} j ↔
      P.Quasicategory ∧ ∃ e : PresheafAmbient.presheaves.{u, w} A ⟶ P,
        categoricalEquivalences e ∧
        AreHomotopic (PresheafAmbient.yoneda.{u, w} A ≫ e) j :=
  isRelativeFreeCocompletion_bot_smallShapes_iff_exists_categoricalEquivalence A j

example (A : SSet.{u}) {P : SSet.{u + 1}}
    (j : (SSet.uliftFunctor.{u + 1, u}).obj A ⟶ P) :
    IsRelativeFreeCocompletion (⊥ : ObjectProperty SSet.{u + 1}) smallShapes.{u, u + 1} j ↔
      P.Quasicategory ∧ ∃ e : printedPresheaves A ⟶ P,
        categoricalEquivalences e ∧
        AreHomotopic (printedYonedaEmbedding A ≫ e) j :=
  isRelativeFreeCocompletion_bot_smallShapes_printed_iff_exists_categoricalEquivalence A j

example (K : SSet.{v}) : idemShape.{v} K = (K = Idem.{v}) := rfl

example {C : SSet.{v}} [C.Quasicategory] :
    AdmitsColimitsIndexedBy idemShape.{v} C ↔ IsIdempotentComplete C :=
  admitsColimitsIndexedBy_idemShape_iff

example {C D : SSet.{v}} [C.Quasicategory] [D.Quasicategory] (f : C ⟶ D) :
    PreservesColimitsIndexedBy idemShape.{v} f :=
  preservesColimitsIndexedBy_idemShape f

example (C D : SSet.{v}) [C.Quasicategory] [D.Quasicategory] :
    functorsPreservingColimits idemShape.{v} C D = ⊤ :=
  functorsPreservingColimits_idemShape C D

example {C D E : SSet.{v}} [C.Quasicategory] [D.Quasicategory] [E.Quasicategory]
    {f : C ⟶ D} (hf : IsIdempotentCompletion f) {e : D ⟶ E} (he : categoricalEquivalences e) :
    IsIdempotentCompletion (f ≫ e) :=
  hf.comp_categoricalEquivalences he

example {C D : SSet.{v}} [C.Quasicategory] [D.Quasicategory]
    {f g : C ⟶ D} (h : AreHomotopic f g) (hf : IsIdempotentCompletion f) :
    IsIdempotentCompletion g :=
  hf.of_areHomotopic h

example (C : SSet.{v}) [C.Quasicategory] :
    ∃ (D : SSet.{v}) (_ : D.Quasicategory) (f : C ⟶ D), IsIdempotentCompletion f :=
  exists_sameUniverse_idempotentCompletion C

example {C P : SSet.{v}} [C.Quasicategory] [P.Quasicategory]
    {f : C ⟶ P} (hf : IsIdempotentCompletion f) :
    IsFreeCocompletion idemShape.{v} ∅ f :=
  hf.isFreeCocompletion_idemShape

example {C P : SSet.{v}} [C.Quasicategory] (f : C ⟶ P) :
    IsFreeCocompletion idemShape.{v} ∅ f ↔ P.Quasicategory ∧ IsIdempotentCompletion f :=
  isFreeCocompletion_idemShape_iff_isIdempotentCompletion f

example {C P : SSet.{v}} [C.Quasicategory] (f : C ⟶ P) :
    IsRelativeFreeCocompletion (⊥ : ObjectProperty SSet.{v}) idemShape.{v} f ↔
      P.Quasicategory ∧ IsIdempotentCompletion f :=
  isRelativeFreeCocompletion_bot_idemShape_iff_isIdempotentCompletion f

example (C : SSet.{v}) [C.Quasicategory] :
    ∃ (P : SSet.{v}) (f : C ⟶ P),
      IsRelativeFreeCocompletion (⊥ : ObjectProperty SSet.{v}) idemShape.{v} f ∧
      IsIdempotentCompletion f :=
  exists_isRelativeFreeCocompletion_bot_idemShape C
