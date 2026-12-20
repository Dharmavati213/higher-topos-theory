module

import HigherToposTheory.Chapter6.EffectiveEpimorphisms
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter2.LeftFibrationEquivalences
import HigherToposTheory.Chapter2.HomotopicMorphisms

/-!
Witnesses for left exactness at an object (HTT Definition 6.1.4.1 and Lemma 6.1.4.3) and for
effective epimorphisms (HTT Proposition 6.2.3.7).

- In the nerve of the walking isomorphism, the edge `x₀ ⟶ x₁` joins two distinct objects. It is an
  equivalence, hence an effective epimorphism by Proposition 6.2.3.7(1), and so is every edge
  homotopic to it by Proposition 6.2.3.7(2).
- A categorical equivalence between ∞-categories is left exact at every object and preserves
  colimit diagrams. It therefore satisfies the hypotheses of Lemma 6.1.4.3 and of
  Proposition 6.2.3.7(3): it carries groupoid objects to groupoid objects and effective
  epimorphisms to effective epimorphisms.
-/

open CategoryTheory Opposite SSet HigherToposTheory
open scoped Simplicial

universe u

namespace EffectiveEpimorphismsExamples

/-- The walking isomorphism has two distinct objects. -/
example : SSet.coherentIso.x₀.{u} ≠ SSet.coherentIso.x₁ := coherentIso_x₀_ne_x₁

/-- The isomorphism `x₀ ⟶ x₁` of the walking isomorphism is invertible in the homotopy category. -/
theorem isIso_homMk_coherentIso_hom :
    IsIso (HomotopyCategory.homMk SSet.coherentIso.hom.{u}) :=
  (isIso_homMk_iff_nonempty_invStruct _).2 ⟨SSet.coherentIso.invStructHom⟩

/-- The isomorphism `x₀ ⟶ x₁` between distinct objects is an effective epimorphism. -/
theorem isEffectiveEpimorphism_coherentIso_hom :
    IsEffectiveEpimorphism SSet.coherentIso.hom.{u} :=
  isEffectiveEpimorphism_of_isIso _ isIso_homMk_coherentIso_hom

/-- Every edge homotopic to `x₀ ⟶ x₁` is an effective epimorphism. -/
example (g : SSet.coherentIso.{u}.Edge SSet.coherentIso.x₀ SSet.coherentIso.x₁)
    (h : HomotopyCategory.homMk SSet.coherentIso.hom = HomotopyCategory.homMk g) :
    IsEffectiveEpimorphism g :=
  (isEffectiveEpimorphism_iff_of_homMk_eq h).1 isEffectiveEpimorphism_coherentIso_hom

variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]

/-- A categorical equivalence of ∞-categories is left exact at every object. -/
theorem isLeftExactAt_of_categoricalEquivalences {F : C ⟶ D}
    (hF : SSet.categoricalEquivalences F) (z : C _⦋0⦌) : IsLeftExactAt F z :=
  fun q hq _ ↦ (isLimitDiagram_comp_iff_of_categoricalEquivalences hF q).2 hq

/-- Lemma 6.1.4.3 for a categorical equivalence, applied to a constant groupoid object. -/
example {F : C ⟶ D} (hF : SSet.categoricalEquivalences F) (x : C _⦋0⦌) :
    IsGroupoidObject (SSet.const x ≫ F : SimplicialObjectIn D) :=
  (isGroupoidObject_const x).comp_of_isLeftExactAt
    (isLeftExactAt_of_categoricalEquivalences hF _)

/-- Proposition 6.2.3.7(3) for a categorical equivalence. -/
theorem IsEffectiveEpimorphism.map_of_categoricalEquivalences {c d : C _⦋0⦌}
    {f : SSet.Edge c d} (hf : IsEffectiveEpimorphism f) {F : C ⟶ D}
    (hF : SSet.categoricalEquivalences F) : IsEffectiveEpimorphism (f.map F) :=
  hf.map (isLeftExactAt_of_categoricalEquivalences hF c)
    (isLeftExactAt_of_categoricalEquivalences hF d)
    (fun q hq ↦ (isColimitDiagram_comp_iff_of_categoricalEquivalences hF q).2 hq)

/-- The image of `x₀ ⟶ x₁` under a categorical equivalence out of the walking isomorphism is an
effective epimorphism. -/
example {F : SSet.coherentIso.{u} ⟶ D} (hF : SSet.categoricalEquivalences F) :
    IsEffectiveEpimorphism (SSet.coherentIso.hom.map F) :=
  IsEffectiveEpimorphism.map_of_categoricalEquivalences isEffectiveEpimorphism_coherentIso_hom hF

/-- In particular, the identity functor of the walking isomorphism preserves it. -/
example : IsEffectiveEpimorphism (SSet.coherentIso.hom.{u}.map (𝟙 _)) :=
  IsEffectiveEpimorphism.map_of_categoricalEquivalences isEffectiveEpimorphism_coherentIso_hom
    (SSet.categoricalEquivalences.id_mem _)

end EffectiveEpimorphismsExamples
