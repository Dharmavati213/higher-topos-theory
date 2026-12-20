module

import HigherToposTheory.Chapter3.EnrichedModel.InvertibleEdgeExtension
import HigherToposTheory.Chapter1.ProjectiveDiagramModel

/-!
# Extending the nonidentity arrow of the enriched walking isomorphism

The two endpoints remain distinct. The factorization in the example is a
cofibration and a trivial fibration obtained in the original enriched model.
The checked extension equation recovers the exact forward classifier.
-/

open CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory HomotopicalAlgebra MorphismProperty
open HigherToposTheory HigherToposTheory.EnrichedModel

namespace EnrichedInvertibleEdgeExtensionExamples

attribute [local instance] enrichedCategory

open scoped SSet.modelCategoryQuillen

noncomputable section

private abbrev V := SSet.{0}
local instance : ModelCategory V := kanQuillenModelCategory

private abbrev A := EnrichedCat.{0,1,0} V
private abbrev interval : A := walkingArrow (𝟙_ V)
private abbrev groupoid : A := walkingIsomorphism V
private abbrev forward : interval ⟶ groupoid := walkingArrowToIsomorphism V

example : forward.obj WalkingArrow.Obj.source ≠ forward.obj WalkingArrow.Obj.target := by
  intro h
  change WalkingIsomorphismObject.source = WalkingIsomorphismObject.target at h
  cases h

private def pointTerminal : IsTerminal (point V : A) :=
  IsTerminal.ofUniqueHom
    (fun C ↦
      { obj := fun _ ↦ PUnit.unit
        map := fun _ _ ↦ isTerminalTensorUnit.from _
        map_id := fun _ ↦ isTerminalTensorUnit.hom_ext _ _
        map_comp := fun _ _ _ ↦ isTerminalTensorUnit.hom_ext _ _ })
    (fun C F ↦ EnrichedFunctor.ext _ (fun x ↦ by
      apply @Subsingleton.elim PUnit inferInstance)
      (fun _ _ ↦ isTerminalTensorUnit.hom_ext _ _))

private def intoGroupoid {C : A} (f : C → groupoid) : C ⟶ groupoid where
  obj := f
  map _ _ := isTerminalTensorUnit.from _
  map_id _ := isTerminalTensorUnit.hom_ext _ _
  map_comp _ _ _ := isTerminalTensorUnit.hom_ext _ _

private theorem intoGroupoid_ext {C : A} {f g : C ⟶ groupoid}
    (h : ∀ x, f.obj x = g.obj x) : f = g :=
  EnrichedFunctor.ext _ h (fun _ _ ↦ isTerminalTensorUnit.hom_ext _ _)

private theorem walkingIsomorphism_fibrant (M : ModelCategory A)
    {J : Type} {L R : J → V} (a : ∀ j, L j ⟶ R j)
    (hCof : letI := M; cofibrations A = weakSaturation (ofHoms (enrichedGenerator.{0,0,1} L R a))) :
    letI := M; IsFibrant groupoid := by
  let := M
  let q : groupoid ⟶ point V := pointTerminal.from _
  have hq : trivialFibrations A q := by
    rw [← cofibrations_rlp, hCof, rlp_weakSaturation]
    rintro _ _ _ ⟨(_ | j)⟩
    · constructor
      intro f g sq
      exact CommSq.HasLift.mk'
        ⟨intoGroupoid (fun _ ↦ WalkingIsomorphismObject.source),
          intoGroupoid_ext (fun x ↦ x.elim), pointTerminal.hom_ext _ _⟩
    · constructor
      intro f g sq
      let l : walkingArrow (R j) ⟶ groupoid := intoGroupoid fun x ↦
        match x with
        | .source => f.obj WalkingArrow.Obj.source
        | .target => f.obj WalkingArrow.Obj.target
      exact CommSq.HasLift.mk' ⟨l, intoGroupoid_ext (by rintro (_ | _) <;> rfl),
        pointTerminal.hom_ext _ _⟩
  exact (isFibrant_iff_of_isTerminal q pointTerminal).2 ((fibration_iff _).2 hq.1)

/-- Choose the replacement by the original model factorization, then obtain a
literal extension across its original left leg. -/
example (M : ModelCategory A) (hMonoidal : (weakEquivalences V).IsMonoidal)
    {J : Type} {L R : J → V} (a : ∀ j, L j ⟶ R j) :
    letI := M
    letI := hMonoidal
    cofibrations A = weakSaturation (ofHoms (enrichedGenerator.{0,0,1} L R a)) →
    weakEquivalences A = enrichedWeakEquivalences V →
    IsLeftProper A → EnrichedInvertibility (V := V) →
    ∃ (E : A) (i : interval ⟶ E) (e : E ⟶ groupoid) (j : E ⟶ groupoid),
      Cofibration i ∧ Fibration e ∧ WeakEquivalence e ∧ i ≫ e = forward ∧ i ≫ j = forward ∧
      j.obj (i.obj WalkingArrow.Obj.source) ≠ j.obj (i.obj WalkingArrow.Obj.target) := by
  let := M
  let := hMonoidal
  intro hCof hW hProper hInvert
  let : IsFibrant groupoid := walkingIsomorphism_fibrant M a hCof
  let d := MorphismProperty.factorizationData (cofibrations A) (trivialFibrations A) forward
  let : Cofibration d.i := (cofibration_iff _).2 d.hi
  let : Fibration d.p := (fibration_iff _).2 d.hp.1
  let : WeakEquivalence d.p := (weakEquivalence_iff _).2 d.hp.2
  obtain ⟨j, hj⟩ := (localizedClassifiedEdge_isIso_iff_exists_extension hW hProper hInvert
    d.i d.p d.fac forward).1 isIso_localizedClassifiedEdge_walkingArrowToIsomorphism
  refine ⟨d.Z, d.i, d.p, j, inferInstance, inferInstance, inferInstance, d.fac, hj, ?_⟩
  have h₀ := congrArg (fun f : interval ⟶ groupoid ↦ f.obj WalkingArrow.Obj.source) hj
  have h₁ := congrArg (fun f : interval ⟶ groupoid ↦ f.obj WalkingArrow.Obj.target) hj
  change j.obj (d.i.obj WalkingArrow.Obj.source) = WalkingIsomorphismObject.source at h₀
  change j.obj (d.i.obj WalkingArrow.Obj.target) = WalkingIsomorphismObject.target at h₁
  rw [h₀, h₁]
  intro he
  cases he

end

end EnrichedInvertibleEdgeExtensionExamples
