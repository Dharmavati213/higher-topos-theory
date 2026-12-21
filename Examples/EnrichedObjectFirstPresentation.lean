module

import HigherToposTheory.Chapter3.EnrichedModel.EnrichedObjectFirstPresentation

/-!
# Presenting an added enriched object before the Hom cells

Start with the walking arrow with a Boolean forward Hom. In its coproduct
with a point, the new point is distinct from the two old objects. The
object-first cell complex and its projection retain those labels.
-/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty
open HigherToposTheory HigherToposTheory.EnrichedModel HigherToposTheory.EnrichedModel.ObjectFirst

namespace EnrichedObjectFirstPresentationExamples

noncomputable section

attribute [local instance] enrichedCategory

private abbrev V := Type 0
private abbrev Enr := EnrichedCat.{0,1,0} V
private abbrev A : Enr := walkingArrow Bool
private abbrev B : Enr := EnrichedCoproducts.adjoining A
private abbrev G : A ⟶ B := EnrichedCoproducts.incl A
private abbrev added : B := (EnrichedCoproducts.newPoint A).obj PUnit.unit

private def summand (b : B) : Bool :=
  (show EnrichedCoproducts.Obj (EnrichedCoproducts.adjoiningFamily A) from b).1.down

private theorem not_old (a : A) : G.obj a ≠ added := by
  intro h
  have h' := congrArg summand h
  cases h'

private def missingPoint : Missing G :=
  ⟨added, fun ⟨a,ha⟩ ↦ not_old a ha⟩

example (M : ModelCategory Enr) (hLP : IsLocallyPresentable.{0} Enr)
    {I : Type} {S T : I → V} (g : ∀ t, S t ⟶ T t)
    (hE : letI := M; cofibrations Enr = weakSaturation.{0} (mixedGenerators g)) :
    ∃ (κ : Cardinal.{0}) (_ : Fact κ.IsRegular) (_ : OrderBot κ.ord.ToType)
      (D : Enr) (k : adjoined G ⟶ D)
      (c : RelativeCellComplex.{0} (fun _ : κ.ord.ToType ↦ homCell g) k)
      (r : RetractArrow (remaining G) k),
      c.incl.app ⊥ ≫ r.r.right = c.isoBot.hom ≫ remaining G ∧
      old G ≫ k ≫ r.r.right = G ∧
      newPoint G missingPoint ≫ k ≫ r.r.right = selectObject V added ∧
      (old G ≫ k).obj WalkingArrow.Obj.source ≠ (newPoint G missingPoint ≫ k).obj PUnit.unit := by
  let := M
  let := hLP
  have hAdd : cofibrations Enr (addObject V) := by
    rw [hE]
    exact le_weakSaturation _ _ ⟨none⟩
  let : Cofibration G := (cofibration_iff _).2
    (of_isPushout (EnrichedCoproducts.adjoiningPushout A (fromEmpty V A)).flip hAdd)
  obtain ⟨_, _, _, κ, hκ, hbot, D, k, c, r, _, _, _, _, _, _, hBottom, hOld, hNew⟩ :=
    objectFirst_presentation G g hE
  refine ⟨κ, hκ, hbot, D, k, c, r, hBottom, hOld, hNew missingPoint, ?_⟩
  intro e
  have h₁ := congrArg (fun f : A ⟶ B ↦ f.obj WalkingArrow.Obj.source) hOld
  have h₂ := congrArg (fun f : point V ⟶ B ↦ f.obj PUnit.unit) (hNew missingPoint)
  exact not_old WalkingArrow.Obj.source (h₁.symm.trans ((congrArg r.r.right.obj e).trans h₂))

end

end EnrichedObjectFirstPresentationExamples
