module

import HigherToposTheory.Chapter6.EffectiveGroupoidEfficiency
import HigherToposTheory.Chapter1.HomotopyGroupoids
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter4.OppositeLimitDiagrams
import HigherToposTheory.Chapter4.WeaklyContractibleColimits
import LeanFormalizations.Quasicategories.CodiscreteNerveProjection

/-!
A moving augmented effective groupoid valued in the walking isomorphism.
Its degree-one vertex and degree-zero vertex differ. Its actual two face
maps are tested after applying the full n-category criterion.
-/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.Examples.EffectiveGroupoidEfficiency

noncomputable section

private abbrev C := nerve (Codiscrete Bool)
private abbrev cospanShape := SimplicialObjectRestriction.FaceCospan.{0}

private instance : C.KanComplex :=
  (isFibrant_iff _).2 ((SSet.modelCategoryQuillen.fibration_iff _).2
    (antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _
      (SSet.rlp_terminal_from_nerveCodiscrete Bool)))

private theorem isIso_edge_of_kan {X : SSet.{0}} [X.KanComplex] (e : X _⦋1⦌) :
    IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' e)) := by
  let : IsGroupoid X.HomotopyCategory := homotopyCategory_isGroupoid_of_kanComplex
  infer_instance

private def witnessFunctor : (AsSmall.{0} AugmentedSimplexCategory)ᵒᵖ ⥤ Codiscrete Bool :=
  Codiscrete.functor (fun a ↦ decide (augmentedSimplexDegree (AsSmall.down.obj a.unop) = 1))

private def witness : AugmentedSimplicialObjectIn C := nerveMap witnessFunctor

private theorem cospanShape_contractible : IsWeaklyContractible (nerve cospanShape) := by
  let w : cospanShape := AsSmall.up.obj WalkingCospan.one
  apply isWeaklyContractible_nerve_of_isTerminal (c := w)
  refine IsTerminal.ofUniqueHom (fun x ↦ ?_) ?_
  · rcases x with ⟨i⟩
    change AsSmall.up.obj i ⟶ AsSmall.up.obj WalkingCospan.one
    rcases i with _ | (_ | _)
    · exact 𝟙 _
    · exact AsSmall.up.map WalkingCospan.Hom.inl
    · exact AsSmall.up.map WalkingCospan.Hom.inr
  · rintro ⟨i⟩ f
    apply ULift.ext
    exact Subsingleton.elim (α := i ⟶ WalkingCospan.one) _ _

private theorem anyCospanCone_limit (q : simplicialLeftCone (nerve cospanShape) ⟶ C) :
    IsLimitDiagram q := by
  rw [isLimitDiagram_iff_isColimitDiagram_opposite]
  let f := oppositeLimitConeDiagram q
  exact (isColimitDiagram_iff_forall_isIso_edge_of_isWeaklyContractible
    ((isWeaklyContractible_op_iff _).2 cospanShape_contractible) (_ ≫ f)
    (fun _ ↦ isIso_edge_of_kan _) f rfl).2 (fun _ ↦ isIso_edge_of_kan _)

private theorem witness_cech : IsCechNerve witness := by
  apply (isCechNerve_iff witness).2
  refine ⟨?_, anyCospanCone_limit _⟩
  intro n s t j hUnion hInter
  exact anyCospanCone_limit _

private theorem witness_realizes : IsGeometricRealization witness.forget witness := by
  let hInit : IsInitial (op (AsSmall.up.obj ⦋0⦌) : (AsSmall.{0} SimplexCategory)ᵒᵖ) :=
    IsInitial.ofUniqueHom
      (fun z ↦ (AsSmall.up.map (SimplexCategory.isTerminalZero.from (AsSmall.down.obj z.unop))).op)
      (fun _ f ↦ by
        apply Quiver.Hom.unop_inj
        exact congrArg AsSmall.up.map (SimplexCategory.isTerminalZero.hom_ext _ _))
  have hK : IsWeaklyContractible (simplexCategoryNerve.{0}).op :=
    (isWeaklyContractible_iff_of_iso (nerveOpIso (AsSmall.{0} SimplexCategory)).symm).2
      (isWeaklyContractible_nerve_of_isInitial hInit)
  let f := augmentedSimplicialObjectConeEquiv C witness
  exact ⟨rfl, (isColimitDiagram_iff_forall_isIso_edge_of_isWeaklyContractible hK
    (_ ≫ f) (fun _ ↦ isIso_edge_of_kan _) f rfl).2 (fun _ ↦ isIso_edge_of_kan _)⟩

private abbrev probe : C _⦋0⦌ := nerveVertex (Codiscrete.mk false)

private theorem vertex_changes :
    witness.app (op ⦋0⦌) (augmentedSimplexVertex 1) ≠ witness.app (op ⦋0⦌) (augmentedSimplexVertex 0) := by
  intro h
  have h' := congrArg (fun (n : C _⦋0⦌) ↦ (n.obj 0).as) h
  exact Bool.noConfusion h'

example : IsEffectiveGroupoid witness.forget ∧
    witness.app (op ⦋0⦌) (augmentedSimplexVertex 1) ≠ witness.app (op ⦋0⦌) (augmentedSimplexVertex 0) ∧
    IsTruncatedKanMap (-1) (effectiveGroupoidMatchingMap witness probe) := by
  have h := (categoricallyEquivalentToNCategory_iff_effectiveGroupoidsAreNEfficient (C := C) 1).1
    ⟨C, 𝟙 C, isNCategory_one_nerve _, SimplicialMap.IsCategoricalEquivalence.of_isIso _⟩
  exact ⟨⟨witness, witness_realizes, witness_cech⟩, vertex_changes, h witness witness_realizes witness_cech probe⟩

end

end HigherToposTheory.Examples.EffectiveGroupoidEfficiency
