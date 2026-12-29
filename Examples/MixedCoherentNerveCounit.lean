module

import HigherToposTheory.Chapter1.DiscreteSimplicialCategory
import HigherToposTheory.Chapter4.MixedCoherentNerveCounit

/-!
The discretely enriched walking arrow with its object type in universe one
and its Hom simplicial sets in universe zero. Its original arrow is the
image of an actual vertex of the realized Hom under the mixed counit.
-/

open CategoryTheory EnrichedCategory HigherToposTheory Opposite SSet
open LeanFormalizations.Quasicategories (kanComplex_ulift_iff)
open LeanFormalizations.Quasicategories.RightMappingComparison
open scoped Simplicial

noncomputable section

private abbrev smallArrow := discreteSimplicialCategory (Cat.of (Fin 2))

private instance : EnrichedCategory SSet.{0} (ULift.{1} smallArrow) where
  Hom a b := a.down ⟶[SSet.{0}] b.down
  id a := eId SSet.{0} a.down
  comp a b c := eComp SSet.{0} a.down b.down c.down
  id_comp a b := e_id_comp SSet.{0} a.down b.down
  comp_id a b := e_comp_id SSet.{0} a.down b.down
  assoc a b c d := e_assoc SSet.{0} a.down b.down c.down d.down

private abbrev LargeArrow := ForgetEnrichment SSet.{0} (ULift.{1} smallArrow)

private instance (a b : LargeArrow) : (a ⟶[SSet.{0}] b).KanComplex :=
  kanComplex_const ((show Fin 2 from a.down) ⟶ (show Fin 2 from b.down))

private abbrev fromObject : LargeArrow := ULift.up (show smallArrow from (0 : Fin 2))

private abbrev toObject : LargeArrow := ULift.up (show smallArrow from (1 : Fin 2))

private def arrow : (SSet.uliftFunctor.{1, 0}.obj (fromObject ⟶[SSet.{0}] toObject)) _⦋0⦌ :=
  ULift.up (show (0 : Fin 2) ⟶ 1 from homOfLE (by decide))

example : (simplicialNerveVertexEquiv LargeArrow).symm fromObject ≠
    (simplicialNerveVertexEquiv LargeArrow).symm toObject :=
  fun h => (by decide : (0 : Fin 2) ≠ 1) (congrArg (fun a : LargeArrow => a.down)
    ((simplicialNerveVertexEquiv LargeArrow).symm.injective h))

example : IsEmpty ((SSet.uliftFunctor.{1, 0}.obj (toObject ⟶[SSet.{0}] fromObject)) _⦋0⦌) :=
  ⟨fun f => (by decide : ¬ (1 : Fin 2) ≤ 0) (leOfHom f.down)⟩

example : ∃ p, (mixedCoherentNerveCounitHom.{0, 1} LargeArrow fromObject toObject).app (op ⦋0⦌) p =
    arrow := by
  let f := mixedCoherentNerveCounitHom.{0, 1} LargeArrow fromObject toObject
  have h := simplicialGeometricWeakEquivalences_invertedBy_components f
    (mixedCoherentNerveCounitHom_weakEquivalence.{0, 1} LargeArrow fromObject toObject)
  obtain ⟨q, _⟩ := ((isIso_iff_bijective _).1 h).surjective (π₀.mk arrow)
  obtain ⟨p, rfl⟩ := π₀.mk_surjective q
  exact ⟨p, ULift.ext ((Preorder.subsingleton_hom (α := Fin 2) 0 1).elim _ _)⟩

/- The opposite universe inequality. The same ordinary walking arrow has
objects in universe zero and its discrete enrichment has Homs in universe
one. The original nerve and the counit's source keep that small object type. -/

private abbrev ReverseArrow : Type :=
  ForgetEnrichment SSet.{1} (TransportEnrichment (SSet.uliftFunctor.{1, 0}) smallArrow)

private instance (a b : ReverseArrow) : (a ⟶[SSet.{1}] b).KanComplex :=
  (kanComplex_ulift_iff ((show smallArrow from a) ⟶[SSet.{0}] (show smallArrow from b))).2
    (kanComplex_const ((show Fin 2 from a) ⟶ (show Fin 2 from b)))

private abbrev reverseFrom : ReverseArrow := (show smallArrow from (0 : Fin 2))

private abbrev reverseTo : ReverseArrow := (show smallArrow from (1 : Fin 2))

private def reverseArrow : (reverseFrom ⟶[SSet.{1}] reverseTo) _⦋0⦌ :=
  ULift.up (show (0 : Fin 2) ⟶ 1 from homOfLE (by decide))

example : (simplicialNerveVertexEquiv ReverseArrow).symm reverseFrom ≠
    (simplicialNerveVertexEquiv ReverseArrow).symm reverseTo :=
  fun h => (by decide : (0 : Fin 2) ≠ 1) ((simplicialNerveVertexEquiv ReverseArrow).symm.injective h)

example : IsEmpty ((reverseTo ⟶[SSet.{1}] reverseFrom) _⦋0⦌) :=
  ⟨fun f => (by decide : ¬ (1 : Fin 2) ≤ 0) (leOfHom f.down)⟩

example : ∃ p, ((mixedCoherentNerveCounitHom.{1, 0} ReverseArrow reverseFrom reverseTo).app
    (op ⦋0⦌) p).down = reverseArrow := by
  let f := mixedCoherentNerveCounitHom.{1, 0} ReverseArrow reverseFrom reverseTo
  have h := simplicialGeometricWeakEquivalences_invertedBy_components f
    (mixedCoherentNerveCounitHom_weakEquivalence.{1, 0} ReverseArrow reverseFrom reverseTo)
  let q := (ULift.up reverseArrow :
    (SSet.uliftFunctor.{0, 1}.obj (reverseFrom ⟶[SSet.{1}] reverseTo)) _⦋0⦌)
  obtain ⟨c, _⟩ := ((isIso_iff_bijective _).1 h).surjective (π₀.mk q)
  obtain ⟨p, rfl⟩ := π₀.mk_surjective c
  exact ⟨p, ULift.ext ((Preorder.subsingleton_hom (α := Fin 2) 0 1).elim _ _)⟩
