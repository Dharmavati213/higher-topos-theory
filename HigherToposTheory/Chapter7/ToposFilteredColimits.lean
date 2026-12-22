module

public import HigherToposTheory.Chapter6.GeometricMorphismComposition
public import HigherToposTheory.Chapter6.TruncatedPresheafColimits
public import HigherToposTheory.Chapter7.FilteredColimitsOfLocalizations
public import HigherToposTheory.Chapter7.FunctorFilteredColimits

import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.Presheaves
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter7.LeftExactFilteredColimits
import HigherToposTheory.Chapter7.ReflectiveTopos
import HigherToposTheory.Chapter7.SheafLimits

/-!
# Filtered colimits in an ∞-topos are left exact

[HTT Example 7.3.4.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=788),
April 9, 2017, printed p. 770. An ∞-topos `X` is a left exact localization of
presheaves `𝒫(C)` on a small quasicategory `C`. Presheaves have finite limits,
and the argument of Example 7.3.4.6 carries a left exact colimit functor of a
small filtered shape on `𝒫(C)` to one on `X`.

* `IsInfinityTopos.leftExactColimit_of_presheaves`: for one shape `I`, a left
  exact colimit functor of shape `I` on the presheaves of the presentation
  gives one on `X`.
* `IsInfinityTopos.hasLeftExactFilteredColimits_of_presheaves`: the
  statement for all small filtered shapes, given left exact filtered colimits
  in presheaves.
* `PresheafAmbient.hasLeftExactFilteredColimits_presheaves`: filtered colimits
  of presheaves are left exact (Examples 7.3.4.4 and 7.3.4.5) in the ambient
  universe `u + 1` of the printed presheaves.
* `IsInfinityTopos.hasLeftExactFilteredColimits`: Example 7.3.4.7 for an
  ∞-topos `X : SSet.{u + 1}` with `IsInfinityTopos.{u, u + 1} X`; the variant
  `_self` takes `IsInfinityTopos.{u, u} X`. For a strictly larger ambient
  universe the reduction above still needs the presheaf statement.
-/

public section

open CategoryTheory SSet

universe u v

namespace HigherToposTheory

open FunctorFilteredColimits

/-- In an ∞-topos with presentation `L : 𝒫(C) ⟶ X`, a left exact colimit functor of shape `I` on
presheaves gives a left exact colimit functor of shape `I` on `X`. -/
theorem IsInfinityTopos.leftExactColimit_of_presheaves {X : SSet.{max (u + 1) v}}
    (hX : IsInfinityTopos.{u, v} X) (I : SSet.{max (u + 1) v})
    (hP : ∀ (C : SSet.{u}) [C.Quasicategory],
      Nonempty (LeftExactColimit I (PresheafAmbient.presheaves.{u, v} C))) :
    Nonempty (LeftExactColimit I X) := by
  obtain ⟨C, _, L, R, adj, hR, hL, -⟩ := hX
  obtain ⟨M, -, -⟩ := id adj
  let := M.sourceQuasicategory
  let := M.targetQuasicategory
  obtain ⟨N⟩ := hP C
  obtain ⟨t, ht, hLex, -⟩ := IsQuasicategoryLeftAdjoint.leftExactColimitSection_of_reflective
    adj hR hL (PresheafAmbient.admitsFiniteColimits_op_presheaves.{u, v} C)
    N.chooseCone N.restrict_chooseCone N.leftExact
  exact ⟨⟨t, ht, hLex⟩⟩

/-- **HTT Example 7.3.4.7, reduction to presheaves.** If small filtered colimits of presheaves
are left exact, then small filtered colimits in every ∞-topos are left exact. -/
theorem IsInfinityTopos.hasLeftExactFilteredColimits_of_presheaves {X : SSet.{max (u + 1) v}}
    (hX : IsInfinityTopos.{u, v} X)
    (hP : ∀ (C : SSet.{u}) [C.Quasicategory],
      HasLeftExactFilteredColimits.{max (u + 1) v, u} (PresheafAmbient.presheaves.{u, v} C)) :
    HasLeftExactFilteredColimits.{max (u + 1) v, u} X := fun I _ hI ↦
  hX.leftExactColimit_of_presheaves I fun C _ ↦ hP C I hI

/-- A left exact colimit functor of shape `I` transports along an isomorphism of quasicategories
with finite limits. -/
theorem FunctorFilteredColimits.LeftExactColimit.nonempty_of_iso {I C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory]
    (e : C ≅ D) (hD : AdmitsFiniteColimits D.op) (M : LeftExactColimit I C) :
    Nonempty (LeftExactColimit I D) := by
  have hcat : SimplicialMap.IsCategoricalEquivalence e.hom := .of_isIso e.hom
  have hcat' : SimplicialMap.IsCategoricalEquivalence e.inv := .of_isIso e.inv
  have adj : IsQuasicategoryLeftAdjoint e.hom e.inv :=
    isQuasicategoryLeftAdjoint_of_areHomotopic_id
      (by rw [e.hom_inv_id]; exact .refl _) (by rw [e.inv_hom_id]; exact .refl _)
  have adj' : IsQuasicategoryLeftAdjoint e.inv e.hom :=
    isQuasicategoryLeftAdjoint_of_areHomotopic_id
      (by rw [e.inv_hom_id]; exact .refl _) (by rw [e.hom_inv_id]; exact .refl _)
  have hG : SimplicialMap.IsFullyFaithful e.inv :=
    ((SimplicialMap.isGeometricEquivalence_iff _).1 hcat').1
  have hG' : SimplicialMap.IsFullyFaithful e.hom :=
    ((SimplicialMap.isGeometricEquivalence_iff _).1 hcat).1
  have hC : AdmitsFiniteColimits C.op := adj'.admitsFiniteColimits_op_of_reflective hG'
    (isLeftExact_of_isCategoricalEquivalence hcat') hD
  obtain ⟨t, ht, hLex, -⟩ := adj.leftExactColimitSection_of_reflective hG
    (isLeftExact_of_isCategoricalEquivalence hcat) hC M.chooseCone M.restrict_chooseCone
    M.leftExact
  exact ⟨⟨t, ht, hLex⟩⟩

/-- The universe lift of a simplicial set in the universe `u + 1` to the universe
`max (u + 1) u` is isomorphic to it. -/
def uliftFunctorSuccIso (X : SSet.{u + 1}) : (SSet.uliftFunctor.{u, u + 1}).obj X ≅ X :=
  NatIso.ofComponents (fun _ ↦ (Equiv.ulift.{u, u + 1}).toIso) (fun _ ↦ rfl)

/-- Filtered colimits of the printed presheaves are left exact
(HTT Examples 7.3.4.4 and 7.3.4.5). -/
theorem hasLeftExactFilteredColimits_printedPresheaves (C : SSet.{u}) :
    HasLeftExactFilteredColimits.{u + 1, u} (printedPresheaves C) :=
  hasLeftExactFilteredColimits_functorCategory _ spaces.{u} admitsFiniteColimits_op_spaces
    hasLeftExactFilteredColimits_spaces

/-- **Filtered colimits of presheaves are left exact** (HTT Examples 7.3.4.4 and 7.3.4.5), in the
ambient universe `u + 1` of the printed presheaves with `v = u + 1`. -/
theorem PresheafAmbient.hasLeftExactFilteredColimits_presheaves (C : SSet.{u}) :
    HasLeftExactFilteredColimits.{u + 1, u} (PresheafAmbient.presheaves.{u, u + 1} C) := by
  intro I _ hI
  let P := printedPresheaves C
  let : P.Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (PresheafAmbient.presheaves.{u, u + 1} C).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff P).2 inferInstance
  obtain ⟨M⟩ := hasLeftExactFilteredColimits_printedPresheaves C I hI
  exact M.nonempty_of_iso (_root_.HigherToposTheory.uliftFunctorSelfIso P).symm
    (PresheafAmbient.admitsFiniteColimits_op_presheaves.{u, u + 1} C)

/-- **Filtered colimits of presheaves are left exact**, as in
`PresheafAmbient.hasLeftExactFilteredColimits_presheaves`, with `v = u`. -/
theorem PresheafAmbient.hasLeftExactFilteredColimits_presheaves_self (C : SSet.{u}) :
    HasLeftExactFilteredColimits.{u + 1, u} (PresheafAmbient.presheaves.{u, u} C) := by
  intro I _ hI
  let P := printedPresheaves C
  let : P.Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (PresheafAmbient.presheaves.{u, u} C).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff P).2 inferInstance
  obtain ⟨M⟩ := hasLeftExactFilteredColimits_printedPresheaves C I hI
  exact M.nonempty_of_iso (uliftFunctorSuccIso P).symm
    (PresheafAmbient.admitsFiniteColimits_op_presheaves.{u, u} C)

/-- **HTT Example 7.3.4.7 for ∞-topoi.** In an ∞-topos `X`, small filtered colimits are left
exact. Here `X` lies in the universe `u + 1` of the printed presheaves on its `u`-small
presentation, which is the Book's usual `IsInfinityTopos.{u, u + 1}`. -/
theorem IsInfinityTopos.hasLeftExactFilteredColimits {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) : HasLeftExactFilteredColimits.{u + 1, u} X :=
  hX.hasLeftExactFilteredColimits_of_presheaves fun C _ ↦
    PresheafAmbient.hasLeftExactFilteredColimits_presheaves C

/-- **HTT Example 7.3.4.7 for ∞-topoi**, as in `IsInfinityTopos.hasLeftExactFilteredColimits`,
with the universe parameter `v = u`. -/
theorem IsInfinityTopos.hasLeftExactFilteredColimits_self {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u} X) : HasLeftExactFilteredColimits.{u + 1, u} X :=
  hX.hasLeftExactFilteredColimits_of_presheaves fun C _ ↦
    PresheafAmbient.hasLeftExactFilteredColimits_presheaves_self C

end HigherToposTheory
