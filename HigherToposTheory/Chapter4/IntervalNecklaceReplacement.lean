module

public import HigherToposTheory.Chapter4.IntervalMappingSpaces
import HigherToposTheory.Chapter4.NecklaceReplacement
public import HigherToposTheory.Chapter4.Necklaces

/-!
# HHR Proposition 6.9 for the intervals and for necklaces

This module specializes the replacement proof of Proposition 6.9 of Hebestreit, Heuts and Ruit,
*A short proof of the straightening theorem* (arXiv:2111.00069), in
`HigherToposTheory.Chapter4.NecklaceReplacement`, to two families of shapes. For a quasicategory
`S` with vertices `s` and `t`, the statement is that the forgetful functor
`necklaceRightForget real S s t`, `(NL ⟶ Iⁿ ⟶ S) ↦ (NL ⟶ S)`, is a weak homotopy equivalence on
nerves. The generic theorem
`simplicialGeometricWeakEquivalences_nerveMap_necklaceRightForget` assumes the hypotheses
`hreal`, `hNec` and `hfib` on the family `real`. This module is a follow-up to unit U5d of the
HHR §6 route to HTT Proposition 2.2.4.1 (hub issue #1909, tracker hub issue #1871) and is not a
statement of HTT.

## The intervals

For the family `intervalShape` of the intervals `Iⁿ` all three hypotheses hold, so the
statement is unconditional
(`simplicialGeometricWeakEquivalences_nerveMap_necklaceRightForget_intervalShape`). HHR state
Proposition 6.9 for necklaces only; this is the same statement for the family of intervals.

* `hreal`: every `Iⁿ` is a categorical interval (`isCategoricalInterval_intervalShape`).
* `hNec`: `HigherToposTheory.Chapter4.IntervalMappingSpaces` identifies the doubly pointed maps
  `Iᵐ ⟶ Iⁿ` with the maps `Δ[m] ⟶ Δ[n]`, hence `ShapedOver intervalShape X` with
  `Δ/Hom^R_X(0, 1)`. That category is weakly contractible for every quasicategory `X` that is a
  categorical interval
  (`IsCategoricalInterval.isWeaklyContractible_nerve_shapedOver_intervalShape`).
* `hfib`: over `Iⁿ` the identity is a terminal shaped object
  (`isWeaklyContractible_nerve_shapedOver_intervalShape_rightMappingInterval`).

For the intervals the weak homotopy equivalence holds for every simplicial set `S`, by
elementary means. The forgetful functor has the section `(Iᵐ ⟶ S) ↦ (Iᵐ ⟶ Iᵐ ⟶ S)` through
the identity of `Iᵐ`, with forget ∘ section the identity. The maps `(g, 𝟙)` form a natural
transformation section ∘ forget ⟶ 𝟭, where `g : Δ[m] ⟶ Δ[n]` corresponds to the map
`Iᵐ ⟶ Iⁿ` of an object under the bijection of `HigherToposTheory.Chapter4.IntervalMappingSpaces`.
So the theorem above mainly shows that the three generic hypotheses can all be met. It is no
progress on HHR's statement for necklaces. The general statement is
`simplicialGeometricWeakEquivalences_nerveMap_necklaceRightForget_intervalShape'`, proved by a
variant of this argument through the projection to `Δ/Hom^R_S(s, t)`.

## Necklaces

For the family `necklaceShape` of `HigherToposTheory.Chapter4.Necklaces`, `hreal` holds. The
inclusion `Δ[n₀] ∨ ⋯ ∨ Δ[nₖ] ⟶ Δ[n₀ + ⋯ + nₖ]` is inner anodyne (the first half of the proof of
HHR Lemma 6.11), so every necklace is a categorical interval at its first and last vertices
(`isCategoricalInterval_necklaceShape`). The hypotheses `hNec` and `hfib` remain
(`simplicialGeometricWeakEquivalences_nerveMap_necklaceRightForget_necklaceShape`). Both need
unit U4, the Dugger–Spivak comparison of `N(Nec/X_{a,b})` with `C[X](a, b)` (HHR Remark 6.8),
which is unit G of the U2/U4 plan on tracker hub issue #1871.
-/

public section

open CategoryTheory SSet
open LeanFormalizations.Quasicategories (toKanHomotopyCategory)
open scoped Simplicial

universe u

namespace HigherToposTheory

variable (S : SSet.{u}) [S.Quasicategory] (s t : S _⦋0⦌)

/-- **HHR Proposition 6.9 for the family of intervals, unconditionally.** For a quasicategory
`S` with vertices `s` and `t`, the forgetful functor `I•/I•/S_{s,t} ⥤ I•/S_{s,t}`,
`(Iᵐ ⟶ Iⁿ ⟶ S) ↦ (Iᵐ ⟶ S)`, is a weak homotopy equivalence on nerves. HHR state the
proposition for necklaces; here the shapes are the intervals `Iⁿ` themselves. The three
hypotheses of `simplicialGeometricWeakEquivalences_nerveMap_necklaceRightForget` hold:
`isCategoricalInterval_intervalShape` (`hreal`),
`IsCategoricalInterval.isWeaklyContractible_nerve_shapedOver_intervalShape` (`hNec`) and
`isWeaklyContractible_nerve_shapedOver_intervalShape_rightMappingInterval` (`hfib`).

The conclusion itself is elementary and holds for every simplicial set `S`. The forgetful
functor has a section through the identities of the intervals, and the bijection between maps
`Iᵐ ⟶ Iⁿ` and maps `Δ[m] ⟶ Δ[n]` gives a natural transformation from section after forget to
the identity. The general statement is
`simplicialGeometricWeakEquivalences_nerveMap_necklaceRightForget_intervalShape'`. This theorem
mainly shows that the three generic hypotheses can all be met. It is no progress on HHR's
statement for necklaces. -/
theorem simplicialGeometricWeakEquivalences_nerveMap_necklaceRightForget_intervalShape :
    simplicialGeometricWeakEquivalences (nerveMap (necklaceRightForget intervalShape S s t)) :=
  simplicialGeometricWeakEquivalences_nerveMap_necklaceRightForget intervalShape S s t
    isCategoricalInterval_intervalShape
    (fun _ _ h ↦ h.isWeaklyContractible_nerve_shapedOver_intervalShape)
    isWeaklyContractible_nerve_shapedOver_intervalShape_rightMappingInterval

omit [S.Quasicategory] in
/-- **HHR Proposition 6.9 for the family of intervals, for every simplicial set.** For any
simplicial set `S` with vertices `s` and `t`, the forgetful functor `I•/I•/S_{s,t} ⥤ I•/S_{s,t}`
is a weak homotopy equivalence on nerves. No property of `S` and no necklace input enter.

The maps `Iᵐ ⟶ Iⁿ` of the objects form a natural transformation from the forgetful functor to
the projection to `Δ/Hom^R_S(s, t)` followed by the equivalence `simplexToIntervalShape`, which
rests on the bijection `rightMappingIntervalEquiv`. The projection is a weak homotopy
equivalence by the Book's Lemma 6.12(b)
(`simplicialGeometricWeakEquivalences_nerveMap_necklaceRightProjection`), since the identity of
each `Iⁿ` is a terminal shaped object. -/
theorem simplicialGeometricWeakEquivalences_nerveMap_necklaceRightForget_intervalShape' :
    simplicialGeometricWeakEquivalences (nerveMap (necklaceRightForget intervalShape S s t)) := by
  let α : necklaceRightForget intervalShape S s t ⟶
      necklaceRightProjection intervalShape S s t ⋙
        simplexToIntervalShape (DoublyPointedSSet.mk S s t) :=
    { app X := ShapedOver.homMk (NecklaceRightMapping.fiberObj intervalShape S s t X).arrow rfl
      naturality _ _ f :=
        ShapedOver.hom_ext (ShapedOver.w (NecklaceRightMapping.fiberHom intervalShape S s t f)) }
  have hπ := simplicialGeometricWeakEquivalences_nerveMap_necklaceRightProjection intervalShape
    S s t isWeaklyContractible_nerve_shapedOver_intervalShape_rightMappingInterval
  have hE : simplicialGeometricWeakEquivalences
      (nerveMap (simplexToIntervalShape (DoublyPointedSSet.mk S s t))) :=
    simplicialGeometricWeakEquivalences_nerveMap_right_of_adjunction
      (intervalShapeEquivalence (DoublyPointedSSet.mk S s t)).toAdjunction
  rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map] at hπ hE ⊢
  rw [toKanHomotopyCategory_map_nerveMap_eq_of_zigzag (Zigzag.of_hom α)]
  change IsIso (toKanHomotopyCategory.map
    (nerveMap (necklaceRightProjection intervalShape S s t) ≫
      nerveMap (simplexToIntervalShape (DoublyPointedSSet.mk S s t))))
  rw [Functor.map_comp]
  infer_instance

/-- **HHR Proposition 6.9 for necklaces, with `hreal` discharged.** For a quasicategory `S` with
vertices `s` and `t`, the forgetful functor `Nec/I•/S_{s,t} ⥤ Nec/S_{s,t}`,
`(NL ⟶ Iⁿ ⟶ S) ↦ (NL ⟶ S)`, is a weak homotopy equivalence on nerves, provided:

* `hNec`: the category `Nec/X_{0,1}` of necklaces over `X` has a weakly contractible nerve for
  every quasicategory `X` that is a categorical interval;
* `hfib`: the category `Nec/Iⁿ_{0,1}` of necklaces over each interval `Iⁿ` has a weakly
  contractible nerve, the hypothesis of the Book's Lemma 6.12(b)
  (`simplicialGeometricWeakEquivalences_nerveMap_necklaceRightProjection`); HHR derive it in
  their proof from Remark 6.8.

Every necklace is a categorical interval (`isCategoricalInterval_necklaceShape`), which is the
hypothesis `hreal` of `simplicialGeometricWeakEquivalences_nerveMap_necklaceRightForget`. Both
remaining hypotheses need unit U4, the Dugger–Spivak comparison of HHR Remark 6.8. Unit G of the
U2/U4 plan on tracker hub issue #1871 is to discharge them. -/
theorem simplicialGeometricWeakEquivalences_nerveMap_necklaceRightForget_necklaceShape
    (hNec : ∀ X : DoublyPointedSSet.{u}, X.toSSet.Quasicategory →
      IsCategoricalInterval X.toSSet X.src X.tgt →
        IsWeaklyContractible (nerve (ShapedOver necklaceShape X)))
    (hfib : ∀ n : ℕ,
      IsWeaklyContractible (nerve (ShapedOver necklaceShape (rightMappingInterval.{u} n)))) :
    simplicialGeometricWeakEquivalences (nerveMap (necklaceRightForget necklaceShape S s t)) :=
  simplicialGeometricWeakEquivalences_nerveMap_necklaceRightForget necklaceShape S s t
    isCategoricalInterval_necklaceShape hNec hfib

end HigherToposTheory
