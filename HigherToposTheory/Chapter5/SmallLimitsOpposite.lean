module

public import HigherToposTheory.Chapter2.InfinityColimits
public import Mathlib.AlgebraicTopology.SimplicialSet.NonDegenerateSimplices
public import Mathlib.SetTheory.Cardinal.HasCardinalLT
import LeanFormalizations.Quasicategories.OvercategoryOpposite
import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

/-!
# Small limits and colimits in the opposite

The small-diagram existence hypothesis in [HTT Remark 5.3.2.10,
p. 393](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=411) is the dual of
that in Proposition 5.3.2.9(2). The same cardinal bounds both diagrams, and
existence is compared in the actual Book simplicial slices, including when
one passes through the double opposite of the ambient simplicial set.
-/

public section

open CategoryTheory Opposite
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace HigherToposTheory

/-- Taking the simplicial opposite preserves the cardinal bound on nondegenerate simplices. -/
theorem hasCardinalLT_nondegenerate_op_iff (K : SSet.{u}) (κ : Cardinal.{v}) :
    HasCardinalLT K.op.N κ ↔ HasCardinalLT K.N κ :=
  hasCardinalLT_iff_of_equiv (SSet.N.opEquiv (X := K)).toEquiv κ

/-- A colimit of the specified diagram exists exactly when a limit of its opposite exists.
The ambient isomorphism lets the limit be taken in the original category when `X` is an
opposite. -/
theorem exists_isInfinityColimit_iff_exists_isInfinityLimit_op {K X Y : SSet.{u}}
    (p : K ⟶ X) (e : X.op ≅ Y) :
    (∃ c, IsInfinityColimit p c) ↔ ∃ c, IsInfinityLimit (SSet.opFunctor.map p ≫ e.hom) c := by
  let q := SSet.opFunctor.map p
  let diagramIso : Under.mk q ≅ Under.mk (q ≫ e.hom) := Under.isoMk e rfl
  let ambient : leftJoinExtensions q ≅ leftJoinExtensions (q ≫ e.hom) :=
    (leftJoinExtensionsArrow K.op ⋙ Arrow.leftFunc).mapIso diagramIso
  let slices : (simplicialUndercategory p).op ≅ simplicialOvercategory (q ≫ e.hom) :=
    SSet.opFunctor.mapIso (simplicialUndercategoryIsoShared p) ≪≫
      joinExtensionsOpIso p ≪≫ ambient ≪≫ (simplicialOvercategoryIsoShared (q ≫ e.hom)).symm
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨_, IsFinal.map_iso hc slices⟩
  · rintro ⟨c, hc⟩
    let z := slices.inv.app (op ⦋0⦌) c
    refine ⟨SSet.opObjEquiv z, ?_⟩
    change IsFinal (simplicialUndercategory p).op (SSet.opObjEquiv.symm (SSet.opObjEquiv z))
    rw [Equiv.symm_apply_apply]
    exact IsFinal.map_iso hc slices.symm

/-- The source admits all `κ`-small limits exactly when its actual opposite admits all
`κ`-small colimits. -/
theorem hasKappaSmallLimits_iff_op_hasKappaSmallColimits (C : SSet.{u}) (κ : Cardinal.{v}) :
    (∀ ⦃K : SSet.{u}⦄, HasCardinalLT K.N κ → ∀ p : K ⟶ C, ∃ c, IsInfinityLimit p c) ↔
      (∀ ⦃K : SSet.{u}⦄, HasCardinalLT K.N κ → ∀ p : K ⟶ C.op, ∃ c, IsInfinityColimit p c) := by
  let involution := SSet.opFunctorCompOpFunctorIso
  constructor
  · intro h K hK p
    exact (exists_isInfinityColimit_iff_exists_isInfinityLimit_op p (involution.app C)).2
      (h ((hasCardinalLT_nondegenerate_op_iff K κ).2 hK) _)
  · intro h K hK p
    let i := involution.app K
    obtain ⟨c, hc⟩ := h ((hasCardinalLT_nondegenerate_op_iff K κ).2 hK) (SSet.opFunctor.map p)
    have hLim := (exists_isInfinityColimit_iff_exists_isInfinityLimit_op
      (SSet.opFunctor.map p) (involution.app C)).1 ⟨c, hc⟩
    rw [show SSet.opFunctor.map (SSet.opFunctor.map p) ≫ (involution.app C).hom =
      i.hom ≫ p from involution.hom.naturality p] at hLim
    obtain ⟨z, hz⟩ := hLim
    let hRestriction := isIso_leftJoinExtensionsRestrict i.hom p
    let slices : simplicialOvercategory p ≅ simplicialOvercategory (i.hom ≫ p) :=
      simplicialOvercategoryIsoShared p ≪≫ asIso (leftJoinExtensionsRestrict i.hom p) ≪≫
        (simplicialOvercategoryIsoShared (i.hom ≫ p)).symm
    exact ⟨_, IsFinal.map_iso hz slices.symm⟩

end HigherToposTheory
