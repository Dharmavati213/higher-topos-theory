module

public import HigherToposTheory.Chapter4.FatOvercategory
public import HigherToposTheory.Chapter1.SimplicialCones
public import HigherToposTheory.Chapter2.OppositeColimitDiagrams
import LeanFormalizations.Quasicategories.OvercategoryOpposite

/-!
# Limit diagrams under simplicial opposite

The actual opposite of a joined cone is a joined cocone. Its limit
property becomes the colimit property through the isomorphism of
the actual cone categories.
-/

@[expose] public section

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

/-- The opposite of a left cone is the right cone on the opposite diagram
shape. -/
def simplicialLeftConeOpIso (K : SSet.{u}) :
    (simplicialLeftCone K).op ≅ simplicialRightCone K.op :=
  simplicialJoinOpIso (Δ[0] : SSet.{u}) K ≪≫
    simplicialJoinBifunctor.mapIso ((Iso.refl K.op).prod (stdSimplex.opIso ⦋0⦌))

set_option backward.isDefEq.respectTransparency false in
/-- The isomorphism of cones identifies the actual base inclusions. -/
@[reassoc]
theorem simplicialLeftConeOpIso_inv_diagram (K : SSet.{u}) :
    simplicialRightConeDiagram.app K.op ≫ (simplicialLeftConeOpIso K).inv =
      opFunctor.map (simplicialLeftConeDiagram.app K) := by
  rw [Iso.comp_inv_eq]
  change simplicialJoinInl K.op Δ[0] = opFunctor.map (simplicialJoinInr Δ[0] K) ≫
    (simplicialJoinOpIso Δ[0] K).hom ≫
      simplicialJoinBifunctor.map (𝟙 K.op ×ₘ (stdSimplex.opIso ⦋0⦌).hom)
  rw [← Category.assoc]
  change _ = (opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] K) ≫
    (simplicialJoinOpIso Δ[0] K).hom) ≫ _
  rw [simplicialJoinOpIso_inr]
  exact (simplicialJoinInl_naturality (𝟙 K.op) (stdSimplex.opIso ⦋0⦌).hom).trans (Category.id_comp _) |>.symm

/-- The actual opposite cocone of a joined cone. -/
def oppositeLimitConeDiagram {K C : SSet.{u}} (q : simplicialLeftCone K ⟶ C) :
    simplicialRightCone K.op ⟶ C.op :=
  (simplicialLeftConeOpIso K).inv ≫ opFunctor.map q

private theorem isFinal_iff_isInitial_op {C : SSet.{u}} (x : C _⦋0⦌) :
    IsFinal C x ↔ IsInitial C.op (opObjEquiv.symm x) := by
  let e := (opFunctorCompOpFunctorIso.app C).symm
  have h : e.hom.app (op ⦋0⦌) x = opObjEquiv.symm (opObjEquiv.symm x) := rfl
  change IsFinal C x ↔ IsFinal C.op.op (opObjEquiv.symm (opObjEquiv.symm x))
  rw [← h]
  refine ⟨fun hx ↦ hx.map_iso e, fun hx ↦ ?_⟩
  have hx' := hx.map_iso e.symm
  change IsFinal C (e.inv.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) x)) at hx'
  rwa [Iso.hom_inv_id_app_apply] at hx'

set_option backward.isDefEq.respectTransparency false in
/-- A specified cone is limiting exactly when its actual opposite cocone
is colimiting. -/
theorem isLimitDiagram_iff_isColimitDiagram_opposite {K C : SSet.{u}}
    (q : simplicialLeftCone K ⟶ C) :
    IsLimitDiagram q ↔ IsColimitDiagram (oppositeLimitConeDiagram q) := by
  let b := simplicialJoinInr Δ[0] K ≫ q
  let g := (simplicialOvercategoryHomEquiv b Δ[0]).symm ⟨q, rfl⟩
  let x := SSet.yonedaEquiv g
  let e := simplicialOvercategoryOpIso b
  let y := e.hom.app (op ⦋0⦌) (opObjEquiv.symm x)
  have h₀ : IsLimitDiagram q ↔ IsInfinityColimit (opFunctor.map b) y := by
    have hx : IsInfinityLimit b x ↔ IsLimitDiagram q := by
      rw [isInfinityLimit_iff_isLimitDiagram, simplicialOvercategoryVertexEquiv_apply_val]
      dsimp only [x, g]
      rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    rw [← hx, IsInfinityLimit, IsInfinityColimit, isFinal_iff_isInitial_op]
    constructor
    · exact fun h ↦ IsFinal.map_iso h (opFunctor.mapIso e)
    · intro h
      have he : IsInitial (simplicialOvercategory b).op
          (e.inv.app (op ⦋0⦌) y) := IsFinal.map_iso h (opFunctor.mapIso e.symm)
      change IsInitial (simplicialOvercategory b).op
        (e.inv.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) (opObjEquiv.symm x))) at he
      rwa [Iso.hom_inv_id_app_apply] at he
  have hy : SSet.yonedaEquiv.symm y = (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map g ≫ e.hom := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, ← Category.assoc, SSet.yonedaEquiv_comp, yonedaEquiv_map_op]
  have hq : (simplicialUndercategoryVertexEquiv (opFunctor.map b) y).val = oppositeLimitConeDiagram q := by
    rw [simplicialUndercategoryVertexEquiv_apply_val, hy]
    change _ = (simplicialJoinOpIso Δ[0] K ≪≫
      simplicialJoinBifunctor.mapIso ((Iso.refl K.op).prod (stdSimplex.opIso ⦋0⦌))).inv ≫ opFunctor.map q
    rw [simplicialUndercategoryHomEquiv_naturality, simplicialOvercategoryOpIso_homEquiv]
    dsimp only [g, b]
    rw [Equiv.apply_symm_apply]
    rfl
  rw [h₀, isInfinityColimit_iff_isColimitDiagram, hq]

end

end HigherToposTheory
