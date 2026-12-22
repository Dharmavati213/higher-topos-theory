module

public import HigherToposTheory.Chapter6.FiniteLimitCompletion
import all HigherToposTheory.Chapter6.FiniteLimitCompletion
import all HigherToposTheory.Chapter6.PresheafLeftExactness

/-!
# Cotensors of presheaf ∞-topoi

This module proves the presheaf case of
[HTT Proposition 6.3.4.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=632)
(April 9, 2017, printed p. 614): for a small ∞-category `D` with finite limits and a
small ∞-category `C`, the ∞-topos `X = 𝒫(D)` admits a cotensor `Mor(C, X)` in the
∞-category of ∞-topoi. Following the printed proof, `Mor(C, X) = 𝒫(D')`, where `D'` is
obtained from `Cᵒᵖ × D` by HTT Lemma 6.3.4.2 (used through the explicit hypothesis
`SmallColimitCompletionStatement`), freely adding finite limits while keeping the finite
limits of each `{c} × D`.

- `isInfinityTopos_presheaves`: `𝒫(D)` is an ∞-topos.
- `exists_ambientLevelwiseLexCompletion`: the levelwise left exact completion of
  `D × Cᵒᵖ`, stated in the ambient universe of the ∞-topoi.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory
open HigherToposTheory.AdjointFunctorCategories
open LeanFormalizations.Quasicategories (quasicategory_ulift_iff)
open scoped Simplicial

universe u v

namespace HigherToposTheory

namespace PresheafToposCotensors

noncomputable section

open FiniteLimitCompletion

/-! ### Presheaf ∞-categories are ∞-topoi -/

set_option linter.checkUnivs false in
/-- `PresheafAmbient.presheaves.{u, v} D` is an ∞-topos for every small quasicategory `D`
(it is its own presentation, with the identity as accessible left exact localization). -/
theorem isInfinityTopos_presheaves (D : SSet.{u}) [D.Quasicategory] :
    IsInfinityTopos.{u, v} (PresheafAmbient.presheaves.{u, v} D) := by
  let X := PresheafAmbient.presheaves.{u, v} D
  let : X.Quasicategory :=
    (quasicategory_ulift_iff (printedPresheaves D)).2 (functorSimplicialSet_quasicategory _ _)
  have hadj : IsQuasicategoryLeftAdjoint (𝟙 X) (𝟙 X) := by
    let : InnerFibration (𝟙 X) := (isCartesianFibration_of_isIso (𝟙 X)).innerFibration
    exact isQuasicategoryLeftAdjoint_section_trivial
      (trivialKanFibrations.of_isIso (𝟙 X)) (𝟙 X) (Category.comp_id _)
  refine ⟨D, inferInstance, 𝟙 X, 𝟙 X, hadj, ?_, isLeftExact_id X, Cardinal.aleph0, ?_⟩
  · exact ((SimplicialFunctor.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_isIso (𝟙 X))).1
  · refine ⟨inferInstance, inferInstance, Cardinal.isRegular_aleph0, ?_, ?_⟩
    · intro K _ _ d
      exact admitsSmallColimits_presheaves D d
    · intro K _ _ c hc
      exact (congrArg (IsColimitDiagram (K := K)) (Category.comp_id c)).mpr
        ((congrArg (IsColimitDiagram (K := K)) (Category.comp_id c)).mpr hc)

/-! ### The universe bridge -/

/-- The two universe lifts `SSet.{u} ⥤ SSet.{max (u + 1) v}` agree:
`ambientSmall X = U_v (U_{u+1} X) ≅ IndAmbient.lift X`. -/
def ambientLiftIso (X : SSet.{u}) :
    ambientSmall.{u, v} X ≅ IndAmbient.lift.{u, max (u + 1) v}.obj X :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun x ↦ ULift.up x.down.down
      invFun := fun x ↦ ULift.up (ULift.up x.down)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }) (fun _ ↦ rfl)

/-- `ambientSmall D × (ambientSmall C)ᵒᵖ ≅ IndAmbient.lift (Cᵒᵖ × D)`. -/
def ambientProdIso (C D : SSet.{u}) :
    ambientSmall.{u, v} D ⊗ (ambientSmall.{u, v} C).op ≅
      IndAmbient.lift.{u, max (u + 1) v}.obj (C.op ⊗ D) :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun x ↦ ULift.up (SSet.opObjEquiv.symm (SSet.opObjEquiv x.2).down.down, x.1.down.down)
      invFun := fun x ↦ (ULift.up (ULift.up x.down.2),
        SSet.opObjEquiv.symm (ULift.up (ULift.up (SSet.opObjEquiv x.down.1))))
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }) (fun _ ↦ rfl)

/-- The section `d ↦ (d, k)` of the projection `D × K ⟶ D` at a vertex `k`. -/
def sectionRight {D K : SSet.{u}} (k : K _⦋0⦌) : D ⟶ D ⊗ K :=
  lift (𝟙 D) (SSet.const k)

set_option linter.checkUnivs false in
set_option backward.isDefEq.respectTransparency false in
/-- **Levelwise left exact completion in the ambient universe.** The instance of HTT
Lemma 6.3.4.2 used in the proof of HTT Proposition 6.3.4.9, stated for the lifts
`ambientSmall` of small quasicategories into the universe of the ∞-topoi. For small
quasicategories `C` and `D`, with `D` admitting finite limits, there are a small
quasicategory `D'` with finite limits and `e₀ : D × Cᵒᵖ ⟶ D'`, left exact in the first
variable, such that for every quasicategory `Y` with finite limits restriction along `e₀`
from the left exact functors `D' ⟶ Y` to `Fun(D × Cᵒᵖ, Y)` is fully faithful with
essential image the functors that are left exact in the first variable. -/
theorem exists_ambientLevelwiseLexCompletion
    (h : SmallColimitCompletionStatement.{u, max (u + 1) v})
    (C D : SSet.{u}) [C.Quasicategory] [D.Quasicategory] (hD : AdmitsFiniteColimits D.op) :
    ∃ (D' : SSet.{u}) (_ : D'.Quasicategory)
      (e₀ : ambientSmall.{u, v} D ⊗ (ambientSmall.{u, v} C).op ⟶ ambientSmall.{u, v} D'),
      AdmitsFiniteColimits D'.op ∧
      (∀ k : (ambientSmall.{u, v} C).op _⦋0⦌, IsLeftExact (sectionRight k ≫ e₀)) ∧
      ∀ (Y : SSet.{max (u + 1) v}) [Y.Quasicategory], AdmitsFiniteColimits Y.op →
        SimplicialMap.IsFullyFaithful ((leftExactFunctors (ambientSmall.{u, v} D') Y).ι ≫
          (pre e₀).app Y) ∧
        ∀ f : ambientSmall.{u, v} D ⊗ (ambientSmall.{u, v} C).op ⟶ Y,
          (mapHomotopyCategory ((leftExactFunctors (ambientSmall.{u, v} D') Y).ι ≫
              (pre e₀).app Y)).essImage
              (HomotopyCategory.mk (functionSpaceVertexEquiv _ Y f)) ↔
            ∀ k : (ambientSmall.{u, v} C).op _⦋0⦌, IsLeftExact (sectionRight k ≫ f) := by
  let : C.op.Quasicategory := quasicategory_op
  obtain ⟨D', _, e, hD', -, huniv⟩ := exists_levelwiseLexCompletion h C.op D hD
  let L := IndAmbient.lift.{u, max (u + 1) v}
  let α := ambientProdIso.{u, v} C D
  let β := ambientLiftIso.{u, v} D'
  let e₀ := α.hom ≫ L.map e ≫ β.inv
  have hcomm : e₀ ≫ β.hom = α.hom ≫ L.map e := by
    simp only [e₀, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  let : (L.obj D').Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff D').2 inferInstance
  let : (ambientSmall.{u, v} D').Quasicategory :=
    (quasicategory_ulift_iff _).2 ((quasicategory_ulift_iff D').2 inferInstance)
  let : (ambientSmall.{u, v} D).Quasicategory :=
    (quasicategory_ulift_iff _).2 ((quasicategory_ulift_iff D).2 inferInstance)
  let : (L.obj D).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff D).2 inferInstance
  have key : ∀ (Y : SSet.{max (u + 1) v}) [Y.Quasicategory], AdmitsFiniteColimits Y.op →
      SimplicialMap.IsFullyFaithful ((leftExactFunctors (ambientSmall.{u, v} D') Y).ι ≫
        (pre e₀).app Y) ∧
      ∀ f : ambientSmall.{u, v} D ⊗ (ambientSmall.{u, v} C).op ⟶ Y,
        (mapHomotopyCategory ((leftExactFunctors (ambientSmall.{u, v} D') Y).ι ≫
            (pre e₀).app Y)).essImage
            (HomotopyCategory.mk (functionSpaceVertexEquiv _ Y f)) ↔
          ∀ k : (ambientSmall.{u, v} C).op _⦋0⦌, IsLeftExact (sectionRight k ≫ f) := by
    intro Y _ hY
    obtain ⟨hFF₀, hES₀⟩ := huniv Y hY
    have hmem : ∀ g : L.obj D' ⟶ Y,
        IsLeftExact ((functionSpaceVertexEquiv _ Y).symm (HomotopyCategory.objEquiv
          (HomotopyCategory.mk (functionSpaceVertexEquiv _ Y g)))) ↔
        IsLeftExact ((functionSpaceVertexEquiv _ Y).symm (HomotopyCategory.objEquiv
          (HomotopyCategory.mk (functionSpaceVertexEquiv _ Y (β.hom ≫ g))))) := by
      intro g
      simp only [HomotopyCategory.objEquiv]
      exact (isLeftExact_iso_comp_iff β g).symm
    obtain ⟨hFF, hES⟩ := restriction_iso_transport (L.map e) e₀ α β hcomm
      (fun v ↦ IsLeftExact ((functionSpaceVertexEquiv _ Y).symm (HomotopyCategory.objEquiv v)))
      (fun v ↦ IsLeftExact ((functionSpaceVertexEquiv _ Y).symm (HomotopyCategory.objEquiv v)))
      hmem hFF₀
    refine ⟨hFF, fun f ↦ (hES f).trans ((hES₀ _).trans ?_)⟩
    constructor
    · intro hk k
      have hsec : L.map (section_ (SSet.opObjEquiv.symm (SSet.opObjEquiv k).down.down)) ≫ α.inv =
          (ambientLiftIso.{u, v} D).inv ≫ sectionRight k := by
        apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro x; rfl
      have := hk (SSet.opObjEquiv.symm (SSet.opObjEquiv k).down.down)
      rw [← Category.assoc, hsec, Category.assoc] at this
      exact (isLeftExact_iso_comp_iff (ambientLiftIso.{u, v} D).symm _).1 this
    · intro hk k
      let k' : (ambientSmall.{u, v} C).op _⦋0⦌ :=
        SSet.opObjEquiv.symm (ULift.up (ULift.up (SSet.opObjEquiv k)))
      have hsec : L.map (section_ k) ≫ α.inv =
          (ambientLiftIso.{u, v} D).inv ≫ sectionRight k' := by
        apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro x; rfl
      rw [← Category.assoc, hsec, Category.assoc]
      exact (isLeftExact_iso_comp_iff (ambientLiftIso.{u, v} D).symm _).2 (hk k')
  let : ((SSet.uliftFunctor.{u + 1, u}).obj D').Quasicategory :=
    (quasicategory_ulift_iff D').2 inferInstance
  have hD'' : AdmitsFiniteColimits (ambientSmall.{u, v} D').op :=
    admitsFiniteColimits_op_ulift (admitsFiniteColimits_op_ulift hD')
  refine ⟨D', inferInstance, e₀, hD', ?_, key⟩
  -- each `e₀ (-, k)` is left exact: test the identity of `ambientSmall D'`
  intro k
  let Y := ambientSmall.{u, v} D'
  obtain ⟨-, hES⟩ := key Y hD''
  have hmemId : functionSpaceVertexEquiv Y Y (𝟙 Y) ∈
      (leftExactFunctors Y Y).obj (op ⦋0⦌) := by
    have hP : IsLeftExact ((functionSpaceVertexEquiv Y Y).symm (HomotopyCategory.objEquiv
        (HomotopyCategory.mk (functionSpaceVertexEquiv Y Y (𝟙 Y))))) := by
      change IsLeftExact ((functionSpaceVertexEquiv Y Y).symm (functionSpaceVertexEquiv Y Y (𝟙 Y)))
      rw [Equiv.symm_apply_apply]
      exact isLeftExact_id Y
    exact (mem_fullSubcategory_obj_zero (fun v ↦ IsLeftExact
      ((functionSpaceVertexEquiv Y Y).symm (HomotopyCategory.objEquiv v))) _).2 hP
  have hres : ((leftExactFunctors Y Y).ι ≫ (pre e₀).app Y).app (op ⦋0⦌)
      ⟨_, hmemId⟩ = functionSpaceVertexEquiv _ Y e₀ := by
    change ((pre e₀).app Y).app (op ⦋0⦌) (functionSpaceVertexEquiv Y Y (𝟙 Y)) = _
    rw [functionSpaceVertexEquiv_pre, Category.comp_id]
  exact (hES e₀).1 ⟨HomotopyCategory.mk ⟨_, hmemId⟩,
    ⟨eqToIso (congrArg HomotopyCategory.mk hres)⟩⟩ k

end

end PresheafToposCotensors

end HigherToposTheory
