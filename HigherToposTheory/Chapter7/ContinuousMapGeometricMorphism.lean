module

public import HigherToposTheory.Chapter6.GeometricMorphismComposition
public import HigherToposTheory.Chapter6.HypercompletionWhitehead
public import HigherToposTheory.Chapter7.DirectImageSheaves
public import HigherToposTheory.Chapter7.SheafTopos

import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter5.ArrowsInvertedByObjects
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter7.AdjunctionRestriction
import HigherToposTheory.Chapter7.InfinityToposConnectivity
import HigherToposTheory.Chapter7.LeftExactReflections
import HigherToposTheory.Chapter7.MonotoneCollage
import HigherToposTheory.Chapter7.ReflectiveTopos
import HigherToposTheory.Chapter7.SheafLimits
import all HigherToposTheory.Chapter5.LocalizationLeftAdjoints
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
import all HigherToposTheory.Chapter7.FrameSheafTopos
import all HigherToposTheory.Chapter7.FunctorFilteredColimits
import all HigherToposTheory.Chapter7.InfinityToposPoints

/-!
# The geometric morphism of a continuous map

Let `p : Y ⟶ X` be a continuous map of small topological spaces. We show that the direct image
`p_* : Shv(Y) ⟶ Shv(X)` of sheaves of spaces is the direct image of a geometric morphism: it has a
left exact left adjoint `p^*` (`exists_inverseImage_sheavesOfSpace`,
`geometricMorphismOfContinuousMap`).

It follows that `p_*` preserves hypercomplete objects (`GeometricMorphism.isLocal_pushforward`,
`mem_hypercompletion_sheafDirectImage`), because `p^*` preserves `∞`-connective morphisms.

## Construction

Sheaves on `Y` are equivalent to the objects of a left exact reflective subcategory `W` of the
presheaves on the lower sets of open subsets of `Y`, by restriction along `U ↦ {V | V ≤ U}`
(`Chapter7/FrameSheafTopos.lean`). So up to this equivalence `p_*` is the inclusion of `W` followed
by the restriction along the monotone map `U ↦ {V | V ≤ p⁻¹(U)}`. Both have left exact left
adjoints; for the second see `Chapter7/MonotoneCollage.lean`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet TopologicalSpace
open HigherToposTheory.LocalizationLeftAdjoints HigherToposTheory.FunctorFilteredColimits HigherToposTheory.MonotoneCollage
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Direct images of hypercomplete objects -/

set_option backward.isDefEq.respectTransparency false in
open LocalEquivalences in
private theorem isEquivalenceEdge_representedEdge_iff {C : SSet.{u}} [C.Quasicategory]
    {a b : C _⦋0⦌} (e : Edge a b) (z : C _⦋0⦌) :
    IsEquivalenceEdge (representedEdge z (SSet.yonedaEquiv.symm e.edge)) ↔
      IsIso (homotopyHomPrecompose (homotopyEnrichmentEdge e)
        (SimplicialMap.homotopyEnrichmentVertex C z)) := by
  let f := SSet.yonedaEquiv.symm e.edge
  have step {a' b' : C _⦋0⦌} (e' : Edge a' b')
      (ha : f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = a')
      (hb : f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = b')
      (he' : (edgeOfSimplicialMap f).edge = e'.edge) :
      IsEquivalenceEdge (representedEdge z f) ↔ IsIso (homotopyHomPrecompose
        (homotopyEnrichmentEdge e') (SimplicialMap.homotopyEnrichmentVertex C z)) := by
    subst a' b'
    rw [← Edge.ext he', homotopyEnrichmentEdge_raw, ← isIso_nativePrecomposition_iff_representedEdge]
    exact isIso_nativePrecomposition_iff_isIso_eHomWhiskerRight z f
  exact step e (edgeMap_source e) (edgeMap_target e) (Equiv.apply_symm_apply _ _)

private theorem mem_infinityConnectiveEdges {C : SSet.{u}} {a b : C _⦋0⦌} {e : Edge a b}
    (he : IsNConnective ⊤ e) :
    SSet.yonedaEquiv.symm e.edge ∈ infinityConnectiveEdges C := by
  change IsNConnective ⊤ (Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm e.edge)))
  rw [Equiv.apply_symm_apply]
  obtain ⟨e, rfl, rfl⟩ := e
  exact he

/-- **The direct image of a geometric morphism preserves hypercomplete objects**, because the
inverse image preserves `∞`-connective morphisms. -/
theorem GeometricMorphism.mem_hypercompletion_pushforward {X Y : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} X Y) {E : X _⦋0⦌}
    (hE : E ∈ (hypercompletion X).obj (op ⦋0⦌)) :
    f.pushforward.app (op ⦋0⦌) E ∈ (hypercompletion Y).obj (op ⦋0⦌) := by
  have hX := f.sourceTopos.connectivityAmbient
  have hY := f.targetTopos.connectivityAmbient
  let := hX.quasicategory
  let := hY.quasicategory
  rw [mem_hypercompletion_vertex_iff] at hE ⊢
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 f.adjunction
  intro j hj
  let e := Edge.mk' (SSet.yonedaEquiv j)
  have he : IsNConnective ⊤ (e.map f.inverseImage) :=
    isNConnective_top_map hY hX f.adjunction f.leftExact hj
  have h := (isEquivalenceEdge_representedEdge_iff _ E).1 (hE _ (mem_infinityConnectiveEdges he))
  have h₁ (y : Y _⦋0⦌) := η.isIso_geometricHomMap hη y E
  have h₃ := unitHom_precomp η e E
  refine Eq.mp (congrArg (fun j ↦ IsEquivalenceEdge (LocalEquivalences.representedEdge _ j))
    (Equiv.symm_apply_apply _ j)) ((isEquivalenceEdge_representedEdge_iff e _).2 ?_)
  have h₄ := h₁ (Y.δ 1 (SSet.yonedaEquiv j))
  have h₅ := h₁ (Y.δ 0 (SSet.yonedaEquiv j))
  refine (isIso_comp_left_iff (η.geometricHomMap _ E) _).1 ?_
  exact h₃ ▸ @IsIso.comp_isIso _ _ _ _ _ _ _ h h₄

/-! ### Sheafification of presheaves on lower sets -/

private theorem exists_leftAdjoint_lowerSets (P : Type (u + 1)) [Order.Frame P] [Small.{u} P] :
    ∃ (L : (ihom (nerve (LowerSet P)ᵒᵖ)).obj spaces.{u} ⟶
        (fullSubcategory _ (latticeSheafObjects P spaces.{u}) : SSet.{u + 1}))
      (N : (fullSubcategory _ (latticeSheafObjects P spaces.{u}) : SSet.{u + 1}) ⟶
        (ihom (nerve (LowerSet P)ᵒᵖ)).obj spaces.{u}),
      IsQuasicategoryLeftAdjoint L N ∧ IsLeftExact L ∧
        N ≫ (pre (nerveMap (principalLowerSet P).monotone.functor.op)).app spaces.{u} =
          (fullSubcategory _ (latticeSheafObjects P spaces.{u})).ι := by
  let : ((ihom (nerve (LowerSet P)ᵒᵖ)).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : ((ihom (nerve Pᵒᵖ)).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : (fullSubcategory _ (latticeSheafObjects P spaces.{u}) : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  let : (fullSubcategory _ (fun x ↦ ∀ b, bothObjects P b x) : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  obtain ⟨η, hη⟩ := exists_isLeftExactReflection_forall_bothObjects P
  obtain ⟨L, hL, hlex, -⟩ := hη.exists_leftAdjoint
    (admitsFiniteLimits_functor _ _ admitsFiniteColimits_op_spaces)
  obtain ⟨s, hs, hsι⟩ : ∃ s : (fullSubcategory _ (fun x ↦ ∀ b, bothObjects P b x) : SSet.{u + 1}) ⟶
      (fullSubcategory _ (latticeSheafObjects P spaces.{u}) : SSet.{u + 1}),
      trivialKanFibrations s ∧ s ≫ (fullSubcategory _ (latticeSheafObjects P spaces.{u})).ι =
        (fullSubcategory _ _).ι ≫
          (pre (nerveMap (principalLowerSet P).monotone.functor.op)).app spaces.{u} := by
    let : FunctorToTypes.Small.{u} (nerve (LowerSet P)ᵒᵖ) := small_nerve_op
    let s := fullSubcategoryPre (C := spaces.{u}) (P := fun x ↦ ∀ b, bothObjects P b x)
      (Q := latticeSheafObjects P spaces.{u}) (nerveMap (principalLowerSet P).monotone.functor.op)
      fun F hF ↦ (mem_fullSubcategory_obj_zero _ _).2
        ((forall_bothObjects_iff P F).1 ((mem_fullSubcategory_obj_zero _ _).1 hF)).2
    exact ⟨s, trivialKanFibrations_restriction_of_isPointwiseRightKan (principalIso P)
      (principalIso_hom_ι P) (forall_bothObjects_iff P)
      (fun F₀ _ x ↦ exists_limit_rightCommaLink _ x _) (fullSubcategoryPre_ι _ _),
      fullSubcategoryPre_ι _ _⟩
  obtain ⟨σ, hσ⟩ := exists_section_of_trivialKanFibrations hs
  have hs' : SimplicialMap.IsCategoricalEquivalence s :=
    (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences s).2
      (categoricalEquivalence_of_rlp_monomorphisms (by rwa [SSet.rlp_monomorphisms]))
  refine ⟨L ≫ s, σ ≫ (fullSubcategory _ _).ι, isQuasicategoryLeftAdjoint_comp _ _ _ _ hL
    (isQuasicategoryLeftAdjoint_trivial_section hs σ hσ),
    IsKappaLeftExact.comp hlex (isLeftExact_of_isCategoricalEquivalence hs'), ?_⟩
  rw [Category.assoc, ← hsι, ← Category.assoc, hσ, Category.id_comp]

/-! ### The inverse image -/

variable {X Y : Type (u + 1)} [TopologicalSpace X] [TopologicalSpace Y]

/-- **The inverse image of sheaves of spaces.** The direct image along a continuous map `p` of small
topological spaces has a left exact left adjoint. -/
theorem exists_inverseImage_sheavesOfSpace [Small.{u} X] [Small.{u} Y] (p : C(Y, X)) :
    ∃ L : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) ⟶ (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}),
      IsQuasicategoryLeftAdjoint L (sheafDirectImage p spaces.{u}) ∧ IsLeftExact L := by
  have : Small.{u} (Opens X) :=
    small_of_injective (β := Set X) (f := fun U ↦ (U : Set X)) SetLike.coe_injective
  have : Small.{u} (Opens Y) :=
    small_of_injective (β := Set Y) (f := fun U ↦ (U : Set Y)) SetLike.coe_injective
  let : ((ihom (nerve (Opens X)ᵒᵖ)).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : ((ihom (nerve (Opens Y)ᵒᵖ)).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : ((ihom (nerve (LowerSet (Opens Y))ᵒᵖ)).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let q := principalLowerSet (Opens Y)
  let m : Opens X →o LowerSet (Opens Y) := q.comp (preimageOpens p)
  have hobj := sheafObjects_eq_latticeSheafObjects Y spaces.{u}
  obtain ⟨L, N, hLN, hL, hN⟩ : ∃ (L : (ihom (nerve (LowerSet (Opens Y))ᵒᵖ)).obj spaces.{u} ⟶
        (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}))
      (N : (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) ⟶
        (ihom (nerve (LowerSet (Opens Y))ᵒᵖ)).obj spaces.{u}),
      IsQuasicategoryLeftAdjoint L N ∧ IsLeftExact L ∧
        N ≫ (pre (nerveMap q.monotone.functor.op)).app spaces.{u} =
          (sheavesOfSpace Y spaces.{u}).ι := by
    rw [sheavesOfSpace, hobj]
    exact exists_leftAdjoint_lowerSets (Opens Y)
  obtain ⟨E, hE, hlex, -, -⟩ := exists_leftAdjoint_collage m
    (fun S ↦ ⟨⊤, fun V _ ↦ (le_top : V ≤ ⊤)⟩)
    fun S U V hU hV ↦ ⟨U ⊓ V, inf_le_left, inf_le_right, fun _ hW ↦
      le_inf (α := Opens Y) (hU hW) (hV hW)⟩
  have hadj := isQuasicategoryLeftAdjoint_comp _ _ _ _ hE hLN
  have h : N ≫ (pre (nerveMap m.monotone.functor.op)).app spaces.{u} =
      sheafDirectImage p spaces.{u} ≫ (sheavesOfSpace X spaces.{u}).ι := by
    have hm : nerveMap m.monotone.functor.op =
        nerveMap (preimageOpens p).monotone.functor.op ≫ nerveMap q.monotone.functor.op := rfl
    rw [sheafDirectImage_ι, hm, MonoidalClosed.pre_map, NatTrans.comp_app, ← Category.assoc, hN]
  rw [h] at hadj
  exact ⟨_, hadj.restrict, IsKappaLeftExact.comp
    (isLeftExact_sheavesOfSpace_ι X admitsFiniteColimits_op_spaces) (IsKappaLeftExact.comp hlex hL)⟩

/-- **The geometric morphism `p_* : Shv(Y) ⟶ Shv(X)`** of a continuous map `p : Y ⟶ X` of small
topological spaces. -/
@[expose] def geometricMorphismOfContinuousMap [Small.{u} X] [Small.{u} Y] (p : C(Y, X)) :
    GeometricMorphism.{u, u + 1} (sheavesOfSpace Y spaces.{u} : SSet.{u + 1})
      (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) where
  sourceTopos := isInfinityTopos_sheavesOfSpace Y
  targetTopos := isInfinityTopos_sheavesOfSpace X
  pushforward := sheafDirectImage p spaces.{u}
  inverseImage := (exists_inverseImage_sheavesOfSpace p).choose
  adjunction := (exists_inverseImage_sheavesOfSpace p).choose_spec.1
  leftExact := (exists_inverseImage_sheavesOfSpace p).choose_spec.2

@[simp]
theorem geometricMorphismOfContinuousMap_pushforward [Small.{u} X] [Small.{u} Y] (p : C(Y, X)) :
    (geometricMorphismOfContinuousMap p).pushforward = sheafDirectImage p spaces.{u} := rfl

/-- The direct image along a continuous map preserves hypercomplete sheaves of spaces. -/
theorem mem_hypercompletion_sheafDirectImage [Small.{u} X] [Small.{u} Y] (p : C(Y, X))
    {E : (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (hE : E ∈ (hypercompletion (sheavesOfSpace Y spaces.{u} : SSet.{u + 1})).obj (op ⦋0⦌)) :
    (sheafDirectImage p spaces.{u}).app (op ⦋0⦌) E ∈
      (hypercompletion (sheavesOfSpace X spaces.{u} : SSet.{u + 1})).obj (op ⦋0⦌) :=
  (geometricMorphismOfContinuousMap p).mem_hypercompletion_pushforward hE

end

end HigherToposTheory
