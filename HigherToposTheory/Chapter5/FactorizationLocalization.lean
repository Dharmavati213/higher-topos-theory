module

public import HigherToposTheory.Chapter5.FactorizationSystems
public import HigherToposTheory.Chapter5.Localizations
import all HigherToposTheory.Chapter5.Localizations

import HigherToposTheory.Chapter2.CartesianFiberSequences
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter3.CovariantMappingSimplexComparisons
import HigherToposTheory.Chapter4.ColimitSectionCriterion
import HigherToposTheory.Chapter5.ArrowLimits
import all HigherToposTheory.Chapter5.CartesianCorrespondenceMapping
import all HigherToposTheory.Chapter5.LocallyCocartesianCriterion
import LeanFormalizations.Quasicategories.SimplicialSquareGluing
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-!
# Right-class localization of the arrow quasicategory

[HTT Lemma 5.2.8.19](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=392),
April 9, 2017, printed pp. 374–375, PDF pp. 392–393.

The factorization-square and uniqueness arguments reduce the two claims to
precomposition by the original square on mapping spaces into right-class arrows.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint curry_arrowEndpoint exists_edge_of_homotopyCategory_hom
  HasSimplicialHomotopyInverse opEdgeMap sectionSpaceRestriction quasicategory_op)
open HigherToposTheory.CovariantMappingSimplexMixedHoms (edgePrecomp)
open LeanFormalizations.Quasicategories.SimplicialSquareGluing
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

/-- The object property on the arrow quasicategory selecting the right-class arrows. -/
@[expose]
def rightClassArrowObjects {C : SSet.{u}} (SR : Set ((Δ[1] : SSet.{u}) ⟶ C)) :
    ObjectProperty ((ihom (Δ[1] : SSet.{u})).obj C).HomotopyCategory :=
  fun x ↦ edgeOfArrowVertex (HomotopyCategory.objEquiv x) ∈ SR

@[simp]
theorem rightClassArrowObjects_mk_arrowVertex {C : SSet.{u}}
    (SR : Set ((Δ[1] : SSet.{u}) ⟶ C)) (f : (Δ[1] : SSet.{u}) ⟶ C) :
    rightClassArrowObjects SR (HomotopyCategory.mk (arrowVertex f)) ↔ f ∈ SR := by
  change edgeOfArrowVertex (arrowVertex f) ∈ SR ↔ _
  rw [edgeOfArrowVertex_arrowVertex]

/-- The full subcategory of the actual arrow quasicategory on the right-class arrows. -/
abbrev rightClassArrowSubcategory {C : SSet.{u}} (SR : Set ((Δ[1] : SSet.{u}) ⟶ C)) :=
  fullSubcategory ((ihom (Δ[1] : SSet.{u})).obj C) (rightClassArrowObjects SR)

private theorem edgeVertex_curry {C : SSet.{u}} (s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
    (i : Fin 2) :
    (curry s).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) =
      arrowVertex ((if i = 0 then SSet.ι₀ else SSet.ι₁) ≫ s) := by
  let v : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm i)
  have hv : yonedaEquiv v = stdSimplex.obj₀Equiv.symm i := yonedaEquiv_const _
  rw [← hv, ← yonedaEquiv_comp, arrowVertex, ← curry_natural_left]
  congr 2
  rw [← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp only [whiskerLeft_fst, Category.assoc]
    fin_cases i <;> simp [ι₀_fst, ι₁_fst]
  · simp only [whiskerLeft_snd, Category.assoc]
    fin_cases i <;> simp [v, ι₀_snd, ι₁_snd, SSet.comp_const]

/-- A constant edge is an equivalence. -/
theorem isEquivalenceEdge_const {C : SSet.{u}} [C.Quasicategory] (v : C _⦋0⦌) :
    IsEquivalenceEdge (SSet.const v : (Δ[1] : SSet.{u}) ⟶ C) := by
  apply (isIso_homMk_iff_nonempty_invStruct _).2
  refine ⟨(SSet.Edge.InvStruct.invStructId v).ofEq ?_⟩
  rw [SSet.Edge.mk'_edge, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)),
    stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
  rfl

/-- A factorization triangle gives a square from its long edge to its right edge.
The square has the left factor as its source component and a constant target component. -/
theorem exists_factorizationSquare {C : SSet.{u}} (σ : (Δ[2] : SSet.{u}) ⟶ C) :
    ∃ α : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C,
      edgeSource α = arrowVertex (stdSimplex.δ (1 : Fin 3) ≫ σ) ∧
      edgeTarget α = arrowVertex (stdSimplex.δ (0 : Fin 3) ≫ σ) ∧
      α ≫ arrowEndpoint C 0 = stdSimplex.δ (2 : Fin 3) ≫ σ ∧
      α ≫ arrowEndpoint C 1 = SSet.const (edgeTarget (stdSimplex.δ (1 : Fin 3) ≫ σ)) := by
  let τ := stdSimplex.σ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) ≫ σ
  have h : stdSimplex.δ (1 : Fin 3) ≫ τ = stdSimplex.δ (1 : Fin 3) ≫ σ := by
    dsimp [τ]
    rw [← Category.assoc, show stdSimplex.δ.{u} (1 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
      𝟙 _ from stdSimplex.δ_comp_σ_self (i := (1 : Fin 2)), Category.id_comp]
  let square := glue τ σ h
  refine ⟨curry square, ?_, ?_, ?_, ?_⟩
  · change (curry square).app _ (stdSimplex.obj₀Equiv.symm 0) = _
    rw [edgeVertex_curry]
    simp only [ite_true, square, horizontal0_glue, τ]
    rw [← Category.assoc, show stdSimplex.δ.{u} (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
      𝟙 _ from stdSimplex.δ_comp_σ_succ (i := (1 : Fin 2)), Category.id_comp]
  · change (curry square).app _ (stdSimplex.obj₀Equiv.symm 1) = _
    rw [edgeVertex_curry]
    simp only [show (1 : Fin 2) ≠ 0 by decide, ite_false, square, horizontal1_glue]
  · rw [curry_arrowEndpoint]
    exact vertical0_glue _ _ _
  · rw [curry_arrowEndpoint]
    dsimp only [square]
    rw [vertical1_glue]
    dsimp [τ]
    rw [← Category.assoc]
    have he : stdSimplex.δ.{u} (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
        stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (0 : Fin 2) := by
      apply SSet.yonedaEquiv.injective
      ext i
      fin_cases i <;> rfl
    rw [he, Category.assoc, stdSimplex_δ_zero_comp_eq_const _ rfl, SSet.comp_const]

/-- Each arrow has a square to a right-class arrow with left-class source component
and an equivalence as target component. -/
theorem IsFactorizationSystem.exists_rightClassArrowSquare {C : SSet.{u}} [C.Quasicategory]
    {SL SR : Set ((Δ[1] : SSet.{u}) ⟶ C)} (F : IsFactorizationSystem SL SR)
    (v : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌) :
    ∃ α : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C,
      edgeSource α = v ∧ rightClassArrowObjects SR (HomotopyCategory.mk (edgeTarget α)) ∧
      α ≫ arrowEndpoint C 0 ∈ SL ∧ IsEquivalenceEdge (α ≫ arrowEndpoint C 1) := by
  obtain ⟨σ, hh, hl, hr⟩ := F.exists_factorization (edgeOfArrowVertex v)
  obtain ⟨α, hs, ht, h0, h1⟩ := exists_factorizationSquare σ
  refine ⟨α, ?_, ?_, h0 ▸ hl, ?_⟩
  · rw [hs, hh, arrowVertex_edgeOfArrowVertex]
  · rw [ht, rightClassArrowObjects_mk_arrowVertex]
    exact hr
  · rw [h1]
    exact isEquivalenceEdge_const _

/-- The condition on a proposed right-class localization square in the actual arrow
quasicategory. The two components are evaluations of the given square. -/
@[expose]
def IsRightClassArrowSquare {C : SSet.{u}}
    (SL SR : Set ((Δ[1] : SSet.{u}) ⟶ C))
    (α : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C) : Prop :=
  rightClassArrowObjects SR (HomotopyCategory.mk (edgeTarget α)) ∧
    α ≫ arrowEndpoint C 0 ∈ SL ∧ IsEquivalenceEdge (α ≫ arrowEndpoint C 1)

private theorem map_equivalenceEdge {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (p : C ⟶ D) (e : (Δ[1] : SSet.{u}) ⟶ C) (he : IsEquivalenceEdge e) :
    IsEquivalenceEdge (e ≫ p) := by
  obtain ⟨I⟩ := (isIso_homMk_iff_nonempty_invStruct _).1 he
  apply (isIso_homMk_iff_nonempty_invStruct _).2
  exact ⟨(I.map p).ofEq (SSet.yonedaEquiv_comp e p).symm⟩

/-- The conditions on the two components of a square are preserved by postcomposition
with an equivalence of arrows, provided the new target belongs to the right class. -/
theorem IsFactorizationSystem.isRightClassArrowSquare_comp_equivalence
    {C : SSet.{u}} [C.Quasicategory] {SL SR : Set ((Δ[1] : SSet.{u}) ⟶ C)}
    (F : IsFactorizationSystem SL SR)
    (σ : (Δ[2] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (hfirst : IsRightClassArrowSquare SL SR (stdSimplex.δ (2 : Fin 3) ≫ σ))
    (hlast : IsEquivalenceEdge (stdSimplex.δ (0 : Fin 3) ≫ σ))
    (htarget : rightClassArrowObjects SR (HomotopyCategory.mk (edgeTarget
      (stdSimplex.δ (1 : Fin 3) ≫ σ)))) :
    IsRightClassArrowSquare SL SR (stdSimplex.δ (1 : Fin 3) ≫ σ) := by
  have : ((ihom (Δ[1] : SSet.{u})).obj C).Quasicategory := quasicategory_ihom _ _
  refine ⟨htarget, ?_, ?_⟩
  · rw [Category.assoc]
    apply F.left_comp (σ ≫ arrowEndpoint C 0)
    · rw [← Category.assoc]
      exact hfirst.2.1
    · rw [← Category.assoc]
      exact F.left_of_isEquivalenceEdge (map_equivalenceEdge _ _ hlast)
  · rw [Category.assoc]
    apply (trivialFactorizationSystem C).left_comp (σ ≫ arrowEndpoint C 1)
    · rw [← Category.assoc]
      exact hfirst.2.2
    · rw [← Category.assoc]
      exact map_equivalenceEdge _ _ hlast

/-- Precomposition on the original coherent Homs is invertible in the geometric
homotopy category exactly when restriction of sections of the representable right
fibration to the source of the original edge is a homotopy equivalence. -/
theorem isIso_map_edgePrecomp_iff_representableSectionRestriction
    {X : SSet.{u}} [X.Quasicategory] (e : (Δ[1] : SSet.{u}) ⟶ X) (z : X _⦋0⦌) :
    IsIso (toSimplicialGeometricHomotopyCategory.map (edgePrecomp e z)) ↔
      HasSimplicialHomotopyInverse (sectionSpaceRestriction (stdSimplex.δ (1 : Fin 2))
        (simplicialOvercategoryProjection (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X)) e) := by
  let : X.op.Quasicategory := quasicategory_op
  rw [map_edgePrecomp_eq_eHomWhiskerRight]
  exact (isIso_eHomWhiskerRight_iff_op_postWhisker e z).symm.trans
    ((isIso_postWhisker_iff_intervalTop (opEdgeMap e) (SSet.opObjEquiv.symm z)).trans
      ((hasSimplicialHomotopyInverse_under_iff_overOp e z).symm.trans
        (coneFiberRestriction_iff_representableSectionRestriction e z (stdSimplex.δ (1 : Fin 2)))))

/-- A square with a right-class target is a localization when precomposition
by the original edge is invertible in the geometric homotopy category into each right-class arrow. -/
theorem isLocalizationMorphism_rightClassArrowObjects_of_precomp {C : SSet.{u}} [C.Quasicategory]
    {SR : Set ((Δ[1] : SSet.{u}) ⟶ C)}
    (α : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (htarget : rightClassArrowObjects SR (HomotopyCategory.mk (edgeTarget α)))
    (hpre : ∀ r ∈ SR, IsIso (toSimplicialGeometricHomotopyCategory.map (edgePrecomp α (arrowVertex r)))) :
    IsLocalizationMorphism (rightClassArrowObjects SR) α := by
  let : ((ihom (Δ[1] : SSet.{u})).obj C).Quasicategory := quasicategory_ihom _ _
  refine (isLocalizationMorphism_iff _ _).2 ⟨htarget, fun v hv ↦ ?_⟩
  rw [← map_edgePrecomp_eq_eHomWhiskerRight]
  have hh := hpre (edgeOfArrowVertex v) hv
  rw [arrowVertex_edgeOfArrowVertex] at hh
  exact hh

/-- The square mapping-space implication suffices for reflectivity, using the
factorization axiom for the original arrows. -/
theorem IsFactorizationSystem.isReflectiveSubcategory_rightClassArrowObjects_of_precomp
    {C : SSet.{u}} [C.Quasicategory] {SL SR : Set ((Δ[1] : SSet.{u}) ⟶ C)}
    (F : IsFactorizationSystem SL SR)
    (hpre : ∀ α : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C,
      IsRightClassArrowSquare SL SR α → ∀ r ∈ SR,
        IsIso (toSimplicialGeometricHomotopyCategory.map (edgePrecomp α (arrowVertex r)))) :
    IsReflectiveSubcategory (rightClassArrowObjects SR) := by
  let : ((ihom (Δ[1] : SSet.{u})).obj C).Quasicategory := quasicategory_ihom _ _
  apply (isReflectiveSubcategory_iff_forall_exists_isLocalizationMorphism _).2
  intro v
  obtain ⟨α, hs, ht, h₀, h₁⟩ := F.exists_rightClassArrowSquare v
  exact ⟨α, hs, isLocalizationMorphism_rightClassArrowObjects_of_precomp α ht
    (hpre α ⟨ht, h₀, h₁⟩)⟩

private def localizationVertexAt {X : SSet.{u}} (P : ObjectProperty X.HomotopyCategory)
    {c : X _⦋0⦌} (f : (Δ[1] : SSet.{u}) ⟶ X) (hs : edgeSource f = c)
    (ht : P (HomotopyCategory.mk (edgeTarget f))) : (localizationUndercategory X P c) _⦋0⦌ :=
  hs ▸ localizationUndercategoryVertex P f ht

private theorem localizationVertexAt_join {X : SSet.{u}} (P : ObjectProperty X.HomotopyCategory)
    {c : X _⦋0⦌} (f : (Δ[1] : SSet.{u}) ⟶ X) (hs : edgeSource f = c)
    (ht : P (HomotopyCategory.mk (edgeTarget f))) :
    (simplicialUndercategoryHomEquiv (SSet.const c) Δ[0]
      (SSet.const (localizationVertexAt P f hs ht) ≫ pullback.fst _ _)).val =
        (simplicialJoinStdIso 0 0).hom ≫ f := by
  subst c
  unfold localizationVertexAt localizationUndercategoryVertex
  dsimp only
  rw [← SSet.yonedaEquiv_symm_zero (X := localizationUndercategory X P (edgeSource f)),
    Equiv.symm_apply_apply, pullback.lift_fst, Equiv.apply_symm_apply]

private theorem localizationVertexAt_isInitial {X : SSet.{u}} [X.Quasicategory]
    (P : ObjectProperty X.HomotopyCategory) {c : X _⦋0⦌}
    (f : (Δ[1] : SSet.{u}) ⟶ X) (hs : edgeSource f = c)
    (ht : P (HomotopyCategory.mk (edgeTarget f))) (hf : IsLocalizationMorphism P f) :
    SimplicialMap.IsHInitial (localizationVertexAt P f hs ht) := by
  subst c
  exact (isLocalizationMorphism_iff_isHInitial P f ht).1 hf

/-- Two localization edges with common source fit into a triangle whose third edge
is an equivalence between the local targets. -/
theorem exists_triangle_of_isLocalizationMorphism {X : SSet.{u}} [X.Quasicategory]
    (P : ObjectProperty X.HomotopyCategory) {f g : (Δ[1] : SSet.{u}) ⟶ X}
    (hf : IsLocalizationMorphism P f) (hg : IsLocalizationMorphism P g)
    (hs : edgeSource f = edgeSource g) :
    ∃ σ : (Δ[2] : SSet.{u}) ⟶ X,
      stdSimplex.δ (2 : Fin 3) ≫ σ = f ∧ stdSimplex.δ (1 : Fin 3) ≫ σ = g ∧
      IsEquivalenceEdge (stdSimplex.δ (0 : Fin 3) ≫ σ) := by
  let c := edgeSource g
  let U := simplicialUndercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ X)
  let V := localizationUndercategory X P c
  let pr : V ⟶ U := pullback.fst _ _
  have hft := ((isLocalizationMorphism_iff P f).1 hf).1
  have hgt := ((isLocalizationMorphism_iff P g).1 hg).1
  let x : V _⦋0⦌ := localizationVertexAt P f hs hft
  let y : V _⦋0⦌ := localizationVertexAt P g rfl hgt
  obtain ⟨hx⟩ := (localizationVertexAt_isInitial P f hs hft hf).isInitial_homotopyCategory
  obtain ⟨hy⟩ := (localizationVertexAt_isInitial P g rfl hgt hg).isInitial_homotopyCategory
  let e := hx.uniqueUpToIso hy
  obtain ⟨k, hk⟩ := exists_edge_of_homotopyCategory_hom e.hom
  let δ := SSet.yonedaEquiv.symm k.edge
  have hδ : IsEquivalenceEdge δ := by
    unfold IsEquivalenceEdge
    rw [Equiv.apply_symm_apply]
    have hi : IsIso (HomotopyCategory.homMk k) := by
      rw [hk]
      exact e.isIso_hom
    have I : Nonempty k.InvStruct := (isIso_homMk_iff_nonempty_invStruct k).1 hi
    exact (isIso_homMk_iff_nonempty_invStruct _).2 ⟨I.some.ofEq rfl⟩
  let τ := (simplicialUndercategoryHomEquiv (SSet.const c) Δ[1] (δ ≫ pr)).val
  let σ := (simplicialJoinStdIso 0 1).inv ≫ τ
  have hfaces (i : Fin 2) :
      stdSimplex.δ i ≫ δ = SSet.const (if i = 0 then y else x) := by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
    fin_cases i
    · exact k.tgt_eq
    · exact k.src_eq
  have hshape (i : Fin 2) :
      (simplicialJoinStdIso 0 0).inv ≫ simplicialJoinBifunctor.map
        (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ i) =
      stdSimplex.δ (i.succ) ≫ (simplicialJoinStdIso 0 1).inv := by
    rw [Iso.eq_comp_inv, Category.assoc]
    have hn := simplicialJoinStdIso_naturality.{u} (𝟙 ⦋0⦌) (SimplexCategory.δ i)
    rw [CategoryTheory.Functor.map_id] at hn
    rw [CosimplicialObject.δ, hn, Iso.inv_hom_id_assoc]
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro j
    fin_cases i <;> fin_cases j <;> rfl
  have hh (i : Fin 2) : stdSimplex.δ (i.succ) ≫ σ =
      (simplicialJoinStdIso 0 0).inv ≫ (simplicialUndercategoryHomEquiv (SSet.const c) Δ[0]
        (SSet.const (if i = 0 then y else x) ≫ pr)).val := by
    dsimp only [σ]
    rw [← Category.assoc, ← hshape, Category.assoc]
    dsimp only [τ]
    rw [← simplicialUndercategoryHomEquiv_naturality,
      ← Category.assoc, hfaces]
  refine ⟨σ, ?_, ?_, ?_⟩
  · change stdSimplex.δ (1 : Fin 2).succ ≫ σ = f
    rw [hh, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    change _ ≫ (simplicialUndercategoryHomEquiv (SSet.const c) Δ[0]
        (SSet.const (localizationVertexAt P f hs hft) ≫ pullback.fst _ _)).val = f
    rw [localizationVertexAt_join, Iso.inv_hom_id_assoc]
  · change stdSimplex.δ (0 : Fin 2).succ ≫ σ = g
    rw [hh, ite_eq_left rfl]
    change _ ≫ (simplicialUndercategoryHomEquiv (SSet.const c) Δ[0]
        (SSet.const (localizationVertexAt P g rfl hgt) ≫ pullback.fst _ _)).val = g
    rw [localizationVertexAt_join, Iso.inv_hom_id_assoc]
  · have hright : stdSimplex.δ (0 : Fin 3) ≫ σ =
          (δ ≫ pr) ≫ simplicialUndercategoryProjection (SSet.const c) := by
      rw [simplicialUndercategoryProjection_homEquiv]
      dsimp only [σ]
      rw [← Category.assoc]
      have hj : stdSimplex.δ (0 : Fin 3) ≫ (simplicialJoinStdIso 0 1).inv =
          simplicialJoinInr (Δ[0] : SSet.{u}) Δ[1] := by
        rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr]
        apply SSet.yonedaEquiv.injective
        apply stdSimplex.ext
        intro i
        fin_cases i <;> rfl
      rw [hj]
    rw [hright, Category.assoc]
    exact map_equivalenceEdge _ _ hδ

/-- Once a factorization square at the source is a localization, every original
localization square at that source has the same right-class and component conditions. -/
theorem IsFactorizationSystem.isRightClassArrowSquare_of_isLocalizationMorphism
    {C : SSet.{u}} [C.Quasicategory] {SL SR : Set ((Δ[1] : SSet.{u}) ⟶ C)}
    (F : IsFactorizationSystem SL SR)
    {α β : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    (hα : IsLocalizationMorphism (rightClassArrowObjects SR) α)
    (hβ : IsLocalizationMorphism (rightClassArrowObjects SR) β)
    (hs : edgeSource β = edgeSource α) (hβclass : IsRightClassArrowSquare SL SR β) :
    IsRightClassArrowSquare SL SR α := by
  let : ((ihom (Δ[1] : SSet.{u})).obj C).Quasicategory := quasicategory_ihom _ _
  obtain ⟨σ, hshort, hlong, he⟩ := exists_triangle_of_isLocalizationMorphism _ hβ hα hs
  rw [← hlong]
  refine F.isRightClassArrowSquare_comp_equivalence σ (hshort ▸ hβclass) he ?_
  rw [hlong]
  exact ((isLocalizationMorphism_iff _ _).1 hα).1

/-- An orthogonality-to-precomposition comparison on the original squares implies
both the reflectivity statement and the square characterization. -/
theorem IsFactorizationSystem.rightClassLocalization_of_orthogonalPrecomp
    {C : SSet.{u}} [C.Quasicategory] {SL SR : Set ((Δ[1] : SSet.{u}) ⟶ C)}
    (F : IsFactorizationSystem SL SR)
    (hmap : ∀ (α : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
      (r : (Δ[1] : SSet.{u}) ⟶ C), IsOrthogonal (α ≫ arrowEndpoint C 0) r →
      IsEquivalenceEdge (α ≫ arrowEndpoint C 1) →
      IsIso (toSimplicialGeometricHomotopyCategory.map (edgePrecomp α (arrowVertex r)))) :
    IsReflectiveSubcategory (rightClassArrowObjects SR) ∧
      ∀ α : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C,
        IsLocalizationMorphism (rightClassArrowObjects SR) α ↔ IsRightClassArrowSquare SL SR α := by
  have hpre α (h : IsRightClassArrowSquare SL SR α) r (hr : r ∈ SR) :=
    hmap α r (F.orthogonal h.2.1 hr) h.2.2
  have localize α (h : IsRightClassArrowSquare SL SR α) :
      IsLocalizationMorphism (rightClassArrowObjects SR) α :=
    isLocalizationMorphism_rightClassArrowObjects_of_precomp α h.1 (hpre α h)
  refine ⟨F.isReflectiveSubcategory_rightClassArrowObjects_of_precomp hpre, fun α ↦
    ⟨?_, localize α⟩⟩
  intro hα
  obtain ⟨β, hs, ht, h₀, h₁⟩ := F.exists_rightClassArrowSquare (edgeSource α)
  exact F.isRightClassArrowSquare_of_isLocalizationMorphism hα
    (localize β ⟨ht, h₀, h₁⟩) hs ⟨ht, h₀, h₁⟩

section ArrowSlices

set_option backward.isDefEq.respectTransparency false

open HigherToposTheory.Chapter5.ArrowLimits
open LeanFormalizations.Quasicategories (leftCylinderEndpoint)

variable {B C T : SSet.{u}}

private theorem inr_intervalJoinLeft (T B : SSet.{u}) :
    sJoinInr ((Δ[1] : SSet.{u}) ⊗ T) B ≫ intervalJoinLeft T B =
      leftCylinderEndpoint 1 B ≫ (Δ[1] : SSet.{u}) ◁ sJoinInr T B := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [intervalJoinLeft, leftCylinderEndpoint, Category.assoc, lift_fst, whiskerLeft_fst]
    rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
      Category.assoc, ← Category.assoc (sJoinInr _ _),
      LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
    apply stdSimplex.ext; intro j; rfl
  · simp only [intervalJoinLeft, leftCylinderEndpoint, Category.assoc, lift_snd, lift_snd_assoc,
      whiskerLeft_snd, Category.id_comp]
    rw [LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.id_comp]

private theorem inr_intervalJoinRight (T B : SSet.{u}) :
    sJoinInr T ((Δ[1] : SSet.{u}) ⊗ B) ≫ intervalJoinRight T B =
      (Δ[1] : SSet.{u}) ◁ sJoinInr T B := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [intervalJoinRight, Category.assoc, lift_fst, whiskerLeft_fst]
    rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
      Category.assoc, ← Category.assoc (sJoinInr _ _),
      LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
    have hσ : stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌) ≫
        stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) := by
      apply SSet.yonedaEquiv.injective
      apply stdSimplex.ext
      intro i
      fin_cases i <;> rfl
    rw [hσ, Category.comp_id]
  · simp only [intervalJoinRight, Category.assoc, lift_snd, whiskerLeft_snd]
    rw [LeanFormalizations.Quasicategories.simplicialJoinInr_naturality]

private theorem inl_intervalJoinLeft (T B : SSet.{u}) :
    sJoinInl ((Δ[1] : SSet.{u}) ⊗ T) B ≫ intervalJoinLeft T B =
      (Δ[1] : SSet.{u}) ◁ sJoinInl T B := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [intervalJoinLeft, Category.assoc, lift_fst, whiskerLeft_fst]
    rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInl_naturality,
      Category.assoc, ← Category.assoc (sJoinInl _ _),
      LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl]
    have hσ : stdSimplex.map (AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌) ≫
        stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) := by
      apply SSet.yonedaEquiv.injective
      apply stdSimplex.ext
      intro i
      fin_cases i <;> rfl
    rw [hσ, Category.comp_id]
  · simp only [intervalJoinLeft, Category.assoc, lift_snd, whiskerLeft_snd]
    rw [LeanFormalizations.Quasicategories.simplicialJoinInl_naturality]

theorem arrowEndpoint_one_uncurry (p : B ⟶ (ihom (Δ[1] : SSet.{u})).obj C) :
    leftCylinderEndpoint 1 B ≫ uncurry p = p ≫ arrowEndpoint C 1 := by
  rw [← curry_arrowEndpoint, curry_uncurry]

/-- Restrict a cone on the uncurried diagram to its target diagram. -/
abbrev arrowSliceRestrict (p : B ⟶ (ihom (Δ[1] : SSet.{u})).obj C) :
    simplicialOvercategory (uncurry p) ⟶ simplicialOvercategory (p ≫ arrowEndpoint C 1) :=
  simplicialOvercategoryRestrict (leftCylinderEndpoint 1 B) (arrowEndpoint_one_uncurry p)

/-- The pullback of the target slice and the uncurried slice along their restrictions. -/
abbrev arrowSlicePullback (p : B ⟶ (ihom (Δ[1] : SSet.{u})).obj C) :=
  pullback (arrowEndpoint (simplicialOvercategory (p ≫ arrowEndpoint C 1)) 0)
    (arrowSliceRestrict p)

private def arrowSliceLeft (p : B ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (f : T ⟶ simplicialOvercategory p) :
    (Δ[1] : SSet.{u}) ⊗ T ⟶ simplicialOvercategory (p ≫ arrowEndpoint C 1) :=
  (simplicialOvercategoryHomEquiv _ _).symm
    ⟨intervalJoinLeft T B ≫ uncurry (simplicialOvercategoryHomEquiv p T f).val, by
      change sJoinInr ((Δ[1] : SSet.{u}) ⊗ T) B ≫ intervalJoinLeft T B ≫
        uncurry (simplicialOvercategoryHomEquiv p T f).val = _
      rw [← Category.assoc, inr_intervalJoinLeft, Category.assoc, ← uncurry_natural_left]
      exact congrArg (fun k ↦ leftCylinderEndpoint 1 B ≫ uncurry k)
        (simplicialOvercategoryHomEquiv p T f).property |>.trans (arrowEndpoint_one_uncurry p)⟩

private def arrowSliceRight (p : B ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (f : T ⟶ simplicialOvercategory p) : T ⟶ simplicialOvercategory (uncurry p) :=
  (simplicialOvercategoryHomEquiv _ _).symm
    ⟨intervalJoinRight T B ≫ uncurry (simplicialOvercategoryHomEquiv p T f).val, by
      change sJoinInr T ((Δ[1] : SSet.{u}) ⊗ B) ≫ intervalJoinRight T B ≫
        uncurry (simplicialOvercategoryHomEquiv p T f).val = _
      rw [← Category.assoc, inr_intervalJoinRight, ← uncurry_natural_left]
      exact congrArg uncurry (simplicialOvercategoryHomEquiv p T f).property⟩

private theorem arrowSlice_compat (p : B ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (f : T ⟶ simplicialOvercategory p) :
    curry (arrowSliceLeft p f) ≫ arrowEndpoint _ 0 =
      arrowSliceRight p f ≫ arrowSliceRestrict p := by
  rw [curry_arrowEndpoint]
  apply (simplicialOvercategoryHomEquiv _ _).injective
  apply Subtype.ext
  rw [simplicialOvercategoryHomEquiv_naturality, simplicialOvercategoryHomEquiv_restrict]
  simp only [arrowSliceLeft, arrowSliceRight, Equiv.apply_symm_apply]
  rw [← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ uncurry (simplicialOvercategoryHomEquiv p T f).val) (intervalJoin_w T B)

private def arrowSliceMap (p : B ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (f : T ⟶ simplicialOvercategory p) : T ⟶ arrowSlicePullback p :=
  pullback.lift (curry (arrowSliceLeft p f)) (arrowSliceRight p f) (arrowSlice_compat p f)

private theorem arrowSliceMap_naturality {S : SSet.{u}}
    (p : B ⟶ (ihom (Δ[1] : SSet.{u})).obj C) (k : S ⟶ T) (f : T ⟶ simplicialOvercategory p) :
    arrowSliceMap p (k ≫ f) = k ≫ arrowSliceMap p f := by
  apply pullback.hom_ext
  · simp only [arrowSliceMap, pullback.lift_fst, Category.assoc]
    rw [← curry_natural_left]
    congr 1
    apply (simplicialOvercategoryHomEquiv _ _).injective
    apply Subtype.ext
    simp only [arrowSliceLeft, Equiv.apply_symm_apply, simplicialOvercategoryHomEquiv_naturality]
    rw [uncurry_natural_left, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ uncurry (simplicialOvercategoryHomEquiv p T f).val)
      (intervalJoinLeft_naturality k (𝟙 B)).symm
  · simp only [arrowSliceMap, pullback.lift_snd, Category.assoc]
    apply (simplicialOvercategoryHomEquiv _ _).injective
    apply Subtype.ext
    simp only [arrowSliceRight, Equiv.apply_symm_apply, simplicialOvercategoryHomEquiv_naturality]
    rw [uncurry_natural_left, ← Category.assoc, ← Category.assoc,
      ← whiskerLeft_id (Δ[1] : SSet.{u}) B]
    exact congrArg (· ≫ uncurry (simplicialOvercategoryHomEquiv p T f).val)
      (intervalJoinRight_naturality k (𝟙 B)).symm

private theorem arrowSliceMap_bijective (p : B ⟶ (ihom (Δ[1] : SSet.{u})).obj C) (T : SSet.{u}) :
    Function.Bijective (arrowSliceMap (T := T) p) := by
  let E := simplicialOvercategoryHomEquiv p T
  let P := intervalProdJoin_isPushout T B
  constructor
  · intro f g h
    apply E.injective
    apply Subtype.ext
    apply uncurry_injective
    apply P.hom_ext
    · have h' := congrArg (fun k ↦ uncurry (k ≫ pullback.fst _ _)) h
      simp only [arrowSliceMap, pullback.lift_fst, uncurry_curry] at h'
      have hh := congrArg (fun k ↦ (simplicialOvercategoryHomEquiv _ _ k).val) h'
      simp only [arrowSliceLeft, Equiv.apply_symm_apply] at hh
      exact hh
    · have h' := congrArg (fun k ↦ k ≫ pullback.snd _ _) h
      simp only [arrowSliceMap, pullback.lift_snd] at h'
      have hh := congrArg (fun k ↦ (simplicialOvercategoryHomEquiv _ _ k).val) h'
      simp only [arrowSliceRight, Equiv.apply_symm_apply] at hh
      exact hh
  · intro k
    let l := simplicialOvercategoryHomEquiv _ _ (uncurry (k ≫ pullback.fst _ _))
    let r := simplicialOvercategoryHomEquiv _ _ (k ≫ pullback.snd _ _)
    have h : sJoinBif.map (leftCylinderEndpoint 0 T ×ₘ 𝟙 B) ≫ l.val =
        sJoinBif.map (𝟙 T ×ₘ leftCylinderEndpoint 1 B) ≫ r.val := by
      have hk : (k ≫ pullback.fst _ _) ≫ arrowEndpoint _ 0 =
          (k ≫ pullback.snd _ _) ≫ arrowSliceRestrict p := by
        simp only [Category.assoc, pullback.condition]
      have h' := congrArg (fun z ↦ (simplicialOvercategoryHomEquiv _ _ z).val) hk
      rw [← curry_uncurry (k ≫ pullback.fst _ _), curry_arrowEndpoint,
        simplicialOvercategoryHomEquiv_naturality, simplicialOvercategoryHomEquiv_restrict] at h'
      exact h'
    let F := P.desc l.val r.val h
    have hF : sJoinInr T B ≫ curry F = p := by
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry, ← inr_intervalJoinRight, Category.assoc, P.inr_desc]
      exact r.property
    let f := E.symm ⟨curry F, hF⟩
    refine ⟨f, pullback.hom_ext ?_ ?_⟩
    · rw [arrowSliceMap, pullback.lift_fst]
      apply uncurry_injective
      rw [uncurry_curry]
      apply (simplicialOvercategoryHomEquiv _ _).injective
      apply Subtype.ext
      simp only [arrowSliceLeft, f, E, Equiv.apply_symm_apply, uncurry_curry]
      exact P.inl_desc _ _ _
    · rw [arrowSliceMap, pullback.lift_snd]
      apply (simplicialOvercategoryHomEquiv _ _).injective
      apply Subtype.ext
      simp only [arrowSliceRight, f, E, Equiv.apply_symm_apply, uncurry_curry]
      exact P.inr_desc _ _ _

/-- A cone to an arrow diagram is a cone to its target in the arrow category of the
target slice, together with a cone from its source to the uncurried diagram. The two
cones agree after evaluating at the source and restricting to the target. -/
def arrowOvercategoryIso (p : B ⟶ (ihom (Δ[1] : SSet.{u})).obj C) :
    simplicialOvercategory p ≅ arrowSlicePullback p :=
  Yoneda.fullyFaithful.preimageIso (NatIso.ofComponents
    (fun T ↦ (Equiv.ofBijective _ (arrowSliceMap_bijective p T.unop)).toIso)
    (fun k ↦ by
      ext f
      exact arrowSliceMap_naturality p k.unop f))

/-- The slice comparison preserves the diagram underlying a cone. -/
theorem arrowOvercategoryIso_hom_projection
    (p : B ⟶ (ihom (Δ[1] : SSet.{u})).obj C) :
    (arrowOvercategoryIso p).hom ≫ pullback.fst _ _ ≫
        (ihom (Δ[1] : SSet.{u})).map (simplicialOvercategoryProjection (p ≫ arrowEndpoint C 1)) =
      simplicialOvercategoryProjection p := by
  change arrowSliceMap p (𝟙 _) ≫ _ = _
  rw [arrowSliceMap, pullback.lift_fst_assoc]
  apply uncurry_injective
  rw [uncurry_natural_right, uncurry_curry, simplicialOvercategoryProjection_homEquiv]
  simp only [arrowSliceLeft, Equiv.apply_symm_apply]
  change sJoinInl _ _ ≫ intervalJoinLeft _ _ ≫ _ =
    uncurry (simplicialOvercategoryProjection p)
  rw [← Category.assoc, inl_intervalJoinLeft, ← uncurry_natural_left]
  exact congrArg uncurry ((simplicialOvercategoryProjection_homEquiv p (𝟙 _)).symm.trans
    (Category.id_comp _))

end ArrowSlices

end

end HigherToposTheory
