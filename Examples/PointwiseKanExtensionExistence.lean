module

import HigherToposTheory.Chapter4.PointwiseKanExtensionExistence
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter2.NCategoryCharacterizations
import LeanFormalizations.Quasicategories.PrefixPointJoinHorn

open CategoryTheory Limits Opposite
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.PointwiseKanExtension.Examples

noncomputable section

open LeanFormalizations.Quasicategories
  (IsInitial boundaryFirstVertex isInitial_iff_boundary prefixPointJoinStdIso
   prefixPointJoinStdIso_base prefixPointJoinStdIso_point)

private abbrev P := (Δ[0] : SSet.{1})
private abbrev I := (Δ[1] : SSet.{1})
private abbrev zero : I _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0

private def zeroMap (X : SSet.{1}) : X ⟶ I := SSet.const zero

private theorem zeroMap_point : zeroMap P = firstVertex 1 := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_map]
  exact SSet.stdSimplex.ext _ _ fun _ ↦ rfl

private def collapse : simplicialJoin P I ⟶ I :=
  (prefixPointJoinStdIso 1).hom ≫ SSet.stdSimplex.σ (0 : Fin 2)

private theorem collapse_inl : simplicialJoinInl P I ≫ collapse = zeroMap P := by
  change LeanFormalizations.Quasicategories.simplicialJoinInl P I ≫
    (prefixPointJoinStdIso 1).hom ≫ SSet.stdSimplex.σ 0 = zeroMap P
  rw [← Category.assoc, prefixPointJoinStdIso_point, zeroMap_point]
  change SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) ≫
    SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) = firstVertex 1
  rw [← CategoryTheory.Functor.map_comp]
  exact congrArg SSet.stdSimplex.map (by decide)

private theorem collapse_inr : simplicialJoinInr P I ≫ collapse = 𝟙 I := by
  change LeanFormalizations.Quasicategories.simplicialJoinInr P I ≫
    (prefixPointJoinStdIso 1).hom ≫ SSet.stdSimplex.σ 0 = 𝟙 I
  rw [← Category.assoc, prefixPointJoinStdIso_base]
  exact SSet.stdSimplex.δ_comp_σ_self (n := 1) (i := (0 : Fin 2))

private def addZero {L T : SSet.{1}} (p : T ⟶ I) : simplicialJoin L T ⟶ I :=
  simplicialJoinBifunctor.map (SSet.stdSimplex.isTerminalObj₀.from L ×ₘ p) ≫ collapse

@[reassoc]
private theorem addZero_inl {L T : SSet.{1}} (p : T ⟶ I) :
    simplicialJoinInl L T ≫ addZero p = zeroMap L := by
  rw [addZero, ← Category.assoc, simplicialJoinInl_naturality, Category.assoc, collapse_inl]
  exact SSet.comp_const _ _

@[reassoc]
private theorem addZero_inr {L T : SSet.{1}} (p : T ⟶ I) :
    simplicialJoinInr L T ≫ addZero p = p := by
  rw [addZero, ← Category.assoc, simplicialJoinInr_naturality, Category.assoc, collapse_inr,
    Category.comp_id]

private theorem addZero_naturality {L S T : SSet.{1}} (a : S ⟶ T) (p : T ⟶ I) :
    simplicialJoinBifunctor.map (𝟙 L ×ₘ a) ≫ addZero p = addZero (a ≫ p) := by
  simp only [addZero, ← Category.assoc, ← CategoryTheory.Functor.map_comp, prod_comp,
    Category.id_comp]

private theorem interval_zeroCategory : IsNCategory 0 I :=
  (isNCategory_zero_nerve (ULift.{1} (Fin 2))).of_iso (SSet.stdSimplex.isoNerve 1).symm

private theorem joinToInterval_ext {L T : SSet.{1}} {f g : simplicialJoin L T ⟶ I}
    (hL : simplicialJoinInl L T ≫ f = simplicialJoinInl L T ≫ g)
    (hT : simplicialJoinInr L T ≫ f = simplicialJoinInr L T ≫ g) : f = g := by
  let E := (⊥ : L.Subcomplex)
  apply interval_zeroCategory.simplicialJoin_hom_ext E (by omega) hL
  let e := simplicialJoinLeftUnitIso (SSet.Subcomplex.isInitialBot (X := L)) T
  rw [← cancel_epi e.hom]
  simp only [e, simplicialJoinLeftUnitIso_hom, ← Category.assoc,
    simplicialJoinInr_naturality, Category.id_comp]
  exact hT

private theorem zero_isInitial : IsInitial I zero := by
  let e := SSet.stdSimplex.isoNerve.{1} 1
  let a : ULift.{1} (Fin 2) := ULift.up 0
  have h := (isInitial_nerve_iff_nonempty_isInitial a).2
    ⟨Limits.IsInitial.ofUniqueHom (fun b ↦ homOfLE (ULift.up_le.2 (Fin.zero_le b.down)))
      fun _ _ ↦ Subsingleton.elim _ _⟩
  have he : e.hom.app (op ⦋0⦌) zero = nerveEquiv.symm a := ComposableArrows.ext₀ rfl
  apply isInitial_iff_boundary.2
  intro n f hf
  have h' : (f ≫ e.hom).app (op ⦋0⦌) (boundaryFirstVertex n) = nerveEquiv.symm a := by
    change e.hom.app _ (f.app _ (boundaryFirstVertex n)) = _
    rw [hf, he]
  obtain ⟨g, hg⟩ := isInitial_iff_boundary.1 h n _ h'
  exact ⟨g ≫ e.inv, by rw [← Category.assoc, hg, Category.assoc, e.hom_inv_id, Category.comp_id]⟩

private theorem zeroCone_isColimit (L : SSet.{1}) :
    IsColimitDiagram (zeroMap (simplicialJoin L P)) := by
  let p := simplicialJoinInl L P ≫ zeroMap (simplicialJoin L P)
  let z := (simplicialUndercategoryVertexEquiv p).symm
    ⟨zeroMap (simplicialJoin L P), rfl⟩
  change IsInitial (simplicialUndercategory p) z
  apply isInitial_iff_boundary.2
  intro n f hf
  let t := (simplicialUndercategoryHomEquiv p (∂Δ[n + 1] : SSet.{1}) f).val
  let y := simplicialJoinInr L (∂Δ[n + 1] : SSet.{1}) ≫ t
  have hvert : (boundaryFirstVertexMap n ≫ f) =
      (simplicialUndercategoryHomEquiv p P).symm ⟨zeroMap (simplicialJoin L P), rfl⟩ := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hf]
    exact simplicialUndercategoryVertexEquiv_symm_apply _ _
  have ht : simplicialJoinBifunctor.map (𝟙 L ×ₘ boundaryFirstVertexMap n) ≫ t =
      zeroMap (simplicialJoin L P) := by
    dsimp only [t]
    rw [← simplicialUndercategoryHomEquiv_naturality, hvert, Equiv.apply_symm_apply]
  have hy : y.app (op ⦋0⦌) (boundaryFirstVertex n) = zero := by
    simpa only [boundaryFirstVertexMap, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      zeroMap, SSet.yonedaEquiv_const] using
      congrArg SSet.yonedaEquiv (show boundaryFirstVertexMap n ≫ y = zeroMap P from by
        dsimp only [y]
        rw [← Category.assoc, ← simplicialJoinInr_naturality, Category.assoc, ht]
        exact SSet.comp_const _ _)
  obtain ⟨g, hg⟩ := isInitial_iff_boundary.1 zero_isInitial n y hy
  have hgp : simplicialJoinInl L _ ≫ addZero g = p := by
    rw [addZero_inl]
    exact (SSet.comp_const _ _).symm
  refine ⟨(simplicialUndercategoryHomEquiv p _).symm ⟨addZero g, hgp⟩, ?_⟩
  apply (simplicialUndercategoryHomEquiv p _).injective
  apply Subtype.ext
  rw [simplicialUndercategoryHomEquiv_naturality, Equiv.apply_symm_apply, addZero_naturality, hg]
  change addZero y = t
  apply joinToInterval_ext
  · rw [addZero_inl, (simplicialUndercategoryHomEquiv p (∂Δ[n + 1] : SSet.{1}) f).property]
    exact (SSet.comp_const _ _).symm
  · exact addZero_inr y

private abbrev i : P ⟶ I := firstVertex 1
private abbrev σ : I ⟶ I := 𝟙 I
private abbrev L := relativeLink i σ
private abbrev L₀ := relativeLink i (firstVertex 1 ≫ σ)

-- The link really contains the cone from vertex zero over the interval.
-- This is a point of the actual pullback, with its literal projection to P.
example : ∃ x : P ⟶ L, x ≫ linkProjection i σ = 𝟙 P ∧
    simplicialJoinBifunctor.map (x ×ₘ 𝟙 I) ≫ linkEvaluation i σ = collapse := by
  let y := (simplicialOvercategoryHomEquiv σ P).symm ⟨collapse, collapse_inr⟩
  have hy : y ≫ simplicialOvercategoryProjection σ = i := by
    rw [simplicialOvercategoryProjection_homEquiv, Equiv.apply_symm_apply, collapse_inl,
      zeroMap_point]
  let x : P ⟶ L := pullback.lift y (𝟙 P) (hy.trans (Category.id_comp _).symm)
  refine ⟨x, pullback.lift_snd _ _ _, ?_⟩
  rw [linkEvaluation_on_probe]
  change (simplicialOvercategoryHomEquiv σ P (x ≫ pullback.fst _ _)).val = _
  rw [show x ≫ pullback.fst _ _ = y from pullback.lift_fst _ _ _,
    Equiv.apply_symm_apply]

-- The actual cell evaluation contains the identity interval, whose two
-- vertices differ, and its link projects to the included zeroth vertex.
example : simplicialJoinInr L I ≫ linkEvaluation i σ = σ ∧
    (simplicialJoinInr L I ≫ linkEvaluation i σ).app (op ⦋0⦌) zero ≠
      (simplicialJoinInr L I ≫ linkEvaluation i σ).app (op ⦋0⦌)
        (SSet.stdSimplex.obj₀Equiv.symm 1) := by
  rw [linkEvaluation_inr]
  refine ⟨rfl, fun h ↦ ?_⟩
  exact (by decide : (0 : Fin 2) ≠ 1) (SSet.stdSimplex.obj₀Equiv.symm.injective h)

-- Attach a second interval cell over its full boundary. The resulting map
-- fixes the previous cell, preserves the original diagram, and takes the
-- new right interval to the genuine nonconstant edge of I.
example : ∃ G' : pushout (linkCellBoundary i 0 σ) (linkCellBoundary i 0 σ) ⟶ I,
    pushout.inl _ _ ≫ G' = addZero (𝟙 I) ∧
    simplicialJoinInl L I ≫ pushout.inr _ _ ≫ G' = zeroMap L ∧
    simplicialJoinInr L I ≫ pushout.inr _ _ ≫ G' = 𝟙 I := by
  let c := zeroMap (simplicialJoin L₀ P)
  let b := addZero (SSet.boundary 1).ι (L := L)
  let j := linkCellBoundary i 0 σ
  have hj : j ≫ addZero (𝟙 I) = b := by
    dsimp only [j, b, linkCellBoundary]
    rw [addZero_naturality, Category.comp_id]
  have hc : simplicialJoinInl L₀ P ≫ c = linkProjection i (firstVertex 1 ≫ σ) ≫ zeroMap P := by
    exact (SSet.comp_const _ _).trans (SSet.comp_const _ _).symm
  have hb : simplicialJoinBifunctor.map (𝟙 L ×ₘ boundaryFirstVertexMap 0) ≫ b =
      simplicialJoinBifunctor.map (linkRestrict i σ (firstVertex 1) ×ₘ 𝟙 P) ≫ c := by
    dsimp only [b]
    rw [addZero_naturality, boundaryFirstVertexMap_ι]
    conv_lhs => rw [← zeroMap_point]
    change addZero (zeroMap P) = _ ≫ zeroMap _
    conv_rhs => rw [zeroMap, SSet.comp_const]
    apply joinToInterval_ext
    · rw [addZero_inl]
      exact (SSet.comp_const _ _).symm
    · rw [addZero_inr]
      exact (SSet.comp_const _ _).symm
  obtain ⟨G', hprev, hl, _⟩ :=
    exists_linkCellPushoutExtension i (zeroMap P) 0 σ j (addZero (𝟙 I))
      c (zeroCone_isColimit _) hc (by rw [hj]; exact hb)
  refine ⟨G', hprev, hl.trans (SSet.comp_const _ _), ?_⟩
  have hg : j ≫ pushout.inr _ _ ≫ G' = b := by
    rw [← Category.assoc, ← pushout.condition, Category.assoc, hprev, hj]
  apply interval_zeroCategory.eq_of_boundary_eq 1 (by decide)
  rw [← Category.assoc, ← simplicialJoinInr_naturality, Category.assoc]
  change simplicialJoinInr L (∂Δ[1] : SSet.{1}) ≫ j ≫ pushout.inr _ _ ≫ G' =
    (SSet.boundary 1).ι ≫ 𝟙 I
  rw [hg]
  dsimp only [b]
  rw [addZero_inr, Category.comp_id]

end

end HigherToposTheory.PointwiseKanExtension.Examples
