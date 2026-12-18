module

import HigherToposTheory.Chapter3.MarkedStrongHomotopy

open CategoryTheory Limits CartesianMonoidalCategory MorphismProperty SSet HomotopicalAlgebra
open scoped Simplicial MonoidalCategory SSet.modelCategoryQuillen

namespace HigherToposTheory.MarkedSSet

private abbrev base := (Δ[1] : SSet.{0})
private abbrev interval := coherentIso.{0}

private noncomputable def intervalToPoint : interval ⟶ (Δ[0] : SSet.{0}) :=
  stdSimplex.isTerminalObj₀.from _
private noncomputable def baseToPoint : base ⟶ (Δ[0] : SSet.{0}) :=
  stdSimplex.isTerminalObj₀.from _
private noncomputable abbrev total := pullback intervalToPoint baseToPoint
private noncomputable abbrev proj : total ⟶ base := pullback.snd _ _

private theorem proj_cartesian : IsCartesianFibration proj := by
  have : interval.KanComplex := (isFibrant_iff _).2
    ((SSet.modelCategoryQuillen.fibration_iff _).2
      (antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _
        coherentIso.rlp_terminal_from))
  exact isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _)
    (isCartesianFibration_toPoint interval)

private abbrev domain : MarkedSSetOver base := MarkedSSetOver.mk (flat.obj base) (𝟙 _)
private noncomputable abbrev target : MarkedSSetOver base :=
  MarkedSSetOver.mk (natural proj proj_cartesian) proj

private noncomputable def sectionAt (c : (Δ[0] : SSet.{0}) ⟶ interval) : domain ⟶ target :=
  Over.homMk ((flatHomEquiv base _).symm
    (pullback.lift (baseToPoint ≫ c) (𝟙 base) (stdSimplex.isTerminalObj₀.hom_ext _ _))) (hom_ext (by
      change pullback.lift _ _ _ ≫ pullback.snd _ _ = 𝟙 base
      exact pullback.lift_snd _ _ _))

private noncomputable def underlyingFamily : interval ⊗ base ⟶ total :=
  pullback.lift (fst interval base) (snd interval base) (stdSimplex.isTerminalObj₀.hom_ext _ _)

private noncomputable def familyMap : flat.obj interval ⊗ domain.left ⟶ target.left where
  hom := underlyingFamily
  map_mem := flat_tensor_comp_mem _

private noncomputable def family :
    interval ⟶ (flatMapOver domain target : SSet.{0}) :=
  (flatMapOverEquiv interval domain target).symm ⟨familyMap, hom_ext (by
    change underlyingFamily ≫ proj = snd interval base ≫ 𝟙 base
    rw [underlyingFamily, pullback.lift_snd, Category.comp_id])⟩

private theorem vertex_sectionAt (c : (Δ[0] : SSet.{0}) ⟶ interval) :
    flatMapOverVertexEquiv domain target (sectionAt c) = c ≫ family := by
  apply (flatMapOverEquiv (Δ[0] : SSet.{0}) domain target).injective
  apply Subtype.ext
  rw [flatMapOverEquiv_vertex, flatMapOverEquiv_comp_parameter, family, Equiv.apply_symm_apply]
  apply hom_ext
  apply pullback.hom_ext
  · change (snd _ _ ≫ pullback.lift (baseToPoint ≫ c) (𝟙 base) _) ≫ pullback.fst _ _ =
      ((c ▷ base) ≫ underlyingFamily) ≫ pullback.fst _ _
    rw [Category.assoc, pullback.lift_fst, Category.assoc, underlyingFamily, pullback.lift_fst,
      whiskerRight_fst, ← Category.assoc]
    exact congrArg (· ≫ c) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  · change (snd _ _ ≫ pullback.lift (baseToPoint ≫ c) (𝟙 base) _) ≫ pullback.snd _ _ =
      ((c ▷ base) ≫ underlyingFamily) ≫ pullback.snd _ _
    rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.assoc, underlyingFamily, pullback.lift_snd,
      whiskerRight_snd]

private abbrev endpoint₀ : (Δ[0] : SSet.{0}) ⟶ interval := SSet.const coherentIso.x₀
private abbrev endpoint₁ : (Δ[0] : SSet.{0}) ⟶ interval := SSet.const coherentIso.x₁

-- The two constant sections are distinct maps over an interval. Their strong
-- homotopy is represented by the family in the literal mapping object.
example : sectionAt endpoint₀ ≠ sectionAt endpoint₁ ∧
    StronglyHomotopic (sectionAt endpoint₀) (sectionAt endpoint₁) ∧
    Nonempty (HomotopyCategory.mk (SSet.yonedaEquiv
      (flatMapOverVertexEquiv domain target (sectionAt endpoint₀))) ≅
      HomotopyCategory.mk (SSet.yonedaEquiv
        (flatMapOverVertexEquiv domain target (sectionAt endpoint₁)))) := by
  have : (flatMapOver domain target : SSet.{0}).Quasicategory :=
    quasicategory_flatMapOver_natural domain proj_cartesian
  have h := (stronglyHomotopic_iff_coherentIso (sectionAt endpoint₀) (sectionAt endpoint₁)).2
    ⟨family, (vertex_sectionAt _).symm, (vertex_sectionAt _).symm⟩
  refine ⟨?_, h, (stronglyHomotopic_iff_isomorphic_vertices _ _).1 h⟩
  intro he
  have h : baseToPoint ≫ endpoint₀ = baseToPoint ≫ endpoint₁ := by
    have h' := congrArg (fun f : domain ⟶ target ↦ f.left.hom ≫ pullback.fst _ _) he
    change
      pullback.lift (baseToPoint ≫ endpoint₀) (𝟙 base) _ ≫ pullback.fst _ _ =
        pullback.lift (baseToPoint ≫ endpoint₁) (𝟙 base) _ ≫ pullback.fst _ _ at h'
    simpa only [pullback.lift_fst] using h'
  have hc : endpoint₀ = endpoint₁ := by
    have hm : (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{0}) ⟶ base) ≫ baseToPoint = 𝟙 _ :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    simpa only [← Category.assoc, hm, Category.id_comp] using
      congrArg (fun f ↦ stdSimplex.δ (0 : Fin 2) ≫ f) h
  have hv : coherentIso.x₀ = coherentIso.x₁ := by
    simpa only [endpoint₀, endpoint₁, SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv hc
  exact Bool.false_ne_true (congrArg
    (fun v : interval _⦋0⦌ ↦ WalkingIso.equivBool (v.obj 0)) hv)

end HigherToposTheory.MarkedSSet
