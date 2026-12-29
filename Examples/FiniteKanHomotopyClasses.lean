module

import HigherToposTheory.Chapter5.SmallKanColimitSubdiagrams
import HigherToposTheory.Chapter1.RealizedKanComparison
import LeanFormalizations.CompleteSegalSpaces.DiscreteFibrations
import Mathlib.CategoryTheory.Limits.Shapes.Preorder.Fin

/-! Forgetting a Boolean label identifies different homotopy classes at a later Kan stage
and forces the small-subdiagram construction to advance beyond the initial stage. -/

open CategoryTheory Limits MonoidalCategory Opposite SSet LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.Examples.FiniteKanHomotopyClasses

noncomputable section

private abbrev labels := (SimplicialObject.const (Type 0)).obj Bool
private abbrev point := (SimplicialObject.const (Type 0)).obj PUnit

private def forgetLabels : labels ⟶ point := SSet.const PUnit.unit

private def stages : Fin 2 ⥤ SSet.{0} := ComposableArrows.mk₁ forgetLabels

private def lastStage : Cocone stages := coconeOfDiagramTerminal (Fin.isTerminalLast 1) stages

private theorem lastStage_ι_zero : lastStage.ι.app (0 : Fin 2) = forgetLabels := by
  change stages.map ((Fin.isTerminalLast 1).from (0 : Fin 2)) = _
  rw [show (Fin.isTerminalLast 1).from (0 : Fin 2) = homOfLE (by decide : (0 : Fin 2) ≤ 1)
    from Subsingleton.elim _ _]
  rfl

private def label (b : Bool) : (Δ[1] : SSet.{0}) ⟶ labels := SSet.const b

private theorem distinctClasses :
    simplicialMapClass (label false) ≠ simplicialMapClass (label true) := by
  let hT : IsTerminal point := Functor.isTerminalConst _ Types.isTerminalPUnit
  let : SSet.KanComplex labels :=
    (HomotopicalAlgebra.isFibrant_iff_of_isTerminal forgetLabels hT).2
      (SSet.fibration_of_const _)
  intro h
  obtain ⟨H⟩ := (simplicialMapClass_eq_iff_homotopy _ _).1 h
  let e : (Δ[1] : SSet.{0}) ⟶ (Δ[1] : SSet.{0}) ⊗ Δ[1] :=
    CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _)
  have hconst := stdSimplex.hom_to_const_eq (e ≫ H.h)
  have endpoint₀ : stdSimplex.δ (1 : Fin 2) ≫ e =
      (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{0}) ⟶ Δ[1]) ≫ ι₀ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, e, CartesianMonoidalCategory.lift_fst, ι₀_fst,
        Category.comp_id, SSet.comp_const]
    · simp only [Category.assoc, e, CartesianMonoidalCategory.lift_snd, ι₀_snd,
        Category.comp_id, SSet.comp_const, stdSimplex.δ_one_eq_const]
  have endpoint₁ : stdSimplex.δ (0 : Fin 2) ≫ e =
      (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{0}) ⟶ Δ[1]) ≫ ι₁ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, e, CartesianMonoidalCategory.lift_fst, ι₁_fst,
        Category.comp_id, SSet.comp_const]
    · simp only [Category.assoc, e, CartesianMonoidalCategory.lift_snd, ι₁_snd,
        Category.comp_id, SSet.comp_const, stdSimplex.δ_zero_eq_const]
  have hsame : stdSimplex.δ (1 : Fin 2) ≫ e ≫ H.h =
      stdSimplex.δ (0 : Fin 2) ≫ e ≫ H.h := by
    rw [hconst, SSet.comp_const, SSet.comp_const]
  rw [← Category.assoc, ← Category.assoc, endpoint₀, endpoint₁,
    Category.assoc, Category.assoc, H.h₀, H.h₁] at hsame
  have hb := congrArg (fun f : (Δ[0] : SSet.{0}) ⟶ labels ↦ SSet.yonedaEquiv f) hsame
  exact Bool.false_ne_true hb

-- The canonical comparison sends both distinct stage-zero classes to one class.
example :
    let K : SSet.{0} := Δ[1]
    let t := colimitOfDiagramTerminal (Fin.isTerminalLast 1) stages
    let comparison := IsColimit.coconePointUniqueUpToIso
      (colimit.isColimit (stages ⋙ simplicialMapClasses K))
      (isColimit_finiteSimplicialMapClasses K (c := lastStage) t)
    simplicialMapClass (label false) ≠ simplicialMapClass (label true) ∧
      comparison.hom (colimit.ι (stages ⋙ simplicialMapClasses K) 0
        (simplicialMapClass (label false))) =
      comparison.hom (colimit.ι (stages ⋙ simplicialMapClasses K) 0
        (simplicialMapClass (label true))) := by
  dsimp only
  refine ⟨distinctClasses, ?_⟩
  have leg := finiteSimplicialMapClasses_colimitIso_ι (Δ[1] : SSet.{0})
    (c := lastStage) (colimitOfDiagramTerminal (Fin.isTerminalLast 1) stages) (0 : Fin 2)
  let comparison := IsColimit.coconePointUniqueUpToIso
    (colimit.isColimit (stages ⋙ simplicialMapClasses Δ[1]))
    (isColimit_finiteSimplicialMapClasses Δ[1] (c := lastStage)
      (colimitOfDiagramTerminal (Fin.isTerminalLast 1) stages))
  have legAt (a : (simplicialMapClasses (Δ[1] : SSet.{0})).obj labels) :
      comparison.hom (colimit.ι (stages ⋙ simplicialMapClasses Δ[1]) 0 a) =
        (simplicialMapClasses Δ[1]).map forgetLabels a := by
    rw [← lastStage_ι_zero]
    exact ConcreteCategory.congr_hom leg a
  change comparison.hom (colimit.ι (stages ⋙ simplicialMapClasses Δ[1]) 0 (simplicialMapClass (label false))) =
    comparison.hom (colimit.ι (stages ⋙ simplicialMapClasses Δ[1]) 0 (simplicialMapClass (label true)))
  have hlabels : (simplicialMapClasses Δ[1]).map forgetLabels
      (simplicialMapClass (label false)) = (simplicialMapClasses Δ[1]).map forgetLabels
      (simplicialMapClass (label true)) := by
    rw [simplicialMapClasses_map_class, simplicialMapClasses_map_class]
    rfl
  exact (legAt (simplicialMapClass (label false))).trans
    (hlabels.trans (legAt (simplicialMapClass (label true))).symm)

private theorem discreteKan (T : Type) : SSet.KanComplex ((SimplicialObject.const (Type 0)).obj T) := by
  let hT : IsTerminal point := Functor.isTerminalConst _ Types.isTerminalPUnit
  exact (HomotopicalAlgebra.isFibrant_iff_of_isTerminal (hT.from _) hT).2
    (SSet.fibration_of_const _)

private theorem discreteFinite (T : Type) [Finite T] :
    SSet.Finite ((SimplicialObject.const (Type 0)).obj T) := by
  let X : SSet.{0} := (SimplicialObject.const (Type 0)).obj T
  let : SSet.HasDimensionLT X 1 := ⟨fun n hn ↦ by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hn)
    apply Set.eq_univ_of_forall
    intro x
    exact SSet.σ_mem_degenerate X (0 : Fin (n + 1)) x⟩
  apply SSet.finite_of_hasDimensionLT X 1
  intro n _
  let : Finite (X _⦋n⦌) := ‹Finite T›
  infer_instance

private theorem stagesKan (j : Fin 2) : SSet.KanComplex (stages.obj j) := by
  fin_cases j
  · exact discreteKan Bool
  · exact discreteKan PUnit

private theorem stagesFinite (j : Fin 2) : SSet.Finite (stages.obj j) := by
  fin_cases j
  · exact discreteFinite Bool
  · exact discreteFinite PUnit

private abbrev κ : Cardinal.{1} := Cardinal.aleph 1
private abbrev τ : Cardinal.{1} := Cardinal.aleph (1 + 1)

local instance : Fact κ.IsRegular := ⟨Cardinal.isRegular_aleph_one⟩
local instance : Fact τ.IsRegular := ⟨Cardinal.isRegular_aleph_add_one 1⟩
private theorem stagesCardinalFiltered : IsCardinalFiltered (Fin 2) τ := by
  let : HasTerminal (Fin 2) := (Fin.isTerminalLast 1).hasTerminal
  exact isCardinalFiltered_of_hasTerminal _ _

private theorem stagesModels (j : Fin 2) :
    ∃ M : SSet.{0}, M.KanComplex ∧ IsKappaSmall M κ ∧
      ∃ a : M ⟶ stages.obj j, HasSimplicialHomotopyInverse a := by
  let : (stages.obj j).Finite := stagesFinite j
  exact ⟨stages.obj j, stagesKan j,
    hasCardinalLT_of_finite _ _ Cardinal.aleph0_lt_aleph_one.le, 𝟙 _,
    hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
      (MorphismProperty.rlp_of_isIso _ _)⟩

/-- Starting at the Boolean stage, an enlargement whose colimit is a
homotopy equivalence must reach the stage that forgets the labels. -/
example : ∃ U : Set (Fin 2), (0 : Fin 2) ∈ U ∧ (1 : Fin 2) ∈ U ∧
    HasSimplicialHomotopyInverse (simplicialSubposetColimitComparison lastStage U) := by
  have hκτ : κ < τ := Cardinal.aleph_lt_aleph.mpr (by norm_num)
  let : IsCardinalFiltered (Fin 2) τ := stagesCardinalFiltered
  obtain ⟨U, hU, _, _, hInv⟩ := exists_smallFilteredSubposet_kanColimit (I := Fin 2) (c := lastStage)
    Cardinal.aleph0_lt_aleph_one hκτ (colimitOfDiagramTerminal (Fin.isTerminalLast 1) stages)
    stagesKan stagesModels ({0} : Set (Fin 2))
    (hasCardinalLT_of_finite _ _ (Cardinal.aleph0_lt_aleph_one.trans hκτ).le)
  have h₀ : (0 : Fin 2) ∈ U := hU (Set.mem_singleton _)
  refine ⟨U, h₀, ?_, hInv⟩
  by_contra h₁
  let D : U ⥤ SSet.{0} := U.mono_coe.functor ⋙ stages
  let j₀ : U := ⟨0, h₀⟩
  have eqZero (j : U) : j = j₀ := by
    obtain ⟨j, hj⟩ := j
    fin_cases j
    · rfl
    · exact (h₁ hj).elim
  let hT : IsTerminal j₀ := IsTerminal.ofUniqueHom
    (fun j ↦ homOfLE (by rw [eqZero j])) (fun _ _ ↦ Subsingleton.elim _ _)
  let e := (colimitOfDiagramTerminal hT D).coconePointUniqueUpToIso (colimit.isColimit D)
  have he : e.hom = colimit.ι D j₀ := by
    have h := IsColimit.comp_coconePointUniqueUpToIso_hom
      (colimitOfDiagramTerminal hT D) (colimit.isColimit D) j₀
    change D.map (hT.from j₀) ≫ e.hom = _ at h
    rw [Subsingleton.elim (hT.from j₀) (𝟙 j₀)] at h
    have hm : D.map (𝟙 j₀) = 𝟙 (D.obj j₀) := D.map_id _
    rwa [hm, Category.id_comp] at h
  let p := simplicialSubposetColimitComparison lastStage U
  have hInj : Function.Injective (mapπ₀ (colimit.ι D j₀ ≫ p)) := by
    rw [← he]
    have hp : Function.Bijective (mapπ₀ p) :=
      (isIso_iff_bijective (π₀Functor.map p)).mp
        (simplicialGeometricWeakEquivalences_invertedBy_components p
          (simplicialGeometricWeakEquivalences_of_homotopyInverse hInv))
    have hcomp : mapπ₀ (e.hom ≫ p) = mapπ₀ p ∘ (π₀Functor.mapIso e).toEquiv :=
      funext (mapπ₀_comp_apply e.hom p)
    rw [hcomp]
    exact hp.injective.comp (π₀Functor.mapIso e).toEquiv.injective
  have hForget : colimit.ι D j₀ ≫ p = forgetLabels :=
    (colimit.ι_desc _ _).trans lastStage_ι_zero
  rw [hForget] at hInj
  have hd : mapπ₀ forgetLabels (π₀.mk false) = mapπ₀ forgetLabels (π₀.mk true) := rfl
  let decode : π₀ labels → Bool := π₀.lift id fun x y e ↦
    e.src_eq.symm.trans e.tgt_eq
  exact Bool.false_ne_true (congrArg decode (hInj hd))

end

end HigherToposTheory.Examples.FiniteKanHomotopyClasses
