module

public import HigherToposTheory.Chapter1.RealizedKanComparison
public import LeanFormalizations.Quasicategories.KanPushoutGluing
import LeanFormalizations.Quasicategories.KanPullbackCospans
import all LeanFormalizations.Quasicategories.SectionSpaceRestriction
import all LeanFormalizations.Quasicategories.KanHomotopyInverse
import all LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
import all HigherToposTheory.Chapter1.RealizedKanComparison

/-!
# Transport relative maps into Kan complexes

A comparison of simplicial pairs consists of a square between two
monomorphisms. When both maps of the pair are inverted by Kan replacement,
precomposition induces a simplicial homotopy equivalence on the strict
fibers of restriction into a Kan complex. A homotopy in the fiber yields
a cylinder fixed on the prescribed subobject.

This supplies the relative transport needed to compare simplicial
representatives in the forward proof of HTT Proposition 2.3.4.18
(April 2017 edition, printed pp. 112–113).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed HomotopicalAlgebra SSet Simplicial
open CartesianMonoidalCategory (fst snd lift lift_fst)
open LeanFormalizations.Quasicategories
open scoped Topology unitInterval SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

private theorem diagramPoint_injective {A K : SSet.{u}} :
    Function.Injective (functionSpaceDiagramPoint (B := A) (Y := K)) :=
  SSet.yonedaEquiv.symm.injective.comp (functionSpaceVertexEquiv A K).injective

/-- A map on the smaller pair with a prescribed boundary is homotopic, fixing
that boundary, to the restriction of a map on the other pair. The boundary
map on the other pair is retained literally. -/
theorem exists_homotopy_relative_of_kanClass_pair
    {A' C' A C K : SSet.{u}} [K.KanComplex]
    (i' : A' ⟶ C') [Mono i'] (i : A ⟶ C) [Mono i]
    (s : A' ⟶ A) (t : C' ⟶ C) (w : i' ≫ t = s ≫ i)
    (hs : IsIso (toKanHomotopyCategory.map s)) (ht : IsIso (toKanHomotopyCategory.map t))
    (b : A ⟶ K) (a : C' ⟶ K) (ha : i' ≫ a = s ≫ b) :
    ∃ f : C ⟶ K, i ≫ f = b ∧
      ∃ H : SSet.Homotopy (t ≫ f) a,
        (i' ▷ (Δ[1] : SSet.{u})) ≫ H.h = fst A' Δ[1] ≫ s ≫ b := by
  let P := (Δ[0] : SSet.{u})
  let p := (pre i).app K
  let p' := (pre i').app K
  let b₀ := functionSpaceDiagramPoint b
  let b₀' := functionSpaceDiagramPoint (s ≫ b)
  let F := pullback p b₀
  let F' := pullback p' b₀'
  let st := (pre s).app K
  let tt := (pre t).app K
  have hcomp : tt ≫ p' = p ≫ st := by
    simpa only [tt, p', p, st, pre_map, NatTrans.comp_app] using
      (congrArg (fun g ↦ (pre g).app K) w)
  have hpoint : 𝟙 P ≫ b₀' = b₀ ≫ st := by
    rw [Category.id_comp]
    exact (functionSpaceDiagramPoint_pre s b).symm
  let ψ : F ⟶ F' := pullback.map p b₀ p' b₀' tt (𝟙 P) st hcomp.symm hpoint.symm
  have : P.KanComplex := kanComplex_standardPoint
  have hId : HasSimplicialHomotopyInverse (𝟙 P) := by
    rw [HasSimplicialHomotopyInverse]
    exact ⟨𝟙 P, ⟨simplicialHomotopyOfCylinder (fst P Δ[1]) (by simp) (by simp)⟩,
      ⟨simplicialHomotopyOfCylinder (fst P Δ[1]) (by simp) (by simp)⟩⟩
  have hψ : HasSimplicialHomotopyInverse ψ :=
    hasSimplicialHomotopyInverse_pullbackMap_of_kanCospans (𝟙 P) tt st hpoint hcomp hId
      ((isIso_toKanHomotopyCategory_map_iff_pre t).mp ht K)
      ((isIso_toKanHomotopyCategory_map_iff_pre s).mp hs K)
  obtain ⟨r, _, ⟨L⟩⟩ := hψ
  let a₀ : P ⟶ F' := pullback.lift (functionSpaceDiagramPoint a) (𝟙 P)
    (by rw [functionSpaceDiagramPoint_pre, ha, Category.id_comp])
  let f₀ := a₀ ≫ r ≫ pullback.fst p b₀
  let f := (functionSpaceVertexEquiv C K).symm (SSet.yonedaEquiv f₀)
  have hf₀ : functionSpaceDiagramPoint f = f₀ := by
    simp [functionSpaceDiagramPoint, f]
  have hfb : i ≫ f = b := by
    apply diagramPoint_injective
    rw [← functionSpaceDiagramPoint_pre, hf₀]
    change (a₀ ≫ r ≫ pullback.fst p b₀) ≫ p = b₀
    rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc,
      ← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext
        ((a₀ ≫ r) ≫ pullback.snd p b₀) (𝟙 P), Category.id_comp]
  let z : (Δ[1] : SSet.{u}) ⟶ P := stdSimplex.isTerminalObj₀.from _
  let l := lift (z ≫ a₀) (𝟙 (Δ[1] : SSet.{u}))
  let e := l ≫ L.h
  let g := e ≫ pullback.fst p' b₀'
  have hleft : stdSimplex.δ (1 : Fin 2) ≫ l = a₀ ≫ SSet.ι₀ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [l, Category.assoc, lift_fst, SSet.ι₀_fst, Category.comp_id]
      rw [← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext
        (stdSimplex.δ (1 : Fin 2) ≫ z) (𝟙 P), Category.id_comp]
    · simp [l, stdSimplex.δ_one_eq_const]
  have hright : stdSimplex.δ (0 : Fin 2) ≫ l = a₀ ≫ SSet.ι₁ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [l, Category.assoc, lift_fst, SSet.ι₁_fst, Category.comp_id]
      rw [← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext
        (stdSimplex.δ (0 : Fin 2) ≫ z) (𝟙 P), Category.id_comp]
    · simp [l, stdSimplex.δ_zero_eq_const]
  have he₀ : stdSimplex.δ (1 : Fin 2) ≫ e = a₀ ≫ r ≫ ψ := by
    change stdSimplex.δ (1 : Fin 2) ≫ (l ≫ L.h) = _
    rw [← Category.assoc, hleft, Category.assoc, L.h₀]
  have he₁ : stdSimplex.δ (0 : Fin 2) ≫ e = a₀ := by
    change stdSimplex.δ (0 : Fin 2) ≫ (l ≫ L.h) = _
    rw [← Category.assoc, hright, Category.assoc, L.h₁, Category.comp_id]
  have hg₀ : stdSimplex.δ (1 : Fin 2) ≫ g = functionSpaceDiagramPoint (t ≫ f) := by
    have hψ₁ : ψ ≫ pullback.fst p' b₀' = pullback.fst p b₀ ≫ tt := pullback.lift_fst _ _ _
    change stdSimplex.δ (1 : Fin 2) ≫ e ≫ pullback.fst p' b₀' = _
    rw [← Category.assoc, he₀, Category.assoc, Category.assoc, hψ₁]
    simpa only [f₀, Category.assoc] using
      ((congrArg (· ≫ tt) hf₀).symm.trans (functionSpaceDiagramPoint_pre t f))
  have hg₁ : stdSimplex.δ (0 : Fin 2) ≫ g = functionSpaceDiagramPoint a := by
    change stdSimplex.δ (0 : Fin 2) ≫ e ≫ pullback.fst p' b₀' = _
    rw [← Category.assoc, he₁, pullback.lift_fst]
  have : Epi (fst C' P) := epi_of_epi_fac
    (lift_fst (𝟙 C') (stdSimplex.isTerminalObj₀.from C'))
  have end₀ : SSet.ι₀ ≫ uncurry g = t ≫ f := by
    have eq := congrArg uncurry hg₀
    rw [uncurry_natural_left, whiskerLeft_δ_source, Category.assoc, uncurry_point] at eq
    exact (cancel_epi (fst C' P)).1 eq
  have end₁ : SSet.ι₁ ≫ uncurry g = a := by
    have eq := congrArg uncurry hg₁
    rw [uncurry_natural_left, whiskerLeft_δ_target, Category.assoc, uncurry_point] at eq
    exact (cancel_epi (fst C' P)).1 eq
  refine ⟨f, hfb, homotopyOfCylinder (uncurry g) end₀ end₁, ?_⟩
  change (i' ▷ (Δ[1] : SSet.{u})) ≫ uncurry g = fst A' Δ[1] ≫ s ≫ b
  rw [← uncurry_pre_app]
  have hgB : g ≫ p' = z ≫ b₀' := by
    change (e ≫ pullback.fst p' b₀') ≫ p' = _
    rw [Category.assoc, pullback.condition, ← Category.assoc,
      stdSimplex.isTerminalObj₀.hom_ext (e ≫ pullback.snd p' b₀') z]
  rw [hgB]
  have hz : z = SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [hz]
  exact uncurry_functionSpaceDiagramPoint (s ≫ b) _

/-- Realizing a simplicial homotopy which is fixed on the image of `i`
gives a continuous homotopy fixed on the image of the realized map. -/
noncomputable def realizeHomotopyRelative {A C K : SSet.{u}} (i : A ⟶ C)
    {f g : C ⟶ K} (H : SSet.Homotopy f g)
    (h : (i ▷ (Δ[1] : SSet.{u})) ≫ H.h = fst A Δ[1] ≫ i ≫ f) :
    ContinuousMap.HomotopyRel (toTop.map f).hom (toTop.map g).hom (Set.range (toTop.map i)) where
  toHomotopy := realizeHomotopy H
  prop' := by
    rintro time _ ⟨y, rfl⟩
    let x := (RealizedPrism.homeo A).symm (time, y)
    have hx : (RealizedPrism.homeo C).symm (time, toTop.map i y) =
        toTop.map ((Δ[1] : SSet.{u}) ◁ i) x := by
      apply (RealizedPrism.homeo C).injective
      rw [Homeomorph.apply_symm_apply, ← id_tensorHom, RealizedPrism.homeo_naturality]
      dsimp only [x]
      rw [Homeomorph.apply_symm_apply]
    have hmap : ((Δ[1] : SSet.{u}) ◁ i) ≫ ((β_ C Δ[1]).inv ≫ H.h) =
        snd Δ[1] A ≫ i ≫ f := by
      rw [← Category.assoc, BraidedCategory.braiding_inv_naturality_right, Category.assoc, h,
        ← Category.assoc, CartesianMonoidalCategory.braiding_inv_fst]
    change toTop.map ((β_ C Δ[1]).inv ≫ H.h)
      ((RealizedPrism.homeo C).symm (time, toTop.map i y)) =
        toTop.map f (toTop.map i y)
    rw [hx, ← toTop.map_comp_apply, hmap, toTop.map_comp_apply, ← RealizedPrism.homeo_snd]
    dsimp only [x]
    rw [Homeomorph.apply_symm_apply, toTop.map_comp_apply]

/-- The extension across an inverted comparison of pairs has the same
realized homotopy class relative to the entire realized boundary. -/
theorem exists_realizedHomotopyRel_of_kanClass_pair
    {A' C' A C K : SSet.{u}} [K.KanComplex]
    (i' : A' ⟶ C') [Mono i'] (i : A ⟶ C) [Mono i]
    (s : A' ⟶ A) (t : C' ⟶ C) (w : i' ≫ t = s ≫ i)
    (hs : IsIso (toKanHomotopyCategory.map s)) (ht : IsIso (toKanHomotopyCategory.map t))
    (b : A ⟶ K) (a : C' ⟶ K) (ha : i' ≫ a = s ≫ b) :
    ∃ f : C ⟶ K, i ≫ f = b ∧
      ContinuousMap.HomotopicRel (toTop.map (t ≫ f)).hom (toTop.map a).hom
        (Set.range (toTop.map i')) := by
  obtain ⟨f, hf, H, hH⟩ := exists_homotopy_relative_of_kanClass_pair i' i s t w hs ht b a ha
  refine ⟨f, hf, ⟨realizeHomotopyRelative i' H ?_⟩⟩
  rw [hH, ← Category.assoc i' t f, w, Category.assoc s i f, hf]

end HigherToposTheory
