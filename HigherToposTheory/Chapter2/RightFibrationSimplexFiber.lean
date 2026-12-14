module

public import HigherToposTheory.Chapter2.RightMappingGeometricCounit
public import LeanFormalizations.Quasicategories.RightAnodyneCylinderEndpoint

/-!
# The first vertex fiber of a right fibration over a simplex

The actual first-vertex fiber in a simplex restriction is a relative
simplicial deformation retract. The argument adapts the
[pinned shared relative cylinder lift](https://github.com/higher-category-formalization/lean-formalizations/blob/ef41125e018cd5ba13a5779955f73d09c939f747/LeanFormalizations/Quasicategories/PullbackRelativeDeformation.lean)
(Keima Akasaka, Apache-2.0),
using right-anodyne lifting for the terminal endpoint. The actual induced
map on Q-realizations is geometrically a weak equivalence. This gives the
fiber-inclusion step in [HTT pp. 80 and 83](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=101).
-/

public section

open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- The first vertex of the specified simplex as a point of the base. -/
abbrev simplexFirstVertex {B : SSet.{u}} {n : ℕ} (s : Δ[n] ⟶ B) : (Δ[0] : SSet.{u}) ⟶ B :=
  SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ s

/-- Include the actual fiber over the first vertex into the actual restriction
of a map to the specified simplex. -/
@[expose]
def firstSimplexFiberInclusion {X B : SSet.{u}} {n : ℕ} (p : X ⟶ B) (s : Δ[n] ⟶ B) :
    pullback p (simplexFirstVertex s) ⟶ pullback p s :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ SSet.const (stdSimplex.obj₀Equiv.symm 0)) (by
    rw [Category.assoc, pullback.condition])

private theorem firstSimplexFiberInclusion_isPullback {X B : SSet.{u}} {n : ℕ}
    (p : X ⟶ B) (s : Δ[n] ⟶ B) :
    IsPullback (firstSimplexFiberInclusion p s) (pullback.snd p (simplexFirstVertex s))
      (pullback.snd p s) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) := by
  let h : IsPullback (firstSimplexFiberInclusion p s ≫ pullback.fst p s)
      (pullback.snd p (simplexFirstVertex s)) p (simplexFirstVertex s) := by
    simpa only [firstSimplexFiberInclusion, pullback.lift_fst] using
      IsPullback.of_hasPullback p (simplexFirstVertex s)
  exact h.of_right (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback p s)

private theorem rightAnodyneExtensions_terminalCoface :
    rightAnodyneExtensions (stdSimplex.δ.{u} (0 : Fin 2)) := by
  rw [← terminalHornIso_hom_ι]
  exact (rightFibrations.llp).comp_mem _ _ (MorphismProperty.of_isIso _ _)
    (fun _ _ q hq => hq _ (rightHornInclusions.intro 1 (by decide)))

private theorem whiskerLeft_terminalCoface (X : SSet.{u}) :
    X ◁ stdSimplex.δ (0 : Fin 2) = fst X (Δ[0] : SSet.{u}) ≫ SSet.ι₁ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · simp [stdSimplex.δ_zero_eq_const, SSet.comp_const]

/-- The actual first-vertex inclusion is a deformation retract relative to
its fiber. The homotopy projects to the standard cylinder collapse. -/
theorem exists_firstSimplexFiber_deformationRetraction {X B : SSet.{u}} {n : ℕ}
    (p : X ⟶ B) (hp : rightFibrations p) (s : Δ[n] ⟶ B) :
    let A := pullback p (simplexFirstVertex s)
    let E := pullback p s
    let j := firstSimplexFiberInclusion p s
    ∃ (r : E ⟶ A) (K : E ⊗ Δ[1] ⟶ E),
      j ≫ r = 𝟙 _ ∧ SSet.ι₀ ≫ K = r ≫ j ∧ SSet.ι₁ ≫ K = 𝟙 E ∧
      (j ▷ (Δ[1] : SSet.{u})) ≫ K = fst A Δ[1] ≫ j ∧
      K ≫ pullback.snd p s = (pullback.snd p s ▷ (Δ[1] : SSet.{u})) ≫ standardSimplexCylinderCollapse n := by
  intro A E j
  let v : (Δ[0] : SSet.{u}) ⟶ Δ[n] := SSet.const (stdSimplex.obj₀Equiv.symm 0)
  let q := pullback.snd p s
  let a := pullback.snd p (simplexFirstVertex s)
  let H := standardSimplexCylinderCollapse.{u} n
  let d := stdSimplex.δ.{u} (0 : Fin 2)
  have fiberSquare : IsPullback j a q v := firstSimplexFiberInclusion_isPullback p s
  let : Mono v := stdSimplex.isTerminalObj₀.mono_from v
  let : Mono j := fiberSquare.mono_fst_of_mono
  let pp := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) j d
  let last := fst E (Δ[0] : SSet.{u})
  let side := fst A (Δ[1] : SSet.{u}) ≫ j
  have compat : (j ▷ (Δ[0] : SSet.{u})) ≫ last = (A ◁ d) ≫ side := by
    dsimp only [last, d, side]
    rw [← Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst,
      CartesianMonoidalCategory.whiskerRight_fst]
  let boundary := pp.isPushout.desc last side compat
  let over := (q ▷ (Δ[1] : SSet.{u})) ≫ H
  have hv : (v ▷ (Δ[1] : SSet.{u})) ≫ H = fst (Δ[0] : SSet.{u}) Δ[1] ≫ v := by
    have hv' : v ▷ (Δ[1] : SSet.{u}) = snd (Δ[0] : SSet.{u}) Δ[1] ≫
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [v, SSet.comp_const]
      · simp
    rw [hv', Category.assoc, standardSimplexCylinderCollapse_initialEdge]
    simp [v, SSet.comp_const]
  let square : CommSq boundary pp.ι q over := ⟨by
    apply pp.isPushout.hom_ext
    · rw [← Category.assoc, pp.isPushout.inl_desc, ← Category.assoc pp.inl, pp.inl_ι]
      change fst E Δ[0] ≫ q = E ◁ stdSimplex.δ (0 : Fin 2) ≫ (q ▷ Δ[1]) ≫ H
      rw [whiskerLeft_terminalCoface, Category.assoc, SSet.ι₁_comp_assoc,
        (standardSimplexCylinderCollapse_endpoints n).2, Category.comp_id]
    · rw [← Category.assoc, pp.isPushout.inr_desc, ← Category.assoc pp.inr, pp.inr_ι]
      change (fst A Δ[1] ≫ j) ≫ q = (j ▷ Δ[1]) ≫ (q ▷ Δ[1]) ≫ H
      rw [Category.assoc, ← MonoidalCategory.comp_whiskerRight_assoc, fiberSquare.w,
        MonoidalCategory.comp_whiskerRight_assoc, hv, CartesianMonoidalCategory.whiskerRight_fst_assoc]⟩
  have hq : rightFibrations q := rightFibrations.pullback_snd p s hp
  obtain ⟨filling⟩ := ((rightAnodyneExtensions_cartesianPushoutProduct
    rightAnodyneExtensions_terminalCoface pp q hq).sq_hasLift square).exists_lift
  let K := filling.l
  have hproj : K ≫ q = over := filling.fac_right
  have hside : (j ▷ (Δ[1] : SSet.{u})) ≫ K = side := by
    have leg : pp.inr ≫ pp.ι = j ▷ (Δ[1] : SSet.{u}) := pp.inr_ι
    rw [← leg, Category.assoc]
    change pp.inr ≫ pp.ι ≫ filling.l = side
    rw [filling.fac_left, pp.isPushout.inr_desc]
  have hlast : (E ◁ d) ≫ K = last := by
    have leg : pp.inl ≫ pp.ι = E ◁ d := pp.inl_ι
    rw [← leg, Category.assoc]
    change pp.inl ≫ pp.ι ≫ filling.l = last
    rw [filling.fac_left, pp.isPushout.inl_desc]
  have hK₁ : SSet.ι₁ ≫ K = 𝟙 E := by
    rw [show E ◁ d = last ≫ SSet.ι₁ from whiskerLeft_terminalCoface E, Category.assoc] at hlast
    let e := lift (𝟙 E) (stdSimplex.isTerminalObj₀.from E)
    have he : e ≫ last = 𝟙 E := CartesianMonoidalCategory.lift_fst _ _
    simpa only [← Category.assoc, he, Category.id_comp] using congrArg (e ≫ ·) hlast
  let t := stdSimplex.isTerminalObj₀.from E
  have start : (SSet.ι₀ ≫ K) ≫ q = t ≫ v := by
    rw [Category.assoc, hproj]
    dsimp only [over]
    rw [SSet.ι₀_comp_assoc, (standardSimplexCylinderCollapse_endpoints n).1, SSet.comp_const]
    exact (SSet.comp_const _ _).symm
  let r := fiberSquare.lift (SSet.ι₀ ≫ K) t start
  have hr : r ≫ j = SSet.ι₀ ≫ K := fiberSquare.lift_fst _ _ _
  refine ⟨r, K, ?_, hr.symm, hK₁, hside, hproj⟩
  apply fiberSquare.hom_ext
  · rw [Category.assoc, hr, ← SSet.ι₀_comp_assoc, hside]
    dsimp only [side]
    rw [← Category.assoc, SSet.ι₀_fst, Category.id_comp]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The original fiber inclusion has a simplicial homotopy inverse. -/
theorem firstSimplexFiberInclusion_hasSimplicialHomotopyInverse {X B : SSet.{u}} {n : ℕ}
    (p : X ⟶ B) (hp : rightFibrations p) (s : Δ[n] ⟶ B) :
    HasSimplicialHomotopyInverse (firstSimplexFiberInclusion p s) := by
  obtain ⟨r, K, hr, h₀, h₁, _, _⟩ := exists_firstSimplexFiber_deformationRetraction p hp s
  refine ⟨r, ?_, ⟨⟨K, h₀, h₁, ?_⟩⟩⟩
  · rw [hr]
    exact ⟨SSet.RelativeMorphism.Homotopy.refl _⟩
  · apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    rintro ⟨x, _⟩
    exact x.property.elim

/-- The original fiber inclusion is geometrically a weak equivalence. -/
theorem firstSimplexFiberInclusion_geometricWeakEquivalence {X B : SSet.{u}} {n : ℕ}
    (p : X ⟶ B) (hp : rightFibrations p) (s : Δ[n] ⟶ B) :
    simplicialGeometricWeakEquivalences (firstSimplexFiberInclusion p s) :=
  simplicialGeometricWeakEquivalences_of_homotopyInverse
    (firstSimplexFiberInclusion_hasSimplicialHomotopyInverse p hp s)

/-- The Q-realization of the actual first-fiber inclusion is a geometric
weak equivalence by naturality of the maximum projection. -/
theorem rightMappingRealization_map_firstSimplexFiberInclusion_geometricWeakEquivalence
    {X B : SSet.{u}} {n : ℕ} (p : X ⟶ B) (hp : rightFibrations p) (s : Δ[n] ⟶ B) :
    simplicialGeometricWeakEquivalences (rightMappingRealization.map (firstSimplexFiberInclusion p s)) := by
  let f := firstSimplexFiberInclusion p s
  let g := rightMappingRealization.map f
  let a := coherentRightMappingProjection.app (pullback p (simplexFirstVertex s))
  let b := coherentRightMappingProjection.app (pullback p s)
  have w : g ≫ b = a ≫ f := coherentRightMappingProjection.naturality f
  have hf : IsWeakHomotopyEquivalence (toTop.map f).hom :=
    firstSimplexFiberInclusion_geometricWeakEquivalence p hp s
  have ha : IsWeakHomotopyEquivalence (toTop.map a).hom :=
    coherentRightMappingProjection_geometricWeakEquivalence _
  have hb : IsWeakHomotopyEquivalence (toTop.map b).hom :=
    coherentRightMappingProjection_geometricWeakEquivalence _
  apply (hb.comp_left_iff (toTop.map g).hom).mp
  simpa only [← TopCat.hom_comp, ← Functor.map_comp, w] using hf.comp ha

end

end HigherToposTheory
