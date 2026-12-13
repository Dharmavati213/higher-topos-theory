module

public import HigherToposTheory.Chapter1.LabeledSimplicialResolution
public import HigherToposTheory.Chapter1.RealizedPrism
public import Mathlib.Topology.Homotopy.Contractible
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# The mapping cylinder of the labeled resolution

The upper endpoint of the simplicial prism is attached along the natural
counit. Its realization deforms to the top copy of the original realization.
This is used in the relative lifting argument behind
[HTT Remark 1.2.10.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=61).

The finite-simplex continuity argument follows the coordinate calculation in
Joël Riou's Apache-2.0 Mathlib proof of
`Convexity.StdSimplex.continuous_convexCombPair`
([Mathlib fc4f59e](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/ConvexSpace/PathConnectedSpaceStdSimplex.lean)).
Here the coefficient and initial simplex vary jointly, and continuity is
proved by the public coordinate evaluations.
-/

public section

open CategoryTheory Limits Opposite SSet MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial unitInterval

universe u v w

namespace HigherToposTheory.LabeledSimplicialResolution

noncomputable section

/-- The simplicial prism on the labeled resolution. -/
abbrev resolutionPrism : SSet.{u} ⥤ SSet.{u} :=
  functor ⋙ tensorLeft (Δ[1] : SSet.{u})

/-- Insertion of an endpoint on every labeled resolution. -/
def resolutionPrismFace (right : Bool) : functor.{u} ⟶ resolutionPrism.{u} where
  app K := RealizedPrism.face (functor.obj K) right
  naturality _ _ a := (RealizedPrism.face_naturality right (functor.map a)).symm

private def prismProjection : resolutionPrism.{u} ⟶ functor.{u} where
  app K := snd (Δ[1] : SSet.{u}) (functor.obj K)
  naturality _ _ a := (whiskerLeft_snd _ (functor.map a)).symm

/-- The simplicial mapping cylinder of the natural counit, attaching the time-one face. -/
def mappingCylinder : SSet.{u} ⥤ SSet.{u} :=
  pushout (resolutionPrismFace.{u} true) counit

/-- The prism leg of the mapping cylinder. -/
def mappingCylinderPrism : resolutionPrism.{u} ⟶ mappingCylinder.{u} :=
  pushout.inl _ _

/-- The top copy of the original simplicial set in the cylinder. -/
def mappingCylinderTop : 𝟭 SSet.{u} ⟶ mappingCylinder.{u} :=
  pushout.inr _ _

/-- The actual pushout square of the mapping cylinder on each simplicial set. -/
theorem mappingCylinder_isPushout (K : SSet.{u}) :
    IsPushout (RealizedPrism.face (functor.obj K) true) (counit.app K)
      (mappingCylinderPrism.app K) (mappingCylinderTop.app K) :=
  Functor.map_isPushout ((evaluation SSet.{u} SSet.{u}).obj K)
    (IsPushout.of_hasPushout (resolutionPrismFace.{u} true) counit.{u})

/-- The bottom copy of the resolution at time zero in the cylinder. -/
def mappingCylinderBottom : functor.{u} ⟶ mappingCylinder.{u} :=
  resolutionPrismFace false ≫ mappingCylinderPrism

@[simp]
theorem mappingCylinderBottom_app (K : SSet.{u}) :
    mappingCylinderBottom.app K =
      RealizedPrism.face (functor.obj K) false ≫ mappingCylinderPrism.app K := by
  rfl

/-- The retraction of the simplicial mapping cylinder to the original set. -/
def mappingCylinderProjection : mappingCylinder.{u} ⟶ 𝟭 SSet.{u} :=
  pushout.desc (prismProjection ≫ counit) (𝟙 _) (by
    apply NatTrans.ext
    funext K
    change RealizedPrism.face (functor.obj K) true ≫
      (snd (Δ[1] : SSet.{u}) (functor.obj K) ≫ counit.app K) = counit.app K ≫ 𝟙 K
    simp)

@[reassoc (attr := simp)]
theorem mappingCylinderPrism_projection (K : SSet.{u}) :
    mappingCylinderPrism.app K ≫ mappingCylinderProjection.app K =
      snd (Δ[1] : SSet.{u}) (functor.obj K) ≫ counit.app K := by
  exact NatTrans.congr_app (pushout.inl_desc _ _ _) K

@[reassoc (attr := simp)]
theorem mappingCylinderTop_projection (K : SSet.{u}) :
    mappingCylinderTop.app K ≫ mappingCylinderProjection.app K = 𝟙 K := by
  exact NatTrans.congr_app (pushout.inr_desc _ _ _) K

@[reassoc (attr := simp)]
theorem mappingCylinderBottom_projection (K : SSet.{u}) :
    mappingCylinderBottom.app K ≫ mappingCylinderProjection.app K = counit.app K := by
  change (RealizedPrism.face (functor.obj K) false ≫ mappingCylinderPrism.app K) ≫
    mappingCylinderProjection.app K = _
  simp [Category.assoc]

instance : PreservesColimitsOfSize.{w,v} mappingCylinder.{u} := by
  let F := span (resolutionPrismFace.{u} true) counit
  let : PreservesColimitsOfSize.{w,v} F.flip :=
    preservesColimits_of_evaluation _ fun j => by
      obtain (⟨⟩ | ⟨⟨⟩⟩) := j
      · exact inferInstanceAs (PreservesColimitsOfSize.{w,v} functor.{u})
      · exact inferInstanceAs (PreservesColimitsOfSize.{w,v} resolutionPrism.{u})
      · exact inferInstanceAs (PreservesColimitsOfSize.{w,v} (𝟭 SSet.{u}))
  exact preservesColimits_of_natIso (colimitIsoFlipCompColim F).symm

section Realization

variable (K : SSet.{u})

local notation "E" => functor.obj K
local notation "Cyl" => mappingCylinder.obj K

private def prismSweep : C(|(Δ[1] : SSet.{u}) ⊗ E| × I, |Cyl|) := by
  let e := RealizedPrism.homeo E
  let includePrism : C(|(Δ[1] : SSet.{u}) ⊗ E|, |Cyl|) :=
    (toTop.map (mappingCylinderPrism.app K)).hom
  exact (includePrism.comp e.symm).comp
    ⟨fun z => (max (e z.1).1 z.2, (e z.1).2), by fun_prop⟩

private def topSweep : C(|K|, C(I, |Cyl|)) :=
  ((toTop.map (mappingCylinderTop.app K)).hom.comp
    (ContinuousMap.fst : C(|K| × I, |K|))).curry

private theorem prismHomeo_symm_upper (a : |E|) :
    (RealizedPrism.homeo E).symm (1, a) = toTop.map (RealizedPrism.face E true) a :=
  (RealizedPrism.homeo E).injective (by rw [Homeomorph.apply_symm_apply, RealizedPrism.homeo_face]; rfl)

private theorem sweep_compatible :
    toTop.map (RealizedPrism.face E true) ≫ TopCat.ofHom (prismSweep K).curry =
      toTop.map (counit.app K) ≫ TopCat.ofHom (topSweep K) := by
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro a
  apply ContinuousMap.ext
  intro t
  change (toTop.map (mappingCylinderPrism.app K)) ((RealizedPrism.homeo E).symm
    (max (RealizedPrism.homeo E (toTop.map (RealizedPrism.face E true) a)).1 t,
      (RealizedPrism.homeo E (toTop.map (RealizedPrism.face E true) a)).2)) =
    (toTop.map (mappingCylinderTop.app K)) (toTop.map (counit.app K) a)
  rw [RealizedPrism.homeo_face]
  change (toTop.map (mappingCylinderPrism.app K)) ((RealizedPrism.homeo E).symm (max 1 t, a)) = _
  rw [max_eq_left (unitInterval.le_one' (t := t))]
  rw [prismHomeo_symm_upper]
  exact ConcreteCategory.congr_hom ((mappingCylinder_isPushout K).map toTop).w a

private def realizedPaths : |Cyl| ⟶ TopCat.of C(I, |Cyl|) :=
  ((mappingCylinder_isPushout K).map toTop).desc
    (TopCat.ofHom (prismSweep K).curry) (TopCat.ofHom (topSweep K)) (sweep_compatible K)

/-- The continuous deformation through the actual realized cylinder, increasing the prism time. -/
def mappingCylinderSweep : C(I × |Cyl|, |Cyl|) :=
  (realizedPaths K).hom.uncurry.comp (Homeomorph.prodComm I |Cyl|)

private theorem mappingCylinderSweep_prism (t : I) (x : |resolutionPrism.obj K|) :
    mappingCylinderSweep K (t, toTop.map (mappingCylinderPrism.app K) x) = prismSweep K (x, t) := by
  have h := ConcreteCategory.congr_hom
    (((mappingCylinder_isPushout K).map toTop).inl_desc
      (TopCat.ofHom (prismSweep K).curry) (TopCat.ofHom (topSweep K)) (sweep_compatible K)) x
  exact DFunLike.congr_fun h t

/-- The deformation fixes the realized top at each time. -/
theorem mappingCylinderSweep_top (t : I) (x : |K|) :
    mappingCylinderSweep K (t, toTop.map (mappingCylinderTop.app K) x) =
      toTop.map (mappingCylinderTop.app K) x := by
  have h := ConcreteCategory.congr_hom
    (((mappingCylinder_isPushout K).map toTop).inr_desc
      (TopCat.ofHom (prismSweep K).curry) (TopCat.ofHom (topSweep K)) (sweep_compatible K)) x
  exact DFunLike.congr_fun h t

private theorem mappingCylinderSweep_zero (x : |Cyl|) :
    mappingCylinderSweep K (0, x) = x := by
  have h : TopCat.ofHom ((mappingCylinderSweep K).curry 0) = 𝟙 |Cyl| := by
    apply ((mappingCylinder_isPushout K).map toTop).hom_ext
    · apply ConcreteCategory.hom_ext
      intro z
      change mappingCylinderSweep K (0, toTop.map (mappingCylinderPrism.app K) z) = _
      rw [mappingCylinderSweep_prism]
      change toTop.map (mappingCylinderPrism.app K)
        ((RealizedPrism.homeo E).symm (max (RealizedPrism.homeo E z).1 0, (RealizedPrism.homeo E z).2)) = _
      rw [max_eq_left unitInterval.nonneg']
      exact congrArg (toTop.map (mappingCylinderPrism.app K)) ((RealizedPrism.homeo E).symm_apply_apply z)
    · apply ConcreteCategory.hom_ext
      intro a
      exact mappingCylinderSweep_top K 0 a
  exact ConcreteCategory.congr_hom h x

private theorem realizedTopProjection (x : |K|) :
    toTop.map (mappingCylinderProjection.app K) (toTop.map (mappingCylinderTop.app K) x) = x := by
  have h := congrArg toTop.map (mappingCylinderTop_projection K)
  rw [CategoryTheory.Functor.map_comp] at h
  exact (ConcreteCategory.congr_hom h x).trans
    (ConcreteCategory.congr_hom (toTop.map_id K) x)

private theorem mappingCylinderSweep_one (x : |Cyl|) :
    mappingCylinderSweep K (1, x) =
      toTop.map (mappingCylinderTop.app K) (toTop.map (mappingCylinderProjection.app K) x) := by
  have h : TopCat.ofHom ((mappingCylinderSweep K).curry 1) =
      toTop.map (mappingCylinderProjection.app K) ≫ toTop.map (mappingCylinderTop.app K) := by
    apply ((mappingCylinder_isPushout K).map toTop).hom_ext
    · apply ConcreteCategory.hom_ext
      intro z
      change mappingCylinderSweep K (1, toTop.map (mappingCylinderPrism.app K) z) =
        toTop.map (mappingCylinderTop.app K)
          (toTop.map (mappingCylinderProjection.app K) (toTop.map (mappingCylinderPrism.app K) z))
      rw [mappingCylinderSweep_prism]
      change toTop.map (mappingCylinderPrism.app K)
        ((RealizedPrism.homeo E).symm (max (RealizedPrism.homeo E z).1 1, (RealizedPrism.homeo E z).2)) = _
      rw [max_eq_right unitInterval.le_one', prismHomeo_symm_upper, RealizedPrism.homeo_snd]
      have hp := congrArg toTop.map (mappingCylinderPrism_projection K)
      simp only [CategoryTheory.Functor.map_comp] at hp
      have hz := ConcreteCategory.congr_hom hp z
      change toTop.map (mappingCylinderProjection.app K) (toTop.map (mappingCylinderPrism.app K) z) =
        toTop.map (counit.app K) (toTop.map (snd (Δ[1] : SSet.{u}) E) z) at hz
      rw [hz]
      exact ConcreteCategory.congr_hom ((mappingCylinder_isPushout K).map toTop).w _
    · apply ConcreteCategory.hom_ext
      intro a
      change mappingCylinderSweep K (1, toTop.map (mappingCylinderTop.app K) a) =
        toTop.map (mappingCylinderTop.app K)
          (toTop.map (mappingCylinderProjection.app K) (toTop.map (mappingCylinderTop.app K) a))
      rw [mappingCylinderSweep_top, realizedTopProjection]
  exact ConcreteCategory.congr_hom h x

/-- The actual realization of the mapping cylinder deforms onto its realized top copy. -/
def mappingCylinderDeformation :
    ContinuousMap.Homotopy (ContinuousMap.id |Cyl|)
      ((toTop.map (mappingCylinderTop.app K)).hom.comp (toTop.map (mappingCylinderProjection.app K)).hom) where
  toContinuousMap := mappingCylinderSweep K
  map_zero_left := mappingCylinderSweep_zero K
  map_one_left := mappingCylinderSweep_one K

/-- The retraction and top inclusion induce an actual homotopy equivalence. -/
def mappingCylinderHomotopyEquiv : ContinuousMap.HomotopyEquiv |Cyl| |K| where
  toFun := (toTop.map (mappingCylinderProjection.app K)).hom
  invFun := (toTop.map (mappingCylinderTop.app K)).hom
  left_inv := ⟨(mappingCylinderDeformation K).symm⟩
  right_inv := by
    have h : (toTop.map (mappingCylinderProjection.app K)).hom.comp
        (toTop.map (mappingCylinderTop.app K)).hom = ContinuousMap.id |K| :=
      ContinuousMap.ext (realizedTopProjection K)
    rw [h]

end Realization

open Convexity in
private theorem stdSimplexContractible (n : ℕ) : ContractibleSpace |(Δ[n] : SSet.{u})| := by
  let b : StdSimplex ℝ (Fin (n + 1)) := .single 0
  let h : C(I × StdSimplex ℝ (Fin (n + 1)), StdSimplex ℝ (Fin (n + 1))) :=
    ⟨fun p => convexCombPair (R := ℝ) (unitInterval.symm p.1) p.1
      (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp) p.2 b, by
      rw [(StdSimplex.isEmbedding_toFun_comp_weights _ _).continuous_iff]
      apply continuous_pi
      intro i
      simp only [Function.comp_apply, unitInterval.coe_symm_eq, StdSimplex.weights_convexCombPair,
        Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have ht : Continuous (fun p : I × StdSimplex ℝ (Fin (n + 1)) => (p.1 : ℝ)) :=
        continuous_subtype_val.comp continuous_fst
      exact ((continuous_const.sub ht).mul
        ((StdSimplex.continuous_weights_apply ℝ i).comp continuous_snd)).add (ht.mul continuous_const)⟩
  let : ContractibleSpace (StdSimplex ℝ (Fin (n + 1))) :=
    (contractible_iff_id_nullhomotopic _).mpr ⟨b, ⟨⟨h, by intro x; simp [h], by intro x; simp [h]⟩⟩⟩
  exact (SimplexCategory.toTopHomeo ⦋n⦌).contractibleSpace

/-- The realized mapping cylinder over any standard simplex is contractible. -/
theorem mappingCylinderRepresentableContractible (n : ℕ) :
    ContractibleSpace |mappingCylinder.obj (Δ[n] : SSet.{u})| := by
  let : ContractibleSpace |(Δ[n] : SSet.{u})| := stdSimplexContractible n
  exact (mappingCylinderHomotopyEquiv (Δ[n] : SSet.{u})).contractibleSpace


end

end HigherToposTheory.LabeledSimplicialResolution
