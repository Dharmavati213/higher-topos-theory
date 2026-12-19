module

public import HigherToposTheory.Chapter1.CGGeometricRealization
public import HigherToposTheory.Chapter1.RealizedSimplicialCylinder
public import HigherToposTheory.Chapter1.SingularOrdinaryComparison
public import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
public import Mathlib.Topology.Homotopy.Contractible
import all HigherToposTheory.Chapter1.SingularOrdinaryComparison
import all LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence

/-!
# Homotopies under the realization–singular adjunction

The realized cylinder compares ordinary simplicial homotopies into the singular complex
with continuous homotopies of the adjoint maps. The endpoint equations identify
vertex-constant simplicial nullhomotopies with free nullhomotopies, a step toward
[HTT Remark 5.3.1.6, p. 382](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=400).
-/

public section

open CategoryTheory MonoidalCategory Simplicial SSet
open LeanFormalizations.Quasicategories (simplicialHomotopyOfCylinder)
open scoped unitInterval

universe u

namespace HigherToposTheory
noncomputable section

local notation "adj" => cgGeometricRealizationAdjunction

/-- The continuous map underlying the actual adjoint of a map into the CG singular complex. -/
@[expose] def singularAdjoint {X : SSet.{u}} {Y : CompactlyGeneratedWeakHausdorff.{u}}
    (f : X ⟶ cgSingular.obj Y) : C(|X|, Y.obj) :=
  cgContinuousMap (((adj).homEquiv X Y).symm f)

private theorem singularAdjoint_injective {X : SSet.{u}} {Y : CompactlyGeneratedWeakHausdorff.{u}} :
    Function.Injective (singularAdjoint (X := X) (Y := Y)) := by
  intro f g h
  apply ((adj).homEquiv X Y).symm.injective
  exact cgForgetToTopFullyFaithful.map_injective (by exact TopCat.hom_ext h)

private theorem singularAdjoint_precomp {X X' : SSet.{u}} {Y : CompactlyGeneratedWeakHausdorff.{u}}
    (i : X' ⟶ X) (f : X ⟶ cgSingular.obj Y) :
    singularAdjoint (i ≫ f) = (singularAdjoint f).comp (toTop.map i).hom := by
  unfold singularAdjoint
  rw [(adj).homEquiv_naturality_left_symm]
  rfl

/-- The adjoint commutes with postcomposition by the map of singular complexes. -/
theorem singularAdjoint_postcomp {X : SSet.{u}} {Y Z : CompactlyGeneratedWeakHausdorff.{u}}
    (f : X ⟶ cgSingular.obj Y) (k : Y ⟶ Z) :
    singularAdjoint (f ≫ cgSingular.map k) = (cgContinuousMap k).comp (singularAdjoint f) := by
  unfold singularAdjoint
  rw [(adj).homEquiv_naturality_right_symm]
  rfl

/-- On cylinder maps, take the actual adjoint and use the realized prism chart. -/
@[expose] def singularCylinderEquiv (X : SSet.{u}) (Y : CompactlyGeneratedWeakHausdorff.{u}) :
    (X ⊗ Δ[1] ⟶ cgSingular.obj Y) ≃ C(I × |X|, Y.obj) where
  toFun K := (singularAdjoint K).comp ((RealizedPrism.cylinderHomeo X).symm : C(I × |X|, |X ⊗ Δ[1]|))
  invFun F := (adj).homEquiv (X ⊗ Δ[1]) Y
    (cgHom (F.comp (RealizedPrism.cylinderHomeo X : C(|X ⊗ Δ[1]|, I × |X|))))
  left_inv K := by
    apply ((adj).homEquiv _ Y).symm.injective
    rw [Equiv.symm_apply_apply]
    apply cgForgetToTopFullyFaithful.map_injective
    apply TopCat.hom_ext
    ext z
    exact congrArg (singularAdjoint K) ((RealizedPrism.cylinderHomeo X).symm_apply_apply z)
  right_inv F := by
    ext z
    change singularAdjoint (((adj).homEquiv _ Y) (cgHom _)) _ = _
    rw [singularAdjoint, Equiv.symm_apply_apply]
    exact congrArg F ((RealizedPrism.cylinderHomeo X).apply_symm_apply z)

/-- Each of the two simplicial endpoint equations holds exactly when the corresponding
restriction of the continuous cylinder map is the specified adjoint. -/
theorem singularCylinderEquiv_endpoint_iff {X : SSet.{u}} {Y : CompactlyGeneratedWeakHausdorff.{u}}
    (K : X ⊗ Δ[1] ⟶ cgSingular.obj Y) (f : X ⟶ cgSingular.obj Y) (right : Bool) :
    (if right then SSet.ι₁ else SSet.ι₀) ≫ K = f ↔
      ∀ x, singularCylinderEquiv X Y K (RealizedPrism.endpoint right, x) = singularAdjoint f x := by
  have endpoint_eq (x : |X|) :
      singularCylinderEquiv X Y K (RealizedPrism.endpoint right, x) =
        singularAdjoint ((if right then SSet.ι₁ else SSet.ι₀) ≫ K) x := by
    rw [singularAdjoint_precomp, ← RealizedPrism.cylinderHomeo_endpoint right x]
    change singularAdjoint K ((RealizedPrism.cylinderHomeo X).symm
      (RealizedPrism.cylinderHomeo X (toTop.map (if right then SSet.ι₁ else SSet.ι₀) x))) = _
    rw [Homeomorph.symm_apply_apply]
    rfl
  simp only [endpoint_eq]
  exact ⟨fun h x => congrArg (fun k => singularAdjoint k x) h,
    fun h => singularAdjoint_injective (ContinuousMap.ext h)⟩

/-- The actual realization–singular adjunction identifies homotopies with the given endpoints. -/
@[expose] def singularHomotopyEquiv {X : SSet.{u}} {Y : CompactlyGeneratedWeakHausdorff.{u}}
    (f g : X ⟶ cgSingular.obj Y) :
    SSet.Homotopy f g ≃ (singularAdjoint f).Homotopy (singularAdjoint g) where
  toFun H :=
    ⟨singularCylinderEquiv X Y H.h,
      (singularCylinderEquiv_endpoint_iff H.h f false).mp H.h₀,
      (singularCylinderEquiv_endpoint_iff H.h g true).mp H.h₁⟩
  invFun F := by
    let K := (singularCylinderEquiv X Y).symm F.toContinuousMap
    have h : singularCylinderEquiv X Y K = F.toContinuousMap :=
      (singularCylinderEquiv X Y).apply_symm_apply _
    refine simplicialHomotopyOfCylinder K
      ((singularCylinderEquiv_endpoint_iff K f false).mpr ?_)
      ((singularCylinderEquiv_endpoint_iff K g true).mpr ?_)
    · rw [h]
      exact F.map_zero_left
    · rw [h]
      exact F.map_one_left
  left_inv H := by
    apply SSet.RelativeMorphism.Homotopy.ext
    simpa only [simplicialHomotopyOfCylinder] using (singularCylinderEquiv X Y).symm_apply_apply H.h
  right_inv F := by
    apply ContinuousMap.Homotopy.ext
    intro z
    simp only [simplicialHomotopyOfCylinder]
    change singularCylinderEquiv X Y ((singularCylinderEquiv X Y).symm F.toContinuousMap) z = F z
    rw [Equiv.apply_symm_apply]
    rfl

/-- The forward homotopy has the cylinder adjoint as its underlying continuous map. -/
theorem singularHomotopyEquiv_toContinuousMap {X : SSet.{u}} {Y : CompactlyGeneratedWeakHausdorff.{u}}
    {f g : X ⟶ cgSingular.obj Y} (H : SSet.Homotopy f g) :
    (singularHomotopyEquiv f g H).toContinuousMap =
      (singularAdjoint H.h).comp ((RealizedPrism.cylinderHomeo X).symm : C(I × |X|, |X ⊗ Δ[1]|)) := rfl

/-- The inverse homotopy has the singular transpose of the continuous cylinder as its map. -/
theorem singularHomotopyEquiv_symm_h {X : SSet.{u}} {Y : CompactlyGeneratedWeakHausdorff.{u}}
    {f g : X ⟶ cgSingular.obj Y} (F : (singularAdjoint f).Homotopy (singularAdjoint g)) :
    ((singularHomotopyEquiv f g).symm F).h = (adj).homEquiv (X ⊗ Δ[1]) Y
      (cgHom (F.toContinuousMap.comp (RealizedPrism.cylinderHomeo X : C(|X ⊗ Δ[1]|, I × |X|)))) := by
  simp only [singularHomotopyEquiv, singularCylinderEquiv, simplicialHomotopyOfCylinder]
  rfl

/-- Postcompose the actual simplicial cylinder by the map of singular complexes. -/
def singularHomotopyPostcomp {X : SSet.{u}} {Y Z : CompactlyGeneratedWeakHausdorff.{u}}
    {f g : X ⟶ cgSingular.obj Y} (H : SSet.Homotopy f g) (k : Y ⟶ Z) :
    SSet.Homotopy (f ≫ cgSingular.map k) (g ≫ cgSingular.map k) :=
  simplicialHomotopyOfCylinder (H.h ≫ cgSingular.map k)
    (by rw [← Category.assoc, H.h₀]) (by rw [← Category.assoc, H.h₁])

/-- Transposing a postcomposed simplicial homotopy postcomposes its continuous homotopy by
the original map. The endpoint identifications are the adjunction's naturality equations. -/
theorem singularHomotopyEquiv_postcomp {X : SSet.{u}} {Y Z : CompactlyGeneratedWeakHausdorff.{u}}
    {f g : X ⟶ cgSingular.obj Y} (H : SSet.Homotopy f g) (k : Y ⟶ Z) :
    (singularHomotopyEquiv _ _ (singularHomotopyPostcomp H k)).cast
        (singularAdjoint_postcomp f k) (singularAdjoint_postcomp g k) =
      (ContinuousMap.Homotopy.refl (cgContinuousMap k)).comp (singularHomotopyEquiv f g H) := by
  apply ContinuousMap.Homotopy.ext
  intro z
  have hK : (singularHomotopyPostcomp H k).h = H.h ≫ cgSingular.map k := by
    simp only [singularHomotopyPostcomp, simplicialHomotopyOfCylinder]
  simp only [ContinuousMap.Homotopy.cast_apply, ContinuousMap.Homotopy.comp_apply,
    ContinuousMap.Homotopy.refl_apply]
  change (singularHomotopyEquiv _ _ (singularHomotopyPostcomp H k)).toContinuousMap z =
    cgContinuousMap k ((singularHomotopyEquiv f g H).toContinuousMap z)
  rw [singularHomotopyEquiv_toContinuousMap, hK, singularAdjoint_postcomp,
    singularHomotopyEquiv_toContinuousMap]
  rfl

/-- The adjoint of a vertex-constant simplicial map is constant at the point represented by
that singular vertex. -/
theorem singularAdjoint_const {X : SSet.{u}} {Y : CompactlyGeneratedWeakHausdorff.{u}}
    (v : (cgSingular.obj Y) _⦋0⦌) :
    singularAdjoint (SSet.const (X := X) v) =
      ContinuousMap.const |X| (TopologicalCategory.singularVertexEquiv Y v) := by
  ext x
  change (cgForgetToTop.map (((adj).homEquiv X Y).symm (SSet.const v))) x = _
  rw [Adjunction.homEquiv_counit, Functor.map_comp, cgGeometricRealization_counit_toTop]
  change (sSetTopAdj.counit.app (cgForgetToTop.obj Y))
    (toTop.map (cgSingularIso.hom.app Y) (toTop.map (SSet.const v) x)) = _
  rw [toTop_const_apply, realizedVertex_naturality, singularEvaluationCounit_realizedVertex]
  rfl

/-- A map to the singular complex is homotopic to a vertex-constant map exactly when its
continuous adjoint is freely nullhomotopic. -/
theorem singularAdjoint_nullhomotopic_iff {X : SSet.{u}} {Y : CompactlyGeneratedWeakHausdorff.{u}}
    (f : X ⟶ cgSingular.obj Y) :
    (singularAdjoint f).Nullhomotopic ↔
      ∃ v : (cgSingular.obj Y) _⦋0⦌, Nonempty (SSet.Homotopy f (SSet.const v)) := by
  constructor
  · rintro ⟨y, h⟩
    obtain ⟨v, rfl⟩ := (TopologicalCategory.singularVertexEquiv Y).surjective y
    rw [← singularAdjoint_const (X := X) v] at h
    exact ⟨v, h.map (singularHomotopyEquiv f (SSet.const v)).symm⟩
  · rintro ⟨v, h⟩
    refine ⟨TopologicalCategory.singularVertexEquiv Y v, ?_⟩
    rw [← singularAdjoint_const (X := X) v]
    exact h.map (singularHomotopyEquiv f (SSet.const v))

end
end HigherToposTheory
