module

public import HigherToposTheory.Chapter1.RealizedPrism
public import HigherToposTheory.Chapter1.SingularKanComplex
public import Mathlib.Topology.Homotopy.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct

/-!
# Homotopy extension across realized simplicial monomorphisms

For the relative comparison used toward [HTT Remark 1.2.10.2, p. 43](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=61),
realization of a simplicial monomorphism has the homotopy extension property.
The simplicial lifting problem is the pushout product of the monomorphism
with the initial interval vertex. Its realization uses the actual prism and
its initial face, with no extra topology hypotheses on the simplicial sets.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet Simplicial HomotopicalAlgebra
open scoped unitInterval
open SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory
open RealizedPrism

private theorem zero_anodyne : anodyneExtensions (stdSimplex.δ.{u} (n := 0) 1) := by
  have hr : Subcomplex.range (stdSimplex.δ.{u} (n := 0) 1) = Λ[1, 0] := by
    rw [stdSimplex.range_δ]
    refine le_antisymm (face_le_horn 1 0 (by decide)) ?_
    rw [horn_eq_iSup]
    refine iSup_le ?_
    intro j
    have hj : j.val = 1 := by
      have hh : j.val ≠ 0 := j.property
      exact (by decide : ∀ k : Fin 2, k ≠ 0 → k = 1) _ hh
    rw [hj]
  have ha : anodyneExtensions (Subcomplex.range (stdSimplex.δ.{u} (n := 0) 1)).ι := by
    rw [hr]
    exact anodyneExtensions.horn_ι _
  rw [← Subcomplex.toRange_ι (stdSimplex.δ.{u} (n := 0) 1)]
  intro E B p hp
  have := ha p hp
  infer_instance

private theorem realized_prism_extension {A B : SSet.{u}} (i : A ⟶ B) [Mono i]
    (Y : TopCat.{u}) (f : |(Δ[0] : SSet.{u}) ⊗ B| ⟶ Y)
    (h : |(Δ[1] : SSet.{u}) ⊗ A| ⟶ Y)
    (compat : toTop.map (stdSimplex.δ (n := 0) 1 ▷ A) ≫ h =
      toTop.map ((Δ[0] : SSet.{u}) ◁ i) ≫ f) :
    ∃ g : |(Δ[1] : SSet.{u}) ⊗ B| ⟶ Y,
      toTop.map (stdSimplex.δ (n := 0) 1 ▷ B) ≫ g = f ∧
      toTop.map ((Δ[1] : SSet.{u}) ◁ i) ≫ g = h := by
  let d := stdSimplex.δ.{u} (n := 0) 1
  let s := Functor.PushoutObjObj.ofHasPushout (curriedTensor _) d i
  let F := sSetTopAdj.homEquiv _ Y f
  let H := sSetTopAdj.homEquiv _ Y h
  have cw : (d ▷ A) ≫ H = ((Δ[0] : SSet.{u}) ◁ i) ≫ F := by
    dsimp only [H, F, d]
    rw [← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_left, compat]
  let a := s.isPushout.desc H F cw
  have := singularSet_kanComplex Y
  let p := terminal.from (TopCat.toSSet.obj Y)
  have hp : Fibration p := by unfold p; infer_instance
  have hl : HasLiftingProperty s.ι p :=
    anodyneExtensions_pushoutObjObjι' s zero_anodyne p ((HomotopicalAlgebra.fibration_iff p).mp hp)
  have sq : CommSq a s.ι p (terminal.from _) := ⟨by simp [p]⟩
  refine ⟨(sSetTopAdj.homEquiv _ Y).symm sq.lift, ?_, ?_⟩
  · apply (sSetTopAdj.homEquiv _ Y).injective
    rw [Adjunction.homEquiv_naturality_left, Equiv.apply_symm_apply]
    change (curriedTensor _ |>.map d).app B ≫ sq.lift = F
    rw [← s.inr_ι, Category.assoc, sq.fac_left, IsPushout.inr_desc]
  · apply (sSetTopAdj.homEquiv _ Y).injective
    rw [Adjunction.homEquiv_naturality_left, Equiv.apply_symm_apply]
    change ((curriedTensor _).obj _).map i ≫ sq.lift = H
    rw [← s.inl_ι, Category.assoc, sq.fac_left, IsPushout.inl_desc]

private theorem homeo_zero (T : SSet.{u}) (z : |(Δ[0] : SSet.{u}) ⊗ T|) :
    homeo T (toTop.map (stdSimplex.δ (n := 0) 1 ▷ T) z) =
      (0, toTop.map (snd Δ[0] T) z) :=
  homeo_endpointInclusion_whiskerRight false z

/-- A homotopy extends across the realization of any simplicial monomorphism when
it agrees at time zero with the given map on the larger realization. -/
theorem realized_mono_hep {A B : SSet.{u}} (i : A ⟶ B) [Mono i]
    (Y : TopCat.{u}) (f : C(|B|, Y)) (h : C(I × |A|, Y))
    (compat : ∀ a, h (0, a) = f (toTop.map i a)) :
    ∃ g : C(I × |B|, Y), (∀ b, g (0, b) = f b) ∧
      ∀ (t : I) (a : |A|), g (t, toTop.map i a) = h (t, a) := by
  let f' : |(Δ[0] : SSet.{u}) ⊗ B| ⟶ Y :=
    TopCat.ofHom (f.comp (toTop.map (snd Δ[0] B)).hom)
  let h' : |(Δ[1] : SSet.{u}) ⊗ A| ⟶ Y := TopCat.ofHom (h.comp (homeo A))
  obtain ⟨g, hg₀, hgi⟩ := realized_prism_extension i Y f' h' (by
    ext z
    change h (homeo A (toTop.map (stdSimplex.δ 1 ▷ A) z)) =
      f (toTop.map (snd Δ[0] B) (toTop.map (Δ[0] ◁ i) z))
    rw [homeo_zero, compat, ← toTop.map_comp_apply, ← toTop.map_comp_apply, whiskerLeft_snd])
  refine ⟨g.hom.comp (homeo B).symm, ?_, ?_⟩
  · intro b
    obtain ⟨z, hz⟩ := (bijective_prodComparison_toTop (Δ[0] : SSet.{u}) B).surjective
      (default, b)
    have hz' : toTop.map (snd Δ[0] B) z = b := congrArg Prod.snd hz
    change g ((homeo B).symm (0, b)) = f b
    rw [← hz', ← homeo_zero, Homeomorph.symm_apply_apply]
    exact ConcreteCategory.congr_hom hg₀ z
  · intro t a
    let z := (homeo A).symm (t, a)
    have hz : homeo A z = (t, a) := Homeomorph.apply_symm_apply _ _
    have he : homeo B (toTop.map (Δ[1] ◁ i) z) = (t, toTop.map i a) := by
      rw [← id_tensorHom, homeo_naturality, hz]
    change g ((homeo B).symm (t, toTop.map i a)) = h (t, a)
    rw [← he, Homeomorph.symm_apply_apply, ← hz]
    exact ConcreteCategory.congr_hom hgi z

/-- A map on the realization of a simplicial subobject extends to the ambient
realization when its codomain contracts to a point. -/
theorem extend_into_contractible {A B : SSet.{u}} (i : A ⟶ B) [Mono i]
    (Y : TopCat.{u}) (hc : ∃ y : Y, (ContinuousMap.id Y).Homotopic (ContinuousMap.const _ y))
    (a : C(|A|, Y)) :
    ∃ b : C(|B|, Y), ∀ x, b (toTop.map i x) = a x := by
  obtain ⟨y, h⟩ := hc
  have hh := h.comp (ContinuousMap.Homotopic.refl a)
  obtain ⟨H⟩ := hh.symm
  obtain ⟨g, _, hg⟩ := realized_mono_hep i Y (ContinuousMap.const _ y)
    H.toContinuousMap (fun x => H.apply_zero x)
  exact ⟨⟨fun b => g (1, b), by fun_prop⟩, fun x => (hg 1 x).trans (H.apply_one x)⟩

end HigherToposTheory
