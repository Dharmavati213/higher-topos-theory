module

public import HigherToposTheory.Chapter2.NerveCartesianFibrations
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction

/-!
# Classical Cartesian morphisms over the standard interval

HTT Remark 2.4.1.2, April 2017, printed p. 115.
Fullness of the nerve identifies a map from an ordinary nerve to the standard
interval with a functor into the two-object order. The ordinary Cartesian
universal property uses factorizations over the identity of the source.
For an arrow over `0 → 1`, this suffices for the strongly Cartesian property:
an arrow of the base ending at `0` must itself be an identity.
-/

public section

open CategoryTheory Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- The ordinary functor classified by a map from a nerve to the standard interval.
The category `ULift (Fin 2)` is the two-object order `0 ≤ 1` in the universe of `C`. -/
noncomputable def intervalFunctorOfNerveMap {C : Type u} [SmallCategory C]
    (p : nerve C ⟶ (Δ[1] : SSet.{u})) : C ⥤ ULift.{u} (Fin 2) :=
  let a : nerveFunctor.obj (Cat.of C) ⟶ nerveFunctor.obj (Cat.of (ULift.{u} (Fin 2))) :=
    p ≫ (stdSimplex.isoNerve 1).hom
  (nerveFunctor.preimage a).toFunctor

/-- The nerve of the extracted ordinary functor is the original map followed by
the standard interval's identification with the nerve of the two-object order. -/
theorem nerveMap_intervalFunctorOfNerveMap {C : Type u} [SmallCategory C]
    (p : nerve C ⟶ (Δ[1] : SSet.{u})) :
    nerveMap (intervalFunctorOfNerveMap p) = p ≫ (stdSimplex.isoNerve 1).hom := by
  exact nerveFunctor.map_preimage
    (X := Cat.of C) (Y := Cat.of (ULift.{u} (Fin 2))) (p ≫ (stdSimplex.isoNerve 1).hom)

/-- The underlying simplicial map in Remark 2.4.1.2 is always an inner fibration. -/
theorem innerFibration_nerveToInterval {C : Type u} [SmallCategory C]
    (p : nerve C ⟶ (Δ[1] : SSet.{u})) : InnerFibration p := by
  let j := stdSimplex.isoNerve.{u} 1
  have h : nerveMap (intervalFunctorOfNerveMap p) ≫ j.inv = p := by
    rw [nerveMap_intervalFunctorOfNerveMap, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [← h, innerFibration_iff]
  exact innerFibrations.comp_mem _ _
    (innerFibration_nerveMap (intervalFunctorOfNerveMap p)).mem (innerFibrations.of_isIso _)

private theorem isStronglyCartesian_iff_isCartesian_of_interval_source {C : Type u}
    [SmallCategory C] (F : C ⥤ ULift.{u} (Fin 2)) {a b : C} (f : a ⟶ b)
    (ha : (F.obj a).down = 0) :
    F.IsStronglyCartesian (F.map f) f ↔ F.IsCartesian (F.map f) f := by
  refine ⟨fun h ↦ by let := h; infer_instance, fun h ↦ ?_⟩
  let := h
  refine ⟨fun {a'} g f' _ ↦ ?_⟩
  have he : F.obj a' = F.obj a := by
    apply ULift.ext
    have hg : F.obj a' ≤ F.obj a := leOfHom g
    change (F.obj a').down ≤ (F.obj a).down at hg
    rw [ha] at hg ⊢
    exact Fin.le_zero_iff.mp hg
  let : F.IsHomLift (F.map f) f' := IsHomLift.of_fac F _ _ he rfl (Subsingleton.elim _ _)
  obtain ⟨k, hk, huniq⟩ := Functor.IsCartesian.universal_property (p := F)
    (f := F.map f) (φ := f) f'
  refine ⟨k, ⟨?_, hk.2⟩, fun k' hk' ↦ huniq k' ⟨?_, hk'.2⟩⟩
  · rw [Subsingleton.elim g (F.map k)]
    infer_instance
  · exact IsHomLift.of_fac F _ _ he rfl (Subsingleton.elim _ _)

private theorem intervalFunctorOfNerveMap_source {C : Type u} [SmallCategory C]
    (p : nerve C ⟶ (Δ[1] : SSet.{u})) (e : (Δ[1] : SSet.{u}) ⟶ nerve C)
    (he : e ≫ p = 𝟙 _) :
    ((intervalFunctorOfNerveMap p).obj (SSet.yonedaEquiv e).left).down = 0 := by
  let j := stdSimplex.isoNerve.{u} 1
  have h : e ≫ nerveMap (intervalFunctorOfNerveMap p) = j.hom := by
    rw [nerveMap_intervalFunctorOfNerveMap, ← Category.assoc, he, Category.id_comp]
  have h₀ := congrArg (fun f : (Δ[1] : SSet.{u}) ⟶ nerve (ULift.{u} (Fin 2)) ↦
    (SSet.yonedaEquiv f).obj 0) h
  rw [SSet.yonedaEquiv_comp, ← Category.id_comp j.hom, SSet.yonedaEquiv_comp] at h₀
  change (intervalFunctorOfNerveMap p).obj (SSet.yonedaEquiv e).left =
    (j.hom.app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))).obj 0 at h₀
  exact (congrArg ULift.down h₀).trans rfl

/-- HTT Remark 2.4.1.2. For an arbitrary map from an ordinary nerve to the
standard interval, an edge over the identity of that interval is Cartesian
exactly when its arrow is Cartesian for the corresponding ordinary functor. -/
theorem isCartesianEdge_nerveToInterval_iff_isCartesian {C : Type u} [SmallCategory C]
    (p : nerve C ⟶ (Δ[1] : SSet.{u})) (e : (Δ[1] : SSet.{u}) ⟶ nerve C)
    (he : IsIso (e ≫ p)) :
    IsCartesianEdge p e ↔
      (intervalFunctorOfNerveMap p).IsCartesian
        ((intervalFunctorOfNerveMap p).map (SSet.yonedaEquiv e).hom) (SSet.yonedaEquiv e).hom := by
  let F := intervalFunctorOfNerveMap p
  let j := stdSimplex.isoNerve.{u} 1
  have hn : nerveMap F = p ≫ j.hom := nerveMap_intervalFunctorOfNerveMap p
  have hq : IsCartesianEdge p e ↔ IsCartesianEdge (nerveMap F) e := by
    rw [hn]
    refine ⟨fun hp ↦ isCartesianEdge_comp p j.hom e hp (isCartesianEdge_of_isIso _ _), fun hp ↦ ?_⟩
    have hi := isCartesianEdge_comp (p ≫ j.hom) j.inv e hp (isCartesianEdge_of_isIso _ _)
    rwa [Category.assoc, Iso.hom_inv_id, Category.comp_id] at hi
  let g : ⦋1⦌ ⟶ ⦋1⦌ := (stdSimplex.{u}).preimage (e ≫ p)
  have hg : stdSimplex.map g = e ≫ p := stdSimplex.map_preimage _
  let : IsIso (stdSimplex.map g) := hg.symm ▸ he
  let : IsIso g := isIso_of_reflects_iso g stdSimplex.{u}
  have hId : e ≫ p = 𝟙 _ := by
    rw [← hg, SimplexCategory.eq_id_of_isIso g]
    exact stdSimplex.{u}.map_id ⦋1⦌
  exact hq.trans ((isCartesianEdge_nerveMap_iff_isStronglyCartesian_hom F e).trans
    (isStronglyCartesian_iff_isCartesian_of_interval_source F _ (intervalFunctorOfNerveMap_source p e hId)))

end HigherToposTheory
