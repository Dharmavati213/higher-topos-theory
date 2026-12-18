module

import HigherToposTheory.Chapter2.CartesianIntervalNerves
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction

/-!
In the three-object chain, send objects `0` and `1` to the lower endpoint
and object `2` to the upper endpoint. Both `0 → 2` and `1 → 2` lie over
the interval edge, but `1 → 2` cannot factor through `0 → 2`.
-/

open CategoryTheory HigherToposTheory Opposite SSet
open scoped Simplicial

private def label (a : Fin 3) : ULift.{0} (Fin 2) :=
  ULift.up (if a = 2 then 1 else 0)

private def F : Fin 3 ⥤ ULift.{0} (Fin 2) :=
  (show Monotone label from by decide).functor

private def good : (1 : Fin 3) ⟶ 2 := homOfLE (by decide)
private def bad : (0 : Fin 3) ⟶ 2 := homOfLE (by decide)

private theorem good_cartesian : F.IsCartesian (F.map good) good := by
  refine ⟨fun {a} g hg ↦ ?_⟩
  have hLow : F.obj a = F.obj 1 := IsHomLift.domain_eq F (F.map good) g
  have hA : a ≤ 1 := by
    by_contra! h
    have ha : a = 2 := Fin.eq_of_val_eq (by omega)
    subst a
    exact (by decide : F.obj 2 ≠ F.obj 1) hLow
  let f : a ⟶ (1 : Fin 3) := homOfLE hA
  have hf : F.IsHomLift (𝟙 (F.obj 1)) f := IsHomLift.of_fac F _ _ hLow rfl (Subsingleton.elim _ _)
  exact ⟨f, ⟨hf, Subsingleton.elim _ _⟩, fun g _ ↦ Subsingleton.elim _ _⟩

private theorem bad_not_cartesian : ¬ F.IsCartesian (F.map bad) bad := by
  intro h
  let := h
  let : F.IsHomLift (F.map bad) good := IsHomLift.of_fac F _ _ rfl rfl (Subsingleton.elim _ _)
  obtain ⟨f, _, _⟩ := Functor.IsCartesian.universal_property (p := F) (f := F.map bad) (φ := bad) good
  exact (by decide : ¬ (1 : Fin 3) ≤ 0) (leOfHom f)

private noncomputable def projection : nerve (Fin 3) ⟶ (Δ[1] : SSet.{0}) :=
  nerveMap F ≫ (stdSimplex.isoNerve 1).inv

private theorem projection_functor : intervalFunctorOfNerveMap projection = F := by
  have h : nerveFunctor.map (intervalFunctorOfNerveMap projection).toCatHom =
      nerveFunctor.map F.toCatHom := by
    change nerveMap (intervalFunctorOfNerveMap projection) = nerveMap F
    rw [nerveMap_intervalFunctorOfNerveMap, projection, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact congrArg Cat.Hom.toFunctor (nerveFunctor.map_injective h)

private noncomputable def edge {a b : Fin 3} (f : a ⟶ b) : (Δ[1] : SSet.{0}) ⟶ nerve (Fin 3) :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f)

private theorem yonedaEquiv_edge {a b : Fin 3} (f : a ⟶ b) :
    SSet.yonedaEquiv (edge f) = ComposableArrows.mk₁ f :=
  Equiv.apply_symm_apply _ _

private theorem edge_projection {a : Fin 3} (f : a ⟶ 2) (ha : a ≠ 2) :
    edge f ≫ projection = 𝟙 _ := by
  let j := stdSimplex.isoNerve.{0} 1
  apply (cancel_mono j.hom).1
  rw [projection, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, yonedaEquiv_edge, nerveMap_app_mk₁, ← Category.id_comp j.hom,
    SSet.yonedaEquiv_comp]
  refine ComposableArrows.ext₁ ?_ ?_ (Subsingleton.elim _ _)
  · change F.obj a =
      ((stdSimplex.isoNerve.{0} 1).hom.app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 Δ[1]))).obj 0
    rw [stdSimplex.isoNerve_hom_app_apply]
    change F.obj a = ULift.up (0 : Fin 2)
    change label a = _
    simp [label, ha]
  · rfl

private theorem edge_isCartesian_iff {a : Fin 3} (f : a ⟶ 2) (ha : a ≠ 2) :
    IsCartesianEdge projection (edge f) ↔ F.IsCartesian (F.map f) f := by
  have hp : IsIso (edge f ≫ projection) := (edge_projection f ha).symm ▸ inferInstance
  rw [isCartesianEdge_nerveToInterval_iff_isCartesian projection (edge f) hp, projection_functor]
  rw [yonedaEquiv_edge]
  rfl

example : IsCartesianEdge projection (edge good) ∧ ¬ IsCartesianEdge projection (edge bad) :=
  ⟨(edge_isCartesian_iff good (by decide)).2 good_cartesian,
    fun h ↦ bad_not_cartesian ((edge_isCartesian_iff bad (by decide)).1 h)⟩
