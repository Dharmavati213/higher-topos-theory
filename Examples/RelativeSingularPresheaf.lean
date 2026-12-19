import HigherToposTheory.Chapter7.RelativeSingularPresheaf

/-!
A varying singular edge over the real line, restricted to the positive open ray.
-/

open CategoryTheory Convexity Opposite TopologicalSpace
open scoped Simplicial

namespace HigherToposTheory.Examples.RelativeSingularPresheaf

private abbrev base : TopCat := TopCat.of ℝ

private abbrev projection : Over base :=
  Over.mk (TopCat.ofHom (ContinuousMap.fst : C(ℝ × ℝ, ℝ)))

private def positive : Opens base :=
  ⟨Set.Ioi 0, isOpen_Ioi⟩

private def positiveInclusion : positive ⟶ (⊤ : Opens base) :=
  (le_top : positive ≤ ⊤).hom

private noncomputable def edge :
    RelativeSingularSimplex projection (⊤ : Opens base) ⦋1⦌ :=
  ⟨⟨fun z ↦ (z.1.val, z.1.val + z.2.weights 1),
    continuous_subtype_val.comp continuous_fst |>.prodMk
      ((continuous_subtype_val.comp continuous_fst).add
        ((StdSimplex.continuous_weights_apply ℝ 1).comp continuous_snd))⟩,
    fun _ ↦ rfl⟩

private noncomputable def restrictedEdge : RelativeSingularSimplex projection positive ⦋1⦌ :=
  ((relativeSingularPresheaf projection).map positiveInclusion.op).app (op ⦋1⦌) edge

private theorem restrictedEdge_apply (a : positive) (t : StdSimplex ℝ (Fin 2)) :
    restrictedEdge.val (a, t) = (a.val, a.val + t.weights 1) := by
  exact relativeSingularRestrict_app projection positiveInclusion (op ⦋1⦌) edge (a, t)

example (a : positive) (t : StdSimplex ℝ (Fin 2)) :
    projection.hom (restrictedEdge.val (a, t)) = a.val :=
  restrictedEdge.property (a, t)

private def atOne : positive :=
  ⟨(1 : ℝ), show (0 : ℝ) < 1 from zero_lt_one⟩

example :
    (restrictedEdge.val (atOne, StdSimplex.single 0)).2 = 1 ∧
    (restrictedEdge.val (atOne, StdSimplex.single 1)).2 = 2 := by
  rw [restrictedEdge_apply, restrictedEdge_apply]
  norm_num [atOne, StdSimplex.weights_single]

end HigherToposTheory.Examples.RelativeSingularPresheaf
