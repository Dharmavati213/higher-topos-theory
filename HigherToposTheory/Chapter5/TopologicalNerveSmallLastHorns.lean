module

public import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
public import HigherToposTheory.Chapter1.SingularOrdinaryComparison
public import LeanFormalizations.Quasicategories.FilteredBoundaryCones
public import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
import LeanFormalizations.Quasicategories.SimplicialNerve.OrdinalThickening

/-!
# The first two boundary extensions in a topological nerve

Nonemptiness and the existence of common targets give the `n = 0` and
`n = 1` extensions in the converse of HTT Proposition 5.3.1.15
(April 2017 edition, printed p. 385). The two legs into the common target
are induced by points of the original enriched hom spaces.
-/

public section

open CategoryTheory EnrichedCategory SSet
open LeanFormalizations.Quasicategories (boundaryToLastHorn boundaryToLastHorn_comp_ι)
open scoped Simplicial

universe u v w

namespace HigherToposTheory.TopologicalCategory

noncomputable section

variable {C : TopologicalCategory.{u, v}}

local notation "Sing" T => ForgetEnrichment SSet (singularEnrichment T)

/-- A vertex of the topological nerve is an object of the actual topological
category. The hom universe and the object universe can differ. -/
def nerveVertexEquiv (C : TopologicalCategory.{u, v}) :
    ((Δ[0] : SSet.{max u v}) ⟶ topologicalNerve C) ≃ C :=
  yonedaEquiv.trans (simplicialNerveVertexEquiv (Sing C))

/-- A point of the enriched hom from `x` to `y` determines a directed edge of
the topological nerve. Take the corresponding singular vertex and use its
ordinary arrow to define the functor on the thickened interval. -/
def nerveEdge (x y : C) (p : (x ⟶[CompactlyGeneratedWeakHausdorff.{u}] y).obj) :
    (Δ[1] : SSet.{max u v}) ⟶ topologicalNerve C :=
  let f : (show Sing C from x) ⟶ (show Sing C from y) :=
    (eHomEquiv SSet.{u}).symm ((SSet.unitHomEquiv _).symm
      ((singularVertexEquiv (x ⟶[CompactlyGeneratedWeakHausdorff.{u}] y)).symm p))
  let lift : ULift.{u} (Fin 2) ⥤ Fin 2 :=
    Monotone.functor (f := ULift.down) (fun _ _ h ↦ h)
  (simplicialNerveHomSimplexEquiv (Sing C) 1).symm
    (SimplicialThickening.ofFunctor (lift ⋙ ComposableArrows.mk₁ f))

/-- The first vertex of a directed nerve edge is its given source. -/
theorem nerveEdge_source (x y : C) (p : (x ⟶[CompactlyGeneratedWeakHausdorff.{u}] y).obj) :
    stdSimplex.δ (1 : Fin 2) ≫ nerveEdge x y p = (nerveVertexEquiv C).symm x := by
  apply (nerveVertexEquiv C).injective
  rw [Equiv.apply_symm_apply]
  change simplicialNerveVertexEquiv (Sing C)
    (simplicialNerveHomSimplexEquiv (Sing C) 0
      (stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ nerveEdge x y p)) = x
  have h := simplicialNerveHomSimplexEquiv_naturality (Sing C) (SimplexCategory.δ (1 : Fin 2))
    (nerveEdge x y p)
  refine (congrArg (simplicialNerveVertexEquiv (Sing C)) h).trans ?_
  rw [nerveEdge, Equiv.apply_symm_apply]
  rfl

/-- The last vertex of a directed nerve edge is its given target. -/
theorem nerveEdge_target (x y : C) (p : (x ⟶[CompactlyGeneratedWeakHausdorff.{u}] y).obj) :
    stdSimplex.δ (0 : Fin 2) ≫ nerveEdge x y p = (nerveVertexEquiv C).symm y := by
  apply (nerveVertexEquiv C).injective
  rw [Equiv.apply_symm_apply]
  change simplicialNerveVertexEquiv (Sing C)
    (simplicialNerveHomSimplexEquiv (Sing C) 0
      (stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ nerveEdge x y p)) = y
  have h := simplicialNerveHomSimplexEquiv_naturality (Sing C) (SimplexCategory.δ (0 : Fin 2))
    (nerveEdge x y p)
  refine (congrArg (simplicialNerveVertexEquiv (Sing C)) h).trans ?_
  rw [nerveEdge, Equiv.apply_symm_apply]
  rfl

/-- The map from the empty boundary extends to the actual last horn of the
one-simplex as soon as the topological category has an object. -/
theorem extend_boundaryToLastHorn_zero (hC : Nonempty C)
    (f : (∂Δ[0] : SSet.{max u v}) ⟶ topologicalNerve C) :
    ∃ g : (Λ[1, Fin.last 1] : SSet.{max u v}) ⟶ topologicalNerve C,
      boundaryToLastHorn 0 ≫ g = f := by
  obtain ⟨x⟩ := hC
  exact ⟨Λ[1, Fin.last 1].ι ≫ stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ≫
    (nerveVertexEquiv C).symm x, boundary.hom_ext₀⟩

/-- Glue the two directed edges with a shared target into the actual last
two-dimensional horn. -/
def lastHornTwo {x y z : C}
    (p : (x ⟶[CompactlyGeneratedWeakHausdorff.{u}] z).obj)
    (q : (y ⟶[CompactlyGeneratedWeakHausdorff.{u}] z).obj) :
    (Λ[2, Fin.last 2] : SSet.{max u v}) ⟶ topologicalNerve C :=
  horn₂₂.isPushout.desc (nerveEdge x z p) (nerveEdge y z q)
    ((nerveEdge_target x z p).trans (nerveEdge_target y z q).symm)

theorem lastHornTwo_left {x y z : C}
    (p : (x ⟶[CompactlyGeneratedWeakHausdorff.{u}] z).obj)
    (q : (y ⟶[CompactlyGeneratedWeakHausdorff.{u}] z).obj) :
    horn₂₂.ι₀₂ ≫ lastHornTwo p q = nerveEdge x z p :=
  horn₂₂.isPushout.inl_desc ..

theorem lastHornTwo_right {x y z : C}
    (p : (x ⟶[CompactlyGeneratedWeakHausdorff.{u}] z).obj)
    (q : (y ⟶[CompactlyGeneratedWeakHausdorff.{u}] z).obj) :
    horn₂₂.ι₁₂ ≫ lastHornTwo p q = nerveEdge y z q :=
  horn₂₂.isPushout.inr_desc ..

private theorem boundaryLeftToLastHorn :
    boundary.ι (1 : Fin 2) ≫ boundaryToLastHorn.{w} 1 =
      stdSimplex.δ (1 : Fin 2) ≫ horn₂₂.ι₀₂ := by
  change _ = stdSimplex.δ (1 : Fin 2) ≫ horn.ι (Fin.last 2) 1 (by decide)
  rw [← cancel_mono (horn 2 (Fin.last 2)).ι, Category.assoc, boundaryToLastHorn_comp_ι,
    boundary.ι_ι_assoc, Category.assoc, horn.ι_ι]
  exact (CosimplicialObject.δ_comp_δ_self stdSimplex (i := 1)).symm

private theorem boundaryRightToLastHorn :
    boundary.ι (0 : Fin 2) ≫ boundaryToLastHorn.{w} 1 =
      stdSimplex.δ (1 : Fin 2) ≫ horn₂₂.ι₁₂ := by
  change _ = stdSimplex.δ (1 : Fin 2) ≫ horn.ι (Fin.last 2) 0 (by decide)
  rw [← cancel_mono (horn 2 (Fin.last 2)).ι, Category.assoc, boundaryToLastHorn_comp_ι,
    boundary.ι_ι_assoc, Category.assoc, horn.ι_ι]
  exact CosimplicialObject.δ_comp_δ stdSimplex (i := 0) (j := 1) (by decide)

/-- The glued horn extends the given boundary map with the same labelled
first and second vertices. -/
theorem lastHornTwo_restrict {x y z : C}
    (p : (x ⟶[CompactlyGeneratedWeakHausdorff.{u}] z).obj)
    (q : (y ⟶[CompactlyGeneratedWeakHausdorff.{u}] z).obj)
    (f : (∂Δ[1] : SSet.{max u v}) ⟶ topologicalNerve C)
    (hx : boundary.ι (1 : Fin 2) ≫ f = (nerveVertexEquiv C).symm x)
    (hy : boundary.ι (0 : Fin 2) ≫ f = (nerveVertexEquiv C).symm y) :
    boundaryToLastHorn 1 ≫ lastHornTwo p q = f := by
  apply boundary.hom_ext
  intro i
  fin_cases i
  · change boundary.ι (0 : Fin 2) ≫ _ = _
    rw [← Category.assoc, boundaryRightToLastHorn, Category.assoc, lastHornTwo_right,
      nerveEdge_source]
    exact hy.symm
  · change boundary.ι (1 : Fin 2) ≫ _ = _
    rw [← Category.assoc, boundaryLeftToLastHorn, Category.assoc, lastHornTwo_left,
      nerveEdge_source]
    exact hx.symm

/-- The two-vertex boundary extends to the actual last horn of the two-simplex
whenever every pair has a common receiving object with arrows into it. -/
theorem extend_boundaryToLastHorn_one
    (hC : ∀ x y : C, ∃ z : C,
      Nonempty (x ⟶[CompactlyGeneratedWeakHausdorff.{u}] z).obj ∧
        Nonempty (y ⟶[CompactlyGeneratedWeakHausdorff.{u}] z).obj)
    (f : (∂Δ[1] : SSet.{max u v}) ⟶ topologicalNerve C) :
    ∃ g : (Λ[2, Fin.last 2] : SSet.{max u v}) ⟶ topologicalNerve C,
      boundaryToLastHorn 1 ≫ g = f := by
  let a := boundary.ι (1 : Fin 2) ≫ f
  let b := boundary.ι (0 : Fin 2) ≫ f
  obtain ⟨z, ⟨p⟩, ⟨q⟩⟩ := hC (nerveVertexEquiv C a) (nerveVertexEquiv C b)
  exact ⟨lastHornTwo p q, lastHornTwo_restrict p q f
    ((nerveVertexEquiv C).symm_apply_apply a).symm
    ((nerveVertexEquiv C).symm_apply_apply b).symm⟩

end

end HigherToposTheory.TopologicalCategory
