/-
The diagram-map construction and its functoriality proofs adapt
[`CovariantMappingSimplexFunctoriality.lean`](https://github.com/higher-category-formalization/lean-formalizations/blob/add9228c0df77a23adcc9653d123929c556bdde1/LeanFormalizations/Quasicategories/CovariantMappingSimplexFunctoriality.lean).
Copyright (c) 2026 The lean-formalizations contributors.
The adapted portions are licensed under Apache-2.0
(see LICENSES/lean-formalizations-Apache-2.0.txt).
-/

module

public import HigherToposTheory.Chapter3.CartesianMappingSimplexOpposite
public import LeanFormalizations.Quasicategories.CovariantMappingSimplexCategoricalEquivalence

import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite

/-!
# Functoriality of Cartesian mapping simplices

In [HTT Remark 3.2.2.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=198)
(April 2017, p. 180), a map of contravariant diagrams acts on the fiber
coordinate over the last vertex of a simplex. The opposite comparison
identifies this map with the established covariant diagram map.
-/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

public section

universe u

namespace HigherToposTheory

variable {n : ℕ} {D E F : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u}}

set_option backward.isDefEq.respectTransparency false in
/-- A map of diagrams acts at the last vertex and retains the base simplex. -/
@[expose] def cartesianMappingSimplexDiagramMap (η : D ⟶ E) :
    cartesianMappingSimplex D ⟶ cartesianMappingSimplex E where
  app m := ↾fun ⟨f, x⟩ ↦ ⟨f, (η.app (op (mappingSimplexLastVertex f))).app m x⟩
  naturality {m m'} r := by
    apply ConcreteCategory.hom_ext
    rintro ⟨f, x⟩
    refine Sigma.ext rfl (heq_of_eq ?_)
    let i := op (mappingSimplexLastVertex f)
    let j := op (mappingSimplexLastVertex (r.unop ≫ f))
    let a := cartesianMappingSimplexLastVertexMap r f
    change (η.app j).app m' ((D.map a).app m' ((D.obj i).map r x)) =
      (E.map a).app m' ((E.obj i).map r ((η.app i).app m x))
    have h := congrArg (fun k : D.obj i ⟶ E.obj j ↦ k.app m') (η.naturality a)
    calc
      _ = (E.map a).app m' ((η.app i).app m' ((D.obj i).map r x)) :=
        ConcreteCategory.congr_hom h ((D.obj i).map r x)
      _ = _ := congrArg ((E.map a).app m') (ConcreteCategory.congr_hom ((η.app i).naturality r) x)

@[simp]
theorem cartesianMappingSimplexDiagramMap_app {m : SimplexCategoryᵒᵖ}
    (η : D ⟶ E) (f : m.unop ⟶ ⦋n⦌)
    (x : (D.obj (op (mappingSimplexLastVertex f))).obj m) :
    (cartesianMappingSimplexDiagramMap η).app m ⟨f, x⟩ =
      ⟨f, (η.app (op (mappingSimplexLastVertex f))).app m x⟩ := rfl

@[simp]
theorem cartesianMappingSimplexDiagramMap_id (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u}) :
    cartesianMappingSimplexDiagramMap (𝟙 D) = 𝟙 (cartesianMappingSimplex D) := by
  ext m x
  rcases x with ⟨f, x⟩
  rfl

@[simp]
theorem cartesianMappingSimplexDiagramMap_comp (η : D ⟶ E) (θ : E ⟶ F) :
    cartesianMappingSimplexDiagramMap (η ≫ θ) =
      cartesianMappingSimplexDiagramMap η ≫ cartesianMappingSimplexDiagramMap θ := by
  ext m x
  rcases x with ⟨f, x⟩
  rfl

@[reassoc (attr := simp)]
theorem cartesianMappingSimplexDiagramMap_projection (η : D ⟶ E) :
    cartesianMappingSimplexDiagramMap η ≫ cartesianMappingSimplexProjection E =
      cartesianMappingSimplexProjection D := by
  ext m x
  rcases x with ⟨f, x⟩
  rfl

/-- The diagram map after reversing the finite ordinal and taking opposite fibers. -/
abbrev cartesianMappingSimplexCovariantDiagramMap (η : D ⟶ E) :
    cartesianMappingSimplexCovariantDiagram D ⟶ cartesianMappingSimplexCovariantDiagram E :=
  Functor.whiskerLeft (mappingSimplexReverse n) (Functor.whiskerRight η SSet.opFunctor)

private theorem diagramMap_cast {i j : Fin (n + 1)} (h : i = j)
    (η : D ⟶ E) (m : SimplexCategoryᵒᵖ) (x : (D.obj (op i)).obj m) :
    cast (congrArg (fun k ↦ (E.obj (op k)).obj m) h) ((η.app (op i)).app m x) =
      (η.app (op j)).app m (cast (congrArg (fun k ↦ (D.obj (op k)).obj m) h) x) := by
  subst j
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The opposite comparison identifies the two actual diagram maps. -/
@[reassoc]
theorem cartesianMappingSimplexDiagramMap_opposite (η : D ⟶ E) :
    cartesianMappingSimplexDiagramMap η ≫ (cartesianMappingSimplexOppositeIso E).hom =
      (cartesianMappingSimplexOppositeIso D).hom ≫ SSet.opFunctor.map
        (covariantMappingSimplexDiagramMap (cartesianMappingSimplexCovariantDiagramMap η)) := by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  rintro ⟨f, x⟩
  dsimp only [NatTrans.comp_app, types_comp_apply]
  apply SSet.opObjEquiv.injective
  rw [cartesianMappingSimplexDiagramMap_app, cartesianMappingSimplexOppositeIso_hom_app]
  have h := cartesianMappingSimplexOppositeIso_hom_app D f x
  change _ = (covariantMappingSimplexDiagramMap (cartesianMappingSimplexCovariantDiagramMap η)).app _
    (SSet.opObjEquiv ((cartesianMappingSimplexOppositeIso D).hom.app m ⟨f, x⟩))
  rw [h]
  refine Sigma.ext rfl (heq_of_eq ?_)
  exact congrArg SSet.opObjEquiv.symm (diagramMap_cast (mappingSimplexFirstVertex_rev f).symm η m x)

/-- A map of diagrams preserves the printed last-fiber marking. -/
@[expose] def markedCartesianMappingSimplexDiagramMap (η : D ⟶ E) :
    markedCartesianMappingSimplex D ⟶ markedCartesianMappingSimplex E where
  hom := cartesianMappingSimplexDiagramMap η
  map_mem {e} he := by
    let equiv : ((Δ[1] : SSet.{u}) ⟶ cartesianMappingSimplex D) ≃
        (cartesianMappingSimplex D) _⦋1⦌ := SSet.yonedaEquiv
    obtain ⟨⟨f, x⟩, rfl⟩ := equiv.symm.surjective e
    let k := η.app (op (mappingSimplexLastVertex f))
    change equiv.symm ⟨f, x⟩ ∈ cartesianMappingSimplexMarkedEdges D at he
    have hx := (cartesianMappingSimplexMarkedEdges_yonedaEquiv_symm D f x).1 he
    change equiv.symm ⟨f, x⟩ ≫ cartesianMappingSimplexDiagramMap η ∈
      cartesianMappingSimplexMarkedEdges E
    have h : SSet.yonedaEquiv (equiv.symm ⟨f, x⟩ ≫ cartesianMappingSimplexDiagramMap η) =
        ⟨f, k.app _ x⟩ := by
      rw [SSet.yonedaEquiv_comp, show SSet.yonedaEquiv (equiv.symm ⟨f, x⟩) =
        ⟨f, x⟩ from equiv.apply_symm_apply _, cartesianMappingSimplexDiagramMap_app]
    rw [← SSet.yonedaEquiv.symm_apply_apply (equiv.symm ⟨f, x⟩ ≫ _), h,
      cartesianMappingSimplexMarkedEdges_yonedaEquiv_symm]
    obtain ⟨j, hj, g, hg, y, rfl⟩ := (SSet.mem_degenerate_iff _ _).1 hx
    exact (SSet.mem_degenerate_iff _ _).2 ⟨j, hj, g, hg, k.app _ y,
      (ConcreteCategory.congr_hom (k.naturality g.op) y).symm⟩

/-- HTT Remark 3.2.2.5. An objectwise categorical equivalence induces a
categorical equivalence on the printed mapping simplices. -/
theorem categoricalEquivalences_cartesianMappingSimplexDiagramMap (η : D ⟶ E)
    (hη : ∀ i, categoricalEquivalences (η.app i)) :
    categoricalEquivalences (cartesianMappingSimplexDiagramMap η) := by
  let η' := cartesianMappingSimplexCovariantDiagramMap η
  have hη' (i : Fin (n + 1)) : categoricalEquivalences (η'.app i) :=
    (categoricalEquivalences_op_iff _).2 (hη ((mappingSimplexReverse n).obj i))
  let e : Arrow.mk (cartesianMappingSimplexDiagramMap η) ≅
      Arrow.mk (SSet.opFunctor.map (covariantMappingSimplexDiagramMap η')) :=
    Arrow.isoMk (cartesianMappingSimplexOppositeIso D) (cartesianMappingSimplexOppositeIso E)
      (cartesianMappingSimplexDiagramMap_opposite η).symm
  exact (categoricalEquivalences.arrow_mk_iso_iff e).2
    ((categoricalEquivalences_op_iff _).2
      (categoricalEquivalences_covariantMappingSimplexDiagramMap η' hη'))

end HigherToposTheory
