import HigherToposTheory.Chapter2.CartesianOvercategories

/-!
Narrow-import regressions for HTT Propositions 2.4.3.1 and 2.4.3.2. Run with
`lake env lean -DwarningAsError=true tests/CartesianOvercategoriesImports.lean` after building the
Book.
-/

open CategoryTheory Limits HigherToposTheory SSet
open LeanFormalizations.Quasicategories (IsCocartesianEdge opEdgeMap)
open scoped Simplicial

universe u

namespace CartesianOvercategoriesImportTests

noncomputable section

variable {K C D : SSet.{u}}

/-! The relative projection `C_{/q} ⟶ C ×_D D_{/pq}`. -/

-- Proposition 2.1.2.1: `p'` is an inner fibration.
example (q : K ⟶ C) (p : C ⟶ D) [InnerFibration p] :
    InnerFibration (simplicialOvercategoryPostcomp q p) :=
  inferInstance

/-! Proposition 2.4.3.1. -/

/-! The comparison of Cartesian edges along a map of Cartesian fibrations. -/

/-! Proposition 2.4.3.2. -/

-- Assertion (i), for every map and every coCartesian edge.
example (q : K ⟶ C) (p : C ⟶ D) (x : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory q)
    (e : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory (q ≫ p)) {g : (Δ[1] : SSet.{u}) ⟶ C}
    (hg : IsCocartesianEdge p g)
    (hgx : stdSimplex.δ (1 : Fin 2) ≫ g = x ≫ simplicialOvercategoryProjection q)
    (hge : g ≫ p = e ≫ simplicialOvercategoryProjection (q ≫ p))
    (hxe : x ≫ simplicialOvercategoryPostcomp q p = stdSimplex.δ (1 : Fin 2) ≫ e) :
    ∃ f : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory q,
      stdSimplex.δ (1 : Fin 2) ≫ f = x ∧ f ≫ simplicialOvercategoryPostcomp q p = e ∧
        f ≫ simplicialOvercategoryProjection q = g :=
  exists_simplicialOvercategoryPostcomp_of_isCocartesianEdge q p x e hg hgx hge hxe

-- Assertion (ii), for every map.
example (q : K ⟶ C) (p : C ⟶ D) (f : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory q)
    (hf : IsCocartesianEdge p (f ≫ simplicialOvercategoryProjection q)) :
    IsCocartesianEdge (simplicialOvercategoryPostcomp q p) f :=
  isCocartesianEdge_simplicialOvercategoryPostcomp_of_isCocartesianEdge q p f hf

-- (2), with the shared coCartesian edges.
example {p : C ⟶ D} (hp : IsCocartesianFibration p) (q : K ⟶ C)
    (f : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory q) :
    IsCocartesianEdge (simplicialOvercategoryPostcomp q p) f ↔
      IsCocartesianEdge p (f ≫ simplicialOvercategoryProjection q) :=
  hp.isCocartesianEdge_simplicialOvercategoryPostcomp_iff q f

end

end CartesianOvercategoriesImportTests

example : List Lean.Name := [
  ``HigherToposTheory.simplicialOvercategoryRelativeProjection_fst,
  ``HigherToposTheory.simplicialOvercategoryRelativeProjection_snd,
  ``HigherToposTheory.isRightFibration_simplicialOvercategoryRelativeProjection,
  ``HigherToposTheory.isCartesianEdge_simplicialOvercategoryPostcomp_of_isCartesianEdge,
  ``HigherToposTheory.IsCartesianFibration.exists_isCartesianEdge_simplicialOvercategoryPostcomp,
  ``HigherToposTheory.IsCartesianFibration.isCartesianFibration_simplicialOvercategoryPostcomp,
  ``HigherToposTheory.IsCartesianFibration.isCartesianEdge_simplicialOvercategoryPostcomp_iff,
  ``HigherToposTheory.exists_triangle_of_isCartesianEdge,
  ``HigherToposTheory.IsCartesianFibration.isCartesianEdge_comp_of_comp_eq_const,
  ``HigherToposTheory.IsCartesianFibration.isCartesianEdge_comp_of_forall_exists,
  ``HigherToposTheory.IsCocartesianFibration.isCocartesianFibration_simplicialOvercategoryPostcomp,
  ``HigherToposTheory.IsCocartesianFibration.isCartesianEdge_op_simplicialOvercategoryPostcomp_iff]
