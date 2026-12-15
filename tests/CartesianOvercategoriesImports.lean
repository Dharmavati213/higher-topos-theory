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

example (q : K ⟶ C) (p : C ⟶ D) :
    simplicialOvercategoryRelativeProjection q p ≫ pullback.fst _ _ =
      simplicialOvercategoryProjection q :=
  simplicialOvercategoryRelativeProjection_fst q p

example (q : K ⟶ C) (p : C ⟶ D) :
    simplicialOvercategoryRelativeProjection q p ≫ pullback.snd _ _ =
      simplicialOvercategoryPostcomp q p :=
  simplicialOvercategoryRelativeProjection_snd q p

example (q : K ⟶ C) (p : C ⟶ D) [InnerFibration p] :
    IsRightFibration (simplicialOvercategoryRelativeProjection q p) :=
  isRightFibration_simplicialOvercategoryRelativeProjection q p

-- Proposition 2.1.2.1: `p'` is an inner fibration.
example (q : K ⟶ C) (p : C ⟶ D) [InnerFibration p] :
    InnerFibration (simplicialOvercategoryPostcomp q p) :=
  inferInstance

/-! Proposition 2.4.3.1. -/

-- Assertion (ii), for every inner fibration.
example (q : K ⟶ C) (p : C ⟶ D) [InnerFibration p]
    (f : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory q)
    (hf : IsCartesianEdge p (f ≫ simplicialOvercategoryProjection q)) :
    IsCartesianEdge (simplicialOvercategoryPostcomp q p) f :=
  isCartesianEdge_simplicialOvercategoryPostcomp_of_isCartesianEdge q p f hf

-- Assertion (i).
example {p : C ⟶ D} (hp : IsCartesianFibration p) (q : K ⟶ C)
    (y : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory q)
    (e : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory (q ≫ p))
    (he : y ≫ simplicialOvercategoryPostcomp q p = stdSimplex.δ (0 : Fin 2) ≫ e) :
    ∃ f : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory q,
      stdSimplex.δ (0 : Fin 2) ≫ f = y ∧ f ≫ simplicialOvercategoryPostcomp q p = e ∧
        IsCartesianEdge (simplicialOvercategoryPostcomp q p) f ∧
          IsCartesianEdge p (f ≫ simplicialOvercategoryProjection q) :=
  hp.exists_isCartesianEdge_simplicialOvercategoryPostcomp q y e he

-- (1).
example {p : C ⟶ D} (hp : IsCartesianFibration p) (q : K ⟶ C) :
    IsCartesianFibration (simplicialOvercategoryPostcomp q p) :=
  hp.isCartesianFibration_simplicialOvercategoryPostcomp q

-- (2).
example {p : C ⟶ D} (hp : IsCartesianFibration p) (q : K ⟶ C)
    (f : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory q) :
    IsCartesianEdge (simplicialOvercategoryPostcomp q p) f ↔
      IsCartesianEdge p (f ≫ simplicialOvercategoryProjection q) :=
  hp.isCartesianEdge_simplicialOvercategoryPostcomp_iff q f

/-! The comparison of Cartesian edges along a map of Cartesian fibrations. -/

example {X S : SSet.{u}} (p : X ⟶ S) {c e : (Δ[1] : SSet.{u}) ⟶ X} (hc : IsCartesianEdge p c)
    (htgt : stdSimplex.δ (0 : Fin 2) ≫ c = stdSimplex.δ 0 ≫ e) (hbase : c ≫ p = e ≫ p) :
    ∃ t : (Δ[2] : SSet.{u}) ⟶ X, stdSimplex.δ 0 ≫ t = c ∧ stdSimplex.δ 1 ≫ t = e ∧
      t ≫ p = stdSimplex.σ 0 ≫ e ≫ p :=
  exists_triangle_of_isCartesianEdge p hc htgt hbase

example {X T : SSet.{u}} {P : X ⟶ T} [InnerFibration P] {p : C ⟶ D}
    (hp : IsCartesianFibration p) {F : X ⟶ C} {G : T ⟶ D} (w : F ≫ p = P ≫ G)
    {u : (Δ[1] : SSet.{u}) ⟶ X} {t : (Δ[0] : SSet.{u}) ⟶ T} (hu : IsCartesianEdge P u)
    (hut : u ≫ P = stdSimplex.σ 0 ≫ t) : IsCartesianEdge p (u ≫ F) :=
  hp.isCartesianEdge_comp_of_comp_eq_const w hu hut

example {X T : SSet.{u}} {P : X ⟶ T} (hP : IsCartesianFibration P) {p : C ⟶ D}
    (hp : IsCartesianFibration p) {F : X ⟶ C} {G : T ⟶ D} (w : F ≫ p = P ≫ G)
    (hlift : ∀ (y : (Δ[0] : SSet.{u}) ⟶ X) (e : (Δ[1] : SSet.{u}) ⟶ T),
      y ≫ P = stdSimplex.δ (0 : Fin 2) ≫ e →
      ∃ f₁ : (Δ[1] : SSet.{u}) ⟶ X, stdSimplex.δ (0 : Fin 2) ≫ f₁ = y ∧ f₁ ≫ P = e ∧
        IsCartesianEdge P f₁ ∧ IsCartesianEdge p (f₁ ≫ F))
    {f : (Δ[1] : SSet.{u}) ⟶ X} (hf : IsCartesianEdge P f) : IsCartesianEdge p (f ≫ F) :=
  hP.isCartesianEdge_comp_of_forall_exists hp w hlift hf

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

-- (1).
example {p : C ⟶ D} (hp : IsCocartesianFibration p) (q : K ⟶ C) :
    IsCocartesianFibration (simplicialOvercategoryPostcomp q p) :=
  hp.isCocartesianFibration_simplicialOvercategoryPostcomp q

-- (2), with the shared coCartesian edges.
example {p : C ⟶ D} (hp : IsCocartesianFibration p) (q : K ⟶ C)
    (f : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory q) :
    IsCocartesianEdge (simplicialOvercategoryPostcomp q p) f ↔
      IsCocartesianEdge p (f ≫ simplicialOvercategoryProjection q) :=
  hp.isCocartesianEdge_simplicialOvercategoryPostcomp_iff q f

-- (2), with the source's coCartesian edges: Cartesian edges of the opposite.
example {p : C ⟶ D} (hp : IsCocartesianFibration p) (q : K ⟶ C)
    (f : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory q) :
    IsCartesianEdge (opFunctor.map (simplicialOvercategoryPostcomp q p)) (opEdgeMap f) ↔
      IsCartesianEdge (opFunctor.map p) (opEdgeMap (f ≫ simplicialOvercategoryProjection q)) :=
  hp.isCartesianEdge_op_simplicialOvercategoryPostcomp_iff q f

end

end CartesianOvercategoriesImportTests
