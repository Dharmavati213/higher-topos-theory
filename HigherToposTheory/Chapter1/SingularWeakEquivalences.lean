module

public import HigherToposTheory.Chapter1.SingularEvaluationComparison
public import HigherToposTheory.Chapter1.SimplicialGeometricComponents
public import HigherToposTheory.Chapter1.GeometricHomotopyEnrichment
public import HigherToposTheory.Chapter1.TopologicalNerve
import HigherToposTheory.Chapter1.GeometricHomotopyPoints

/-!
# Weak equivalences for the realization–singular adjunction

The actual unit is a simplicial geometric weak equivalence by the realized
triangle. The counit naturality square shows that the ordinary singular
functor preserves and reflects geometric weak equivalences. The same
comparison holds for the actual singular functor of compactly generated
weakly Hausdorff spaces. These are map-level comparisons from
[HTT p. 19](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=37), used towards
[Remark 1.2.10.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=61).
-/

public section

open CategoryTheory SSet Simplicial
open scoped unitInterval Topology Topology.Homotopy

universe u

namespace HigherToposTheory

/-- The actual unit of the ordinary realization–singular adjunction is a
geometric weak equivalence of simplicial sets. -/
theorem simplicialGeometricWeakEquivalences_unit (S : SSet.{u}) :
    simplicialGeometricWeakEquivalences (sSetTopAdj.unit.app S) := by
  change IsWeakHomotopyEquivalence (toTop.map (sSetTopAdj.unit.app S)).hom
  apply ((singularEvaluationCounit_isWeakHomotopyEquivalence _).comp_left_iff _).mp
  have h : (sSetTopAdj.counit.app |S|).hom.comp (toTop.map (sSetTopAdj.unit.app S)).hom =
      ContinuousMap.id |S| := congrArg TopCat.Hom.hom (sSetTopAdj.left_triangle_components S)
  rw [h]
  exact isWeakHomotopyEquivalence_id _

/-- The ordinary singular functor preserves and reflects weak homotopy
equivalences of the actual maps. -/
theorem singular_map_weakEquivalence_iff {X Y : TopCat.{u}} (f : X ⟶ Y) :
    simplicialGeometricWeakEquivalences (TopCat.toSSet.map f) ↔ IsWeakHomotopyEquivalence f.hom := by
  let eX := sSetTopAdj.counit.app X
  let eY := sSetTopAdj.counit.app Y
  let sf := toTop.map (TopCat.toSSet.map f)
  have h : eY.hom.comp sf.hom = f.hom.comp eX.hom :=
    congrArg TopCat.Hom.hom (sSetTopAdj.counit.naturality f)
  calc
    simplicialGeometricWeakEquivalences (TopCat.toSSet.map f) ↔
        IsWeakHomotopyEquivalence (eY.hom.comp sf.hom) :=
      ((singularEvaluationCounit_isWeakHomotopyEquivalence Y).comp_left_iff sf.hom).symm
    _ ↔ IsWeakHomotopyEquivalence (f.hom.comp eX.hom) := by rw [h]
    _ ↔ IsWeakHomotopyEquivalence f.hom :=
      (singularEvaluationCounit_isWeakHomotopyEquivalence X).comp_right_iff_of_surjective
        (singularEvaluationCounit_surjective X) f.hom

/-- An isomorphism of ordinary spaces is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_of_isIso {X Y : TopCat.{u}} (f : X ⟶ Y) [IsIso f] :
    IsWeakHomotopyEquivalence f.hom := by
  let g := inv f
  have hgf : g.hom.comp f.hom = ContinuousMap.id X := congrArg TopCat.Hom.hom (IsIso.hom_inv_id f)
  have hfg (y : Y) : f (g y) = y := ConcreteCategory.congr_hom (IsIso.inv_hom_id f) y
  have hc : IsWeakHomotopyEquivalence (g.hom.comp f.hom) := hgf.symm ▸ isWeakHomotopyEquivalence_id X
  have hs : Function.Surjective f := fun y => ⟨g y, hfg y⟩
  constructor
  · refine ⟨?_, ?_⟩
    · have h := hc.1.injective
      rw [zerothHomotopyMap_comp] at h
      exact h.of_comp
    · intro a
      induction a with
      | mk y =>
        obtain ⟨x, rfl⟩ := hs y
        exact ⟨ZerothHomotopy.mk x, rfl⟩
  · intro x n
    refine ⟨?_, ?_⟩
    · have h := (hc.2 x n).injective
      rw [homotopyGroupMap_comp, MonoidHom.coe_comp] at h
      exact h.of_comp
    · intro a
      obtain ⟨q⟩ := a
      have hx : g (f x) = x := ConcreteCategory.congr_hom (IsIso.hom_inv_id f) x
      let p : GenLoop (Fin (n + 1)) X x :=
        ⟨g.hom.comp q.val, fun t ht => (congrArg g (GenLoop.boundary q t ht)).trans hx⟩
      refine ⟨⟦p⟧, ?_⟩
      rw [homotopyGroupMap_mk]
      exact congrArg (fun a : GenLoop (Fin (n + 1)) Y (f x) =>
        (⟦a⟧ : π_ (n + 1) Y (f x))) (GenLoop.ext _ _ fun t => hfg (q t))

/-- Singular weak equivalence detection on CGWH uses the actual singular
functor of the enriched category and its canonical underlying comparison. -/
theorem cgSingular_weakEquivalence_iff {X Y : CompactlyGeneratedWeakHausdorff.{u}} (f : X ⟶ Y) :
    simplicialGeometricWeakEquivalences (cgSingular.map f) ↔ cgWeakEquivalences f := by
  let e : cgSingular.{u} ≅ cgForgetToTop ⋙ TopCat.toSSet := cgSingularIso
  let f₀ := cgForgetToTop.map f
  let sf := toTop.map (cgSingular.map f)
  let tf := toTop.map (TopCat.toSSet.map f₀)
  let α := toTop.map (e.hom.app X)
  let β := toTop.map (e.hom.app Y)
  have h : β.hom.comp sf.hom = tf.hom.comp α.hom := by
    have hn := congrArg (fun k => (toTop.map k).hom) (e.hom.naturality f)
    rwa [Functor.map_comp, Functor.map_comp] at hn
  have hα : IsWeakHomotopyEquivalence α.hom := isWeakHomotopyEquivalence_of_isIso α
  have hβ : IsWeakHomotopyEquivalence β.hom := isWeakHomotopyEquivalence_of_isIso β
  have hs : Function.Surjective α := (ConcreteCategory.bijective_of_isIso α).2
  calc
    simplicialGeometricWeakEquivalences (cgSingular.map f) ↔ IsWeakHomotopyEquivalence (β.hom.comp sf.hom) :=
      (hβ.comp_left_iff sf.hom).symm
    _ ↔ IsWeakHomotopyEquivalence (tf.hom.comp α.hom) := by rw [h]
    _ ↔ IsWeakHomotopyEquivalence tf.hom := hα.comp_right_iff_of_surjective hs tf.hom
    _ ↔ cgWeakEquivalences f := (singular_map_weakEquivalence_iff f₀).trans (cgWeakEquivalences_iff f).symm

end HigherToposTheory
