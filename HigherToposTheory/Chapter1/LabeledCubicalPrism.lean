module

public import HigherToposTheory.Chapter1.LabeledCubeSection
public import HigherToposTheory.Chapter1.LabeledGeometricEquivalence
public import HigherToposTheory.Chapter1.RealizedBooleanCube
public import HigherToposTheory.Chapter1.RelativeCubicalLifting

/-!
# A labeled prism with prescribed cubical boundary

For the geometric input to the first factor in HTT 2.2.4.1 via 2.2.3.7,
apply relative cubical lifting directly to the map of labeled resolutions.
This produces a single prism with fixed sides for subsequent approximation.
No simplicial lift or comparison with Kan weak equivalences is asserted here.
-/

public section

open CategoryTheory SSet
open scoped Topology unitInterval Simplicial

universe u

namespace HigherToposTheory.LabeledSimplicialResolution

open RealizedBooleanCube

variable {d : ℕ} {K L A : SSet.{u}}

/-- The prescribed map on any embedded subobject is recovered strictly. -/
@[reassoc]
theorem cubeSection_map_counit (i : A ⟶ simplicialCube d) [Mono i] (a : A ⟶ K) :
    cubeSection i ≫ functor.map a ≫ counit.app K = a := by
  rw [counit.naturality, cubeSection_counit_assoc]
  rfl

theorem realized_cubeSection_map_counit (i : A ⟶ simplicialCube d) [Mono i]
    (a : A ⟶ K) (z : |A|) :
    toTop.map (counit.app K) (toTop.map (cubeSection i ≫ functor.map a) z) = toTop.map a z := by
  rw [← toTop.map_comp_apply, Category.assoc, cubeSection_map_counit]

/-- The labeled boundary data and prescribed labeled top form a strict square. -/
theorem cubeSection_commSq (q : K ⟶ L) (a : (simplicialCubeBoundary d : SSet) ⟶ K)
    (b : simplicialCube d ⟶ L) (sq : CommSq a (simplicialCubeBoundary d).ι q b) :
    CommSq (cubeSection (simplicialCubeBoundary d).ι ≫ functor.map a)
      (simplicialCubeBoundary d).ι (functor.map q)
      (cubeSection (𝟙 (simplicialCube d)) ≫ functor.map b) := by
  let i := (simplicialCubeBoundary.{u} d).ι
  constructor
  rw [Category.assoc, ← functor.map_comp, sq.w, functor.map_comp,
    cubeSection_naturality_assoc i (𝟙 _) i (Category.comp_id _)]

/-- Every cubical square against a geometric weak equivalence admits a
continuous lift in the labeled source up to a homotopy in the labeled target,
stationary on the entire prescribed boundary. This includes the point cube. -/
theorem exists_labeledCubicalPrism (q : K ⟶ L) (a : (simplicialCubeBoundary d : SSet) ⟶ K)
    (b : simplicialCube d ⟶ L) (sq : CommSq a (simplicialCubeBoundary d).ι q b)
    (hq : simplicialGeometricWeakEquivalences q) :
    ∃ (c : C(Fin d → I, |functor.obj K|)) (P : C(I × (Fin d → I), |functor.obj L|)),
      (∀ z, c (homeo d (toTop.map (simplicialCubeBoundary d).ι z)) =
        toTop.map (cubeSection (simplicialCubeBoundary d).ι ≫ functor.map a) z) ∧
      (∀ z, P (0, z) = toTop.map (functor.map q) (c z)) ∧
      (∀ z, P (1, homeo d z) = toTop.map (cubeSection (𝟙 (simplicialCube d)) ≫ functor.map b) z) ∧
      (∀ s z, P (s, homeo d (toTop.map (simplicialCubeBoundary d).ι z)) =
        toTop.map (cubeSection (simplicialCubeBoundary d).ι ≫ functor.map (a ≫ q)) z) := by
  let i := (simplicialCubeBoundary.{u} d).ι
  let f := (toTop.map (functor.map q)).hom
  let a' := (toTop.map (cubeSection i ≫ functor.map a)).hom.comp
    ⟨(boundaryHomeo.{u} d).symm, (boundaryHomeo d).symm.continuous⟩
  let b' := (toTop.map (cubeSection (𝟙 (simplicialCube d)) ≫ functor.map b)).hom.comp
    ⟨(homeo.{u} d).symm, (homeo d).symm.continuous⟩
  have ha (z : |(simplicialCubeBoundary.{u} d : SSet)|) :
      a' (boundaryHomeo d z) = toTop.map (cubeSection i ≫ functor.map a) z := by
    exact congrArg (toTop.map (cubeSection i ≫ functor.map a)) ((boundaryHomeo d).symm_apply_apply z)
  have hb (z : |simplicialCube.{u} d|) :
      b' (homeo d z) = toTop.map (cubeSection (𝟙 (simplicialCube d)) ≫ functor.map b) z := by
    exact congrArg (toTop.map (cubeSection (𝟙 (simplicialCube d)) ≫ functor.map b))
      ((homeo d).symm_apply_apply z)
  have comm (t : Cube.boundary (Fin d)) : b' t = f (a' t) := by
    obtain ⟨z, rfl⟩ := (boundaryHomeo.{u} d).surjective t
    rw [ha, boundaryHomeo_apply, hb, ← toTop.map_comp_apply, ← (cubeSection_commSq q a b sq).w,
      toTop.map_comp_apply]
  have hf : IsWeakHomotopyEquivalence f := (map_geometricWeakEquivalence_iff q).mpr hq
  obtain ⟨c, hc, ⟨P⟩⟩ := IsWeakHomotopyEquivalence.lift_cube hf a' b' comm
  refine ⟨c, P.toContinuousMap, ?_,
    P.apply_zero, fun z => (P.apply_one _).trans (hb z), ?_⟩
  · intro z
    rw [← boundaryHomeo_apply]
    exact (hc (boundaryHomeo d z)).trans (ha z)
  intro s z
  rw [← boundaryHomeo_apply]
  refine (P.eq_fst s (boundaryHomeo d z).prop).trans ?_
  change toTop.map (functor.map q) (c (boundaryHomeo d z)) = _
  rw [hc, ha, ← toTop.map_comp_apply, Category.assoc, functor.map_comp]

end HigherToposTheory.LabeledSimplicialResolution
