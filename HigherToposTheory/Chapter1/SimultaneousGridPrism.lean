module

public import HigherToposTheory.Chapter1.GridPrismApproximation
import all HigherToposTheory.Chapter1.GridPrismApproximation

/-!
# Simultaneous simplicial approximation on a cubical prism

For the geometric comparison behind HTT 2.2.3.7, choose positive labels
just once on the whole prism. The same labels approximate the lift in the
source, the prescribed top in the Boolean cube and all sides in its boundary.
The lower corner must agree already in the source. This is the input to a
subsequent simplicial lifting problem, without a Kan assumption here.
-/

public section

open CategoryTheory SSet Opposite MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial Topology unitInterval

universe u

namespace HigherToposTheory.RealizedGrid

open LabeledSimplicialResolution RealizedBooleanCube

noncomputable section

variable {K L : SSet.{u}} {n d : ℕ}

private def cubePoint (n d : ℕ) :
    C(|cubicalGrid.{u} n d|, |simplicialCube d|) :=
  ⟨fun z => (homeo d).symm (gridCoordinates n d z),
    (homeo d).symm.continuous.comp (gridCoordinates n d).continuous⟩

private def boundaryPoint (n d : ℕ) : C(|(gridBoundary.{u} n d : SSet)|,
    |(simplicialCubeBoundary d : SSet)|) := by
  let i := (gridBoundary.{u} n d).ι
  have hm (z : |(gridBoundary.{u} n d : SSet)|) :
      gridCoordinates n d (toTop.map i z) ∈ Cube.boundary (Fin d) := by
    change toTop.map i z ∈ cubicalHomeomorph n d ⁻¹' Cube.boundary (Fin d)
    rw [← range_realization_gridBoundary]
    exact ⟨z, rfl⟩
  exact ⟨fun z => (boundaryHomeo d).symm ⟨_, hm z⟩, (boundaryHomeo d).symm.continuous.comp
    (((gridCoordinates n d).continuous.comp (toTop.map i).hom.continuous).subtype_mk hm)⟩

private theorem boundaryPoint_apply (z : |(gridBoundary.{u} n d : SSet)|) :
    homeo d (toTop.map (simplicialCubeBoundary d).ι (boundaryPoint n d z)) =
      gridCoordinates n d (toTop.map (gridBoundary n d).ι z) := by
  rw [← boundaryHomeo_apply]
  exact congrArg Subtype.val ((boundaryHomeo d).apply_symm_apply _)

private def topValue (n d : ℕ) :
    C(|cubicalGrid.{u} n d|, |functor.obj (simplicialCube d)|) :=
  (toTop.map (cubeSection (𝟙 (simplicialCube d)))).hom.comp (cubePoint n d)

private def sideValue (n d : ℕ) : C(|intervalGrid.{u} n ⊗ (gridBoundary n d : SSet)|,
    |functor.obj (simplicialCubeBoundary d)|) :=
  (toTop.map (cubeSection (simplicialCubeBoundary d).ι)).hom.comp
    ((boundaryPoint n d).comp (toTop.map (snd _ _)).hom)

private theorem sideValue_end (b : Bool) (z : |(gridBoundary.{u} n d : SSet)|) :
    sideValue n d (toTop.map (gridEnd n _ b) z) =
      toTop.map (cubeSection (simplicialCubeBoundary d).ι) (boundaryPoint n d z) := by
  change toTop.map _ (boundaryPoint n d (toTop.map (snd _ _) (toTop.map (gridEnd n _ b) z))) = _
  rw [← toTop.map_comp_apply, gridEnd_snd, toTop.map_id]
  rfl

private theorem corner_top (z : |(gridBoundary.{u} n d : SSet)|) :
    toTop.map (functor.map (simplicialCubeBoundary d).ι)
        (sideValue n d (toTop.map (gridEnd n _ true) z)) =
      topValue n d (toTop.map (gridBoundary n d).ι z) := by
  rw [sideValue_end, ← toTop.map_comp_apply,
    cubeSection_naturality (simplicialCubeBoundary d).ι (𝟙 _) (simplicialCubeBoundary d).ι
      (Category.comp_id _), toTop.map_comp_apply]
  apply congrArg (toTop.map (cubeSection (𝟙 (simplicialCube d))))
  apply (homeo d).injective
  rw [boundaryPoint_apply]
  exact ((homeo d).apply_symm_apply _).symm

private theorem top_faces (A : PositiveLabels _ (topValue.{u} n d)) :
    PreservesGridFaces n d A.approximation := by
  cases d with
  | zero => trivial
  | succ d =>
    intro i b
    apply A.range_approximation_le
    intro z
    let j := (face.{u} i b).ι
    have h : cubePoint n (d + 1) (toTop.map (gridFace n d i b) z) ∈
        Set.range (toTop.map (face i b).ι) := by
      rw [range_face]
      change homeo (d + 1) ((homeo (d + 1)).symm
        (cubicalHomeomorph n (d + 1) (toTop.map (gridFace n d i b) z))) i = _
      rw [Homeomorph.apply_symm_apply, cubicalHomeomorph_face, Fin.insertNth_apply_same]
    obtain ⟨y, hy⟩ := h
    refine ⟨toTop.map (cubeSection j) y, ?_⟩
    rw [← toTop.map_comp_apply, cubeSection_naturality j (𝟙 _) j (Category.comp_id _),
      toTop.map_comp_apply, hy]
    rfl

private theorem corner_labels {g : C(|intervalGrid.{u} n ⊗ cubicalGrid n d|, |functor.obj L|)}
    (A : PositiveLabels _ g) (b : Bool) {m : SimplexCategory}
    (x : (gridBoundary n d : SSet.{u}).obj (op m)) :
    A.label ((intervalGrid n ◁ (gridBoundary n d).ι).app _ ((gridEnd n _ b).app _ x)) =
      A.label ((gridEnd n _ b).app _ ((gridBoundary n d).ι.app _ x)) := by
  exact congrArg A.label (ConcreteCategory.congr_hom
    (NatTrans.congr_app (gridEnd_naturality n (gridBoundary n d).ι b) (op m)) x)

/-- A geometric weak equivalence admits a simultaneous simplicial grid
prism against any cubical boundary square. One grid suffices for the
bottom, the top, every side, both corners and all coordinate faces. -/
theorem exists_gridPrism (q : K ⟶ L) (a : (simplicialCubeBoundary d : SSet) ⟶ K)
    (b : simplicialCube d ⟶ L) (sq : CommSq a (simplicialCubeBoundary d).ι q b)
    (hq : simplicialGeometricWeakEquivalences q) :
    ∃ n, Nonempty (GridPrism n q a b) := by
  obtain ⟨c, P, hc, h₀, h₁, hs⟩ := exists_labeledCubicalPrism q a b sq hq
  obtain ⟨n, ⟨A⟩⟩ := exists_prismLabels P
  let g := P.comp (prismCoordinates.{u} n d)
  let k := c.comp (gridCoordinates.{u} n d)
  let i := (gridBoundary.{u} n d).ι
  have bottom (z : |cubicalGrid.{u} n d|) :
      toTop.map (functor.map q) (k z) = g (toTop.map (gridEnd n _ false) z) := by
    simp only [g, ContinuousMap.comp_apply, prismCoordinates_end]
    exact (h₀ _).symm
  have top (z : |cubicalGrid.{u} n d|) :
      toTop.map (functor.map b) (topValue n d z) = g (toTop.map (gridEnd n _ true) z) := by
    have e := h₁ (cubePoint n d z)
    change P (1, homeo d ((homeo d).symm (gridCoordinates n d z))) = _ at e
    rw [Homeomorph.apply_symm_apply, toTop.map_comp_apply] at e
    simp only [g, ContinuousMap.comp_apply, prismCoordinates_end]
    exact e.symm
  have side (z : |intervalGrid.{u} n ⊗ (gridBoundary n d : SSet)|) :
      toTop.map (functor.map (a ≫ q)) (sideValue n d z) = g (toTop.map (intervalGrid n ◁ i) z) := by
    let t := prismCoordinates n d (toTop.map (intervalGrid n ◁ i) z)
    have e := hs t.1 (boundaryPoint n d (toTop.map (snd _ _) z))
    rw [boundaryPoint_apply, ← prismCoordinates_side, toTop.map_comp_apply] at e
    exact e.symm
  let R := A.pull (gridEnd n _ false) q bottom
  let T := A.pull (gridEnd n _ true) b top
  let S := A.pull (intervalGrid n ◁ i) (a ≫ q) side
  refine ⟨n, ⟨⟨A.approximation, R.approximation, T.approximation, S.approximation,
    (A.pull_approximation _ _ bottom).symm, (A.pull_approximation _ _ top).symm, ?_, ?_, ?_,
    top_faces T⟩⟩⟩
  · exact (A.pull_approximation _ _ side).symm
  · symm
    refine S.approximation_compare R _ _ a ?_ ?_
    · intro m x
      unfold S R
      rw [PositiveLabels.pull_label, PositiveLabels.pull_label]
      exact corner_labels A false x
    intro z
    have e := hc (boundaryPoint n d z)
    rw [boundaryPoint_apply, toTop.map_comp_apply] at e
    rw [sideValue_end]
    exact e.symm
  · symm
    refine S.approximation_compare T _ _ _ ?_ corner_top
    intro m x
    unfold S T
    rw [PositiveLabels.pull_label, PositiveLabels.pull_label]
    exact corner_labels A true x

end
end HigherToposTheory.RealizedGrid
