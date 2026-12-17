import HigherToposTheory.Chapter1.SimplicialLocalizedVertices
import HigherToposTheory.Chapter1.SimultaneousGridPrism

open HigherToposTheory HigherToposTheory.RealizedGrid HigherToposTheory.RealizedBooleanCube
open CategoryTheory SSet Opposite MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial Topology unitInterval

universe u

-- q forgets the entire varying coordinate on the boundary of the square.
-- Keep the lower corner equation before q, and separate all opposite faces
-- of the approximating top map, including degenerate boundary simplices.
example :
    let i := (simplicialCubeBoundary.{u} 2).ι
    let q : (Δ[1] : SSet.{u}) ⟶ Δ[0] := SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1))
    let a := i ≫ projection 0
    ∃ (n : ℕ) (R : GridPrism n q a (projection 0 ≫ q)),
      ((gridBoundary n 2).ι ≫ R.lower = gridEnd n _ false ≫ R.sides ≫ a) ∧
      (∀ (j : Fin 2) (m : ℕ) (x y : (cubicalGrid.{u} n 1) _⦋m⦌),
        (gridFace n 1 j false ≫ R.upper).app _ x ≠
          (gridFace n 1 j true ≫ R.upper).app _ y) := by
  intro i q a
  have sq : CommSq a i q (projection 0 ≫ q) := ⟨Category.assoc _ _ _⟩
  obtain ⟨n, ⟨R⟩⟩ := exists_gridPrism q a _ sq
    (simplicialGeometricWeakEquivalences_stdSimplex q)
  refine ⟨n, R, R.bottom_corner, ?_⟩
  intro j m x y e
  let z := realizationPoint ((gridFace n 1 j true ≫ R.upper).app _ y) (.single 0)
  have hz (b : Bool) (w : (cubicalGrid.{u} n 1) _⦋m⦌)
      (h : (gridFace n 1 j b ≫ R.upper).app _ w = (gridFace n 1 j true ≫ R.upper).app _ y) :
      homeo 2 z j = RealizedPrism.endpoint b := by
    have hf := (preservesGridFaces_succ R.upper).mp R.faces j b
    have hw : (gridFace n 1 j true ≫ R.upper).app _ y ∈ (face j b).obj _ := hf _ ⟨w, h⟩
    have hr : z ∈ Set.range (toTop.map (face j b).ι) := by
      refine ⟨realizationPoint ⟨_, hw⟩ (.single 0), ?_⟩
      rw [realizationPoint_naturality]
      rfl
    rw [range_face] at hr
    exact hr
  exact zero_ne_one (α := I) ((hz false x e).symm.trans (hz true y rfl))

-- In dimension zero the two prescribed endpoints can be different.
example :
    ∃ (n : ℕ) (P : intervalGrid.{u} n ⊗ cubicalGrid n 0 ⟶ Δ[1]),
      gridEnd n _ false ≫ P ≠ gridEnd n _ true ≫ P := by
  let q := stdSimplex.δ.{u} (n := 0) 1
  let v := stdSimplex.δ.{u} (n := 0) 0
  let i := (simplicialCubeBoundary.{u} 0).ι
  let a := i ≫ simplicialCubeToSimplex 0
  let b := simplicialCubeToSimplex.{u} 0 ≫ v
  have sq : CommSq a i q b := by
    have h : Limits.IsInitial (simplicialCubeBoundary.{u} 0 : SSet) := by
      rw [show simplicialCubeBoundary.{u} 0 = ⊥ by simp [simplicialCubeBoundary]]
      exact Subcomplex.isInitialBot
    exact ⟨h.hom_ext _ _⟩
  obtain ⟨n, ⟨R⟩⟩ := exists_gridPrism q a b sq (simplicialGeometricWeakEquivalences_stdSimplex q)
  refine ⟨n, R.prism, ?_⟩
  rw [R.bottom, R.top]
  intro e
  simp only [q, b, v, stdSimplex.δ_one_eq_const, stdSimplex.δ_zero_eq_const, SSet.comp_const] at e
  let x : (cubicalGrid.{u} n 0) _⦋0⦌ := stdSimplex.obj₀Equiv.symm (0 : Fin 1)
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋0⦌)) x
  exact zero_ne_one (α := Fin 2) (congrArg (fun y : (Δ[1] : SSet.{u}) _⦋0⦌ => y 0) h)

-- Degenerating a common boundary simplex before the corner comparison
-- gives the same value as degenerating the chosen side after applying a.
example {K L : SSet.{u}} {n d : ℕ}
    {q : K ⟶ L} {a : (simplicialCubeBoundary d : SSet) ⟶ K} {b : simplicialCube d ⟶ L}
    (R : GridPrism n q a b) {m : ℕ} (j : Fin (m + 1)) :
    (gridBoundary n d : SSet).map (SimplexCategory.σ j).op ≫
      ((gridBoundary n d).ι ≫ R.lower).app (op ⦋m + 1⦌) =
    (gridEnd n _ false ≫ R.sides ≫ a).app (op ⦋m⦌) ≫ K.map (SimplexCategory.σ j).op := by
  rw [R.bottom_corner]
  exact (gridEnd n _ false ≫ R.sides ≫ a).naturality _
