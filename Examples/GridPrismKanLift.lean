import HigherToposTheory.Chapter1.GridPrismKanLift

open HigherToposTheory HigherToposTheory.RealizedGrid
open CategoryTheory Limits SSet Opposite MonoidalCategory CartesianMonoidalCategory
open HomotopicalAlgebra LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

-- Both endpoints of every interval grid lift against an arbitrary Kan fibration.
example (n : ℕ) (b : Bool) {E B : SSet.{u}} (p : E ⟶ B) [Fibration p] :
    HasLiftingProperty (SSet.const (nodeVertex (endpointNode n b)) :
      (Δ[0] : SSet.{u}) ⟶ intervalGrid n) p :=
  anodyneExtensions_endpoint n b p ((fibration_iff p).mp inferInstance)

-- The lift, its upper end and the descent input in dimensions 0, 1 and 2.
section Instances

variable {K L : SSet.{u}} {n : ℕ} {q : K ⟶ L}

example [Fibration q] {a : (simplicialCubeBoundary 0 : SSet) ⟶ K} {b : simplicialCube 0 ⟶ L}
    (P : GridPrism n q a b) :
    ∃ M : intervalGrid n ⊗ cubicalGrid n 0 ⟶ K, gridEnd n _ false ≫ M = P.lower ∧
      intervalGrid n ◁ (gridBoundary n 0).ι ≫ M = P.sides ≫ a ∧ M ≫ q = P.prism :=
  P.exists_prismLift

example [Fibration q] {a : (simplicialCubeBoundary 1 : SSet) ⟶ K} {b : simplicialCube 1 ⟶ L}
    (P : GridPrism n q a b) :
    ∃ l : cubicalGrid n 1 ⟶ K, (gridBoundary n 1).ι ≫ l = gridEnd n _ true ≫ P.sides ≫ a ∧
      l ≫ q = P.upper ≫ b :=
  P.exists_upperLift

-- The upper end is the end of the lift, with the side and top equations.
example [Fibration q] {a : (simplicialCubeBoundary 2 : SSet) ⟶ K} {b : simplicialCube 2 ⟶ L}
    (P : GridPrism n q a b) :
    ∃ M : intervalGrid n ⊗ cubicalGrid n 2 ⟶ K, gridEnd n _ false ≫ M = P.lower ∧
      (gridBoundary n 2).ι ≫ gridEnd n _ true ≫ M = gridEnd n _ true ≫ P.sides ≫ a ∧
      (gridEnd n _ true ≫ M) ≫ q = P.upper ≫ b := by
  obtain ⟨M, h₀, hs, hq⟩ := P.exists_prismLift
  exact ⟨M, h₀, P.upperEnd_lift hs hq⟩

-- The exact `hl` input of `hasLift_of_kanClass_pair`, with `w` from the upper corner.
example [K.KanComplex] [L.KanComplex] [Fibration q] {a : (simplicialCubeBoundary 2 : SSet) ⟶ K}
    {b : simplicialCube 2 ⟶ L} (P : GridPrism n q a b)
    (sq : CommSq a (simplicialCubeBoundary 2).ι q b)
    (hs : IsIso (toKanHomotopyCategory.map (gridEnd n _ true ≫ P.sides)))
    (ht : IsIso (toKanHomotopyCategory.map P.upper)) : sq.HasLift := by
  obtain ⟨l, hl, hq⟩ := P.exists_upperLift
  exact hasLift_of_kanClass_pair (simplicialCubeBoundary 2).ι (gridBoundary n 2).ι q
    (gridEnd n _ true ≫ P.sides) P.upper P.upper_corner hs ht sq
    ⟨l, hl.trans (Category.assoc _ _ _).symm, hq⟩

example [K.KanComplex] [L.KanComplex] [Fibration q] {a : (simplicialCubeBoundary 1 : SSet) ⟶ K}
    {b : simplicialCube 1 ⟶ L} (P : GridPrism n q a b)
    (sq : CommSq a (simplicialCubeBoundary 1).ι q b)
    (hs : IsIso (toKanHomotopyCategory.map (gridEnd n _ true ≫ P.sides)))
    (ht : IsIso (toKanHomotopyCategory.map P.upper)) : sq.HasLift :=
  P.hasLift_of_kanClass sq hs ht

end Instances

-- In dimension zero both boundaries are empty, so a prism is a path in the
-- target with a lifted initial vertex and a chosen final vertex.
section Dimension0

private theorem empty_gridBoundary (n : ℕ) {m : SimplexCategoryᵒᵖ}
    (x : (gridBoundary.{u} n 0 : SSet).obj m) : False := by
  simpa [gridBoundary] using x.2

private theorem ext_side {n : ℕ} {Z : SSet.{u}}
    (f g : intervalGrid n ⊗ (gridBoundary n 0 : SSet) ⟶ Z) : f = g := by
  apply SSet.hom_ext
  intro m
  apply ConcreteCategory.hom_ext
  intro x
  exact (empty_gridBoundary n x.2).elim

private theorem ext_corner {n : ℕ} {Z : SSet.{u}} (f g : (gridBoundary n 0 : SSet) ⟶ Z) :
    f = g := by
  apply SSet.hom_ext
  intro m
  apply ConcreteCategory.hom_ext
  intro x
  exact (empty_gridBoundary n x).elim

private noncomputable def gridPrismZero {K L : SSet.{u}} (n : ℕ) (q : K ⟶ L)
    (a : (simplicialCubeBoundary 0 : SSet) ⟶ K) (b : simplicialCube 0 ⟶ L)
    (prism : intervalGrid n ⊗ cubicalGrid n 0 ⟶ L) (lower : cubicalGrid n 0 ⟶ K)
    (upper : cubicalGrid n 0 ⟶ simplicialCube 0)
    (bottom : gridEnd n _ false ≫ prism = lower ≫ q) (top : gridEnd n _ true ≫ prism = upper ≫ b) :
    GridPrism n q a b where
  prism := prism
  lower := lower
  upper := upper
  sides := snd _ _ ≫ (Subcomplex.isInitialBot (X := cubicalGrid n 0)).to _
  bottom := bottom
  top := top
  side := ext_side _ _
  bottom_corner := ext_corner _ _
  top_corner := ext_corner _ _
  faces := preservesGridFaces_zero _

private theorem const_ne (n : ℕ) :
    (SSet.const (nodeVertex (endpointNode n false)) : (Δ[0] : SSet.{u}) ⟶ intervalGrid n) ≠
      SSet.const (nodeVertex (endpointNode n true)) := by
  intro e
  let y : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have h : endpointNode n false = endpointNode n true := by
    have := congrArg
      (fun f : (Δ[0] : SSet.{u}) ⟶ intervalGrid n => intervalSimplexNode (f.app (op ⦋0⦌) y) 0) e
    simpa only [intervalSimplexNode_const] using this
  have h' := congrArg nodeCoordinate h
  rw [nodeCoordinate_endpoint, nodeCoordinate_endpoint] at h'
  exact zero_ne_one (α := unitInterval) h'

/-- The vertex of the cube in dimension zero. -/
private noncomputable def cubeVertex : (cubicalGrid.{u} n 0 ⟶ simplicialCube 0) :=
  SSet.const (nerveEquiv.symm (⊥ : Set (ULift.{u} (Fin 0))))

-- Failure case: the initial endpoint `q` of the grid is not a fibration. The
-- identity path of the grid is a grid prism over it with no strict lift.
example (n : ℕ) :
    let q : (Δ[0] : SSet.{u}) ⟶ intervalGrid n := SSet.const (nodeVertex (endpointNode n false))
    ∃ (a : (simplicialCubeBoundary 0 : SSet) ⟶ Δ[0]) (b : simplicialCube 0 ⟶ intervalGrid n)
      (P : GridPrism n q a b), ¬ ∃ M : intervalGrid n ⊗ cubicalGrid n 0 ⟶ Δ[0], M ≫ q = P.prism := by
  intro q
  have h₀ : IsInitial (simplicialCubeBoundary.{u} 0 : SSet) := by
    rw [show simplicialCubeBoundary.{u} 0 = ⊥ by simp [simplicialCubeBoundary]]
    exact Subcomplex.isInitialBot
  let b : simplicialCube 0 ⟶ intervalGrid n := SSet.const (nodeVertex (endpointNode n true))
  refine ⟨h₀.to _, b, gridPrismZero n q _ b (fst _ _) (𝟙 _) cubeVertex
    (by simp [q]) (by simp [b, SSet.comp_const]), ?_⟩
  rintro ⟨M, hM⟩
  apply const_ne.{u} n
  have h := congrArg (gridEnd n _ true ≫ ·) hM
  simp only [q, SSet.comp_const] at h
  exact h.trans (gridEnd_fst _ _ _)

-- Non-injective Kan fibration over the non-Kan interval grid: the projection
-- away from the singular complex of the unit interval lifts the identity path.
example (n : ℕ) (x : (TopCat.toSSet.obj (TopCat.of unitInterval)) _⦋0⦌) :
    let F := TopCat.toSSet.obj (TopCat.of unitInterval)
    ∃ M : intervalGrid.{0} n ⊗ cubicalGrid n 0 ⟶ intervalGrid n ⨯ F,
      M ≫ prod.fst = fst _ _ ∧
        gridEnd n _ false ≫ M = prod.lift (SSet.const (nodeVertex (endpointNode n false)))
          (SSet.const x) := by
  intro F
  have : F.KanComplex := singularSet_kanComplex _
  have : (fibrations SSet.{0}).IsStableUnderBaseChange := by
    rw [modelCategoryQuillen.fibrations_eq]
    infer_instance
  let q : intervalGrid.{0} n ⨯ F ⟶ intervalGrid n := prod.fst
  have h₀ : IsInitial (simplicialCubeBoundary.{0} 0 : SSet) := by
    rw [show simplicialCubeBoundary.{0} 0 = ⊥ by simp [simplicialCubeBoundary]]
    exact Subcomplex.isInitialBot
  let b : simplicialCube 0 ⟶ intervalGrid n := SSet.const (nodeVertex (endpointNode n true))
  let P := gridPrismZero n q (h₀.to _) b (fst _ _)
    (prod.lift (SSet.const (nodeVertex (endpointNode n false))) (SSet.const x)) cubeVertex
    (by simp [q]) (by simp [b, SSet.comp_const])
  obtain ⟨M, h₀, -, hq⟩ := P.exists_prismLift
  exact ⟨M, hq, h₀⟩

end Dimension0
