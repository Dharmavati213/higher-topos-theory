module

public import HigherToposTheory.Chapter7.PostnikovDiagonalConnectivity
import all HigherToposTheory.Chapter6.ConstantConeShapes
import all HigherToposTheory.Chapter7.KSheafLocality
import all HigherToposTheory.Chapter7.PostnikovDiagonalTower
import all HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter5.FactorizationLocalization
import HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism

/-!
# The steps of the diagonal tower

In the proof of [HTT Proposition 7.2.1.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=738)
(April 9, 2017, printed p. 720) the step `G(j + 1) ⟶ G(j)` of the diagonal tower
`G(a) = F(∞) ×_{F(a)} F(∞)` is a base change of the diagonal of `F(j + 1) ⟶ F(j)`. This file
prepares that comparison.

## Main results

* `IsLimitDiagram.nonempty_iso_coneVertex`: the cone points of two limit cones over the same
  diagram are isomorphic in the homotopy category.
* `diagonalStepCube j`: a cube `(Δ¹ × Δ¹) × Δ¹ ⟶ N(ℤ_{≥ 0}^∞)^op` whose composite with a tower `F`
  is a cospan of squares `S₀ ⟶ S₂ ⟵ S₀` with `S₀` the square `F(∞) ⟶ F(∞)` over
  `F(j + 1) ⟶ F(j + 1)` and `S₂` the square `F(j + 1) ⟶ F(j)` over itself. Its pointwise pullback is
  the square `F(∞) ×_{F(j+1)} F(∞) ⟶ F(∞) ×_{F(j)} F(∞)` over the diagonal
  `F(j + 1) ⟶ F(j + 1) ×_{F(j)} F(j + 1)`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift lift_whiskerLeft lift_whiskerRight comp_lift)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

open KSheafLocality

noncomputable section

variable {C S : SSet.{u}}

/-- **Uniqueness of limits.** The cone points of two limit cones over the same diagram are
isomorphic in the homotopy category. -/
theorem IsLimitDiagram.nonempty_iso_coneVertex [C.Quasicategory]
    {q q' : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C} (hlim : IsLimitDiagram q)
    (hlim' : IsLimitDiagram q') (h : simplicialJoinInr _ _ ≫ q = simplicialJoinInr _ _ ≫ q') :
    Nonempty (HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q)) ≅
      HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q'))) := by
  let p := simplicialJoinInr (Δ[0] : SSet.{u}) S ≫ q
  let : (simplicialOvercategory p).Quasicategory := quasicategory_simplicialOvercategory p
  have hw := isFinal_coneVertex_of_eq hlim (rfl : simplicialJoinInr _ _ ≫ q = p)
  have hw' := isFinal_coneVertex_of_eq hlim' h.symm
  obtain ⟨ht⟩ := ((isTruncatedObject_neg_two_iff_isHFinal _).1
    ((isTruncatedObject_neg_two_iff_isFinal _).2 hw)).isTerminal_homotopyCategory
  obtain ⟨ht'⟩ := ((isTruncatedObject_neg_two_iff_isHFinal _).1
    ((isTruncatedObject_neg_two_iff_isFinal _).2 hw')).isTerminal_homotopyCategory
  have hproj (r : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C) (hr : simplicialJoinInr _ _ ≫ r = p) :
      (simplicialOvercategoryProjection p).app (op ⦋0⦌)
        ((simplicialOvercategoryVertexEquiv p).symm ⟨r, hr⟩) =
          SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ r) := by
    rw [simplicialOvercategoryVertexEquiv_symm_apply, ← SSet.yonedaEquiv_comp,
      simplicialOvercategoryProjection_homEquiv, Equiv.apply_symm_apply]
  have e := (SSet.hoFunctor.map (simplicialOvercategoryProjection p)).toFunctor.mapIso
    (ht.uniqueUpToIso ht')
  rw [← hproj q rfl, ← hproj q' h.symm]
  exact ⟨e⟩

/-! ### The cube of indices -/

local notation "iv" => SSet.stdSimplex.obj₀Equiv.symm

/-- The value at `(x, y, κ)` of the cube of indices: for `κ = 0` the square
`∞ ⟶ ∞, j + 1 ⟶ j + 1` (depending on `y`), for `κ = 1` the square `j + 1 ⟶ j` (depending on `x`). -/
def diagonalStepIndex (j : ℕ) (x y κ : Fin 2) : postnikovPoset.{u} :=
  if κ = 0 then (if y = 0 then ⊤ else ((ULift.up (j + 1) : ULift.{u} ℕ) : postnikovPoset.{u}))
  else (if x = 0 then ((ULift.up (j + 1) : ULift.{u} ℕ) : postnikovPoset.{u})
    else ((ULift.up j : ULift.{u} ℕ) : postnikovPoset.{u}))

private theorem diagonalStepIndex_anti (j : ℕ) {x y κ x' y' κ' : Fin 2} (hx : x ≤ x') (hy : y ≤ y')
    (hκ : κ ≤ κ') : diagonalStepIndex.{u} j x' y' κ' ≤ diagonalStepIndex.{u} j x y κ := by
  unfold diagonalStepIndex
  fin_cases x <;> fin_cases y <;> fin_cases κ <;> fin_cases x' <;> fin_cases y' <;> fin_cases κ' <;>
    simp_all

/-- The cube of indices as a functor. -/
def diagonalStepFunctor (j : ℕ) :
    SquarePoset.{u} × ULift.{u} (Fin 2) ⥤ postnikovPoset.{u}ᵒᵖ where
  obj p := op (diagonalStepIndex j p.1.down.1 p.1.down.2 p.2.down)
  map f := (homOfLE (diagonalStepIndex_anti j (leOfHom f.1).1 (leOfHom f.1).2
    (ULift.up_le.1 (leOfHom f.2)))).op
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- The cube of indices `(Δ¹ × Δ¹) × Δ¹ ⟶ N(ℤ_{≥ 0}^∞)^op`. -/
def diagonalStepCube (j : ℕ) :
    ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ (Δ[1] : SSet.{u}) ⟶ postnikovIndex.{u} :=
  (squareIsoNerve.hom ⊗ₘ (stdSimplex.isoNerve.{u} 1).hom) ≫
    (nerveProdIso _ _).inv ≫ nerveMap (diagonalStepFunctor j) ≫ (nerveOpIso _).hom

theorem diagonalStepCube_vertex (j : ℕ) (x y κ : Fin 2) :
    (diagonalStepCube.{u} j).app (op ⦋0⦌) ((iv x, iv y), iv κ) =
      postnikovIndexVertexOf (diagonalStepIndex j x y κ) := by
  rw [← postnikovIndexVertex_eq_iff]
  change (opObjEquiv ((nerveOpIso _).hom.app (op ⦋0⦌) _)).obj 0 = _
  refine (nerveOpIso_hom_app_obj (n := 0) (i := 0) ..).trans ?_
  fin_cases x <;> fin_cases y <;> fin_cases κ <;> rfl

private theorem iv_cases (a : (Δ[1] : SSet.{u}) _⦋0⦌) : ∃ x : Fin 2, a = iv x :=
  ⟨_, (Equiv.symm_apply_apply _ a).symm⟩

private theorem postnikovIndexEdge_app {b a : postnikovPoset.{u}} (h : b ≤ a) (t : Fin 2) :
    (postnikovIndexEdge h).app (op ⦋0⦌) (iv t) = postnikovIndexVertexOf (if t = 0 then a else b) := by
  fin_cases t
  · exact postnikovIndexEdge_zero h
  · exact postnikovIndexEdge_one h

/-- For `κ = 0` the cube is the edge `∞ ⟶ j + 1` along the second coordinate. -/
theorem lift_const_zero_comp_diagonalStepCube (j : ℕ) :
    lift (𝟙 _) (SSet.const (iv 0)) ≫ diagonalStepCube.{u} j =
      snd (Δ[1] : SSet.{u}) Δ[1] ≫ postnikovIndexEdge
        (le_top : ((ULift.up (j + 1) : ULift.{u} ℕ) : postnikovPoset.{u}) ≤ ⊤) := by
  apply nerveOp_hom_ext_of_thin
  rintro ⟨a, b⟩
  obtain ⟨x, rfl⟩ := iv_cases a
  obtain ⟨y, rfl⟩ := iv_cases b
  change (diagonalStepCube j).app _ ((iv x, iv y), iv 0) = (postnikovIndexEdge _).app _ (iv y)
  rw [diagonalStepCube_vertex, postnikovIndexEdge_app]
  fin_cases y <;> rfl

/-- For `κ = 1` the cube is the edge `j + 1 ⟶ j` along the first coordinate. -/
theorem lift_const_one_comp_diagonalStepCube (j : ℕ) :
    lift (𝟙 _) (SSet.const (iv 1)) ≫ diagonalStepCube.{u} j =
      fst (Δ[1] : SSet.{u}) Δ[1] ≫ postnikovNatToNatEdge j.le_succ := by
  apply nerveOp_hom_ext_of_thin
  rintro ⟨a, b⟩
  obtain ⟨x, rfl⟩ := iv_cases a
  obtain ⟨y, rfl⟩ := iv_cases b
  change (diagonalStepCube j).app _ ((iv x, iv y), iv 1) = (postnikovIndexEdge _).app _ (iv x)
  rw [diagonalStepCube_vertex, postnikovIndexEdge_app]
  fin_cases x <;> fin_cases y <;> rfl

private theorem postnikovTopHomotopy_app (v : postnikovIndex.{u} _⦋0⦌) (κ : Fin 2) :
    postnikovTopHomotopy.{u}.app (op ⦋0⦌) (v, iv κ) = if κ = 0 then postnikovTopVertex.{u} else v := by
  fin_cases κ
  · exact congrArg (fun f ↦ f.app (op ⦋0⦌) v) lift_const_zero_comp_postnikovTopHomotopy
  · exact congrArg (fun f ↦ f.app (op ⦋0⦌) v) lift_const_one_comp_postnikovTopHomotopy

/-- Along the first coordinate at `y = 0`, the cube is the homotopy from `∞` restricted to the
edge `j + 1 ⟶ j`. -/
theorem whiskerRight_diagonalStepCube (j : ℕ) :
    ((SSet.ι₀ : (Δ[1] : SSet.{u}) ⟶ _) ▷ (Δ[1] : SSet.{u})) ≫ diagonalStepCube.{u} j =
      (postnikovNatToNatEdge j.le_succ ▷ (Δ[1] : SSet.{u})) ≫ postnikovTopHomotopy.{u} := by
  apply nerveOp_hom_ext_of_thin
  rintro ⟨a, b⟩
  obtain ⟨x, rfl⟩ := iv_cases a
  obtain ⟨κ, rfl⟩ := iv_cases b
  change (diagonalStepCube j).app _ ((iv x, iv 0), iv κ) =
    postnikovTopHomotopy.{u}.app _ ((postnikovIndexEdge _).app _ (iv x), iv κ)
  rw [diagonalStepCube_vertex, postnikovIndexEdge_app, postnikovTopHomotopy_app]
  fin_cases x <;> fin_cases κ <;> rfl

/-- At the corner `(0, 1)` the cube is constant at `j + 1`. -/
theorem lift_const_corner01_comp_diagonalStepCube (j : ℕ) :
    lift (SSet.const ((iv 0, iv 1) : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌)) (𝟙 _) ≫
      diagonalStepCube.{u} j = SSet.const (postnikovNatVertex.{u} (j + 1)) := by
  apply nerveOp_hom_ext_of_thin
  intro b
  obtain ⟨κ, rfl⟩ := iv_cases b
  change (diagonalStepCube j).app _ ((iv 0, iv 1), iv κ) = _
  rw [diagonalStepCube_vertex]
  fin_cases κ <;> rfl

/-- At the corner `(1, 1)` the cube is the edge `j + 1 ⟶ j`. -/
theorem lift_const_corner11_comp_diagonalStepCube (j : ℕ) :
    lift (SSet.const ((iv 1, iv 1) : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌)) (𝟙 _) ≫
      diagonalStepCube.{u} j = postnikovNatToNatEdge j.le_succ := by
  apply nerveOp_hom_ext_of_thin
  intro b
  obtain ⟨κ, rfl⟩ := iv_cases b
  change (diagonalStepCube j).app _ ((iv 1, iv 1), iv κ) = (postnikovIndexEdge _).app _ (iv κ)
  rw [diagonalStepCube_vertex, postnikovIndexEdge_app]
  fin_cases κ <;> rfl

/-! ### The cospan of squares and its pointwise pullback -/

variable {X : SSet.{u}}

/-- Squares with two parallel equivalences along the first factor are pullback squares. This is
the exact statement `isPullbackSquare_of_isEquivalenceEdge_ι` of Book PR #1147 (by another
contributor), specialized to `X`; we take it as an explicit hypothesis. -/
def PullbackOfParallelEquivalences (X : SSet.{u}) : Prop :=
  ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X, IsEquivalenceEdge (SSet.ι₀ ≫ σ) →
    IsEquivalenceEdge (SSet.ι₁ ≫ σ) → IsPullbackSquare σ

/-- A square constant along the first factor is a pullback square. -/
theorem PullbackOfParallelEquivalences.isPullbackSquare_snd [X.Quasicategory]
    (hEq : PullbackOfParallelEquivalences X) (e : (Δ[1] : SSet.{u}) ⟶ X) :
    IsPullbackSquare (snd (Δ[1] : SSet.{u}) Δ[1] ≫ e) := by
  apply hEq
  · rw [← Category.assoc, SSet.ι₀_snd, SSet.const_comp]
    exact isEquivalenceEdge_const _
  · rw [← Category.assoc, SSet.ι₁_snd, SSet.const_comp]
    exact isEquivalenceEdge_const _

/-- A square constant along the second factor is a pullback square. -/
theorem PullbackOfParallelEquivalences.isPullbackSquare_fst [X.Quasicategory]
    (hEq : PullbackOfParallelEquivalences X) (e : (Δ[1] : SSet.{u}) ⟶ X) :
    IsPullbackSquare (fst (Δ[1] : SSet.{u}) Δ[1] ≫ e) := by
  rw [← isPullbackSquare_swap, ← Category.assoc]
  have h : (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ fst _ _ = snd _ _ := rfl
  rw [h]
  exact hEq.isPullbackSquare_snd e

/-- The cospan `S₀ ⟶ S₂ ⟵ S₀` of squares of the tower `F` at `j`. -/
def diagonalStepDiagram (F : postnikovIndex.{u} ⟶ X) (j : ℕ) :
    (Λ[2, 2] : SSet.{u}) ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj X :=
  curry ((((Δ[1] : SSet.{u}) ⊗ Δ[1]) ◁ (Λ[2, 2].ι ≫ stdSimplex.map (SimplexCategory.σ 0))) ≫
    diagonalStepCube.{u} j ≫ F)

theorem diagonalStepDiagram_vertex (F : postnikovIndex.{u} ⟶ X) (j : ℕ)
    (k : (Λ[2, 2] : SSet.{u}) _⦋0⦌) :
    (functionSpaceVertexEquiv _ X).symm ((diagonalStepDiagram F j).app (op ⦋0⦌) k) =
      lift (𝟙 _) (SSet.const ((Λ[2, 2].ι ≫ stdSimplex.map (SimplexCategory.σ 0)).app (op ⦋0⦌) k)) ≫
        diagonalStepCube.{u} j ≫ F := by
  rw [← slice_uncurry, diagonalStepDiagram, uncurry_curry, ← Category.assoc, lift_whiskerLeft,
    SSet.const_comp]

theorem diagonalStepDiagram_comp_evalAtVertex (F : postnikovIndex.{u} ⟶ X) (j : ℕ)
    (v : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌) :
    diagonalStepDiagram F j ≫ evalAtVertex v X =
      Λ[2, 2].ι ≫ stdSimplex.map (SimplexCategory.σ 0) ≫
        (lift (SSet.const v) (𝟙 _) ≫ diagonalStepCube.{u} j) ≫ F := by
  rw [comp_evalAtVertex, diagonalStepDiagram, uncurry_curry, ← Category.assoc,
    lift_whiskerLeft, Category.id_comp]
  have h : lift (SSet.const v) (Λ[2, 2].ι ≫ stdSimplex.map (SimplexCategory.σ 0)) =
      (Λ[2, 2].ι ≫ stdSimplex.map (SimplexCategory.σ 0)) ≫ lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u})) := by
    rw [comp_lift, SSet.comp_const, Category.comp_id]
  rw [h]
  simp only [Category.assoc]

/-- The squares of the cospan are pullback squares. -/
theorem isPullbackSquare_diagonalStepDiagram_vertex [X.Quasicategory]
    (hEq : PullbackOfParallelEquivalences X) (F : postnikovIndex.{u} ⟶ X) (j : ℕ)
    (k : (Λ[2, 2] : SSet.{u}) _⦋0⦌) :
    IsPullbackSquare ((functionSpaceVertexEquiv _ X).symm ((diagonalStepDiagram F j).app (op ⦋0⦌) k)) := by
  rw [diagonalStepDiagram_vertex]
  obtain ⟨κ, hκ⟩ := iv_cases ((Λ[2, 2].ι ≫ stdSimplex.map (SimplexCategory.σ 0)).app (op ⦋0⦌) k)
  rw [hκ]
  fin_cases κ
  · rw [← Category.assoc, show ((⟨0, by omega⟩ : Fin 2)) = 0 from rfl,
      lift_const_zero_comp_diagonalStepCube, Category.assoc]
    exact hEq.isPullbackSquare_snd _
  · rw [← Category.assoc, show ((⟨1, by omega⟩ : Fin 2)) = 1 from rfl,
      lift_const_one_comp_diagonalStepCube, Category.assoc]
    exact hEq.isPullbackSquare_fst _

/-- **The square of pullbacks.** The cone point of a pointwise pullback of the cospan of squares is
a pullback square (limits commute with limits). -/
theorem isPullbackSquare_diagonalStepConePoint [X.Quasicategory]
    (hEq : PullbackOfParallelEquivalences X) (F : postnikovIndex.{u} ⟶ X) (j : ℕ)
    {q : simplicialLeftCone (Λ[2, 2] : SSet.{u}) ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj X}
    (hq : simplicialLeftConeDiagram.app _ ≫ q = diagonalStepDiagram F j)
    (hpt : ∀ v, IsLimitDiagram (q ≫ evalAtVertex v X)) :
    IsPullbackSquare ((functionSpaceVertexEquiv _ X).symm
      (q.app (op ⦋0⦌) (simplicialLeftConeVertex _))) := by
  refine isLimitDiagram_comp_of_pointwise horn22LeftConeIsoSquare.hom q (fun _ ↦ hpt _)
    (fun k ↦ ?_)
  have hk : q.app (op ⦋0⦌) (leftConeBaseVertex k) = (diagonalStepDiagram F j).app (op ⦋0⦌) k :=
    congrArg (fun f ↦ f.app (op ⦋0⦌) k) hq
  rw [hk]
  exact isPullbackSquare_diagonalStepDiagram_vertex hEq F j k

/-! ### The step of the diagonal tower is the left side of the square of pullbacks -/

private theorem yonedaEquiv_inl_comp {Z : SSet.{u}}
    (q : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ Z) :
    SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q) = q.app (op ⦋0⦌) (simplicialLeftConeVertex S) := by
  rw [simplicialLeftConeVertex_eq, SSet.yonedaEquiv_comp]
  congr 1
  conv_lhs => rw [← Category.id_comp (simplicialJoinInl _ _), SSet.yonedaEquiv_comp]
  congr 1
  exact stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)

private theorem functionSpaceVertexEquiv_symm_pre {A B Z : SSet.{u}} (φ : Z ⟶ (ihom A).obj X)
    (g : B ⟶ A) (z : Z _⦋0⦌) :
    (functionSpaceVertexEquiv B X).symm ((φ ≫ (MonoidalClosed.pre g).app X).app (op ⦋0⦌) z) =
      g ≫ (functionSpaceVertexEquiv A X).symm (φ.app (op ⦋0⦌) z) := by
  rw [← slice_uncurry, ← slice_uncurry, uncurry_pre_app, ← Category.assoc, ← Category.assoc]
  congr 1

private theorem pre_app_comp_evalAtVertex {A B Z : SSet.{u}} (φ : Z ⟶ (ihom A).obj X) (g : B ⟶ A)
    (b : B _⦋0⦌) :
    (φ ≫ (MonoidalClosed.pre g).app X) ≫ evalAtVertex b X = φ ≫ evalAtVertex (g.app (op ⦋0⦌) b) X := by
  rw [comp_evalAtVertex, comp_evalAtVertex, uncurry_pre_app, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext <;> simp

/-- The restriction of the cospan `F(∞) ⟶ F ⟵ F(∞)` of towers to the step `j + 1 ⟶ j` is the
restriction of the cospan of squares to the side `y = 0`. -/
theorem diagonalTowerCospan_comp_pre (F : postnikovIndex.{u} ⟶ X) (j : ℕ) :
    diagonalTowerCospan F ≫ (MonoidalClosed.pre (postnikovNatToNatEdge.{u} j.le_succ)).app X =
      diagonalStepDiagram F j ≫ (MonoidalClosed.pre (SSet.ι₀ : (Δ[1] : SSet.{u}) ⟶ _)).app X := by
  apply uncurry_injective
  rw [uncurry_pre_app, uncurry_pre_app, diagonalStepDiagram, uncurry_curry, diagonalTowerCospan,
    towerTopEdge, ← Category.assoc (Λ[2, 2].ι), uncurry_natural_left, uncurry_curry]
  simp only [← whisker_exchange_assoc]
  rw [reassoc_of% whiskerRight_diagonalStepCube]

/-- **The step of the diagonal tower.** Let `c` be a pointwise pullback over
`F(∞) ⟶ F ⟵ F(∞)` with cone point the diagonal tower `G`, and let `q` be a pointwise pullback of
the cospan of squares at `j`, with cone point the square `T`. Then the step `G(j + 1) ⟶ G(j)` is
equivalent to the side `T(0, 0) ⟶ T(1, 0)`. -/
theorem areHomotopic_towerStep_diagonalStepConePoint [X.Quasicategory] (F : postnikovIndex.{u} ⟶ X)
    (j : ℕ)
    {c : simplicialLeftCone (Λ[2, 2] : SSet.{u}) ⟶ (ihom postnikovIndex.{u}).obj X}
    (hc : simplicialLeftConeDiagram.app _ ≫ c = diagonalTowerCospan F)
    (hpt : ∀ a, IsLimitDiagram (c ≫ evalAtVertex a X))
    {q : simplicialLeftCone (Λ[2, 2] : SSet.{u}) ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj X}
    (hq : simplicialLeftConeDiagram.app _ ≫ q = diagonalStepDiagram F j)
    (hqpt : ∀ v, IsLimitDiagram (q ≫ evalAtVertex v X)) :
    AreHomotopic (SSet.yonedaEquiv.symm (towerStep ((functionSpaceVertexEquiv postnikovIndex.{u} X).symm
        (c.app (op ⦋0⦌) (simplicialLeftConeVertex _))) j).edge)
      (SSet.ι₀ ≫ (functionSpaceVertexEquiv _ X).symm (q.app (op ⦋0⦌) (simplicialLeftConeVertex _))) := by
  let : ((ihom (Δ[1] : SSet.{u})).obj X).Quasicategory := functorSimplicialSet_quasicategory _ X
  have h₁ : IsLimitDiagram (c ≫ (MonoidalClosed.pre (postnikovNatToNatEdge.{u} j.le_succ)).app X) :=
    isLimitDiagram_functor_of_pointwise _ (fun b ↦ by
      exact (congrArg IsLimitDiagram (pre_app_comp_evalAtVertex c _ b)).mpr (hpt _))
  have h₂ : IsLimitDiagram (q ≫ (MonoidalClosed.pre (SSet.ι₀ : (Δ[1] : SSet.{u}) ⟶ _)).app X) :=
    isLimitDiagram_functor_of_pointwise _ (fun b ↦ by
      exact (congrArg IsLimitDiagram (pre_app_comp_evalAtVertex q _ b)).mpr (hqpt _))
  have hbase : simplicialJoinInr _ _ ≫ c ≫ (MonoidalClosed.pre (postnikovNatToNatEdge.{u} j.le_succ)).app X =
      simplicialJoinInr _ _ ≫ q ≫ (MonoidalClosed.pre (SSet.ι₀ : (Δ[1] : SSet.{u}) ⟶ _)).app X := by
    exact (congrArg (· ≫ (MonoidalClosed.pre (postnikovNatToNatEdge.{u} j.le_succ)).app X) hc).trans
      ((diagonalTowerCospan_comp_pre F j).trans
        (congrArg (· ≫ (MonoidalClosed.pre (SSet.ι₀ : (Δ[1] : SSet.{u}) ⟶ _)).app X) hq).symm)
  obtain ⟨θ⟩ := h₁.nonempty_iso_coneVertex h₂ hbase
  rw [yonedaEquiv_inl_comp, yonedaEquiv_inl_comp] at θ
  refine ⟨?_⟩
  rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv, yonedaEquiv_symm_towerStep_edge]
  have k₁ := functionSpaceVertexEquiv_symm_pre c (postnikovNatToNatEdge.{u} j.le_succ)
    (simplicialLeftConeVertex _)
  have k₂ := functionSpaceVertexEquiv_symm_pre q (SSet.ι₀ : (Δ[1] : SSet.{u}) ⟶ _)
    (simplicialLeftConeVertex _)
  rw [← k₁, ← k₂, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact θ

end

end HigherToposTheory
