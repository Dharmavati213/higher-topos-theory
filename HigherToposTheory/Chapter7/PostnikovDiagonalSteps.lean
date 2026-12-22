module

public import HigherToposTheory.Chapter7.PostnikovDiagonalConnectivity
import all HigherToposTheory.Chapter6.ConstantConeShapes
import all HigherToposTheory.Chapter7.KSheafLocality
import all HigherToposTheory.Chapter7.PostnikovDiagonalTower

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
    (lift (𝟙 _) (SSet.const (iv 0)) ▷ (Δ[1] : SSet.{u})) ≫ diagonalStepCube.{u} j =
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

end

end HigherToposTheory
