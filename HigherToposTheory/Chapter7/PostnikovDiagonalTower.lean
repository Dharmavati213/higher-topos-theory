module

public import HigherToposTheory.Chapter7.PostnikovTowerLifts
public import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import all HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import all HigherToposTheory.Chapter7.KSheafLocality
import all HigherToposTheory.Chapter7.PostnikovTowerLimits
import HigherToposTheory.Chapter4.OrdinaryQuillenTheoremA
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter6.MappingSpaceBoundaryCriterion

/-!
# The diagonal tower of a limit tower

In the proof of [HTT Proposition 7.2.1.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=738)
(April 9, 2017, printed p. 720) the case `m > 0` of the claim "we can take `k = 0`" is deduced "by
applying the inductive hypothesis to the tower
`X(∞) → ⋯ → X(∞) ×_{X(1)} X(∞) → X(∞) ×_{X(0)} X(∞)`".

This file constructs that tower coherently and shows that it is a limit tower. The homotopy
`postnikovTopHomotopy : N(ℤ_{≥ 0}^∞)^op × Δ¹ ⟶ N(ℤ_{≥ 0}^∞)^op` from the constant map at `∞` to the
identity gives, for a tower `F`, an edge `towerTopEdge F` from the constant tower at `F(∞)` to `F`
in the quasicategory `Fun(N(ℤ_{≥ 0}^∞)^op, X)` of towers. Its pullback along itself, computed
pointwise (HTT Corollary 5.1.2.3, `exists_pointwiseLimitDiagram`), is a tower `G` with
`G(a) = F(∞) ×_{F(a)} F(∞)`. Since limits commute with limits (HTT Lemma 5.5.2.3,
`isLimitDiagram_comp_of_pointwise`), `G` is a limit tower when `F` is: the constant tower is a limit
tower because `N(ℤ_{≥ 0})` is weakly contractible.

## Main results

* `postnikovTopHomotopy`: the homotopy from the constant map at `∞` to the identity.
* `towerTopEdge F`, `diagonalTowerCospan F`: the cospan `F(∞) ⟶ F ⟵ F(∞)` of towers.
* `diagonalTowerCospan_comp_evalAtVertex`: its value at `a` is the cospan
  `F(∞) ⟶ F(a) ⟵ F(∞)` of legs.
* `IsLimitTower.exists_diagonalTower`: the pointwise pullback is a limit tower.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

open KSheafLocality

noncomputable section

/-- The functor `ℤ_{≥ 0}^∞ × [1] ⥤ ℤ_{≥ 0}^∞`, `(a, 0) ↦ a`, `(a, 1) ↦ ∞`. -/
def postnikovTopHomotopyFunctor : postnikovPoset.{u} × ULift.{u} (Fin 2) ⥤ postnikovPoset.{u} where
  obj p := if p.2.down = 0 then p.1 else ⊤
  map {p q} f := homOfLE (by
    have h₁ : p.1 ≤ q.1 := leOfHom f.1
    have h₂ : p.2.down ≤ q.2.down := ULift.up_le.1 (leOfHom f.2)
    change (if p.2.down = 0 then p.1 else ⊤) ≤ (if q.2.down = 0 then q.1 else ⊤)
    split_ifs with hp hq hq
    · exact h₁
    · exact le_top
    · exact absurd h₂ (by omega)
    · exact le_rfl)

/-- The homotopy `N(ℤ_{≥ 0}^∞) × Δ¹ ⟶ N(ℤ_{≥ 0}^∞)` from the identity to the constant map at `∞`. -/
def postnikovNerveTopHomotopy : postnikovNerve.{u} ⊗ (Δ[1] : SSet.{u}) ⟶ postnikovNerve.{u} :=
  (postnikovNerve.{u} ◁ (stdSimplex.isoNerve.{u} 1).hom) ≫
    (nerveProdIso postnikovPoset.{u} (ULift.{u} (Fin 2))).inv ≫ nerveMap postnikovTopHomotopyFunctor

/-- `op(X ⊗ Y) ≅ Xᵒᵖ ⊗ Yᵒᵖ` (the identity on simplices). -/
private def opTensorIso' (X Y : SSet.{u}) : opFunctor.obj (X ⊗ Y) ≅ opFunctor.obj X ⊗ opFunctor.obj Y where
  hom := { app := fun _ ↦ TypeCat.ofHom id, naturality := fun _ _ _ ↦ rfl }
  inv := { app := fun _ ↦ TypeCat.ofHom id, naturality := fun _ _ _ ↦ rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- `op(X ⊗ Δ¹) ≅ Xᵒᵖ ⊗ Δ¹`, reversing `Δ¹`. -/
private def opCylinderIso' (E : SSet.{u}) :
    opFunctor.obj (E ⊗ (Δ[1] : SSet.{u})) ≅ opFunctor.obj E ⊗ (Δ[1] : SSet.{u}) :=
  opTensorIso' E Δ[1] ≪≫ whiskerLeftIso (opFunctor.obj E) (stdSimplex.opIso.{u} ⦋1⦌)

/-- The homotopy `N(ℤ_{≥ 0}^∞)^op × Δ¹ ⟶ N(ℤ_{≥ 0}^∞)^op` from the constant map at `∞` (at `0`)
to the identity (at `1`). -/
def postnikovTopHomotopy : postnikovIndex.{u} ⊗ (Δ[1] : SSet.{u}) ⟶ postnikovIndex.{u} :=
  (opCylinderIso' postnikovNerve.{u}).inv ≫ opFunctor.map postnikovNerveTopHomotopy

local notation "iv" => SSet.stdSimplex.obj₀Equiv.symm

/-- At the end `1` the homotopy is the identity. -/
theorem lift_const_one_comp_postnikovTopHomotopy :
    lift (𝟙 postnikovIndex.{u}) (SSet.const (iv 1)) ≫ postnikovTopHomotopy.{u} =
      𝟙 postnikovIndex.{u} := by
  apply nerveOp_hom_ext_of_thin
  intro x
  rfl

/-- At the end `0` the homotopy is constant at `∞`. -/
theorem lift_const_zero_comp_postnikovTopHomotopy :
    lift (𝟙 postnikovIndex.{u}) (SSet.const (iv 0)) ≫ postnikovTopHomotopy.{u} =
      SSet.const postnikovTopVertex.{u} := by
  apply nerveOp_hom_ext_of_thin
  intro x
  apply ComposableArrows.ext₀
  rfl

/-- At a vertex `a` the homotopy is the edge `∞ → a`. -/
theorem lift_const_comp_postnikovTopHomotopy (a : postnikovPoset.{u}) :
    lift (SSet.const (postnikovIndexVertexOf a)) (𝟙 (Δ[1] : SSet.{u})) ≫ postnikovTopHomotopy.{u} =
      postnikovIndexEdge (le_top : a ≤ ⊤) := by
  apply nerveOp_hom_ext_of_thin
  intro x
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
  apply ComposableArrows.ext₀
  fin_cases i <;> rfl

variable {X : SSet.{u}}

/-- The natural transformation from the constant tower at `F(∞)` to `F`, as an edge of the
quasicategory of towers. -/
def towerTopEdge (F : postnikovIndex.{u} ⟶ X) :
    (Δ[1] : SSet.{u}) ⟶ (ihom postnikovIndex.{u}).obj X :=
  curry (postnikovTopHomotopy.{u} ≫ F)

/-- The cospan `F(∞) ⟶ F ⟵ F(∞)` of towers, with the constant tower at `F(∞)`. -/
def diagonalTowerCospan (F : postnikovIndex.{u} ⟶ X) :
    (Λ[2, 2] : SSet.{u}) ⟶ (ihom postnikovIndex.{u}).obj X :=
  Λ[2, 2].ι ≫ stdSimplex.map (SimplexCategory.σ 0) ≫ towerTopEdge F

theorem towerTopEdge_comp_evalAtVertex (F : postnikovIndex.{u} ⟶ X) (a : postnikovPoset.{u}) :
    towerTopEdge F ≫ evalAtVertex (postnikovIndexVertexOf a) X =
      postnikovIndexEdge (le_top : a ≤ ⊤) ≫ F := by
  rw [comp_evalAtVertex, towerTopEdge, uncurry_curry, ← Category.assoc,
    lift_const_comp_postnikovTopHomotopy]

theorem diagonalTowerCospan_comp_evalAtVertex (F : postnikovIndex.{u} ⟶ X)
    (a : postnikovPoset.{u}) :
    diagonalTowerCospan F ≫ evalAtVertex (postnikovIndexVertexOf a) X =
      Λ[2, 2].ι ≫ stdSimplex.map (SimplexCategory.σ 0) ≫ postnikovIndexEdge (le_top : a ≤ ⊤) ≫ F := by
  rw [diagonalTowerCospan, Category.assoc, Category.assoc, towerTopEdge_comp_evalAtVertex]

/-- The towers at the two ends of `towerTopEdge F`. -/
theorem functionSpaceVertexEquiv_symm_towerTopEdge (F : postnikovIndex.{u} ⟶ X) (i : Fin 2) :
    (functionSpaceVertexEquiv postnikovIndex.{u} X).symm ((towerTopEdge F).app (op ⦋0⦌) (iv i)) =
      if i = 0 then SSet.const (F.app (op ⦋0⦌) postnikovTopVertex.{u}) else F := by
  rw [← slice_uncurry, towerTopEdge, uncurry_curry, ← Category.assoc]
  fin_cases i
  · rw [show ((⟨0, by omega⟩ : Fin 2)) = 0 from rfl, lift_const_zero_comp_postnikovTopHomotopy,
      SSet.const_comp, ite_eq_left_iff.2 (fun h ↦ absurd rfl h)]
  · rw [show ((⟨1, by omega⟩ : Fin 2)) = 1 from rfl, lift_const_one_comp_postnikovTopHomotopy,
      Category.id_comp, ite_eq_right_iff.2 (fun h ↦ absurd h (by decide))]

theorem isWeaklyContractible_pretowerIndex : IsWeaklyContractible pretowerIndex.{u} :=
  (isWeaklyContractible_op_iff _).2 (isWeaklyContractible_nerve_of_isInitial
    (c := (ULift.up 0 : ULift.{u} ℕ))
    (IsInitial.ofUnique _ (h := fun _ ↦ ⟨⟨homOfLE (ULift.up_le.2 (Nat.zero_le _))⟩,
      fun _ ↦ Subsingleton.elim _ _⟩)))

/-- **The diagonal tower.** Let `F` be a limit tower in a quasicategory with pullbacks. The
pullback `G = F(∞) ×_F F(∞)` of the natural transformation from the constant tower at `F(∞)` to
`F` along itself, computed pointwise, is a limit tower, with `G(a) = F(∞) ×_{F(a)} F(∞)`; in
particular `G(∞) ≃ F(∞)` (limits commute with limits, HTT Lemma 5.5.2.3). -/
theorem IsLimitTower.exists_diagonalTower [X.Quasicategory]
    (hpb : ∀ d : (Λ[2, 2] : SSet.{u}) ⟶ X, ∃ c : simplicialLeftCone (Λ[2, 2] : SSet.{u}) ⟶ X,
      simplicialLeftConeDiagram.app _ ≫ c = d ∧ IsLimitDiagram c)
    {F : postnikovIndex.{u} ⟶ X} (hF : IsLimitTower F) :
    ∃ c : simplicialLeftCone (Λ[2, 2] : SSet.{u}) ⟶ (ihom postnikovIndex.{u}).obj X,
      simplicialLeftConeDiagram.app _ ≫ c = diagonalTowerCospan F ∧
        (∀ a, IsLimitDiagram (c ≫ evalAtVertex a X)) ∧
          IsLimitTower ((functionSpaceVertexEquiv postnikovIndex.{u} X).symm
            (c.app (op ⦋0⦌) (simplicialLeftConeVertex _))) := by
  obtain ⟨c, hc, -, hpt⟩ := exists_pointwiseLimitDiagram (diagonalTowerCospan F)
    (fun a ↦ hpb _)
  refine ⟨c, hc, hpt, ?_⟩
  unfold IsLimitTower towerCone
  refine isLimitDiagram_comp_of_pointwise towerConeChart.{u}.hom c (fun x ↦ hpt _) (fun k ↦ ?_)
  have hk : c.app (op ⦋0⦌) (leftConeBaseVertex k) = (diagonalTowerCospan F).app (op ⦋0⦌) k :=
    congrArg (fun f ↦ f.app (op ⦋0⦌) k) hc
  obtain ⟨i, hi⟩ := stdSimplex.obj₀Equiv.symm.surjective
    ((stdSimplex.map (SimplexCategory.σ 0)).app (op ⦋0⦌) ((Λ[2, 2].ι).app (op ⦋0⦌) k))
  have hd : (diagonalTowerCospan F).app (op ⦋0⦌) k = (towerTopEdge F).app (op ⦋0⦌) (iv i) := by
    rw [hi]
    rfl
  rw [hk, hd, functionSpaceVertexEquiv_symm_towerTopEdge]
  split_ifs
  · exact (SSet.comp_const towerConeChart.{u}.hom _).symm ▸
      isLimitDiagram_const_of_isWeaklyContractible isWeaklyContractible_pretowerIndex _
  · exact hF

end

end HigherToposTheory
