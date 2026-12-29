import HigherToposTheory.Chapter2.CartesianBoundaryLifting
import HigherToposTheory.Chapter3.MarkedCartesianFibrations

/-! Lift the edge from 1 to 2 over the identity of Δ[2]. Its first vertex is
initial in the strict fiber. The reversed walking edge gives a boundary
that does not extend when the first vertex of the strict fiber fails initiality. -/

open CategoryTheory Limits Opposite HigherToposTheory SSet
open LeanFormalizations.Quasicategories (boundaryFirstVertex boundaryOneOfVertices)
open scoped Simplicial

private abbrev edge : (Δ[1] : SSet.{0}) ⟶ Δ[2] := stdSimplex.δ 0

private theorem edgeSquare :
    CommSq ((∂Δ[1]).ι ≫ edge) (∂Δ[1]).ι (𝟙 (Δ[2] : SSet.{0})) edge :=
  ⟨Category.comp_id _⟩

example : edgeSquare.HasLift := by
  let x := ((∂Δ[1]).ι ≫ edge).app (op ⦋0⦌) (boundaryFirstVertex 0)
  let b : (Δ[0] : SSet.{0}) ⟶ Δ[2] := SSet.const x
  have hfiber : SimplicialMap.IsHInitial (strictFiberVertex (𝟙 _) x rfl) := by
    apply (SimplicialMap.isHInitial_iff_of_iso (asIso (pullback.snd (𝟙 _) b)) _).1
    exact SimplicialMap.IsHInitial.of_isInitial
      (LeanFormalizations.Quasicategories.isInitial_iff_boundary.2 fun _ f _ ↦
        ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ f⟩)
  exact (isCartesianFibration_of_isIso _).hasLift_boundary_of_isHInitial_strictFiber edgeSquare hfiber

private def reverseBoundary : (∂Δ[1] : SSet.{0}) ⟶ Δ[1] :=
  boundaryOneOfVertices (stdSimplex.obj₀Equiv.symm 1) (stdSimplex.obj₀Equiv.symm 0)

private abbrev toPoint : (Δ[1] : SSet.{0}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _

private theorem reverseSquare :
    CommSq reverseBoundary (∂Δ[1]).ι toPoint toPoint :=
  ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩

private theorem reverseSquare_noLift : ¬ reverseSquare.HasLift := by
  intro h
  let : reverseSquare.HasLift := h
  obtain ⟨θ, hθ⟩ := stdSimplex.map_surjective reverseSquare.lift
  have hrestriction : (∂Δ[1]).ι ≫ stdSimplex.map θ = reverseBoundary :=
    hθ ▸ reverseSquare.fac_left
  let vertex (i : Fin 2) : (∂Δ[1] : SSet.{0}) _⦋0⦌ :=
    ⟨stdSimplex.obj₀Equiv.symm i, by rw [boundary_obj_eq_univ 0 1 (by decide)]; trivial⟩
  have atVertex (i : Fin 2) := ConcreteCategory.congr_hom
    (congr_app hrestriction (op ⦋0⦌)) (vertex i)
  have h₀ : θ.toOrderHom 0 = 1 := congrArg (fun z : (Δ[1] : SSet.{0}) _⦋0⦌ ↦ z 0) (atVertex 0)
  have h₁ : θ.toOrderHom 1 = 0 := congrArg (fun z : (Δ[1] : SSet.{0}) _⦋0⦌ ↦ z 0) (atVertex 1)
  have hm := θ.toOrderHom.monotone (Fin.zero_le (1 : Fin 2))
  rw [h₀, h₁] at hm
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) hm

example : IsCartesianFibration toPoint ∧
    ¬ SimplicialMap.IsHInitial
      (strictFiberVertex toPoint (reverseBoundary.app (op ⦋0⦌) (boundaryFirstVertex 0)) rfl) ∧
    ¬ reverseSquare.HasLift := by
  refine ⟨MarkedSSet.isCartesianFibration_toPoint _, ?_, reverseSquare_noLift⟩
  let x : (Δ[1] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
  let b : (Δ[0] : SSet.{0}) ⟶ Δ[0] := SSet.const (toPoint.app (op ⦋0⦌) x)
  let : IsIso b := isIso_of_isTerminal stdSimplex.isTerminalObj₀ stdSimplex.isTerminalObj₀ b
  intro h
  have hx := (SimplicialMap.isHInitial_iff_of_iso (asIso (pullback.fst toPoint b))
    (strictFiberVertex toPoint x rfl)).2 h
  change SimplicialMap.IsHInitial ((pullback.fst toPoint b).app (op ⦋0⦌)
    (strictFiberVertex toPoint x rfl)) at hx
  rw [strictFiberVertex_fst] at hx
  exact not_isHInitial_stdSimplex_one hx
