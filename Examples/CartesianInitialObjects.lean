import HigherToposTheory.Chapter2.CartesianInitialObjects

/-! For the Cartesian projection `Δ[1] ⟶ Δ[0]`, the initial vertex of its
nontrivial strict fiber is initial in the total space. The two negative
controls isolate initiality in the base and in the fiber. -/

open CategoryTheory Limits Opposite HigherToposTheory SSet
open scoped Simplicial

universe u

private theorem point_isHInitial (x : (Δ[0] : SSet.{u}) _⦋0⦌) :
    SimplicialMap.IsHInitial x :=
  SimplicialMap.IsHInitial.of_isInitial
    (LeanFormalizations.Quasicategories.isInitial_iff_boundary.2 fun _ f _ ↦
      ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ f⟩)

private abbrev projection : (Δ[1] : SSet.{u}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _

private theorem projection_cartesian : IsCartesianFibration projection.{u} := by
  let : InnerFibration projection.{u} :=
    (quasicategory_iff_of_isTerminal projection stdSimplex.isTerminalObj₀).1 inferInstance
  refine ⟨inferInstance, fun f y _ ↦
    ⟨SSet.const (SSet.yonedaEquiv y), ?_, stdSimplex.isTerminalObj₀.hom_ext _ f, ?_⟩⟩
  · rw [SSet.comp_const, ← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  · exact isPCartesianEdge_const projection _

private theorem initial_terminalFiber_iff (x : (Δ[1] : SSet.{u}) _⦋0⦌) :
    SimplicialMap.IsHInitial (strictFiberVertex projection x rfl) ↔
      SimplicialMap.IsHInitial x := by
  let t : (Δ[0] : SSet.{u}) ⟶ Δ[0] := SSet.const (projection.app (op ⦋0⦌) x)
  let : IsIso t := isIso_of_isTerminal stdSimplex.isTerminalObj₀ stdSimplex.isTerminalObj₀ t
  have h := SimplicialMap.isHInitial_iff_of_iso (asIso (pullback.fst projection t))
    (strictFiberVertex projection x rfl)
  change SimplicialMap.IsHInitial
    ((pullback.fst projection (SSet.const (projection.app (op ⦋0⦌) x) :
      (Δ[0] : SSet.{u}) ⟶ Δ[0])).app _ (strictFiberVertex projection x rfl)) ↔
    SimplicialMap.IsHInitial (strictFiberVertex projection x rfl) at h
  rw [strictFiberVertex_fst] at h
  exact h.symm

example : SimplicialMap.IsHInitial (stdSimplex.obj₀Equiv.{u}.symm (0 : Fin 2)) := by
  let x : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  exact projection_cartesian.isHInitial_of_isHInitial_strictFiber x (point_isHInitial _)
    ((initial_terminalFiber_iff x).2 isHInitial_stdSimplex_zero)

/-- The base point is initial, while the last vertex of the fiber is not. -/
example :
    SimplicialMap.IsHInitial (projection.app _ (stdSimplex.obj₀Equiv.{u}.symm (1 : Fin 2))) ∧
    ¬ SimplicialMap.IsHInitial (strictFiberVertex projection (stdSimplex.obj₀Equiv.symm 1) rfl) :=
  ⟨point_isHInitial _, fun h ↦ not_isHInitial_stdSimplex_one ((initial_terminalFiber_iff _).1 h)⟩

/-- The strict fiber of the identity over the last vertex has an initial
vertex even though the last vertex of the base is not initial. -/
example :
    SimplicialMap.IsHInitial
      (strictFiberVertex (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 1) rfl) ∧
    ¬ SimplicialMap.IsHInitial (stdSimplex.obj₀Equiv.{u}.symm (1 : Fin 2)) := by
  let x : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
  let p : (Δ[1] : SSet.{u}) ⟶ Δ[1] := 𝟙 _
  let : IsIso p := inferInstanceAs (IsIso (𝟙 (Δ[1] : SSet.{u})))
  let t : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.const (p.app (op ⦋0⦌) x)
  exact ⟨(SimplicialMap.isHInitial_iff_of_iso (asIso (pullback.snd p t))
    (strictFiberVertex p x rfl)).1 (point_isHInitial _), not_isHInitial_stdSimplex_one⟩
