/-
The private `Quasicategory (Δ[n])` instance is adapted from the private `stdQuasicategory` in
LeanFormalizations/Quasicategories/TrivialVertexFiberCriterion.lean, and the private
`joinPoints_inl` and `joinPoints_inr` are copied from the private lemmas of the same names in
LeanFormalizations/Quasicategories/JoinExtensions.lean, both at
8ee304188d38b22d3972836a7a7f75c9c4a04c41.
Copyright (c) 2026 The lean-formalizations contributors.
Used under Apache-2.0, see LICENSES/lean-formalizations-Apache-2.0.txt.
-/

import HigherToposTheory.Chapter4.QuillenTheoremA
import HigherToposTheory.Chapter1.SimplicialLocalizedVertices
import LeanFormalizations.Quasicategories.Isofibrations

/-!
Narrow-import witnesses for HTT Theorem 4.1.3.1 and Proposition 4.1.1.3(3).
Run with `lake env lean -DwarningAsError=true tests/QuillenTheoremAImports.lean`
after building the Book and
`lake build LeanFormalizations.Quasicategories.Isofibrations`.

The collapse `Δ[1] ⟶ Δ[0]` is shown cofinal through Theorem 4.1.3.1 by computing
its comma object, and it is not right anodyne. The initial vertex of `Δ[1]` is
shown not cofinal through Theorem 4.1.3.1: its comma object under the object `1`
is empty. The comma object formed with the overcategory instead is nonempty, so
the theorem depends on the orientation of the join. Dually, the terminal vertex
is not left cofinal: its comma object over the object `0` is empty.
-/

open CategoryTheory Limits SSet HigherToposTheory
open scoped Simplicial

universe u

namespace QuillenTheoremAImportTests
noncomputable section

private instance (n : ℕ) : SSet.Quasicategory (Δ[n] : SSet.{u}) := by
  let e := stdSimplex.isoNerve.{u} n
  constructor
  intro m i f hi hn
  obtain ⟨g, hg⟩ := SSet.Quasicategory.hornFilling hi hn (f ≫ e.hom)
  exact ⟨g ≫ e.inv, by rw [← Category.assoc, ← hg]; simp⟩

private abbrev vertex (i : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm i
private abbrev point (i : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.const (vertex i)

private theorem point_zero_ne_one : point.{u} 0 ≠ point 1 := fun h ↦ by
  have h' := congrArg yonedaEquiv h
  simp only [point, yonedaEquiv_const] at h'
  exact absurd (stdSimplex.obj₀Equiv.symm.injective h') (by decide)

/-- The collapse of the 1-simplex. -/
private abbrev collapse : (Δ[1] : SSet.{u}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _

/-- A simplicial set without vertices is not weakly contractible. -/
private theorem not_isWeaklyContractible_of_isEmpty {X : SSet.{u}} (h : IsEmpty (X _⦋0⦌)) :
    ¬ IsWeaklyContractible X := by
  intro hX
  have hb := bijective_mapπ₀_of_localized_isIso LeanFormalizations.Quasicategories.toKanHomotopyCategory
    _ ((isWeaklyContractible_iff_isIso_toKanHomotopyCategory_map X).1 hX)
  obtain ⟨a, -⟩ := hb.2 (π₀.mk (stdSimplex.obj₀Equiv.symm 0))
  induction a using π₀.rec with
  | mk x => exact h.false x

/-! ### A cofinal map that is not right anodyne -/

/-- Every undercategory in the point is terminal. -/
private def isTerminal_simplicialUndercategory_point {K : SSet.{u}} (p : K ⟶ Δ[0]) :
    IsTerminal (simplicialUndercategory p) :=
  IsTerminal.ofUniqueHom
    (fun Y ↦ (simplicialUndercategoryHomEquiv p Y).symm
      ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩)
    (fun Y _ ↦ (simplicialUndercategoryHomEquiv p Y).injective
      (Subtype.ext (stdSimplex.isTerminalObj₀.hom_ext _ _)))

-- Theorem 4.1.3.1, direction (2) ⇒ (1): over the point the undercategory
-- projection is an isomorphism, so the comma object is `Δ[1]`.
theorem isCofinal_collapse : IsCofinal collapse.{u} := by
  rw [isCofinal_iff_isWeaklyContractible_pullback]
  intro d
  have : IsIso (simplicialUndercategoryProjection (SSet.const d : (Δ[0] : SSet.{u}) ⟶ Δ[0])) :=
    isIso_of_isTerminal (isTerminal_simplicialUndercategory_point _) stdSimplex.isTerminalObj₀ _
  rw [isWeaklyContractible_iff_of_iso (asIso (pullback.fst collapse _))]
  exact simplicialGeometricWeakEquivalences_stdSimplex _

-- The collapse does not lift against the trivial Kan fibration from the
-- walking coherent isomorphism to the point, so it is not right anodyne.
theorem not_isRightAnodyne_collapse : ¬ IsRightAnodyne collapse.{u} := by
  intro h
  have hq : IsRightFibration (terminal.from coherentIso.{u}) :=
    isRightFibration_of_trivialKanFibrations
      (by change (SSet.modelCategoryQuillen.I).rlp _
          rw [← SSet.rlp_monomorphisms]
          exact coherentIso.rlp_terminal_from)
  have := h _ hq
  let vertices (v : (Δ[1] : SSet.{u}) _⦋0⦌) : WalkingIso.{u} :=
    if stdSimplex.obj₀Equiv v = 0 then WalkingIso.zero else WalkingIso.one
  let e : (Δ[1] : SSet.{u}) ⟶ coherentIso := (coherentIso.homEquivVertices _).symm vertices
  have sq : CommSq e collapse (terminal.from _) (terminal.from _) := ⟨terminal.hom_ext _ _⟩
  have hv (i : Fin 2) : coherentIso.homEquivVertices _ (collapse ≫ sq.lift) (vertex i) =
      vertices (vertex i) := by
    rw [sq.fac_left, Equiv.apply_symm_apply]
  have h0 := hv 0
  have h1 := hv 1
  rw [coherentIso.homEquivVertices_comp_apply] at h0 h1
  have hc : collapse.{u}.app _ (vertex 0) = collapse.app _ (vertex 1) :=
    stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
  rw [hc, h1] at h0
  exact absurd h0 (by simp only [vertices, Equiv.apply_symm_apply]; decide)

example : IsCofinal collapse.{u} ∧ ¬ IsRightAnodyne collapse.{u} ∧ ¬ Mono collapse.{u} :=
  ⟨isCofinal_collapse, not_isRightAnodyne_collapse, fun _ ↦ point_zero_ne_one
    ((cancel_mono collapse).1 (stdSimplex.isTerminalObj₀.hom_ext _ _))⟩

-- Proposition 4.1.1.3(3) for the collapse.
example : simplicialGeometricWeakEquivalences collapse.{u} :=
  simplicialGeometricWeakEquivalences_of_isCofinal isCofinal_collapse

/-! ### A map whose comma object is empty -/

private theorem joinPoints_inl :
    simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
      stdSimplex.δ (1 : Fin 2) := by
  rw [simplicialJoinStdIso_inl]
  congr 1
  ext i
  fin_cases i
  rfl

private theorem joinPoints_inr :
    simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
      stdSimplex.δ (0 : Fin 2) := by
  rw [simplicialJoinStdIso_inr]
  congr 1
  ext i
  fin_cases i
  rfl

/-- A map `Δ[1] ⟶ Δ[1]` that sends `0` to `1` also sends `1` to `1`. -/
private theorem endpoint_of_initial (ψ : (Δ[1] : SSet.{u}) ⟶ Δ[1])
    (h : stdSimplex.δ 1 ≫ ψ = point 1) : stdSimplex.δ 0 ≫ ψ = point 1 := by
  obtain ⟨σ, rfl⟩ := yonedaEquiv.symm.surjective ψ
  rw [stdSimplex.δ_comp_yonedaEquiv_symm, yonedaEquiv_symm_zero] at h ⊢
  have h' := congrArg yonedaEquiv h
  simp only [yonedaEquiv_const] at h'
  have hmono : σ 0 ≤ σ 1 := stdSimplex.monotone_apply σ (show (0 : Fin 2) ≤ 1 by decide)
  have h0 : σ 0 = 1 := congrArg stdSimplex.obj₀Equiv h'
  have h1 : σ 1 = 1 := le_antisymm (Fin.le_last _) (h0 ▸ hmono)
  congr 1
  exact stdSimplex.obj₀Equiv.injective h1

/-- Every object of `Δ[1]_{1/}` lies over `1`: the vertex `1` sits at the initial
end of each join. -/
private theorem undercategoryProjection_one
    (x : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory (point.{u} 1)) :
    x ≫ simplicialUndercategoryProjection (point 1) = point 1 := by
  rw [simplicialUndercategoryProjection_homEquiv]
  have hφ := (simplicialUndercategoryHomEquiv (point.{u} 1) Δ[0] x).property
  let e := simplicialJoinStdIso.{u} 0 0
  have h := endpoint_of_initial (e.inv ≫ (simplicialUndercategoryHomEquiv (point.{u} 1) Δ[0] x).val)
    (by rw [← joinPoints_inl, Category.assoc, e.hom_inv_id_assoc]; exact hφ)
  rwa [← joinPoints_inr, Category.assoc, e.hom_inv_id_assoc] at h

/-- The comma object `{0} ×_{Δ[1]} Δ[1]_{1/}` has no vertices. -/
theorem isEmpty_comma_initialVertex :
    IsEmpty ((pullback (point.{u} 0) (simplicialUndercategoryProjection (point.{u} 1))) _⦋0⦌) := by
  refine ⟨fun z ↦ point_zero_ne_one ?_⟩
  let x := yonedaEquiv.symm z
  have hc := congrArg (x ≫ ·) (pullback.condition (f := point.{u} 0)
    (g := simplicialUndercategoryProjection (point.{u} 1)))
  rw [← Category.assoc, ← Category.assoc, undercategoryProjection_one,
    stdSimplex.isTerminalObj₀.hom_ext (x ≫ pullback.fst _ _) (𝟙 _), Category.id_comp] at hc
  exact hc

-- Theorem 4.1.3.1, direction (1) ⇒ (2): the initial vertex `δ 1` of `Δ[1]` is
-- not cofinal, since its comma object under `1` is empty.
example : ¬ IsCofinal (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
  rw [stdSimplex.δ_one_eq_const, isCofinal_iff_isWeaklyContractible_pullback]
  exact fun h ↦ not_isWeaklyContractible_of_isEmpty isEmpty_comma_initialVertex (h (vertex 1))

-- With the overcategory `Δ[1]_{/1}` in place of the undercategory, the comma
-- object is nonempty: the edge `0 ⟶ 1` lies over `0`.
example : Nonempty
    ((pullback (point.{u} 0) (simplicialOvercategoryProjection (point.{u} 1))) _⦋0⦌) := by
  let e := simplicialJoinStdIso.{u} 0 0
  let x : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory (point.{u} 1) :=
    (simplicialOvercategoryHomEquiv (point 1) Δ[0]).symm
      ⟨e.hom, by rw [joinPoints_inr, stdSimplex.δ_zero_eq_const]⟩
  have hx : x ≫ simplicialOvercategoryProjection (point 1) = point 0 := by
    rw [simplicialOvercategoryProjection_homEquiv, Equiv.apply_symm_apply, joinPoints_inl,
      stdSimplex.δ_one_eq_const]
  exact ⟨yonedaEquiv (pullback.lift (𝟙 _) x (by rw [Category.id_comp, hx]))⟩

/-! ### The dual -/

/-- A map `Δ[1] ⟶ Δ[1]` that sends `1` to `0` also sends `0` to `0`. -/
private theorem initial_of_endpoint (ψ : (Δ[1] : SSet.{u}) ⟶ Δ[1])
    (h : stdSimplex.δ 0 ≫ ψ = point 0) : stdSimplex.δ 1 ≫ ψ = point 0 := by
  obtain ⟨σ, rfl⟩ := yonedaEquiv.symm.surjective ψ
  rw [stdSimplex.δ_comp_yonedaEquiv_symm, yonedaEquiv_symm_zero] at h ⊢
  have h' := congrArg yonedaEquiv h
  simp only [yonedaEquiv_const] at h'
  have hmono : σ 0 ≤ σ 1 := stdSimplex.monotone_apply σ (show (0 : Fin 2) ≤ 1 by decide)
  have h1 : σ 1 = 0 := congrArg stdSimplex.obj₀Equiv h'
  have h0 : σ 0 = 0 := le_antisymm (h1 ▸ hmono) (Fin.zero_le _)
  congr 1
  exact stdSimplex.obj₀Equiv.injective h0

/-- Every object of `Δ[1]_{/0}` lies over `0`. -/
private theorem overcategoryProjection_zero
    (x : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory (point.{u} 0)) :
    x ≫ simplicialOvercategoryProjection (point 0) = point 0 := by
  rw [simplicialOvercategoryProjection_homEquiv]
  have hφ := (simplicialOvercategoryHomEquiv (point.{u} 0) Δ[0] x).property
  let e := simplicialJoinStdIso.{u} 0 0
  have h := initial_of_endpoint (e.inv ≫ (simplicialOvercategoryHomEquiv (point.{u} 0) Δ[0] x).val)
    (by rw [← joinPoints_inr, Category.assoc, e.hom_inv_id_assoc]; exact hφ)
  rwa [← joinPoints_inl, Category.assoc, e.hom_inv_id_assoc] at h

-- The dual theorem: the terminal vertex `δ 0` of `Δ[1]` is not left cofinal,
-- since its comma object `{1} ×_{Δ[1]} Δ[1]_{/0}` is empty.
example : ¬ LeanFormalizations.Quasicategories.IsLeftCofinal
    (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
  rw [stdSimplex.δ_zero_eq_const, isLeftCofinal_iff_isWeaklyContractible_pullback]
  refine fun h ↦ not_isWeaklyContractible_of_isEmpty ⟨fun z ↦ point_zero_ne_one ?_⟩ (h (vertex 0))
  let x := yonedaEquiv.symm z
  have hc := congrArg (x ≫ ·) (pullback.condition (f := point.{u} 1)
    (g := simplicialOvercategoryProjection (point.{u} 0)))
  rw [← Category.assoc, ← Category.assoc, overcategoryProjection_zero,
    stdSimplex.isTerminalObj₀.hom_ext (x ≫ pullback.fst _ _) (𝟙 _), Category.id_comp] at hc
  exact hc.symm

end
end QuillenTheoremAImportTests
