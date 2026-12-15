/-
`finalVertex` and the proof of `isLeftFibration_finalVertex` are adapted from the private
`terminalVertexInclusion` and the `example` that follows it in
LeanFormalizations/Quasicategories/LeftRightFibrations.lean
at 8ee304188d38b22d3972836a7a7f75c9c4a04c41.
Copyright (c) 2026 The lean-formalizations contributors.
Used under Apache-2.0, see LICENSES/lean-formalizations-Apache-2.0.txt.
-/
import HigherToposTheory

/-!
Witnesses for HTT Lemma 2.1.1.4, Proposition 2.1.3.1 and Lemma 2.1.3.2.
Run with `lake env lean -DwarningAsError=true tests/LeftFibrationTransport.lean`
after building the Book.

* The inclusion `j : {1} ⊆ Δ[1]` of the final vertex is a left fibration. Its
  fiber over `0` is empty and its fiber over `1` is a point, so transport along
  the nondegenerate edge `0 ⟶ 1` is not invertible in `H`. By Proposition 2.1.3.1
  `j` is not a Kan fibration. It misses the vertex `0`, so by Lemma 2.1.3.2 it has
  no simplicial homotopy inverse. With `r : Δ[1] ⟶ Δ[0]` it still has `j ≫ r = 𝟙`
  and a homotopy `𝟙 ⟶ r ≫ j` in the reversed direction, so the general form of
  Lemma 2.1.3.2 depends on the direction `r ≫ j ⟶ 𝟙` required by
  `HasSimplicialHomotopyInverse`.
* The identity of `Δ[1]` is a Kan fibration. Proposition 2.1.3.1 makes every
  transport invertible, including the one along the nondegenerate edge.
-/

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MorphismProperty Opposite
open HigherToposTheory
open LeanFormalizations.Quasicategories LeanFormalizations.Quasicategories.KanHomotopyCategory
open SSet (Edge yonedaEquiv)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeftFibrationTransportTests

noncomputable section

/-! ### The final vertex of `Δ[1]` -/

/-- The inclusion `{1} ⊆ Δ[1]`. -/
def finalVertex : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)

/-- The nondegenerate edge `0 ⟶ 1` of `Δ[1]`. -/
def walkingEdge : Edge ((Δ[1] : SSet.{u}).δ 1 (yonedaEquiv (𝟙 Δ[1])))
    ((Δ[1] : SSet.{u}).δ 0 (yonedaEquiv (𝟙 Δ[1]))) :=
  Edge.mk' _

theorem walkingEdge_source :
    yonedaEquiv.symm ((Δ[1] : SSet.{u}).δ 1 (yonedaEquiv (𝟙 Δ[1]))) =
      SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) := by
  rw [← SSet.stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, Category.comp_id,
    SSet.stdSimplex.δ_one_eq_const]

theorem walkingEdge_target :
    yonedaEquiv.symm ((Δ[1] : SSet.{u}).δ 0 (yonedaEquiv (𝟙 Δ[1]))) = finalVertex := by
  rw [← SSet.stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, Category.comp_id,
    SSet.stdSimplex.δ_zero_eq_const, finalVertex]

theorem const_zero_ne_finalVertex :
    SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) ≠ finalVertex.{u} := by
  intro h
  have h' := congrArg
    (fun f : (Δ[0] : SSet.{u}) ⟶ Δ[1] ↦ SSet.stdSimplex.obj₀Equiv (yonedaEquiv f)) h
  simp only [finalVertex, SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at h'
  exact absurd h' (by decide)

/-- The inclusion `{1} ⊆ Δ[1]` is a left fibration. -/
theorem isLeftFibration_finalVertex : IsLeftFibration finalVertex.{u} := by
  rw [isLeftFibration_iff_leftFibrations]
  rintro _ _ _ @⟨n, i, hi⟩
  refine ⟨fun {f g} sq ↦ ?_⟩
  let v : (Λ[n + 1, i] : SSet.{u}) _⦋0⦌ :=
    ⟨SSet.stdSimplex.obj₀Equiv.symm 0, by
      apply (SSet.mem_horn_iff_notMem_range _ i).2
      refine ⟨Fin.last (n + 1), hi.ne', ?_⟩
      rintro ⟨a, ha⟩
      have h := congr_arg Fin.val ha
      change (0 : ℕ) = n + 1 at h
      omega⟩
  have hg : (g.app (op ⦋0⦌) v.val) 0 = 1 := by
    have hv := ConcreteCategory.congr_hom (congr_app sq.w (op ⦋0⦌)) v
    exact (congr_arg (fun x : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ x 0) hv).symm
  have h0 : yonedaEquiv g 0 = 1 := by
    have hv := SSet.yonedaEquiv_symm_app_objEquiv_symm (yonedaEquiv g)
      (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0)
    rw [Equiv.symm_apply_apply] at hv
    exact (congr_arg (fun x : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ x 0) hv).symm.trans hg
  refine CommSq.HasLift.mk' ⟨SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0), ?_, ?_⟩
  · apply SSet.hom_ext
    rintro ⟨⟨d⟩⟩
    apply ConcreteCategory.hom_ext
    intro x
    apply SSet.stdSimplex.ext
    intro j
    apply Fin.ext
    omega
  · change _ ≫ SSet.const _ = g
    rw [SSet.comp_const]
    apply yonedaEquiv.injective
    apply SSet.stdSimplex.ext
    intro j
    change (1 : Fin 2) = yonedaEquiv g j
    rw [← h0]
    apply le_antisymm (SSet.stdSimplex.monotone_apply _ (Fin.zero_le j))
    change yonedaEquiv g j ≤ yonedaEquiv g 0
    rw [h0]
    exact Fin.le_last _

/-- The fiber of `j` over a vertex `v` has a point exactly when `v = 1`. -/
theorem nonempty_point_fiber_iff (v : (Δ[0] : SSet.{u}) ⟶ Δ[1]) :
    Nonempty ((Δ[0] : SSet.{u}) ⟶ pullback finalVertex v) ↔ finalVertex = v := by
  constructor
  · rintro ⟨z⟩
    have h := congrArg (z ≫ ·) (pullback.condition (f := finalVertex.{u}) (g := v))
    simp only [← Category.assoc] at h
    rwa [SSet.stdSimplex.isTerminalObj₀.hom_ext (z ≫ pullback.fst _ _) (𝟙 _),
      SSet.stdSimplex.isTerminalObj₀.hom_ext (z ≫ pullback.snd _ _) (𝟙 _),
      Category.id_comp, Category.id_comp] at h
  · intro h
    exact ⟨pullback.lift (𝟙 _) (𝟙 _) (by rw [h])⟩

/-- Transport along `0 ⟶ 1` is not an isomorphism in `H`: an inverse would map the
point of the fiber over `1` into the empty fiber over `0`. -/
theorem not_isIso_transport_walkingEdge :
    ¬ IsIso ((leftFibrationTransport finalVertex.{u} isLeftFibration_finalVertex).map
      (homMk walkingEdge)) := by
  intro hIso
  obtain ⟨m, -⟩ := Quot.exists_rep (inv ((leftFibrationTransport finalVertex.{u}
    isLeftFibration_finalVertex).map (homMk walkingEdge)))
  obtain ⟨z⟩ := (nonempty_point_fiber_iff _).2 walkingEdge_target.symm
  have h := (nonempty_point_fiber_iff
    (yonedaEquiv.symm ((Δ[1] : SSet.{u}).δ 1 (yonedaEquiv (𝟙 Δ[1]))))).1 ⟨z ≫ m⟩
  rw [walkingEdge_source] at h
  exact const_zero_ne_finalVertex h.symm

-- The final vertex inclusion is a left fibration but not a Kan fibration,
-- detected by Proposition 2.1.3.1.
example : ¬ Fibration finalVertex.{u} := fun h ↦
  not_isIso_transport_walkingEdge
    ((fibration_iff_isIso_leftFibrationTransport_map_homMk _ isLeftFibration_finalVertex).1 h
      walkingEdge)

-- A solution of the lifting problem over `0 ⟶ 1` exists, and its restriction
-- `f_!` to the fiber over `1` is not a homotopy equivalence of Kan fibers.
example : ∃ (P : pullback finalVertex.{u} (yonedaEquiv.symm
      ((Δ[1] : SSet.{u}).δ 1 (yonedaEquiv (𝟙 Δ[1])))) ⊗ Δ[1] ⟶ Δ[0])
    (b : pullback finalVertex.{u}
        (yonedaEquiv.symm ((Δ[1] : SSet.{u}).δ 1 (yonedaEquiv (𝟙 Δ[1])))) ⟶
      pullback finalVertex (yonedaEquiv.symm ((Δ[1] : SSet.{u}).δ 0 (yonedaEquiv (𝟙 Δ[1]))))),
    P ≫ finalVertex = CartesianMonoidalCategory.snd _ _ ≫ SSet.yonedaEquiv.symm walkingEdge.edge ∧
    SSet.ι₀ ≫ P = pullback.fst _ _ ∧ b ≫ pullback.fst _ _ = SSet.ι₁ ≫ P ∧
    ¬ HasSimplicialHomotopyInverse b := by
  obtain ⟨P, b, hP, h₀, hb⟩ :=
    exists_leftFibrationTransport_lift _ isLeftFibration_finalVertex walkingEdge
  exact ⟨P, b, hP, h₀, hb, fun h ↦ not_isIso_transport_walkingEdge
    ((isIso_leftFibrationTransport_map_homMk_iff _ _ walkingEdge P hP h₀ b hb).2 h)⟩

/-- The final vertex inclusion misses the vertex `0`. -/
theorem not_surjective_finalVertex : ¬ Function.Surjective (finalVertex.{u}.app (op ⦋0⦌)) := by
  intro h
  obtain ⟨x, hx⟩ := h (SSet.stdSimplex.obj₀Equiv.symm 0)
  have h' := congrArg SSet.stdSimplex.obj₀Equiv hx
  rw [Equiv.apply_symm_apply] at h'
  change (1 : Fin 2) = 0 at h'
  exact absurd h' (by decide)

-- By Lemma 2.1.3.2 the left fibration `{1} ⊆ Δ[1]` has no simplicial homotopy inverse.
example : ¬ HasSimplicialHomotopyInverse finalVertex.{u} := fun h ↦
  not_surjective_finalVertex
    (surjective_of_isLeftFibration_of_hasSimplicialHomotopyInverse _ isLeftFibration_finalVertex h)

/-- The cylinder `(a, t) ↦ max a t` on `Δ[1]`. -/
def maxCylinder : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1] where
  app _ := TypeCat.ofHom fun x ↦ SSet.stdSimplex.objMk
    ⟨fun i ↦ max (SSet.stdSimplex.asOrderHom x.1 i) (SSet.stdSimplex.asOrderHom x.2 i),
      (SSet.stdSimplex.asOrderHom x.1).monotone.max (SSet.stdSimplex.asOrderHom x.2).monotone⟩

theorem ι₀_maxCylinder : SSet.ι₀ ≫ maxCylinder.{u} = 𝟙 _ := by
  apply SSet.hom_ext
  rintro ⟨⟨d⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  apply SSet.stdSimplex.ext
  intro j
  change max (x j) 0 = x j
  exact max_eq_left (Fin.zero_le _)

theorem ι₁_maxCylinder :
    SSet.ι₁ ≫ maxCylinder.{u} = SSet.stdSimplex.isTerminalObj₀.from _ ≫ finalVertex := by
  apply SSet.hom_ext
  rintro ⟨⟨d⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  apply SSet.stdSimplex.ext
  intro j
  change max (x j) 1 = 1
  exact max_eq_right (Fin.le_last _)

-- The direction of the homotopy matters in Lemma 2.1.3.2. With `r : Δ[1] ⟶ Δ[0]` we have
-- `j ≫ r = 𝟙` and a homotopy `𝟙 ⟶ r ≫ j`. Since `j ≫ r = 𝟙`, the previous example rules out
-- a homotopy `r ≫ j ⟶ 𝟙`, which `HasSimplicialHomotopyInverse` requires.
example : ∃ (r : (Δ[1] : SSet.{u}) ⟶ Δ[0]) (H : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1]),
    finalVertex.{u} ≫ r = 𝟙 _ ∧ SSet.ι₀ ≫ H = 𝟙 _ ∧ SSet.ι₁ ≫ H = r ≫ finalVertex :=
  ⟨_, maxCylinder, SSet.stdSimplex.isTerminalObj₀.hom_ext _ _, ι₀_maxCylinder, ι₁_maxCylinder⟩

-- The transport functor of `j` still satisfies the identity and composition laws.
example : (leftFibrationTransport finalVertex.{u} isLeftFibration_finalVertex).map
      (homMk walkingEdge) ≫
    (leftFibrationTransport finalVertex.{u} isLeftFibration_finalVertex).map
      (homMk (Edge.id _)) =
    (leftFibrationTransport finalVertex.{u} isLeftFibration_finalVertex).map
      (homMk walkingEdge) :=
  leftFibrationTransport_map_homMk_comp _ _ (Edge.CompStruct.compId walkingEdge)

/-! ### The identity of `Δ[1]` -/

theorem isLeftFibration_id : IsLeftFibration (𝟙 (Δ[1] : SSet.{u})) :=
  (isLeftFibration_iff_leftFibrations _).2 (leftFibrations.id_mem _)

-- The identity is a Kan fibration, so transport along the nondegenerate edge is invertible.
example : IsIso ((leftFibrationTransport (𝟙 (Δ[1] : SSet.{u})) isLeftFibration_id).map
    (homMk walkingEdge)) :=
  (fibration_iff_isIso_leftFibrationTransport_map_homMk _ isLeftFibration_id).1
    inferInstance walkingEdge

-- Every morphism of `hΔ[1]` is inverted.
example {a b : (Δ[1] : SSet.{u}).HomotopyCategory} (f : a ⟶ b) :
    IsIso ((leftFibrationTransport (𝟙 (Δ[1] : SSet.{u})) isLeftFibration_id).map f) :=
  (fibration_iff_isIso_leftFibrationTransport_map _ isLeftFibration_id).1 inferInstance f

-- Every transport map over the identity has a simplicial homotopy inverse.
example {x y : (Δ[1] : SSet.{u}) _⦋0⦌} (e : Edge x y)
    (P : pullback (𝟙 (Δ[1] : SSet.{u})) (yonedaEquiv.symm x) ⊗ Δ[1] ⟶ Δ[1])
    (hP : P ≫ 𝟙 _ = CartesianMonoidalCategory.snd _ _ ≫ SSet.yonedaEquiv.symm e.edge)
    (h₀ : SSet.ι₀ ≫ P = pullback.fst _ _)
    (b : pullback (𝟙 (Δ[1] : SSet.{u})) (yonedaEquiv.symm x) ⟶ pullback (𝟙 _) (yonedaEquiv.symm y))
    (hb : b ≫ pullback.fst _ _ = SSet.ι₁ ≫ P) :
    HasSimplicialHomotopyInverse b :=
  (fibration_iff_hasSimplicialHomotopyInverse_transport _ isLeftFibration_id).1
    inferInstance e P hP h₀ b hb

end

end LeftFibrationTransportTests
