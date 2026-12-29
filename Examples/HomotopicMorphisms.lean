module

import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
import HigherToposTheory.Chapter2.HomotopicMorphisms
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Concrete Examples and Negative Controls for HTT Proposition 2.2.5.7

This module exercises `HigherToposTheory.Chapter2.HomotopicMorphisms` on concrete ∞-categories
(`SSet.coherentIso` and the nerve `N(Fin 2)` of the 2-element poset `0 ≤ 1`):
- **Positive witness (`K = Δ⁰`, `C = coherentIso`)**: the two distinct point inclusions
  `const x₀ ≠ const x₁ : Δ⁰ ⟶ coherentIso` ARE homotopic, ARE left-homotopic, and lie in the same
  path component of `equivalenceCore (Fun(Δ⁰, coherentIso))`.
- **Positive witness on non-trivial source (`K = Δ¹`, `C = coherentIso`)**: two distinct maps
  `const x₀ ≠ const x₁ : Δ¹ ⟶ coherentIso` ARE homotopic and left-homotopic.
- **Genuine negative control (`K = Δ⁰`, `C = N(Fin 2)`)**: even though there IS a directed
  morphism `0 → 1` in `N(Fin 2)` (extending `0 ∐ 1` over `Δ⁰ ⊗ Δ¹`), the two vertex maps
  `0, 1 : Δ⁰ ⟶ N(Fin 2)` are NOT homotopic and therefore by HTT Proposition 2.2.5.7 are NOT
  left-homotopic, and do NOT extend over `Δ⁰ ⊗ S` for any contractible Kan complex `S` with
  distinct vertices `x ≠ y`.
- **Genuine negative control on non-trivial source (`K = Δ¹`, `C = N(Fin 2)`)**: the constant
  map `0 : Δ¹ ⟶ N(Fin 2)` and the non-degenerate edge `0 → 1 : Δ¹ ⟶ N(Fin 2)` are NOT homotopic
  and NOT left-homotopic (even though there is a natural transformation from `0` to `0 → 1`).
- **Non-triviality of the mapping-cylinder hypothesis**: `Δ¹` is NOT a Joyal mapping cylinder for
  `Δ⁰` because `Δ¹ ⟶ Δ⁰` is NOT a categorical equivalence (showing why the directed cylinder
  `Δ⁰ ⊗ Δ¹` in Example 3 does not witness `AreLeftHomotopic`).

Run with `lake env lean -DwarningAsError=true Examples/HomotopicMorphisms.lean` after building the Book.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite
open SSet HigherToposTheory
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples.HomotopicMorphisms

noncomputable section

/-- The 2-element poset `0 ≤ 1` in `Type u`. -/
abbrev TwoPoset : Type u := ULift.{u} (Fin 2)

/-- The ∞-category `N(Fin 2)`. -/
abbrev Two : SSet.{u} := nerve TwoPoset.{u}

/-- The 0-simplex of `Two` at `i : Fin 2`. -/
private def twoPt (i : Fin 2) : Two.{u} _⦋0⦌ :=
  (Functor.const _).obj ⟨i⟩

/-- In `Two = N(Fin 2)`, the two vertex maps `0, 1 : Δ⁰ ⟶ Two` are NOT homotopic. -/
private theorem not_areHomotopic_twoPt_zero_one :
    ¬ AreHomotopic (SSet.const (twoPt.{u} 0) : (Δ[0] : SSet.{u}) ⟶ Two.{u})
        (SSet.const (twoPt.{u} 1)) := by
  intro h
  have : (SSet.coherentIso.{u}).KanComplex := coherentIso_kanComplex
  obtain ⟨H, h₀, h₁⟩ := (areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).1 h
  let k : SSet.coherentIso.{u} ⟶ Two.{u} :=
    lift (SSet.stdSimplex.isTerminalObj₀.from SSet.coherentIso.{u}) (𝟙 _) ≫ H
  have hk₀ : k.app (op ⦋0⦌) SSet.coherentIso.x₀ = twoPt 0 := by
    have h1 : (SSet.const (X := (Δ[0] : SSet.{u})) SSet.coherentIso.x₀) ≫ k =
        SSet.const (twoPt 0) := by
      dsimp only [k]
      rw [← Category.assoc]
      have hfac : (SSet.const (X := (Δ[0] : SSet.{u})) SSet.coherentIso.x₀) ≫
          lift (SSet.stdSimplex.isTerminalObj₀.from SSet.coherentIso.{u}) (𝟙 _) =
          lift (𝟙 (Δ[0] : SSet.{u})) (SSet.const SSet.coherentIso.x₀) := by
        apply CartesianMonoidalCategory.hom_ext
        · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
        · simp
      rw [hfac, h₀]
    have h2 := congrArg SSet.yonedaEquiv h1
    rwa [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h2
  have hk₁ : k.app (op ⦋0⦌) SSet.coherentIso.x₁ = twoPt 1 := by
    have h1 : (SSet.const (X := (Δ[0] : SSet.{u})) SSet.coherentIso.x₁) ≫ k =
        SSet.const (twoPt 1) := by
      dsimp only [k]
      rw [← Category.assoc]
      have hfac : (SSet.const (X := (Δ[0] : SSet.{u})) SSet.coherentIso.x₁) ≫
          lift (SSet.stdSimplex.isTerminalObj₀.from SSet.coherentIso.{u}) (𝟙 _) =
          lift (𝟙 (Δ[0] : SSet.{u})) (SSet.const SSet.coherentIso.x₁) := by
        apply CartesianMonoidalCategory.hom_ext
        · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
        · simp
      rw [hfac, h₁]
    have h2 := congrArg SSet.yonedaEquiv h1
    rwa [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h2
  -- `k` maps the directed inverse edge `coherentIso.inv` from `x₁` to `x₀` into `Two`,
  -- giving an edge `twoPt 1 → twoPt 0` in `Two = N(Fin 2)`, impossible!
  let edge := k.app (op ⦋1⦌) SSet.coherentIso.inv.edge
  have hsrc : Two.{u}.δ 1 edge = twoPt 1 := (SSet.coherentIso.inv.map k).src_eq.trans hk₁
  have htgt : Two.{u}.δ 0 edge = twoPt 0 := (SSet.coherentIso.inv.map k).tgt_eq.trans hk₀
  have h10 : (twoPt.{u} 1).obj 0 ≤ (twoPt.{u} 0).obj 0 := by
    rw [← hsrc, ← htgt]
    exact leOfHom (edge.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide)))
  exact absurd (show (1 : Fin 2) ≤ 0 from h10) (by decide)

/-! ### Example 1: Distinct yet homotopic & left-homotopic vertices in `coherentIso` -/

example :
    let f : (Δ[0] : SSet.{u}) ⟶ SSet.coherentIso.{u} := SSet.const SSet.coherentIso.x₀
    let g : (Δ[0] : SSet.{u}) ⟶ SSet.coherentIso.{u} := SSet.const SSet.coherentIso.x₁
    f ≠ g ∧ AreHomotopic f g ∧ AreLeftHomotopic f g ∧
      π₀.mk (equivalenceCoreVertex ((functorSimplicialSetVertexEquiv Δ[0] _).symm f)) =
        π₀.mk (equivalenceCoreVertex ((functorSimplicialSetVertexEquiv Δ[0] _).symm g)) := by
  intro f g
  have : (SSet.coherentIso.{u}).KanComplex := coherentIso_kanComplex
  have hne : f ≠ g := by
    intro h
    have h0 := congrArg SSet.yonedaEquiv h
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h0
    exact coherentIso_x₀_ne_x₁ h0
  have hleft : AreLeftHomotopic f g := by
    refine ⟨coherentIsoCylinder (Δ[0] : SSet.{u}), snd Δ[0] SSet.coherentIso.{u}, ?_, ?_⟩
    · change lift (𝟙 (Δ[0] : SSet.{u})) (SSet.const SSet.coherentIso.x₀) ≫ snd _ _ = f
      rw [lift_snd]
    · change lift (𝟙 (Δ[0] : SSet.{u})) (SSet.const SSet.coherentIso.x₁) ≫ snd _ _ = g
      rw [lift_snd]
  have hhom : AreHomotopic f g := (areHomotopic_iff_areLeftHomotopic f g).2 hleft
  have hπ : π₀.mk (equivalenceCoreVertex ((functorSimplicialSetVertexEquiv Δ[0] _).symm f)) =
      π₀.mk (equivalenceCoreVertex ((functorSimplicialSetVertexEquiv Δ[0] _).symm g)) :=
    (areHomotopic_iff_same_component_equivalenceCore f g).1 hhom
  exact ⟨hne, hhom, hleft, hπ⟩

/-! ### Example 2: Distinct yet homotopic & left-homotopic maps `Δ¹ ⟶ coherentIso` -/

example :
    let f : (Δ[1] : SSet.{u}) ⟶ SSet.coherentIso.{u} := SSet.const SSet.coherentIso.x₀
    let g : (Δ[1] : SSet.{u}) ⟶ SSet.coherentIso.{u} := SSet.const SSet.coherentIso.x₁
    f ≠ g ∧ AreHomotopic f g ∧ AreLeftHomotopic f g := by
  intro f g
  have : (SSet.coherentIso.{u}).KanComplex := coherentIso_kanComplex
  have hne : f ≠ g := by
    intro h
    have h0 := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌))
      (stdSimplex.obj₀Equiv.symm 0)
    have hf0 : f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = SSet.coherentIso.x₀ := by
      have hid : (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌) := by
        rw [← op_id]; congr 1; ext i; exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
      change SSet.coherentIso.{u}.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op SSet.coherentIso.x₀ = _
      rw [hid, SSet.coherentIso.{u}.map_id]; rfl
    have hg0 : g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = SSet.coherentIso.x₁ := by
      have hid : (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌) := by
        rw [← op_id]; congr 1; ext i; exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
      change SSet.coherentIso.{u}.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op SSet.coherentIso.x₁ = _
      rw [hid, SSet.coherentIso.{u}.map_id]; rfl
    rw [hf0, hg0] at h0
    exact coherentIso_x₀_ne_x₁ h0
  have hleft : AreLeftHomotopic f g := by
    refine ⟨coherentIsoCylinder (Δ[1] : SSet.{u}), snd Δ[1] SSet.coherentIso.{u}, ?_, ?_⟩
    · change lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const SSet.coherentIso.x₀) ≫ snd _ _ = f
      rw [lift_snd]
    · change lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const SSet.coherentIso.x₁) ≫ snd _ _ = g
      rw [lift_snd]
  exact ⟨hne, (areHomotopic_iff_areLeftHomotopic f g).2 hleft, hleft⟩

/-! ### Example 3: Genuine negative control in `N(Fin 2)` (directed morphism ≠ homotopy) -/

/-- A directed edge `Δ⁰ ⊗ Δ¹ ⟶ N(Fin 2)` connects `0` to `1`, yet `0, 1 : Δ⁰ ⟶ N(Fin 2)` are
NOT homotopic, NOT left-homotopic, and do NOT extend over `Δ⁰ ⊗ S` for any contractible Kan
complex `S` with distinct vertices `x ≠ y`. -/
example :
    let f : (Δ[0] : SSet.{u}) ⟶ Two.{u} := SSet.const (twoPt 0)
    let g : (Δ[0] : SSet.{u}) ⟶ Two.{u} := SSet.const (twoPt 1)
    (∃ H : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ Two.{u},
        lift (𝟙 Δ[0]) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ H = f ∧
        lift (𝟙 Δ[0]) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ H = g) ∧
      ¬ AreHomotopic f g ∧
      ¬ AreLeftHomotopic f g ∧
      (∀ (S : SSet.{u}) [S.KanComplex], IsWeaklyContractible S →
        ∀ {x y : S _⦋0⦌}, x ≠ y →
          ¬ ∃ H : (Δ[0] : SSet.{u}) ⊗ S ⟶ Two.{u},
            lift (𝟙 Δ[0]) (SSet.const x) ≫ H = f ∧ lift (𝟙 Δ[0]) (SSet.const y) ≫ H = g) := by
  intro f g
  have hnot_hom : ¬ AreHomotopic f g := not_areHomotopic_twoPt_zero_one
  have hnot_left : ¬ AreLeftHomotopic f g :=
    fun hl ↦ hnot_hom ((areHomotopic_iff_areLeftHomotopic f g).2 hl)
  refine ⟨?_, hnot_hom, hnot_left, fun S _ hS x y hxy hcyl ↦
    hnot_hom ((areHomotopic_iff_exists_contractibleKanCylinder_hom hS hxy f g).2 hcyl)⟩
  -- Directed edge `Δ⁰ ⊗ Δ¹ —snd→ Δ¹ ≅ N(Fin 2)` connects `0` to `1`:
  refine ⟨snd Δ[0] Δ[1] ≫ (stdSimplex.isoNerve 1).hom, ?_, ?_⟩
  · rw [lift_snd_assoc]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const]
    refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun i j _ ↦ Subsingleton.elim _ _)
    fin_cases i; rfl
  · rw [lift_snd_assoc]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const]
    refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun i j _ ↦ Subsingleton.elim _ _)
    fin_cases i; rfl

/-! ### Example 4: Genuine negative control on `K = Δ¹` in `N(Fin 2)` -/

/-- The constant map `0 : Δ¹ ⟶ N(Fin 2)` and the identity edge `0 → 1 : Δ¹ ⟶ N(Fin 2)` are NOT
homotopic and NOT left-homotopic (evaluating at the target vertex `1 : Δ⁰ ⟶ Δ¹` recovers Example 3). -/
example :
    let f : (Δ[1] : SSet.{u}) ⟶ Two.{u} := SSet.const (twoPt 0)
    let g : (Δ[1] : SSet.{u}) ⟶ Two.{u} := (stdSimplex.isoNerve 1).hom
    ¬ AreHomotopic f g ∧ ¬ AreLeftHomotopic f g := by
  intro f g
  have hnot_hom : ¬ AreHomotopic f g := by
    intro h
    let v1 : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm 1)
    have h01 : AreHomotopic (v1 ≫ f) (v1 ≫ g) := h.comp_left v1
    have hvf : v1 ≫ f = SSet.const (twoPt 0) := SSet.comp_const _ _
    have hvg : v1 ≫ g = SSet.const (twoPt 1) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const]
      refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun i j _ ↦ Subsingleton.elim _ _)
      fin_cases i; rfl
    rw [hvf, hvg] at h01
    exact not_areHomotopic_twoPt_zero_one h01
  exact ⟨hnot_hom, fun hl ↦ hnot_hom ((areHomotopic_iff_areLeftHomotopic f g).2 hl)⟩

/-! ### Example 5: `Δ¹` is NOT a Joyal mapping cylinder for `Δ⁰` -/

/-- The directed interval `Δ¹` has a non-categorical-equivalence projection `Δ¹ ⟶ Δ⁰`, so `Δ¹`
cannot serve as the retraction of a Joyal mapping cylinder for `Δ⁰` (explaining why the directed
edge `Δ⁰ ⊗ Δ¹ ⟶ N(Fin 2)` in Example 3 does not contradict HTT Proposition 2.2.5.7). -/
example : ¬ SimplicialMap.IsCategoricalEquivalence
    (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) :=
  SimplicialMap.not_isCategoricalEquivalence_stdSimplex_one_toPoint

end

end HigherToposTheory.Examples.HomotopicMorphisms
