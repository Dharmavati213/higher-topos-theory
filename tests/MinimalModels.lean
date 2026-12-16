module

/-
`nonempty_invStruct_codiscrete` adapts the private `nonempty_invStruct_codiscrete`
(LeanFormalizations/CompleteSegalSpaces/OrdinalGroupoidCore.lean)
at 8ee304188d38b22d3972836a7a7f75c9c4a04c41.
Copyright (c) 2026 The lean-formalizations contributors.
Used under Apache-2.0, see LICENSES/lean-formalizations-Apache-2.0.txt.
-/
import HigherToposTheory
import Mathlib.AlgebraicTopology.SimplicialSet.NerveCodiscrete

/-!
Root-import regressions for HTT Proposition 2.3.3.8.
Run with `lake env lean -DwarningAsError=true tests/MinimalModels.lean`
after building the Book.
-/

open CategoryTheory Limits MonoidalCategory Opposite SSet HigherToposTheory
open scoped Simplicial

universe u

namespace MinimalModelsTests
noncomputable section

/-! ### The relation `σ ∼ σ'` -/

-- Reflexivity, symmetry and transitivity for an inner fibration.
example {X S : SSet.{u}} (p : X ⟶ S) [InnerFibration p] {n : ℕ} {σ σ' σ'' : Δ[n] ⟶ X}
    (h : IsHomotopicRelBoundary p σ σ') (h' : IsHomotopicRelBoundary p σ' σ'') :
    IsHomotopicRelBoundary p σ'' σ :=
  (h.trans h').symm

example {X S : SSet.{u}} (p : X ⟶ S) [InnerFibration p] (n : ℕ) :
    Equivalence (fun σ σ' : Δ[n] ⟶ X ↦ IsHomotopicRelBoundary p σ σ') :=
  isHomotopicRelBoundary_equivalence p n

-- The two vertices of the walking isomorphism are related in both orders, and the composite
-- relation returns to the first vertex.
example : IsHomotopicRelBoundary (n := 0) (terminal.from coherentIso.{u})
    (SSet.const coherentIso.x₁) (SSet.const coherentIso.x₀) :=
  IsHomotopicRelBoundary.symm isHomotopicRelOver_coherentIso

example : IsHomotopicRelBoundary (n := 0) (terminal.from coherentIso.{u})
    (SSet.const coherentIso.x₀) (SSet.const coherentIso.x₀) :=
  IsHomotopicRelBoundary.trans isHomotopicRelOver_coherentIso
    (IsHomotopicRelBoundary.symm isHomotopicRelOver_coherentIso)

-- Related degenerate simplices are equal.
example {X S : SSet.{u}} (p : X ⟶ S) {n : ℕ} {σ σ' : Δ[n] ⟶ X}
    (h : IsHomotopicRelBoundary p σ σ') (hσ : yonedaEquiv σ ∈ X.degenerate n)
    (hσ' : yonedaEquiv σ' ∈ X.degenerate n) : σ = σ' :=
  h.eq_of_mem_degenerate hσ hσ'

/-! ### Parts (1) to (4) -/

example {X S : SSet.{u}} (p : X ⟶ S) [InnerFibration p] :
    ∃ (X' : X.Subcomplex) (r : X ⟶ X'), X'.ι ≫ r = 𝟙 _ ∧
      IsMinimalInnerFibration (X'.ι ≫ p) ∧ r ≫ X'.ι ≫ p = p ∧
      IsHomotopicRelOver p X'.ι X'.ι p (𝟙 X) (r ≫ X'.ι) ∧
      ∀ {T} (g : T ⟶ S), categoricalEquivalences
        (pullback.map (X'.ι ≫ p) g p g X'.ι (𝟙 T) (𝟙 S) (by simp) (by simp)) :=
  exists_minimalModel p

example {X S T : SSet.{u}} (p : X ⟶ S) [InnerFibration p] (g : T ⟶ S) :
    categoricalEquivalences (pullback.map ((minimalModel p).ι ≫ p) g p g
      (minimalModel p).ι (𝟙 T) (𝟙 S) (by simp) (by simp)) :=
  categoricalEquivalences_minimalModel_pullback p g

-- The recursive description of `X′`.
example {X S : SSet.{u}} (p : X ⟶ S) [InnerFibration p] {n : ℕ} (σ : Δ[n] ⟶ X) :
    Subcomplex.range σ ≤ minimalModel p ↔
      minimalModelRep p σ = σ ∧ Subcomplex.range ((boundary n).ι ≫ σ) ≤ minimalModel p :=
  range_le_minimalModel_iff σ

/-! ### The codiscrete category on `Bool` over `Δ⁰`

Its nerve is an ∞-category with two distinct vertices joined by an invertible edge, so it is not
minimal. Its minimal model has exactly one simplex in each dimension. -/

/-- The nerve of the codiscrete category on `Bool`. -/
abbrev B : SSet.{0} := nerve (Codiscrete Bool)

/-- Its projection to `Δ⁰`. -/
abbrev q : B ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from B

instance : InnerFibration q :=
  (quasicategory_iff_of_isTerminal q stdSimplex.isTerminalObj₀).1 inferInstance

theorem nonempty_invStruct_codiscrete {x y : B _⦋0⦌} (e : B.Edge x y) :
    Nonempty e.InvStruct := by
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective e
  let g := (Codiscrete.iso y x).hom
  refine ⟨⟨nerve.edgeMk g, ?_, ?_⟩⟩
  · rw [← nerve.edgeMk_id]
    exact ((nerve.nonempty_compStruct_iff f g (𝟙 x)).2 (Subsingleton.elim _ _)).some
  · rw [← nerve.edgeMk_id]
    exact ((nerve.nonempty_compStruct_iff g f (𝟙 y)).2 (Subsingleton.elim _ _)).some

/-- Any two vertices are related over `Δ⁰`. -/
theorem isHomotopicRelBoundary_vertex (x y : B _⦋0⦌) :
    IsHomotopicRelBoundary (n := 0) q (SSet.const x) (SSet.const y) := by
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨I⟩ := nonempty_invStruct_codiscrete (nerve.edgeMk (Codiscrete.iso x y).hom)
  exact (isHomotopicRelOver_stdSimplex_iff q _ _ _ _).2 (isHomotopicRelOver_const_of_invStruct I)

/-- Vertices are determined by the constant maps at them. -/
theorem eq_of_const_eq {a b : B _⦋0⦌} (h : (SSet.const a : Δ[0] ⟶ B) = SSet.const b) : a = b := by
  have h' := congrArg SSet.yonedaEquiv h
  rwa [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h'

-- The nerve itself is not minimal.
example : ¬ IsMinimalInnerFibration q := fun h ↦ by
  have := eq_of_const_eq (h.2 0 _ _ (isHomotopicRelBoundary_vertex
    (nerveEquiv.symm (Codiscrete.mk false)) (nerveEquiv.symm (Codiscrete.mk true))))
  have := congrArg (fun z ↦ (nerveEquiv z).as) this
  simp at this

-- Its minimal model is a minimal inner fibration over `Δ⁰`.
example : IsMinimalInnerFibration ((minimalModel q).ι ≫ q) :=
  isMinimalInnerFibration_minimalModel q

/-- The minimal model has at most one vertex: two of its vertices are related, and both are the
chosen representative of their class. -/
theorem minimalModel_vertex_eq (x y : B _⦋0⦌) (hx : x ∈ (minimalModel q).obj (op ⦋0⦌))
    (hy : y ∈ (minimalModel q).obj (op ⦋0⦌)) : x = y := by
  have hr (z : B _⦋0⦌) (hz : z ∈ (minimalModel q).obj (op ⦋0⦌)) :
      Subcomplex.range (SSet.const z : Δ[0] ⟶ B) ≤ minimalModel q := by
    rw [← SSet.yonedaEquiv_symm_zero, Subcomplex.range_eq_ofSimplex, Equiv.apply_symm_apply,
      Subcomplex.ofSimplex_le_iff]
    exact hz
  exact eq_of_const_eq
    ((isHomotopicRelBoundary_vertex x y).eq_of_range_le_minimalModel (hr x hx) (hr y hy))

/-- The minimal model has exactly one simplex in each dimension: simplices of the nerve of a
codiscrete category are determined by their vertices. -/
theorem minimalModel_subsingleton (n : ℕ) : Subsingleton ((minimalModel q).obj (op ⦋n⦌)) := by
  refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext (Equiv.injective Codiscrete.equivFun (funext fun k ↦ ?_))⟩
  have e := minimalModel_vertex_eq _ _ ((minimalModel q).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ k).op hx)
    ((minimalModel q).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ k).op hy)
  exact congrArg (fun z ↦ Codiscrete.equivFun z 0) e

theorem minimalModel_nonempty (n : ℕ) : Nonempty ((minimalModel q).obj (op ⦋n⦌)) := by
  let σ : Δ[0] ⟶ B := SSet.const (nerveEquiv.symm (Codiscrete.mk false))
  have h : Subcomplex.range (minimalModelRep q σ) ≤ minimalModel q :=
    range_minimalModelRep_le (by rintro _ _ ⟨⟨x, hx⟩, rfl⟩; simp at hx)
  rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff] at h
  exact ⟨⟨_, (minimalModel q).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op h⟩⟩

-- The minimal model is a single point: one simplex in each dimension.
example (n : ℕ) : Nonempty ((minimalModel q).obj (op ⦋n⦌)) ∧
    Subsingleton ((minimalModel q).obj (op ⦋n⦌)) :=
  ⟨minimalModel_nonempty n, minimalModel_subsingleton n⟩

end
end MinimalModelsTests
