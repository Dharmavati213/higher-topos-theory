import HigherToposTheory

/-!
Witnesses for the closure properties of the categorical equivalences of HTT Definition 1.1.5.14
and for HTT Lemma 2.2.5.2. Run with
`lake env lean -DwarningAsError=true tests/CategoricalEquivalenceClosure.lean`
after building the Book.

* Inner horn inclusions are categorical equivalences, and so are their composites with the
  units of quasicategory replacement.
* The inclusion `Λ[2, 1] ⟶ Δ[2]` induces a categorical equivalence of quasicategory
  replacements.
* Negative example: the inclusion of the vertex `0` into `Δ[1]` is not a categorical
  equivalence. Every arrow of the homotopy category of a standard simplex goes up in the
  vertex order, so `1` is not isomorphic to `0` there and lies outside the essential image.
* The example of HTT Remark 2.2.5.3: the inner horn inclusion `Λ[2, 1] ⟶ Δ[2]` is a
  categorical equivalence, its preimage along the edge `{0, 2}` of `Δ[2]` is `∂Δ[1]`, and the
  inclusion `∂Δ[1] ⟶ Δ[1]` is not a categorical equivalence. Every arrow of the homotopy
  category of `∂Δ[1]` joins a vertex to itself, while `Δ[1]` has an edge from `0` to `1`, so
  the induced functor is not full. The remark's conclusion, that the Joyal model structure is
  not right proper, needs that model structure (HTT Theorem 2.2.5.1) and is not checked here.
-/

open CategoryTheory Opposite HigherToposTheory
open scoped Simplicial

universe u

namespace CategoricalEquivalenceClosureTests

/-! ### Lemma 2.2.5.2 and two-out-of-three -/

theorem horn_three_one : SimplicialMap.IsCategoricalEquivalence
    (Λ[3, 1].ι : (Λ[3, 1] : SSet.{u}) ⟶ Δ[3]) :=
  SimplicialMap.isCategoricalEquivalence_of_innerAnodyneExtensions
    (SSet.innerAnodyneExtensions.horn_ι (by decide) (by decide))

example : SimplicialMap.IsCategoricalEquivalence
    ((Λ[3, 1].ι : (Λ[3, 1] : SSet.{u}) ⟶ Δ[3]) ≫ SSet.quasicategoryReplacementUnit.app Δ[3]) :=
  horn_three_one.comp (SimplicialMap.isCategoricalEquivalence_quasicategoryReplacementUnit _)

-- Cancelling the horn inclusion recovers the replacement unit of `Δ[3]`.
example : SimplicialMap.IsCategoricalEquivalence
    (SSet.quasicategoryReplacementUnit.app (Δ[3] : SSet.{u})) :=
  horn_three_one.of_precomp (horn_three_one.comp
    (SimplicialMap.isCategoricalEquivalence_quasicategoryReplacementUnit _))

-- Cancelling the replacement unit recovers the horn inclusion.
example : SimplicialMap.IsCategoricalEquivalence
    (Λ[3, 1].ι : (Λ[3, 1] : SSet.{u}) ⟶ Δ[3]) :=
  (SimplicialMap.isCategoricalEquivalence_quasicategoryReplacementUnit _).of_postcomp
    (horn_three_one.comp
      (SimplicialMap.isCategoricalEquivalence_quasicategoryReplacementUnit _))

example (n : ℕ) (e : (Δ[n] : SSet.{u}) ≅ Δ[n]) : SimplicialMap.IsCategoricalEquivalence e.hom :=
  SimplicialMap.IsCategoricalEquivalence.of_isIso e.hom

/-! ### Quasicategory replacement -/

example : SimplicialMap.IsCategoricalEquivalence
    (SSet.quasicategoryReplacement.map (Λ[2, 1].ι : (Λ[2, 1] : SSet.{u}) ⟶ Δ[2])) :=
  (SimplicialMap.isCategoricalEquivalence_iff_quasicategoryReplacement_map _).1
    SimplicialMap.isCategoricalEquivalence_horn_two_one

/-! ### A map that is not a categorical equivalence -/

/-- Every arrow of the homotopy category of `Δ[n]` goes up in the vertex order. -/
theorem le_of_hom {n : ℕ} {a b : (Δ[n] : SSet.{u}).HomotopyCategory} (φ : a ⟶ b) :
    SSet.HomotopyCategory.objEquiv a 0 ≤ SSet.HomotopyCategory.objEquiv b 0 := by
  induction φ using SSet.HomotopyCategory.hom_rec with
  | @homMk x y e =>
    have h₀ : (Δ[n] : SSet.{u}).δ 1 e.edge 0 = e.edge 0 := rfl
    have h₁ : (Δ[n] : SSet.{u}).δ 0 e.edge 0 = e.edge 1 := rfl
    rw [e.src_eq] at h₀
    rw [e.tgt_eq] at h₁
    change x 0 ≤ y 0
    rw [h₀, h₁]
    exact SSet.stdSimplex.monotone_apply e.edge (Fin.zero_le 1)
  | comp _ _ hf hg => exact hf.trans hg

/-- The inclusion of the vertex `0` into `Δ[1]` is not a categorical equivalence. -/
theorem not_isCategoricalEquivalence_vertex_zero :
    ¬ SimplicialMap.IsCategoricalEquivalence (SSet.stdSimplex.{u}.δ (1 : Fin 2)) := by
  intro h
  have := h.isEquivalence_mapHomotopyCategory
  obtain ⟨a, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage
    (SSet.mapHomotopyCategory (SSet.stdSimplex.{u}.δ (1 : Fin 2)))
    (SSet.HomotopyCategory.mk (SSet.stdSimplex.obj₀Equiv.symm 1))
  induction a using SSet.HomotopyCategory.rec with
  | mk x =>
    obtain rfl : x = SSet.stdSimplex.obj₀Equiv.symm 0 :=
      SSet.stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
    exact absurd (le_of_hom e.inv) (by decide)

/-! ### The example of Remark 2.2.5.3 -/

example : SimplicialMap.IsCategoricalEquivalence (Λ[2, 1].ι : (Λ[2, 1] : SSet.{u}) ⟶ Δ[2]) :=
  SimplicialMap.isCategoricalEquivalence_horn_two_one

/-- The preimage of the inner horn `Λ[2, 1]` along the edge `{0, 2}` of `Δ[2]` is `∂Δ[1]`. -/
theorem preimage_horn_two_one :
    (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).preimage (SSet.stdSimplex.δ 1) = ∂Δ[1] := by
  ext ⟨m⟩ s
  induction m using SimplexCategory.rec with
  | _ d =>
  simp only [SSet.Subcomplex.preimage_obj, Set.mem_preimage]
  rw [SSet.mem_horn_iff_notMem_range, SSet.mem_boundary_iff_notMem_range]
  constructor
  · rintro ⟨k, hk, hr⟩
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
    exact ⟨j, fun ⟨i, hi⟩ ↦ hr ⟨i, by rw [← hi]; rfl⟩⟩
  · rintro ⟨j, hr⟩
    refine ⟨(1 : Fin 3).succAbove j, Fin.succAbove_ne _ _, fun ⟨i, hi⟩ ↦ hr ⟨i, ?_⟩⟩
    exact (Fin.succAbove_right_injective (p := (1 : Fin 3))) hi

/-- Every arrow of the homotopy category of `∂Δ[1]` joins a vertex to itself. -/
theorem eq_of_hom_boundary_one {a b : (∂Δ[1] : SSet.{u}).HomotopyCategory} (φ : a ⟶ b) :
    (SSet.HomotopyCategory.objEquiv a).1 0 = (SSet.HomotopyCategory.objEquiv b).1 0 := by
  induction φ using SSet.HomotopyCategory.hom_rec with
  | @homMk x y e =>
    have h₀ : ((∂Δ[1] : SSet.{u}).δ 1 e.edge).1 0 = e.edge.1 0 := rfl
    have h₁ : ((∂Δ[1] : SSet.{u}).δ 0 e.edge).1 0 = e.edge.1 1 := rfl
    rw [e.src_eq] at h₀
    rw [e.tgt_eq] at h₁
    change x.1 0 = y.1 0
    rw [h₀, h₁]
    obtain ⟨j, hj⟩ := (SSet.mem_boundary_iff_notMem_range e.edge.1).1 e.edge.2
    have hle : e.edge.1 0 ≤ e.edge.1 1 :=
      SSet.stdSimplex.monotone_apply e.edge.1 (Fin.zero_le 1)
    by_contra hne
    have h₂ := Fin.lt_def.1 (lt_of_le_of_ne hle hne)
    have h₃ := (e.edge.1 1).isLt
    apply hj
    fin_cases j
    · exact ⟨0, Fin.ext (by simp; omega)⟩
    · exact ⟨1, Fin.ext (by simp; omega)⟩
  | comp _ _ hf hg => exact hf.trans hg

/-- The vertex `i` of `∂Δ[1]`. -/
abbrev boundaryOneVertex (i : Fin 2) : (∂Δ[1] : SSet.{u}) _⦋0⦌ :=
  ⟨SSet.stdSimplex.obj₀Equiv.symm i, by
    rw [SSet.mem_boundary_iff_notMem_range]
    exact ⟨i + 1, by rintro ⟨j, hj⟩; fin_cases j; revert hj; fin_cases i <;> decide⟩⟩

/-- The inclusion `∂Δ[1] ⟶ Δ[1]` is not a categorical equivalence. -/
theorem not_isCategoricalEquivalence_boundary_one :
    ¬ SimplicialMap.IsCategoricalEquivalence (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι := by
  intro h
  have := h.isEquivalence_mapHomotopyCategory
  let e : SSet.Edge (SSet.stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌)
      (SSet.stdSimplex.obj₀Equiv.symm 1) :=
    .mk (SSet.stdSimplex.edge 1 0 1 (by decide)) (by decide) (by decide)
  obtain ⟨φ, -⟩ :=
    (SSet.mapHomotopyCategory (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι).map_surjective
      (X := SSet.HomotopyCategory.mk (boundaryOneVertex 0))
      (Y := SSet.HomotopyCategory.mk (boundaryOneVertex 1)) (SSet.HomotopyCategory.homMk e)
  exact absurd (eq_of_hom_boundary_one φ) (by decide)

end CategoricalEquivalenceClosureTests
