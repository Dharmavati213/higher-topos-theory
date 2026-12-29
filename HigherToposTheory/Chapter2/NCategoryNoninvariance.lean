module

public import HigherToposTheory.Chapter2.NCategories
public import HigherToposTheory.Chapter1.GeometricEnrichedComparison
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences
import Mathlib.CategoryTheory.Adjunction.Evaluation

/-!
# Noninvariance of n-categories under categorical equivalence

[HTT Remark 2.3.4.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=126)
states that being an `n`-category is not invariant under categorical equivalence.
For each integer `n`, choose `k > n` and take the right adjoint to evaluation
at degree `k` of the two-element type. Maps into this simplicial set are
labelings of the `k`-simplices. Labels extend along degreewise injections,
so the map to the point is a trivial Kan fibration. On the standard
`k`-simplex, two labels can differ at its identity simplex and still agree
on its boundary, which violates condition (2) of HTT Definition 2.3.4.1.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private abbrev twoLabels : Type u := ULift.{u} Bool

private abbrev cofreeSimplexLabels (k : ℕ) : SSet.{u} :=
  (evaluationRightAdjoint (Type u) (op ⦋k⦌)).obj twoLabels.{u}

private theorem cofreeSimplexLabels_rlp (k : ℕ) :
    (monomorphisms SSet.{u}).rlp
      (stdSimplex.isTerminalObj₀.from (cofreeSimplexLabels.{u} k)) := by
  intro A B i hi
  let : Mono i := hi
  constructor
  intro f g _
  let adj := evaluationAdjunctionLeft (Type u) (op ⦋k⦌)
  let labelA := (adj.homEquiv A twoLabels.{u}).symm f
  let labelB : B.obj (op ⦋k⦌) ⟶ twoLabels.{u} :=
    TypeCat.ofHom (Function.extend (i.app (op ⦋k⦌)) labelA (fun _ ↦ ULift.up false))
  refine CommSq.HasLift.mk' ⟨adj.homEquiv B _ labelB, ?_, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  apply (adj.homEquiv A twoLabels.{u}).symm.injective
  rw [adj.homEquiv_naturality_left_symm, Equiv.symm_apply_apply]
  ext x
  exact congrArg ULift.down
    ((injective_of_mono (i.app (op ⦋k⦌))).extend_apply labelA (fun _ ↦ ULift.up false) x)

private theorem not_isNCategory_cofreeSimplexLabels {n : ℤ} {k : ℕ} (hkn : n < k) :
    ¬ IsNCategory n (cofreeSimplexLabels.{u} k) := by
  classical
  intro h
  let d := op ⦋k⦌
  let adj := evaluationAdjunctionLeft (Type u) d
  let idSimplex : (Δ[k] : SSet.{u}).obj d := stdSimplex.objMk .id
  let label₀ : (Δ[k] : SSet.{u}).obj d ⟶ twoLabels.{u} := TypeCat.ofHom (fun _ ↦ ULift.up false)
  let label₁ : (Δ[k] : SSet.{u}).obj d ⟶ twoLabels.{u} :=
    TypeCat.ofHom (fun x ↦ ULift.up (if x = idSimplex then true else false))
  let σ₀ := adj.homEquiv (Δ[k] : SSet.{u}) twoLabels.{u} label₀
  let σ₁ := adj.homEquiv (Δ[k] : SSet.{u}) twoLabels.{u} label₁
  have agree : (boundary k).ι ≫ σ₀ = (boundary k).ι ≫ σ₁ := by
    dsimp only [σ₀, σ₁]
    simp only [← adj.homEquiv_naturality_left]
    apply congrArg (adj.homEquiv _ _)
    ext x
    have hx : x.val ≠ idSimplex := by
      intro e
      have hmem : idSimplex ∈ (boundary k).obj d := e ▸ x.property
      exact stdSimplex.notMem_boundary k hmem
    change false = (if x.val = idSimplex then true else false)
    simp [hx]
  have same := h.eq_of_boundary_eq k hkn σ₀ σ₁ agree
  have sameLabels := (adj.homEquiv (Δ[k] : SSet.{u}) twoLabels.{u}).injective same
  have impossible := ConcreteCategory.congr_hom sameLabels idSimplex
  simp [label₀, label₁] at impossible

/-- HTT Remark 2.3.4.6, the noninvariance assertion for every integer `n`.
The point is an `n`-category, and a categorically equivalent quasicategory
has two distinct simplices above degree `n` with the same boundary. -/
theorem exists_categoricalEquivalence_point_not_isNCategory (n : ℤ) :
    ∃ (C : SSet.{u}) (p : C ⟶ Δ[0]), C.Quasicategory ∧ SimplicialMap.IsCategoricalEquivalence p ∧
      IsNCategory n (Δ[0] : SSet.{u}) ∧ ¬ IsNCategory n C := by
  let k := n.toNat + 1
  let C := cofreeSimplexLabels.{u} k
  let p := stdSimplex.isTerminalObj₀.from C
  have hp : (monomorphisms SSet.{u}).rlp p := cofreeSimplexLabels_rlp k
  have hC : C.Quasicategory := (quasicategory_iff_of_isTerminal p stdSimplex.isTerminalObj₀).2
    ⟨fun _ _ i hi ↦ hp i (innerHornInclusions_le_monomorphisms i hi)⟩
  exact ⟨C, p, hC, SimplicialMap.IsCategoricalEquivalence.of_rlp_monomorphisms hp,
    isNCategory_stdSimplex_zero n, not_isNCategory_cofreeSimplexLabels (by dsimp [k]; omega)⟩

end

end HigherToposTheory
