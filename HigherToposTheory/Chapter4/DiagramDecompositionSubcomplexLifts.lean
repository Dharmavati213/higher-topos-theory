module

public import HigherToposTheory.Chapter4.DiagramDecompositionSimplexLifts
public import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter5.FilteredContractible
import Mathlib.Data.Fintype.Order

/-!
# Simplex lifts for diagrams of subcomplexes

[HTT Remark 4.2.3.9, April 9, 2017, printed p. 252](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=270)
identifies the lifts of a simplex in a monotone subcomplex diagram with the
stages containing that simplex. Under a directed covering, these stage
posets have weakly contractible nerves. A degenerate simplex has only
degenerate lifts because each stage includes by a monomorphism.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial

universe u

namespace HigherToposTheory.DiagramDecomposition

variable {K : SSet.{u}} {I : Type u} [PartialOrder I]

/-- The diagram of a monotone family of subcomplexes in the slice over the ambient
simplicial set. Its arrows are the actual stage inclusions. -/
def subcomplexDiagram (A : I →o K.Subcomplex) : I ⥤ Over K where
  obj i := Over.mk (A i).ι
  map f := Over.homMk (SSet.Subcomplex.homOfLE (A.monotone (leOfHom f)))
    (SSet.Subcomplex.homOfLE_ι _)
  map_id _ := Over.OverMorphism.ext rfl
  map_comp _ _ := Over.OverMorphism.ext rfl

/-- The induced poset of stages containing the given simplex. -/
abbrev ContainingStages (A : I →o K.Subcomplex) {n : ℕ} (σ : K _⦋n⦌) :=
  {i : I // σ ∈ (A i).obj (op ⦋n⦌)}

/-- Send a lift to its stage, recording that the included simplex is the given one. -/
def simplexLiftToContainingStages (A : I →o K.Subcomplex) {n : ℕ} (σ : K _⦋n⦌) :
    SimplexLiftCategory (subcomplexDiagram A) σ ⥤ ContainingStages A σ where
  obj x := ⟨x.obj, by
    have hx : x.val.val.val = σ := x.val.property
    exact Eq.mp (congrArg (fun z ↦ z ∈ (A x.obj).obj (op ⦋n⦌)) hx) x.val.val.property⟩
  map f := homOfLE (leOfHom f.hom)

/-- For subcomplex diagrams, passage to the stage is an equivalence. The uniqueness
of a lift over a containing stage is literal equality of simplices in that subset. -/
theorem isEquivalence_simplexLiftToContainingStages (A : I →o K.Subcomplex)
    {n : ℕ} (σ : K _⦋n⦌) : (simplexLiftToContainingStages A σ).IsEquivalence where
  faithful := ⟨fun _ ↦ Functor.Elements.hom_ext (Subsingleton.elim _ _)⟩
  full := ⟨by
    intro x y f
    have hxy := leOfHom f
    change x.obj ≤ y.obj at hxy
    refine ⟨Functor.Elements.homMk (homOfLE hxy) ?_, Subsingleton.elim _ _⟩
    apply Subtype.ext
    apply Subtype.ext
    exact x.val.property.trans y.val.property.symm⟩
  essSurj := ⟨fun i ↦
    ⟨(simplexLiftFunctor (subcomplexDiagram A) σ).elementsMk i.val ⟨⟨σ, i.property⟩, rfl⟩,
      ⟨eqToIso (by apply Subtype.ext; rfl)⟩⟩⟩

/-- A lift of a degenerate simplex into a subcomplex is degenerate. -/
theorem degenerateLift_subcomplexDiagram (A : I →o K.Subcomplex) {n : ℕ} {σ : K _⦋n⦌}
    (hσ : σ ∈ K.degenerate n) (x : SimplexLiftCategory (subcomplexDiagram A) σ) :
    degenerateLift (subcomplexDiagram A) σ x := by
  change x.val.val ∈ (A x.obj : SSet.{u}).degenerate n
  by_contra hx
  have h := (SSet.nonDegenerate_iff_of_mono (A x.obj).ι x.val.val).2 hx
  exact (x.val.property ▸ h) hσ

/-- Over a degenerate simplex, the actual inclusion of degenerate lifts is an
equivalence of categories. -/
theorem isEquivalence_degenerateSimplexLiftInclusion (A : I →o K.Subcomplex)
    {n : ℕ} {σ : K _⦋n⦌} (hσ : σ ∈ K.degenerate n) :
    (degenerateLift (subcomplexDiagram A) σ).ι.IsEquivalence where
  essSurj := ⟨fun x ↦ ⟨⟨x, degenerateLift_subcomplexDiagram A hσ x⟩, ⟨Iso.refl _⟩⟩⟩

/-- Weak contractibility can be tested on the nerve of the containing-stage poset. -/
theorem isWeaklyContractible_nerve_simplexLiftCategory_iff_containingStages
    (A : I →o K.Subcomplex) {n : ℕ} (σ : K _⦋n⦌) :
    IsWeaklyContractible (nerve (SimplexLiftCategory (subcomplexDiagram A) σ)) ↔
      IsWeaklyContractible (nerve (ContainingStages A σ)) := by
  let F := simplexLiftToContainingStages A σ
  have : F.IsEquivalence := isEquivalence_simplexLiftToContainingStages A σ
  exact isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
    (simplicialGeometricWeakEquivalences_nerveMap_of_isEquivalence F)

/-- For a monotone subcomplex diagram, the two hypotheses of HTT 4.2.3.8
are equivalent to weak contractibility of every simplex-lift nerve. A simplex
and its nondegenerate source generate the same subcomplex. -/
theorem simplexLiftConditions_subcomplexDiagram_iff (A : I →o K.Subcomplex) :
    ((∀ (n : ℕ) (σ : K _⦋n⦌), σ ∈ K.nonDegenerate n →
        IsWeaklyContractible (nerve (SimplexLiftCategory (subcomplexDiagram A) σ))) ∧
      ∀ (n : ℕ) (σ : K _⦋n⦌), σ ∈ K.degenerate n →
        simplicialGeometricWeakEquivalences (nerveMap (degenerateLift (subcomplexDiagram A) σ).ι)) ↔
    ∀ (n : ℕ) (σ : K _⦋n⦌),
      IsWeaklyContractible (nerve (SimplexLiftCategory (subcomplexDiagram A) σ)) := by
  constructor
  · rintro ⟨h, -⟩ n σ
    obtain ⟨m, f, _, τ, rfl⟩ := K.exists_nonDegenerate σ
    let s : Set I := ⟨fun i ↦ K.map f.op τ.val ∈ (A i).obj (op ⦋n⦌)⟩
    let t : Set I := ⟨fun i ↦ τ.val ∈ (A i).obj (op ⦋m⦌)⟩
    have hSet : s = t := by
      ext i
      change K.map f.op τ.val ∈ (A i).obj (op ⦋n⦌) ↔ τ.val ∈ (A i).obj (op ⦋m⦌)
      rw [← SSet.Subcomplex.ofSimplex_le_iff, ← SSet.Subcomplex.ofSimplex_le_iff,
        SSet.Subcomplex.ofSimplex_map_of_epi]
    let e : ContainingStages A (K.map f.op τ.val) ≌ ContainingStages A τ.val :=
      (Set.orderIsoOfEq s t hSet).equivalence
    apply (isWeaklyContractible_nerve_simplexLiftCategory_iff_containingStages A _).2
    apply (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
      (simplicialGeometricWeakEquivalences_nerveMap_of_isEquivalence e.functor)).2
    exact (isWeaklyContractible_nerve_simplexLiftCategory_iff_containingStages A τ.val).1
      (h m τ.val τ.property)
  · intro h
    refine ⟨fun n σ _ ↦ h n σ, fun n σ hσ ↦ ?_⟩
    have : (degenerateLift (subcomplexDiagram A) σ).ι.IsEquivalence :=
      isEquivalence_degenerateSimplexLiftInclusion A hσ
    exact simplicialGeometricWeakEquivalences_nerveMap_of_isEquivalence _

/-- In a directed cover, the nerve of the actual simplex-lift category is weakly
contractible. The containing stages form a nonempty directed subposet. -/
theorem isWeaklyContractible_nerve_simplexLiftCategory_subcomplexDiagram
    [IsDirectedOrder I] (A : I →o K.Subcomplex) (hCover : (⨆ i, A i) = ⊤)
    {n : ℕ} (σ : K _⦋n⦌) :
    IsWeaklyContractible (nerve (SimplexLiftCategory (subcomplexDiagram A) σ)) := by
  have hσ : σ ∈ (⨆ i, A i).obj (op ⦋n⦌) := by rw [hCover]; trivial
  obtain ⟨i, hi⟩ : ∃ i, σ ∈ (A i).obj (op ⦋n⦌) := by
    simpa only [Subfunctor.iSup_obj, Set.mem_iUnion] using hσ
  let : Nonempty (ContainingStages A σ) := ⟨⟨i, hi⟩⟩
  let : IsDirectedOrder (ContainingStages A σ) := ⟨fun a b ↦ by
    obtain ⟨c, hac, hbc⟩ := directed_of (· ≤ ·) a.val b.val
    exact ⟨⟨c, A.monotone hac _ a.property⟩, hac, hbc⟩⟩
  have hStages : HigherToposTheory.IsFiltered (nerve (ContainingStages A σ)) := by
    apply (isKappaFiltered_nerve_iff Cardinal.isRegular_aleph0).2
    intro S hS
    let : Finite S := (hasCardinalLT_aleph0_iff S).1 hS
    obtain ⟨b, hb⟩ := Finite.exists_le (fun s : S ↦ s.val)
    exact ⟨b, fun a ha ↦ hb ⟨a, ha⟩⟩
  exact (isWeaklyContractible_nerve_simplexLiftCategory_iff_containingStages A σ).2
    hStages.isWeaklyContractible

end HigherToposTheory.DiagramDecomposition
