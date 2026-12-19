module

public import HigherToposTheory.Chapter2.MinimalInnerFibrations
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import LeanFormalizations.Quasicategories.EquivalenceCoreUniversalProperty
import LeanFormalizations.Quasicategories.KanPullbackCospans

/-!
# Minimal Kan fibrations

[HTT Remark 2.3.3.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=120)
identifies minimal inner fibrations that are Kan fibrations with classical minimal Kan
fibrations as defined in
[Goerss and Jardine, §I.10, p. 47](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/Goerss-Jardine2.pdf#page=62).
The vertex edges of any cylinder over the base factor through the actual
Kan vertex fibers, so the fiber equivalence condition in Definition 2.3.3.1 is automatic.
-/

@[expose] public section

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst lift)
open LeanFormalizations.Quasicategories (kanComplex_standardPoint kanFibration_pullback_snd)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

variable {X S : SSet.{u}}

/-- A classical minimal Kan fibration identifies any two simplices connected by a cylinder
over the base relative to their boundary. -/
def IsMinimalKanFibration (p : X ⟶ S) : Prop :=
  Fibration p ∧ ∀ (n : ℕ) (σ σ' : Δ[n] ⟶ X),
    (∃ F : Δ[n] ⊗ Δ[1] ⟶ X,
      ι₀ ≫ F = σ ∧ ι₁ ≫ F = σ' ∧
      F ≫ p = fst _ _ ≫ σ ≫ p ∧
      ((boundary n).ι ▷ Δ[1]) ≫ F = fst _ _ ≫ (boundary n).ι ≫ σ) → σ = σ'

/-- Over a Kan fibration, a relative cylinder automatically has invertible vertex tracks
in the fibers. The equivalence uses the same cylinder in both directions. -/
theorem isHomotopicRelOver_iff_exists_cylinder_of_fibration {A B : SSet.{u}}
    (p : X ⟶ S) [Fibration p] (i : A ⟶ B) (a : A ⟶ X) (v : B ⟶ S)
    (f f' : B ⟶ X) :
    IsHomotopicRelOver p i a v f f' ↔
      ∃ F : B ⊗ Δ[1] ⟶ X, ι₀ ≫ F = f ∧ ι₁ ≫ F = f' ∧
        F ≫ p = fst _ _ ≫ v ∧ (i ▷ Δ[1]) ≫ F = fst _ _ ≫ a := by
  constructor
  · rintro ⟨F, h₀, h₁, hbase, hboundary, _⟩
    exact ⟨F, h₀, h₁, hbase, hboundary⟩
  · rintro ⟨F, h₀, h₁, hbase, hboundary⟩
    refine ⟨F, h₀, h₁, hbase, hboundary, fun b ↦ ?_⟩
    let s := v.app _ b
    let point : (Δ[0] : SSet.{u}) ⟶ S := SSet.const s
    let track : (Δ[1] : SSet.{u}) ⟶ X := lift (SSet.const b) (𝟙 _) ≫ F
    have htrack : track ≫ p = SSet.const s := by
      dsimp only [track, s]
      rw [Category.assoc, hbase, CartesianMonoidalCategory.lift_fst_assoc, SSet.const_comp]
    let fiberTrack : (Δ[1] : SSet.{u}) ⟶ pullback p point :=
      pullback.lift track (stdSimplex.isTerminalObj₀.from _) (by
        rw [htrack, SSet.comp_const])
    let : KanComplex (Δ[0] : SSet.{u}) := kanComplex_standardPoint
    let : Fibration (pullback.snd p point) := kanFibration_pullback_snd p point
    let : (pullback p point).KanComplex := isFibrant_of_fibration (pullback.snd p point)
    refine (isFiberEquivalence_iff_exists_map p _).2
      ⟨_, pullback.fst p point, s, SSet.yonedaEquiv fiberTrack, ?_, ?_, ?_⟩
    · rw [pullback.condition, SSet.comp_const]
    · rw [← SSet.yonedaEquiv_comp, pullback.lift_fst]
      rfl
    · apply edge_mem_equivalenceCore_iff.mp
      exact range_le_equivalenceCore_of_kanComplex (𝟙 (pullback p point)) (op ⦋1⦌)
        ⟨_, rfl⟩

/-- HTT Remark 2.3.3.2. For a Kan fibration over any simplicial set, Book minimality
is equivalent to classical minimal Kan fibration minimality. -/
theorem isMinimalInnerFibration_iff_isMinimalKanFibration (p : X ⟶ S) [Fibration p] :
    IsMinimalInnerFibration p ↔ IsMinimalKanFibration p := by
  have hp : InnerFibration p :=
    ⟨MorphismProperty.antitone_rlp innerHornInclusions_le_J _
      ((SSet.modelCategoryQuillen.fibration_iff p).1 inferInstance)⟩
  constructor
  · intro h
    refine ⟨inferInstance, fun n σ σ' hF ↦ h.2 n σ σ' ?_⟩
    exact (isHomotopicRelOver_iff_exists_cylinder_of_fibration p _ _ _ _ _).2 hF
  · intro h
    refine ⟨hp, fun n σ σ' hF ↦ h.2 n σ σ' ?_⟩
    exact (isHomotopicRelOver_iff_exists_cylinder_of_fibration p _ _ _ _ _).1 hF

end HigherToposTheory
