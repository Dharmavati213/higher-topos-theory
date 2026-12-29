module

import HigherToposTheory.Chapter2.TruncatedKanCubeExtensions
import HigherToposTheory.Chapter2.MinimalInnerFibrations
import all HigherToposTheory.Chapter1.CubicalBoundaryLifting
import LeanFormalizations.Quasicategories.CoherentCylinder
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence

open CategoryTheory HomotopicalAlgebra Limits Opposite MorphismProperty SSet Simplicial
open HigherToposTheory LeanFormalizations.Quasicategories
open scoped Topology Simplicial SSet.modelCategoryQuillen

namespace TruncatedKanCubeExtensionsExamples

noncomputable section

private abbrev K := coherentIso.{0}

private instance : K.KanComplex :=
  (isFibrant_iff _).2 ((SSet.modelCategoryQuillen.fibration_iff _).2
    (antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ coherentIso.rlp_terminal_from))

private theorem hWeak : IsWeaklyContractible K := by
  let e := terminalIsTerminal.uniqueUpToIso stdSimplex.isTerminalObj₀.{0}
  have h : simplicialGeometricWeakEquivalences (terminal.from K) :=
    simplicialGeometricWeakEquivalences_of_homotopyInverse
      (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ coherentIso.rlp_terminal_from)
  have := isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _ h
  apply (isWeaklyContractible_iff_isIso_toKanHomotopyCategory_map K).2
  rw [show stdSimplex.isTerminalObj₀.from K = terminal.from K ≫ e.hom from
    stdSimplex.isTerminalObj₀.hom_ext _ _, toKanHomotopyCategory.map_comp]
  infer_instance

private theorem hTruncated : IsHomotopyTruncated (-1) K := by
  have hr : IsWeakHomotopyEquivalence (toTop.map (stdSimplex.isTerminalObj₀.from K)).hom := hWeak
  have hComp : Subsingleton (ZerothHomotopy |(Δ[0] : SSet.{0})|) := by
    constructor
    intro a b
    induction a using Quotient.inductionOn with | _ x => ?_
    induction b using Quotient.inductionOn with | _ y => ?_
    exact congrArg _ (Subsingleton.elim x y)
  rw [IsHomotopyTruncated, ite_eq_right (by norm_num : ¬ (-1 : ℤ) ≤ -2)]
  refine ⟨fun _ ↦ hr.1.injective.subsingleton, fun d _ x ↦ ?_⟩
  have hGroup : Subsingleton (π_ (d + 1) |(Δ[0] : SSet.{0})| ((toTop.map
      (stdSimplex.isTerminalObj₀.from K)) x)) := by
    constructor
    intro a b
    refine Quotient.inductionOn₂ a b (fun p q ↦ congrArg _ ?_)
    exact GenLoop.ext p q fun _ ↦ Subsingleton.elim _ _
  exact (hr.groupIso x d).toEquiv.subsingleton

private def endpointFunctor (d : ℕ) (i : Fin d) : Set (ULift.{0} (Fin d)) ⥤ WalkingIso.{0} where
  obj s := by
    classical
    exact if ULift.up i ∈ s then WalkingIso.one else WalkingIso.zero
  map _ := default
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private def boundaryToK (d : ℕ) (i : Fin d) : (simplicialCubeBoundary.{0} d : SSet) ⟶ K :=
  (simplicialCubeBoundary d).ι ≫ nerveMap (endpointFunctor d i)

private def lowVertex {d : ℕ} (i : Fin d) : (simplicialCubeBoundary.{0} d : SSet) _⦋0⦌ := by
  let v : (simplicialCube.{0} d) _⦋0⦌ := nerveEquiv.symm ∅
  have hv : v ∈ (simplicialCubeLowerFace i).obj (op ⦋0⦌) := by
    change ULift.up i ∉ (∅ : Set (ULift.{0} (Fin d)))
    exact Set.notMem_empty _
  exact ⟨v, ((le_iSup (simplicialCubeLowerFace (d := d)) i).trans le_sup_right) _ hv⟩

private def highVertex {d : ℕ} (i : Fin d) : (simplicialCubeBoundary.{0} d : SSet) _⦋0⦌ := by
  let v : (simplicialCube.{0} d) _⦋0⦌ := nerveEquiv.symm Set.univ
  have hv : v ∈ (simplicialCubeUpperFace i).obj (op ⦋0⦌) := by
    change ULift.up i ∈ (Set.univ : Set (ULift.{0} (Fin d)))
    exact Set.mem_univ _
  exact ⟨v, ((le_iSup (simplicialCubeUpperFace (d := d)) i).trans le_sup_left) _ hv⟩

private theorem extend_distinct_endpoints (d : ℕ) (hd : 1 ≤ d) (i : Fin d) :
    ∃ b : simplicialCube.{0} d ⟶ K, (simplicialCubeBoundary d).ι ≫ b = boundaryToK d i ∧
    ((simplicialCubeBoundary d).ι ≫ b).app (op ⦋0⦌) (lowVertex i) = coherentIso.x₀ ∧
    ((simplicialCubeBoundary d).ι ≫ b).app (op ⦋0⦌) (highVertex i) = coherentIso.x₁ := by
  obtain ⟨b, hb⟩ := hTruncated.exists_simplicialCube_extension d (by omega) (boundaryToK d i)
  refine ⟨b, hb, ?_, ?_⟩
  · rw [hb]
    apply nerveEquiv.injective
    change (endpointFunctor d i).obj ∅ = WalkingIso.zero
    simp [endpointFunctor]
  · rw [hb]
    apply nerveEquiv.injective
    change (endpointFunctor d i).obj Set.univ = WalkingIso.one
    simp [endpointFunctor]

-- The interval extension preserves distinct endpoints and the square
-- extension has the analogous actual boundary condition in positive degree.
example : ∀ (d : ℕ), 1 ≤ d → ∀ (i : Fin d),
    ∃ b : simplicialCube.{0} d ⟶ K, (simplicialCubeBoundary d).ι ≫ b = boundaryToK d i ∧
    ((simplicialCubeBoundary d).ι ≫ b).app (op ⦋0⦌) (lowVertex i) ≠
      ((simplicialCubeBoundary d).ι ≫ b).app (op ⦋0⦌) (highVertex i) := by
  intro d hd i
  obtain ⟨b, hb, hlow, hhigh⟩ := extend_distinct_endpoints d hd i
  exact ⟨b, hb, hlow ▸ hhigh ▸ coherentIso_x₀_ne_x₁⟩

-- Filling the empty boundary at the contractible endpoint yields an actual vertex.
example : Nonempty (K _⦋0⦌) := by
  let a : (simplicialCubeBoundary.{0} 0 : SSet) ⟶ K := by
    rw [show simplicialCubeBoundary.{0} 0 = ⊥ by simp [simplicialCubeBoundary]]
    exact Subcomplex.isInitialBot.to _
  have h : IsHomotopyTruncated (-2) K := by
    simpa only [IsHomotopyTruncated, le_refl, ite_eq_left] using hWeak
  obtain ⟨b, _⟩ := h.exists_simplicialCube_extension 0 (by norm_num) a
  exact ⟨b.app (op ⦋0⦌) (nerveEquiv.symm ∅)⟩

end

end TruncatedKanCubeExtensionsExamples
