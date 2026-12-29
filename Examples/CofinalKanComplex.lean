import HigherToposTheory.Chapter4.CofinalKanComplex
import HigherToposTheory.Chapter4.QuillenTheoremA
import HigherToposTheory.Chapter5.FilteredContractible
import HigherToposTheory.Chapter1.WeakContractibility
import HigherToposTheory.Chapter3.SharpMappingCoherentExtensions

/-!
Examples and negative controls for `HigherToposTheory.Chapter4.CofinalKanComplex`
(HTT Corollary 4.1.2.6). Run with
`lake env lean -DwarningAsError=true Examples/CofinalKanComplex.lean` after building the Book.

* **Positive witness 1 (`Δ[1] ⟶ Δ[0]`)**: `Δ[1]` is weakly contractible; by Corollary 4.1.2.6
  the terminal map `Δ[1] ⟶ Δ[0]` is cofinal, left-cofinal, and cofinal after `SSet.opFunctor`.
* **Positive witness 2 (`Δ[0] ⟶ SSet.coherentIso`)**: into the contractible Kan complex
  `SSet.coherentIso`, the vertex inclusion is a weak homotopy equivalence, hence right anodyne,
  left anodyne, Kan anodyne, and cofinal.
* **Negative control 1 (Kan complex target hypothesis is essential)**:
  `stdSimplex.δ (1 : Fin 2) : Δ[0] ⟶ Δ[1]` is a monomorphism and a weak homotopy equivalence into
  the ∞-category `Δ[1]` (which is not a Kan complex), yet it is neither cofinal nor right anodyne.
* **Negative control 2 (weak homotopy equivalence hypothesis is essential)**:
  the empty simplicial set `(⊥ : SSet.Subcomplex Δ[0]).toSSet ⟶ Δ[0]` maps into the Kan complex
  `Δ[0]`, is not a weak homotopy equivalence, and is neither cofinal nor left-cofinal.
* **Constant colimit and limit witnesses**: over the weakly contractible shape `Δ[1]`, the
  constant right cone `Δ[1] ⋆ Δ[0] ⟶ nerve (Fin 2)` at `0` is a colimit diagram and the constant
  left cone `Δ[0] ⋆ Δ[1] ⟶ nerve (Fin 2)` at `0` is a limit cone and ∞-limit.
-/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra Opposite SSet HigherToposTheory
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace CofinalKanComplexExamples

noncomputable section

private theorem isWeaklyContractible_stdSimplexOne : IsWeaklyContractible (Δ[1] : SSet.{u}) :=
  (isCofinal_terminal_iff_isWeaklyContractible (Δ[1] : SSet.{u})).1
    (isCofinal_stdSimplexOne_toPoint (SSet.stdSimplex.isTerminalObj₀.from Δ[1]))

private theorem simplicialGeometricWeakEquivalences_of_section {X : SSet.{u}}
    (s : (Δ[0] : SSet.{u}) ⟶ X) (hX : IsWeaklyContractible X) :
    simplicialGeometricWeakEquivalences s := by
  have hsec : s ≫ SSet.stdSimplex.isTerminalObj₀.from X = 𝟙 (Δ[0] : SSet.{u}) :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have hid : simplicialGeometricWeakEquivalences (𝟙 (Δ[0] : SSet.{u})) := by
    have : IsCofinal (𝟙 (Δ[0] : SSet.{u})) := by
      rw [isCofinal_iff_exists_isRightAnodyne_trivialKanFibrations]
      exact ⟨Δ[0], 𝟙 Δ[0], 𝟙 Δ[0],
        (isRightAnodyne_iff_rightAnodyneExtensions _).2
          (LeanFormalizations.Quasicategories.rightFibrations.llp.id_mem _),
        MorphismProperty.of_isIso _ _, Category.id_comp _⟩
    exact simplicialGeometricWeakEquivalences_of_isCofinal this
  change IsWeakHomotopyEquivalence (toTop.map s).hom
  have hcomp : (toTop.map (SSet.stdSimplex.isTerminalObj₀.from X)).hom.comp (toTop.map s).hom =
      (toTop.map (𝟙 (Δ[0] : SSet.{u}))).hom := by
    rw [← TopCat.hom_comp, ← Functor.map_comp, hsec]
  have h1 : IsWeakHomotopyEquivalence
      ((toTop.map (SSet.stdSimplex.isTerminalObj₀.from X)).hom.comp (toTop.map s).hom) := by
    rw [hcomp]
    exact hid
  exact (IsWeakHomotopyEquivalence.comp_left_iff hX _).1 h1

/-! ### Positive witness 1: `Δ[1] ⟶ Δ[0]` -/

example : IsCofinal (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) ∧
    LeanFormalizations.Quasicategories.IsLeftCofinal
      (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) ∧
    IsCofinal (SSet.opFunctor.map (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}))) := by
  have hK : IsWeaklyContractible (Δ[1] : SSet.{u}) := isWeaklyContractible_stdSimplexOne
  refine ⟨(isCofinal_terminal_iff_isWeaklyContractible _).2 hK,
    (isLeftCofinal_terminal_iff_isWeaklyContractible _).2 hK, ?_⟩
  have : (Δ[0] : SSet.{u}).KanComplex := LeanFormalizations.Quasicategories.kanComplex_standardPoint
  exact (isCofinal_op_iff_simplicialGeometricWeakEquivalences_of_kanComplex _).2 hK

/-! ### Positive witness 2: `Δ[0] ⟶ SSet.coherentIso` -/

example :
    let i : (Δ[0] : SSet.{u}) ⟶ SSet.coherentIso := SSet.const SSet.coherentIso.x₀
    IsRightAnodyne i ∧ IsLeftAnodyne i ∧ SSet.anodyneExtensions i ∧ IsCofinal i := by
  intro i
  have : SSet.coherentIso.{u}.KanComplex := (isFibrant_iff _).2
    ((SSet.modelCategoryQuillen.fibration_iff _).2
      (antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _
        SSet.coherentIso.rlp_terminal_from))
  have hK : IsWeaklyContractible SSet.coherentIso.{u} :=
    (isWeaklyContractible_iff_shared _).2
      ((LeanFormalizations.Quasicategories.isWeaklyContractible_iff_rlp_monomorphisms _).2
        SSet.coherentIso.rlp_terminal_from)
  have hsec : i ≫ SSet.stdSimplex.isTerminalObj₀.from SSet.coherentIso = 𝟙 (Δ[0] : SSet.{u}) :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have : Mono i := by
    have : IsSplitMono i := ⟨⟨{ retraction := SSet.stdSimplex.isTerminalObj₀.from _, id := hsec }⟩⟩
    infer_instance
  have hi_weq : simplicialGeometricWeakEquivalences i :=
    simplicialGeometricWeakEquivalences_of_section i hK
  exact ⟨(isRightAnodyne_iff_simplicialGeometricWeakEquivalences_of_mono_kanComplex i).2 hi_weq,
    (isLeftAnodyne_iff_simplicialGeometricWeakEquivalences_of_mono_kanComplex i).2 hi_weq,
    (anodyneExtensions_iff_simplicialGeometricWeakEquivalences_of_mono_kanComplex i).2 hi_weq,
    (isCofinal_iff_simplicialGeometricWeakEquivalences_of_kanComplex i).2 hi_weq⟩

/-! ### Negative control 1: Kan complex target hypothesis is necessary -/

-- `δ 1 : Δ[0] ⟶ Δ[1]` is a weak homotopy equivalence into the quasicategory `Δ[1]`, yet is NOT
-- cofinal and NOT right anodyne.
example :
    simplicialGeometricWeakEquivalences (SSet.stdSimplex.{u}.δ (1 : Fin 2)) ∧
    ¬ IsCofinal (SSet.stdSimplex.{u}.δ (1 : Fin 2)) ∧
    ¬ IsRightAnodyne (SSet.stdSimplex.{u}.δ (1 : Fin 2)) :=
  ⟨simplicialGeometricWeakEquivalences_of_section _ isWeaklyContractible_stdSimplexOne,
    not_isCofinal_initialEndpoint,
    fun h ↦ not_isCofinal_initialEndpoint ((isCofinal_iff_isRightAnodyne_of_mono _).2 h)⟩

/-! ### Negative control 2: weak homotopy equivalence hypothesis is necessary -/

-- The empty simplicial set `(⊥ : SSet.Subcomplex Δ[0]).toSSet ⟶ Δ[0]` maps into the Kan complex
-- `Δ[0]`, is not a weak homotopy equivalence, and is neither cofinal nor left-cofinal.
example :
    let E : SSet.{u} := (⊥ : SSet.Subcomplex (Δ[0] : SSet.{u})).toSSet
    ¬ simplicialGeometricWeakEquivalences (SSet.stdSimplex.isTerminalObj₀.from E) ∧
    ¬ IsCofinal (SSet.stdSimplex.isTerminalObj₀.from E) ∧
    ¬ LeanFormalizations.Quasicategories.IsLeftCofinal
        (SSet.stdSimplex.isTerminalObj₀.from E) := by
  intro E
  have hnot : ¬ IsWeaklyContractible E := fun hW ↦ by
    obtain ⟨⟨_, hx⟩⟩ := hW.nonempty
    exact hx
  exact ⟨hnot,
    fun h ↦ hnot ((isCofinal_terminal_iff_isWeaklyContractible _).1 h),
    fun h ↦ hnot ((isLeftCofinal_terminal_iff_isWeaklyContractible _).1 h)⟩

/-! ### Constant colimit and limit witnesses over `Δ[1]` -/

private def finTwoZero : (nerve (Fin 2)) _⦋0⦌ := ComposableArrows.mk₀ (0 : Fin 2)

example :
    IsColimitDiagram (SSet.const finTwoZero :
      simplicialJoin (Δ[1] : SSet.{0}) (Δ[0] : SSet.{0}) ⟶ nerve (Fin 2)) :=
  isColimitDiagram_const_of_isWeaklyContractible isWeaklyContractible_stdSimplexOne finTwoZero

example :
    LeanFormalizations.Quasicategories.IsLimitCone
      (SSet.const finTwoZero : (Δ[1] : SSet.{0}) ⟶ nerve (Fin 2))
      ((LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv
          (SSet.const finTwoZero : (Δ[1] : SSet.{0}) ⟶ nerve (Fin 2)) ⦋0⦌).symm
        ⟨SSet.const finTwoZero, SSet.comp_const _ _⟩) :=
  isLimitCone_const_of_isWeaklyContractible isWeaklyContractible_stdSimplexOne finTwoZero

example :
    IsInfinityLimit
      (SSet.const finTwoZero : (Δ[1] : SSet.{0}) ⟶ nerve (Fin 2))
      ((simplicialOvercategoryIsoShared
          (SSet.const finTwoZero : (Δ[1] : SSet.{0}) ⟶ nerve (Fin 2))).inv.app (op ⦋0⦌)
        ((LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv
            (SSet.const finTwoZero : (Δ[1] : SSet.{0}) ⟶ nerve (Fin 2)) ⦋0⦌).symm
          ⟨SSet.const finTwoZero, SSet.comp_const _ _⟩)) :=
  isInfinityLimit_const_of_isWeaklyContractible isWeaklyContractible_stdSimplexOne finTwoZero

end

end CofinalKanComplexExamples
