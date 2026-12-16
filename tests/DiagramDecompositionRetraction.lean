module

import HigherToposTheory

open CategoryTheory Opposite SimplexCategory SSet

universe u

local notation "⦋" n "⦌" => SimplexCategory.mk n
local notation3 "Δ[" n "]" => SSet.stdSimplex.obj (SimplexCategory.mk n)

namespace HigherToposTheory.DiagramDecompositionRetraction.Tests
open HigherToposTheory.DiagramDecompositionRetraction HigherToposTheory.DiagramDecompositionRetraction.Assembly HigherToposTheory.DiagramDecompositionRetraction.Cut

private def mixedPrefix : Fin 1 →o Fin 2 := ⟨fun _ => 0, fun _ _ _ => le_rfl⟩
private def mixedTail : Fin 2 →o Fin 3 := ⟨Fin.succ, fun _ _ h => Nat.succ_le_succ h⟩

/-- The mixed selection with one prefix and two suffix vertices traverses all
three vertices, even though the first transition is the proper face δ₂. -/
example : retractionOrdinal mixedPrefix (δ (Fin.last 2)) mixedTail (by decide)
    = 𝟙 ⦋2⦌ := by
  apply SimplexCategory.Hom.ext
  ext i
  fin_cases i <;> decide

/-- A genuine codegeneracy after the chosen terminal simplex may collapse two
images, and the new splice uses the collapsed last vertex of the first suffix. -/
example : (retractionOrdinal mixedPrefix (δ (Fin.last 2)) mixedTail (by decide)
    ≫ σ (0 : Fin 2)).toOrderHom (1 : Fin 3) = (0 : Fin 2) := by decide

private def firstTransition : ⦋1⦌ ⟶ ⦋2⦌ := δ (2 : Fin 3)
private def retainedTransition : ⦋2⦌ ⟶ ⦋3⦌ := δ (3 : Fin 4)
private def lastTransition : ⦋3⦌ ⟶ ⦋4⦌ := δ (4 : Fin 5)

private def originalTail : Fin 4 →o Fin 5 := ⟨Fin.succ, fun _ _ h => Nat.succ_le_succ h⟩
private def retainedTail : Fin 2 →o Fin 4 := ⟨Fin.natAdd 2, fun _ _ h => Nat.add_le_add_left h 2⟩
private def retainedIndices : Fin 2 →o Fin 4 :=
  ⟨fun i => (Fin.castAdd 1 i).succ, fun _ _ h => Nat.succ_le_succ h⟩
private def omitFirstAndLastSuffix : ⦋2⦌ ⟶ ⦋4⦌ :=
  δ (1 : Fin 4) ≫ δ (4 : Fin 5)

/-- An actual change of both the first and the terminal retained suffix, not an
identity change or a one-vertex test. -/
example :
    lastTransition.toOrderHom.comp
        (retractionOrderMap (firstTransition.toOrderHom.comp mixedPrefix)
          retainedTransition.toOrderHom retainedTail (by decide)) =
      (retractionOrderMap mixedPrefix
        ((firstTransition ≫ retainedTransition) ≫ lastTransition).toOrderHom originalTail
        (by decide)).comp omitFirstAndLastSuffix.toOrderHom := by
  exact retractionOrderMap_restrict_nonempty_suffix (k := 1) (l := 3) (k' := 1) (l' := 1)
    mixedPrefix ((firstTransition ≫ retainedTransition) ≫ lastTransition).toOrderHom
    originalTail (by decide) omitFirstAndLastSuffix.toOrderHom
    OrderHom.id retainedIndices
    (by intro i; fin_cases i; decide)
    (by intro j; fin_cases j <;> decide)
    firstTransition.toOrderHom retainedTransition.toOrderHom retainedTail (by decide)
    lastTransition.toOrderHom rfl (by apply DFunLike.ext; intro j; fin_cases j <;> decide)

private def singletonTail : Fin 1 →o Fin 3 := ⟨fun _ => 1, fun _ _ _ => le_rfl⟩

/-- Actual last-face restriction drops the *entire* one-vertex suffix of
this mixed Δ², leaving the proper front edge in an arbitrary target K. -/
example {K : SSet.{u}} (σ : (Δ[2] : SSet.{u}) ⟶ K) :
    SSet.stdSimplex.map (δ (2 : Fin 3)) ≫
      SSet.stdSimplex.map (retractionOrdinal (k := 2) (l := 0) OrderHom.id
        (δ (2 : Fin 3)) singletonTail (by decide)) ≫ σ =
      SSet.stdSimplex.map (δ (2 : Fin 3)) ≫ σ := by
  have h := retractionSimplex_restrict_empty_suffix (k := 1) (l := 0) OrderHom.id
    (δ (2 : Fin 3)) singletonTail (by decide) σ (δ (2 : Fin 3)) (by decide)
  have hi : mkHom (restrictToRetainedPrefix (k := 2) (l := 1)
      (δ (2 : Fin 3)).toOrderHom (by decide)) = 𝟙 ⦋1⦌ := by
    apply SimplexCategory.Hom.ext
    ext j
    fin_cases j <;> decide
  have hm : SSet.stdSimplex.{u}.map (𝟙 ⦋1⦌) = 𝟙 _ := SSet.stdSimplex.map_id _
  rw [hi, hm, Category.id_comp] at h
  exact h

private def demoLast : SimplexOver (Δ[4] : SSet.{u}) :=
  CostructuredArrow.mk (𝟙 (Δ[4] : SSet.{u}))
private def demoσ₂ : SimplexOver (Δ[4] : SSet.{u}) :=
  CostructuredArrow.mk (SSet.stdSimplex.map (δ (4 : Fin 5)) ≫ demoLast.hom)
private def demoσ₁ : SimplexOver (Δ[4] : SSet.{u}) :=
  CostructuredArrow.mk (SSet.stdSimplex.map (δ (3 : Fin 4)) ≫ demoσ₂.hom)
private def demoσ₀ : SimplexOver (Δ[4] : SSet.{u}) :=
  CostructuredArrow.mk (SSet.stdSimplex.map (δ (2 : Fin 3)) ≫ demoσ₁.hom)
private def demoMixed : MixedSimplex (Δ[4] : SSet.{u}) 0 3 where
  suffix := ComposableArrows.mk₃
    (show demoσ₀ ⟶ demoσ₁ from CostructuredArrow.homMk' demoσ₁ (δ (2 : Fin 3)))
    (show demoσ₁ ⟶ demoσ₂ from CostructuredArrow.homMk' demoσ₂ (δ (3 : Fin 4)))
    (show demoσ₂ ⟶ demoLast from CostructuredArrow.homMk' demoLast (δ (4 : Fin 5)))
  prefixLift := δ (1 : Fin 2)

/-- The actual mixed record loses the first and final suffix objects along
the composite of proper faces, without assuming either chain square. -/
example :
    SSet.stdSimplex.map omitFirstAndLastSuffix ≫ (demoMixed.{u}).eval =
      (demoMixed.{u}.restrict (𝟙 ⦋0⦌) retainedIndices).eval :=
  MixedSimplex.eval_restrict (k := 0) (l := 3) demoMixed.{u} (k' := 0) (l' := 1)
    omitFirstAndLastSuffix (𝟙 ⦋0⦌) retainedIndices
    (by intro i; fin_cases i; decide) (by intro j; fin_cases j <;> decide)

private def repeatSuffixVertex : BlockOperator (.mixed 0 4) (.mixed 0 3) :=
  ⟨OrderHom.id, (σ (1 : Fin 4)).toOrderHom⟩

private def discardPrefix : BlockOperator (.rightOnly 4) (.mixed 0 4) :=
  ⟨⟨Fin.elim0, fun i _ _ ↦ Fin.elim0 i⟩, OrderHom.id⟩

/-- A real suffix codegeneracy in the four-object chain, then deletion of the
whole prefix. This uses the all-case record composition law across shapes. -/
example :
    discardPrefix.act (repeatSuffixVertex.act demoMixed.{u}) =
      reindex demoMixed.{u}.suffix (σ (1 : Fin 4)).toOrderHom :=
  BlockOperator.act_comp discardPrefix repeatSuffixVertex demoMixed.{u}

/-- The duplicated suffix vertices really become the same simplex object. -/
example :
    (discardPrefix.act (repeatSuffixVertex.act demoMixed.{u})).obj (1 : Fin 5) =
      (discardPrefix.act (repeatSuffixVertex.act demoMixed.{u})).obj (2 : Fin 5) := by
  change demoMixed.{u}.suffix.obj (((σ (1 : Fin 4)).toOrderHom) (1 : Fin 5)) =
    demoMixed.{u}.suffix.obj (((σ (1 : Fin 4)).toOrderHom) (2 : Fin 5))
  exact congrArg demoMixed.{u}.suffix.obj (by decide)

/-- A proper front face maps entirely to the prefix, deleting the suffix. -/
example : (simplexMapDecomposition (k := 1) (l := 0) (δ (2 : Fin 3))).b = 0 :=
  (suffixLength_eq_zero_iff (k := 2) (l := 1) (δ (2 : Fin 3)).toOrderHom).2 (by decide)

/-- A proper final face maps entirely to the suffix; no artificial prefix vertex. -/
example : (simplexMapDecomposition (k := 0) (l := 1) (δ (0 : Fin 3))).a = 0 :=
  (prefixLength_eq_zero_iff (k := 1) (l := 2) (δ (0 : Fin 3)).toOrderHom).2 (by decide)

/-- The cut calculation does not secretly require injectivity: σ₁ repeats a
prefix vertex, so three of its four vertices lie in the two-vertex prefix. -/
example : (simplexMapDecomposition (k := 1) (l := 0) (σ (1 : Fin 3))).a = 3 := by
  have lo := (lt_prefixLength_iff (k := 2) (l := 1) (σ (1 : Fin 3)).toOrderHom (2 : Fin 4)).2
    (by decide)
  have hi := mt (lt_prefixLength_iff (k := 2) (l := 1) (σ (1 : Fin 3)).toOrderHom (3 : Fin 4)).1
    (by decide)
  change 2 < prefixLength (k := 2) (l := 1) (σ (1 : Fin 3)).toOrderHom at lo
  change ¬3 < prefixLength (k := 2) (l := 1) (σ (1 : Fin 3)).toOrderHom at hi
  change prefixLength (k := 2) (l := 1) (σ (1 : Fin 3)).toOrderHom = 3
  omega

private def demoGlobal : CutSimplex (Δ[4] : SSet.{u}) 4 :=
  ⟨.mixed 0 3, rfl, demoMixed.{u}⟩

private def demoBlock : BlockOperator (.mixed 0 1) (.mixed 0 3) :=
  ⟨OrderHom.id, retainedIndices⟩

private theorem demoBlock_realizes : demoBlock.toOrderHom = omitFirstAndLastSuffix.toOrderHom := by
  apply DFunLike.ext
  intro i
  fin_cases i <;> decide

/-- Regression on the actual simplicial set, not merely a block operator:
the proper two-face restriction removes the outer suffix objects. -/
example :
    (((KF (Δ[4] : SSet.{u})).map omitFirstAndLastSuffix.op) demoGlobal.{u}) =
      CutSimplex.mk (n := 2) (.mixed 0 1) rfl (demoMixed.{u}.restrict (𝟙 ⦋0⦌) retainedIndices) := by
  let p : PulledCut ((castOrdinal demoGlobal.{u}.size.symm).comp
      omitFirstAndLastSuffix.toOrderHom) :=
    ⟨.mixed 0 1, rfl, demoBlock, by exact demoBlock_realizes⟩
  change CutSimplex.fromOperator demoGlobal.{u}.data
      (PulledCut.canonical ((castOrdinal demoGlobal.{u}.size.symm).comp
        omitFirstAndLastSuffix.toOrderHom) (Nat.zero_lt_succ 2)) = _
  have h : PulledCut.canonical ((castOrdinal demoGlobal.{u}.size.symm).comp
      omitFirstAndLastSuffix.toOrderHom) (Nat.zero_lt_succ 2) = p := PulledCut.unique _ _
  exact congrArg (CutSimplex.fromOperator demoGlobal.{u}.data) h

/-- Repeat a suffix vertex by an actual codegeneracy of the cut simplicial set. -/
example :
    (KF (Δ[4] : SSet.{u})).map (σ (2 : Fin 5)).op demoGlobal.{u} =
      CutSimplex.mk (n := 5) (.mixed 0 4) rfl (repeatSuffixVertex.act demoMixed.{u}) := by
  let p : PulledCut ((castOrdinal demoGlobal.{u}.size.symm).comp
      (σ (2 : Fin 5)).toOrderHom) :=
    ⟨.mixed 0 4, rfl, repeatSuffixVertex, by
      apply DFunLike.ext
      intro i
      fin_cases i <;> decide⟩
  change CutSimplex.fromOperator demoGlobal.{u}.data
      (PulledCut.canonical ((castOrdinal demoGlobal.{u}.size.symm).comp
        (σ (2 : Fin 5)).toOrderHom) (Nat.zero_lt_succ 5)) = _
  exact congrArg (CutSimplex.fromOperator demoGlobal.{u}.data) (PulledCut.unique _ p)

/-- Test the named canonical retraction through the ordinary public root import. -/
example (K : SSet.{u}) : kfIncludePrefix K ≫ kfEvaluation K = 𝟙 K :=
  kfIncludePrefix_evaluation K

/-- Test the exact pre-existing Book suffix endpoint, not merely equivalence on vertices. -/
example (K : SSet.{u}) : kfIncludeBookSuffix K ≫ kfEvaluation K =
    HigherToposTheory.categoryOfSimplicesLastVertex K :=
  kfIncludeBookSuffix_evaluation K

end HigherToposTheory.DiagramDecompositionRetraction.Tests

/-! The tests above do not name these declarations directly. Resolving their names
checks that they stay available through this file's imports. -/
example : List Lean.Name := [
  ``HigherToposTheory.DiagramDecompositionRetraction.Assembly.KF,
  ``HigherToposTheory.DiagramDecompositionRetraction.Assembly.kfEvaluation,
  ``HigherToposTheory.DiagramDecompositionRetraction.Assembly.kfIncludePrefix_evaluation,
  ``HigherToposTheory.DiagramDecompositionRetraction.Assembly.kfIncludeBookSuffix_evaluation,
  ``HigherToposTheory.DiagramDecompositionRetraction.Assembly.fromBook_toBook,
  ``HigherToposTheory.DiagramDecompositionRetraction.Assembly.toBook_fromBook]
