module

import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
import HigherToposTheory.Chapter4.FatOvercategory
import HigherToposTheory.Chapter4.JoinRealizationEquivalence
import LeanFormalizations.Quasicategories.CategoricalAnodyneRestriction

/-!
Examples and negative controls for HTT Corollaries 4.2.1.3 and 4.2.1.4 and Remark 4.2.1.9. Run with
`lake env lean -DwarningAsError=true Examples/JoinRealizationEquivalence.lean` after building the
Book.

* **Corollary 4.2.1.3**:
  - Positive witness: the join of two non-isomorphic fat-join comparisons
    `(Δ¹ ⋄ Δ⁰ ⟶ Δ¹ ⋆ Δ⁰) ⋆ (Δ⁰ ⋄ Δ¹ ⟶ Δ⁰ ⋆ Δ¹)` is a Book categorical equivalence.
  - Negative control: joining `𝟙 Δ⁰` with `⊥ ⟶ Δ⁰` is NOT a categorical equivalence, because
    under `Δ⁰ ⋆ ⊥ ≅ Δ⁰` and `Δ⁰ ⋆ Δ⁰ ≅ Δ¹` it identifies with the face `δ¹ : Δ⁰ ⟶ Δ¹`.
* **Corollary 4.2.1.4**:
  - Positive witness + strict-isomorphism negative control: for `X = Δ¹` and `Y = Δ⁰`, the
    comparison `C[Δ¹ ⋆ Δ⁰] ⟶ C[Δ¹] ⋆ C[Δ⁰]` is an equivalence of simplicial categories and a
    CG-realized topological equivalence, even though it is NOT an isomorphism.
  - Concrete cross-block witness: the right mapping space in `Δ¹ ⋆ Δ⁰` from the left vertex `0` to
    the right vertex `0` has a unique `n`-simplex in every degree `n`.
* **Remark 4.2.1.9**:
  - Positive witness: for the terminal vertex `p = δ⁰ : Δ⁰ ⟶ Δ¹`, `(Δ¹)^{/p}` is a quasicategory,
    `(Δ¹)^{/p} ⟶ Δ¹` is a right fibration, `(Δ¹)_{/p} ⟶ (Δ¹)^{/p}` is a categorical equivalence
    over `Δ¹`, and there is an explicit `0`-simplex of `(Δ¹)^{/p}` projecting to vertex `0` of `Δ¹`.
  - Orientation negative control + undercategory contrast: for the initial vertex
    `p = δ¹ : Δ⁰ ⟶ Δ¹`, there is NO `0`-simplex of `(Δ¹)^{/p}` whose projection to `Δ¹` is
    vertex `1`, whereas the dual undercategory `(Δ¹)^{p/}` DOES have an explicit `0`-simplex
    projecting to vertex `1`.
  - Dual of Proposition 4.2.1.6, Corollary 4.2.1.7, and post-4.2.1.5 finality: concrete witnesses
    for the relative right fibration along `∂Δ¹ ⊆ Δ¹`, the Kan fiber homotopy equivalence over
    vertex `0` of `Δ¹`, and finality transfer along `(Δ¹)_{/1} ⟶ (Δ¹)^{/1}`.
-/

open CategoryTheory EnrichedCategory Limits MonoidalCategory Opposite SSet HigherToposTheory
open scoped CategoryTheory.Prod Simplicial

universe u

namespace JoinRealizationEquivalenceExamples

noncomputable section

-- Corollary 4.2.1.3 (positive witness): the join of two non-isomorphism categorical equivalences
-- `(Δ¹ ⋄ Δ⁰ ⟶ Δ¹ ⋆ Δ⁰) ⋆ (Δ⁰ ⋄ Δ¹ ⟶ Δ⁰ ⋆ Δ¹)` is a Book categorical equivalence.
example :
    SimplicialMap.IsCategoricalEquivalence
      (simplicialJoinBifunctor.map
        (fatJoinComparison (Δ[1] : SSet.{u}) Δ[0] ×ₘ
          fatJoinComparison (Δ[0] : SSet.{u}) Δ[1])) :=
  isCategoricalEquivalence_simplicialJoin_map_of_isCategoricalEquivalence
    (isCategoricalEquivalence_fatJoinComparison (Δ[1] : SSet.{u}) Δ[0])
    (isCategoricalEquivalence_fatJoinComparison (Δ[0] : SSet.{u}) Δ[1])

-- Corollary 4.2.1.3 (negative control): joining `𝟙 Δ⁰` with the non-equivalence `⊥ ⟶ Δ⁰` is NOT a
-- categorical equivalence.
example :
    ¬ SimplicialMap.IsCategoricalEquivalence
      (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ initial.to (Δ[0] : SSet.{u}))) := by
  intro h
  let eL : (Δ[0] : SSet.{u}) ≅ simplicialJoin (Δ[0] : SSet.{u}) (⊥_ SSet.{u}) :=
    simplicialJoinRightUnitIso.{u} initialIsInitial (Δ[0] : SSet.{u})
  let eR : simplicialJoin (Δ[0] : SSet.{u}) Δ[0] ≅ Δ[1] := simplicialJoinStdIso.{u} 0 0
  have hComp : eL.hom ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ initial.to (Δ[0] : SSet.{u})) ≫
      eR.hom = stdSimplex.δ (1 : Fin 2) := by
    change simplicialJoinInl (Δ[0] : SSet.{u}) (⊥_ SSet.{u}) ≫ _ ≫ eR.hom = _
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp]
    refine (simplicialJoinStdIso_inl.{u} 0 0).trans ?_
    apply SSet.yonedaEquiv.injective
    ext i
    fin_cases i
    rfl
  have hδ : SimplicialMap.IsCategoricalEquivalence (stdSimplex.{u}.δ (1 : Fin 2)) := by
    rw [← hComp]
    exact SimplicialMap.IsCategoricalEquivalence.comp
      (SimplicialMap.IsCategoricalEquivalence.of_isIso eL.hom)
      (SimplicialMap.IsCategoricalEquivalence.comp h
        (SimplicialMap.IsCategoricalEquivalence.of_isIso eR.hom))
  exact SimplicialMap.not_isCategoricalEquivalence_stdSimplex_δ_one hδ

-- Corollary 4.2.1.4 (positive witness + strict-isomorphism negative control):
-- for `X = Δ¹` and `Y = Δ⁰`, `C[Δ¹ ⋆ Δ⁰] ⟶ C[Δ¹] ⋆ C[Δ⁰]` is an equivalence of simplicial
-- categories and a CG-realized topological equivalence, yet is NOT an isomorphism.
example :
    LeanFormalizations.Quasicategories.EnrichedEquivalence.IsEquivalence
        (simplicialGeometricHomotopyFunctor
          (coherentRealizationJoinComparison (Δ[1] : SSet.{u}) Δ[0])) ∧
      LeanFormalizations.Quasicategories.EnrichedEquivalence.IsEquivalence
        (geometricHomotopyFunctor (cgRealizationEnrichedFunctor
          (coherentRealizationJoinComparison (Δ[1] : SSet.{u}) Δ[0]))) ∧
      ¬ IsIso (coherentRealizationJoinComparison (Δ[1] : SSet.{u}) Δ[0]) :=
  ⟨isEquivalence_coherentRealizationJoinComparison (Δ[1] : SSet.{u}) Δ[0],
    isGeometricEquivalence_coherentRealizationJoinComparison (Δ[1] : SSet.{u}) Δ[0],
    coherentRealizationJoinComparison_not_isIso⟩

-- Corollary 4.2.1.4 (concrete cross-block mapping space):
-- in `Δ¹ ⋆ Δ⁰`, the right mapping space from vertex `0` of `Δ¹` to vertex `0` of `Δ⁰` has a unique
-- `n`-simplex in every degree `n`.
example (n : ℕ) :
    Unique
      ((rightMappingSpace (C := simplicialJoin (Δ[1] : SSet.{u}) Δ[0])
        ((simplicialJoinInl (Δ[1] : SSet.{u}) Δ[0]).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
        ((simplicialJoinInr (Δ[1] : SSet.{u}) Δ[0]).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))
        _⦋n⦌) := by
  let x : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let y : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let hTerm := isTerminal_rightMappingSpace_simplicialJoin x y
  let e := hTerm.uniqueUpToIso SSet.stdSimplex.isTerminalObj₀.{u}
  let pt : (Δ[0] : SSet.{u}) _⦋n⦌ := ⟨SimplexCategory.const ⦋n⦌ ⦋0⦌ 0⟩
  have hSub : ∀ a b : (Δ[0] : SSet.{u}) _⦋n⦌, a = b := fun a b ↦ by
    apply ULift.ext; apply SimplexCategory.Hom.ext; apply OrderHom.ext
    funext i; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
  exact
    { default := e.inv.app (op ⦋n⦌) pt
      uniq := fun s ↦ by
        have h := congrArg (e.inv.app (op ⦋n⦌)) (hSub (e.hom.app (op ⦋n⦌) s) pt)
        have hId : e.inv.app (op ⦋n⦌) (e.hom.app (op ⦋n⦌) s) = s := by simp
        exact hId.symm.trans h }

-- Remark 4.2.1.9 (positive witness on `p = δ⁰ : Δ⁰ ⟶ Δ¹`, the terminal vertex `1` of `Δ¹`):
-- `(Δ¹)^{/1}` is a quasicategory, its projection to `Δ¹` is a right fibration, the comparison
-- `(Δ¹)_{/1} ⟶ (Δ¹)^{/1}` is a Book categorical equivalence over `Δ¹`, and there is an explicit
-- `0`-simplex of `(Δ¹)^{/1}` projecting to vertex `0` of `Δ¹`.
example :
    (fatOvercategory (stdSimplex.{u}.δ (0 : Fin 2))).Quasicategory ∧
      IsRightFibration (fatOvercategoryProjection (stdSimplex.{u}.δ (0 : Fin 2))) ∧
      SimplicialMap.IsCategoricalEquivalence
        (fatOvercategoryComparison (stdSimplex.{u}.δ (0 : Fin 2))) ∧
      ∃ v : (fatOvercategory (stdSimplex.{u}.δ (0 : Fin 2))) _⦋0⦌,
        (fatOvercategoryProjection (stdSimplex.{u}.δ (0 : Fin 2))).app (op ⦋0⦌) v =
          stdSimplex.obj₀Equiv.symm 0 := by
  let p : (Δ[0] : SSet.{u}) ⟶ Δ[1] := stdSimplex.δ (0 : Fin 2)
  have hStdInl : simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso.{u} 0 0).hom =
      stdSimplex.δ (1 : Fin 2) := by
    refine (simplicialJoinStdIso_inl.{u} 0 0).trans ?_
    apply SSet.yonedaEquiv.injective; ext i; fin_cases i; rfl
  have hStdInr : simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso.{u} 0 0).hom =
      p := by
    refine (simplicialJoinStdIso_inr.{u} 0 0).trans ?_
    apply SSet.yonedaEquiv.injective; ext i; fin_cases i; rfl
  let f : fatJoin (Δ[0] : SSet.{u}) Δ[0] ⟶ Δ[1] :=
    fatJoinComparison (Δ[0] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso.{u} 0 0).hom
  have hfR : fatJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ f = p := by
    dsimp only [f]
    rw [← Category.assoc, fatJoinInr_comparison, hStdInr]
  let v : (fatOvercategory p) _⦋0⦌ := (fatOvercategorySimplexEquiv p ⦋0⦌).symm ⟨f, hfR⟩
  refine ⟨quasicategory_fatOvercategory p, isRightFibration_fatOvercategoryProjection p,
    isCategoricalEquivalence_fatOvercategoryComparison p, v, ?_⟩
  have hProj : SSet.yonedaEquiv.symm v ≫ fatOvercategoryProjection p = stdSimplex.δ (1 : Fin 2) := by
    rw [fatOvercategoryProjection_homEquiv, fatOvercategoryHomEquiv_stdSimplex,
      Equiv.apply_symm_apply]
    dsimp only [v]
    rw [Equiv.apply_symm_apply]
    dsimp only [f]
    rw [← Category.assoc, fatJoinInl_comparison, hStdInl]
  have hApp := congrArg SSet.yonedaEquiv hProj
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at hApp
  refine hApp.trans ?_
  apply ULift.ext; apply SimplexCategory.Hom.ext; ext i; fin_cases i; rfl

-- Remark 4.2.1.9 (orientation negative control on `p = δ¹ : Δ⁰ ⟶ Δ¹`, the initial vertex `0`):
-- there is NO `0`-simplex of `(Δ¹)^{/0}` whose projection to `Δ¹` is vertex `1`, because any
-- map `Δ⁰ ⋄ Δ⁰ ⟶ Δ¹` restricting to `1` on the left and `0` on the right would restrict on the
-- cylinder `Δ⁰ × Δ⁰ × Δ¹` to an edge `1 → 0` in `Δ¹`.
example :
    ¬ ∃ v : (fatOvercategory (stdSimplex.{u}.δ (1 : Fin 2))) _⦋0⦌,
        (fatOvercategoryProjection (stdSimplex.{u}.δ (1 : Fin 2))).app (op ⦋0⦌) v =
          stdSimplex.obj₀Equiv.symm 1 := by
  let p : (Δ[0] : SSet.{u}) ⟶ Δ[1] := stdSimplex.δ (1 : Fin 2)
  rintro ⟨v, hv⟩
  let f : fatJoin (Δ[0] : SSet.{u}) Δ[0] ⟶ Δ[1] := (fatOvercategorySimplexEquiv p ⦋0⦌ v).val
  have hfR : fatJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ f = p :=
    (fatOvercategorySimplexEquiv p ⦋0⦌ v).property
  have hfL : fatJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ f = stdSimplex.δ (0 : Fin 2) := by
    have hProj := fatOvercategoryProjection_homEquiv p (SSet.yonedaEquiv.symm v)
    rw [fatOvercategoryHomEquiv_stdSimplex, Equiv.apply_symm_apply] at hProj
    rw [← hProj]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hv]
    apply ULift.ext; apply SimplexCategory.Hom.ext; ext i; fin_cases i; rfl
  let pt : (Δ[1] : SSet.{u}) ⟶ (Δ[0] : SSet.{u}) ⊗ Δ[0] :=
    CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from Δ[1])
      (stdSimplex.isTerminalObj₀.from Δ[1])
  let e : (Δ[1] : SSet.{u}) ⟶ Δ[1] :=
    CartesianMonoidalCategory.lift pt (𝟙 Δ[1]) ≫
      fatJoinCylinder (Δ[0] : SSet.{u}) Δ[0] ≫ f
  have h0 : stdSimplex.δ (1 : Fin 2) ≫ e = stdSimplex.δ (0 : Fin 2) := by
    have hι₀ : stdSimplex.δ (1 : Fin 2) ≫ CartesianMonoidalCategory.lift pt (𝟙 Δ[1]) =
        (stdSimplex.δ (1 : Fin 2) ≫ pt) ≫ SSet.ι₀ (X := (Δ[0] : SSet.{u}) ⊗ Δ[0]) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.ι₀_fst]
      · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.comp_id,
          SSet.ι₀_snd]
        apply SSet.yonedaEquiv.injective
        apply ULift.ext; apply SimplexCategory.Hom.ext; ext i; fin_cases i; rfl
    dsimp only [e]
    rw [← Category.assoc, hι₀, Category.assoc, ← Category.assoc (SSet.ι₀), ι₀_fatJoinCylinder,
      Category.assoc, Category.assoc (CartesianMonoidalCategory.fst (Δ[0] : SSet.{u}) Δ[0]), hfL]
    have hEq : (stdSimplex.δ (1 : Fin 2) ≫ pt) ≫
        CartesianMonoidalCategory.fst (Δ[0] : SSet.{u}) Δ[0] = 𝟙 Δ[0] :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    have hEq_assoc := reassoc_of% hEq
    simpa only [Category.assoc] using hEq_assoc (stdSimplex.δ (0 : Fin 2))
  have h1 : stdSimplex.δ (0 : Fin 2) ≫ e = stdSimplex.δ (1 : Fin 2) := by
    have hι₁ : stdSimplex.δ (0 : Fin 2) ≫ CartesianMonoidalCategory.lift pt (𝟙 Δ[1]) =
        (stdSimplex.δ (0 : Fin 2) ≫ pt) ≫ SSet.ι₁ (X := (Δ[0] : SSet.{u}) ⊗ Δ[0]) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.ι₁_fst]
      · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.comp_id,
          SSet.ι₁_snd]
        apply SSet.yonedaEquiv.injective
        apply ULift.ext; apply SimplexCategory.Hom.ext; ext i; fin_cases i; rfl
    dsimp only [e]
    rw [← Category.assoc, hι₁, Category.assoc, ← Category.assoc (SSet.ι₁), ι₁_fatJoinCylinder,
      Category.assoc, Category.assoc (CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) Δ[0]), hfR]
    have hEq : (stdSimplex.δ (0 : Fin 2) ≫ pt) ≫
        CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) Δ[0] = 𝟙 Δ[0] :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    have hEq_assoc := reassoc_of% hEq
    simpa only [Category.assoc] using hEq_assoc p
  let φ : ⦋1⦌ ⟶ ⦋1⦌ := (SSet.yonedaEquiv e).down
  have he : e = stdSimplex.map φ := by
    apply SSet.yonedaEquiv.injective
    apply ULift.ext; exact (Category.id_comp φ).symm
  have hφ0 : φ.toOrderHom 0 = 1 := by
    have h : stdSimplex.{u}.map (SimplexCategory.δ (1 : Fin 2) ≫ φ) =
        stdSimplex.{u}.map (SimplexCategory.δ (0 : Fin 2)) := by
      rw [Functor.map_comp, ← he]; exact h0
    have h' := congrArg (fun (g : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ↦ (SSet.yonedaEquiv g).down.toOrderHom 0) h
    exact h'
  have hφ1 : φ.toOrderHom 1 = 0 := by
    have h : stdSimplex.{u}.map (SimplexCategory.δ (0 : Fin 2) ≫ φ) =
        stdSimplex.{u}.map (SimplexCategory.δ (1 : Fin 2)) := by
      rw [Functor.map_comp, ← he]; exact h1
    have h' := congrArg (fun (g : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ↦ (SSet.yonedaEquiv g).down.toOrderHom 0) h
    exact h'
  have hMono : φ.toOrderHom 0 ≤ φ.toOrderHom 1 := φ.toOrderHom.monotone (by decide : (0 : Fin 2) ≤ 1)
  rw [hφ0, hφ1] at hMono
  exact absurd hMono (by decide)

-- Remark 4.2.1.9 (undercategory contrast for `p = δ¹ : Δ⁰ ⟶ Δ¹`, the initial vertex `0`):
-- in contrast to `(Δ¹)^{/0}` above, the fat undercategory `(Δ¹)^{0/}` DOES have a `0`-simplex
-- projecting to vertex `1` of `Δ¹`.
example :
    ∃ v : (fatUndercategory (stdSimplex.{u}.δ (1 : Fin 2))) _⦋0⦌,
      (fatUndercategoryProjection (stdSimplex.{u}.δ (1 : Fin 2))).app (op ⦋0⦌) v =
        stdSimplex.obj₀Equiv.symm 1 := by
  let p : (Δ[0] : SSet.{u}) ⟶ Δ[1] := stdSimplex.δ (1 : Fin 2)
  have hStdInl : simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso.{u} 0 0).hom =
      p := by
    refine (simplicialJoinStdIso_inl.{u} 0 0).trans ?_
    apply SSet.yonedaEquiv.injective; ext i; fin_cases i; rfl
  have hStdInr : simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso.{u} 0 0).hom =
      stdSimplex.δ (0 : Fin 2) := by
    refine (simplicialJoinStdIso_inr.{u} 0 0).trans ?_
    apply SSet.yonedaEquiv.injective; ext i; fin_cases i; rfl
  let f : fatJoin (Δ[0] : SSet.{u}) Δ[0] ⟶ Δ[1] :=
    fatJoinComparison (Δ[0] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso.{u} 0 0).hom
  have hfL : fatJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ f = p := by
    dsimp only [f]; rw [← Category.assoc, fatJoinInl_comparison, hStdInl]
  let v : (fatUndercategory p) _⦋0⦌ := (fatUndercategorySimplexEquiv p ⦋0⦌).symm ⟨f, hfL⟩
  refine ⟨v, ?_⟩
  have hProj : SSet.yonedaEquiv.symm v ≫ fatUndercategoryProjection p = stdSimplex.δ (0 : Fin 2) := by
    rw [fatUndercategoryProjection_homEquiv, fatUndercategoryHomEquiv_stdSimplex,
      Equiv.apply_symm_apply]
    dsimp only [v]
    rw [Equiv.apply_symm_apply]
    dsimp only [f]
    rw [← Category.assoc, fatJoinInr_comparison, hStdInr]
  have hApp := congrArg SSet.yonedaEquiv hProj
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at hApp
  refine hApp.trans ?_
  apply ULift.ext; apply SimplexCategory.Hom.ext; ext i; fin_cases i; rfl

-- Remark 4.2.1.9 (dual of Proposition 4.2.1.6, Corollary 4.2.1.7, and post-4.2.1.5 finality):
-- for `∂Δ¹ ⊆ Δ¹`, `p = 𝟙 Δ¹`, and `q : Δ¹ ⟶ Δ⁰`, the relative comparison is a right fibration;
-- for `p = δ⁰ : Δ⁰ ⟶ Δ¹` at vertex `0 = δ¹`, the fibre comparison has a simplicial homotopy
-- inverse between Kan complexes; and finality transfers across `(Δ¹)_{/1} ⟶ (Δ¹)^{/1}`.
example :
    IsRightFibration
        (fatOvercategoryRelativeComparison (boundary.{u} 1).ι (𝟙 (Δ[1] : SSet.{u}))
          (terminal.from (Δ[1] : SSet.{u}))) ∧
      (fatOvercategoryFiber (stdSimplex.{u}.δ (0 : Fin 2)) (stdSimplex.{u}.δ (1 : Fin 2))).KanComplex ∧
      LeanFormalizations.Quasicategories.HasSimplicialHomotopyInverse
        (fatOvercategoryFiberComparison (stdSimplex.{u}.δ (0 : Fin 2))
          (stdSimplex.{u}.δ (1 : Fin 2))) ∧
      ((∃ c : (simplicialOvercategory (stdSimplex.{u}.δ (0 : Fin 2))) _⦋0⦌,
          SimplicialMap.IsHFinal c) ↔
        ∃ v : (fatOvercategory (stdSimplex.{u}.δ (0 : Fin 2))) _⦋0⦌,
          SimplicialMap.IsHFinal v) :=
  ⟨isRightFibration_fatOvercategoryRelativeComparison (boundary.{u} 1).ι (𝟙 (Δ[1] : SSet.{u}))
      (terminal.from (Δ[1] : SSet.{u}))
      ((SSet.quasicategory_iff_categoricalFibrations_terminal_from (Δ[1] : SSet.{u})).1 inferInstance),
    kanComplex_fatOvercategoryFiber (stdSimplex.{u}.δ (0 : Fin 2)) (stdSimplex.{u}.δ (1 : Fin 2)),
    hasSimplicialHomotopyInverse_fatOvercategoryFiberComparison
      (stdSimplex.{u}.δ (0 : Fin 2)) (stdSimplex.{u}.δ (1 : Fin 2)),
    exists_isHFinal_simplicialOvercategory_iff (stdSimplex.{u}.δ (0 : Fin 2))⟩

end

end JoinRealizationEquivalenceExamples
