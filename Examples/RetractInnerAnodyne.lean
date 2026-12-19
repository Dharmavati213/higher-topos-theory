module

import HigherToposTheory.Chapter4.RetractInnerAnodyne

/-!
Concrete positive witnesses and negative controls for HTT Definition 4.4.5.4, Remark 4.4.5.5,
Proposition 4.4.5.6, Corollary 4.4.5.7, and Lemma 4.4.5.8:

* **Definitions & Remark 4.4.5.5:** On `Idem⁺ = nerve WalkingRetract`, the weak retraction diagram
  `Ret.ι` corresponds under `weakRetractionDiagramEquiv` to the `2`-simplex `Y → X → Y` and induces
  a retraction in `h(Idem⁺)`. The idempotent `idemToIdemPlus` induces an idempotent endomorphism
  `e ≫ e = e` in `h(Idem⁺)`.
* **Lemma 4.4.5.8 positive witnesses:** Both `J = {0, 2} ⊆ Fin 3` (the inner horn `Λ[2, 1] ⊆ Δ[2]`)
  and `J = {0, 3} ⊆ Fin 4` (a multi-step non-horn subcomplex of `Δ[3]`) satisfy
  `innerAnodyneExtensions (simplexAvoidingFace J).ι`.
* **Lemma 4.4.5.8 negative control:** For `J = {0, 1} ⊆ Fin 2` (no missing vertex strictly between
  elements of `J`), `simplexAvoidingFace J ⊆ Δ[1]` is NOT inner anodyne, because the map sending
  `0 ↦ 1` and `1 ↦ 0` into the quasicategory `nerve (Fin 2)` does not extend across `Δ[1]`.
* **Proposition 4.4.5.6 & Corollary 4.4.5.7 positive witnesses:** `Ret ⊆ Idem⁺` is inner anodyne;
  for the quasicategories `IdemPlus` and `nerve (Fin 2)`, `strongRetractionToWeakRetraction` is a
  trivial Kan fibration and weak retraction diagrams extend to strong retraction diagrams.
* **Corollary 4.4.5.7 negative control:** Without the quasicategory hypothesis, the identity weak
  retraction diagram `𝟙 Ret : Ret ⟶ Ret` does NOT extend to any map `Idem⁺ ⟶ Ret` (because the
  `2`-simplex `X → Y → X` of `Idem⁺` has no image in `Ret`).
-/

open CategoryTheory Limits MorphismProperty Opposite SSet
open HigherToposTheory WalkingRetract
open scoped Simplicial

noncomputable section

namespace RetractInnerAnodyneExamples

/-! ### Definition 4.4.5.4 & Remark 4.4.5.5 witnesses -/

example : (idempotentCategory IdemPlus.{0}).Quasicategory :=
  idempotentCategory_quasicategory IdemPlus.{0}

example : (weakRetractionCategory IdemPlus.{0}).Quasicategory :=
  weakRetractionCategory_quasicategory IdemPlus.{0}

example : (strongRetractionCategory IdemPlus.{0}).Quasicategory :=
  strongRetractionCategory_quasicategory IdemPlus.{0}

example :
    (weakRetractionDiagramEquiv IdemPlus.{0} Ret.{0}.ι).simplex =
      ComposableArrows.mk₂ WalkingRetract.i WalkingRetract.r := by
  rw [weakRetractionDiagramEquiv_simplex]
  change SSet.yonedaEquiv retractSimplex = _
  exact Equiv.apply_symm_apply SSet.yonedaEquiv _

example :
    (WeakRetractionDiagram.retractInHomotopyCategory Ret.{0}.ι).i ≫
      (WeakRetractionDiagram.retractInHomotopyCategory Ret.{0}.ι).r =
    𝟙 _ :=
  (WeakRetractionDiagram.retractInHomotopyCategory Ret.{0}.ι).retract

example :
    Idempotent.homInHomotopyCategory idemToIdemPlus.{0} ≫
      Idempotent.homInHomotopyCategory idemToIdemPlus.{0} =
    Idempotent.homInHomotopyCategory idemToIdemPlus.{0} :=
  Idempotent.homInHomotopyCategory_idempotent idemToIdemPlus.{0}

/-! ### Lemma 4.4.5.8 positive witnesses -/

/-- For `J = {0, 2} ⊆ Fin 3`, `i = 0 < j = 1 < k = 2`, `simplexAvoidingFace J ⊆ Δ[2]` is inner
anodyne (recovering the inner horn `Λ[2, 1] ⊆ Δ[2]`). -/
example :
    SSet.innerAnodyneExtensions
      (simplexAvoidingFace.{0} ({(0 : Fin 3), 2} : Finset (Fin 3))).ι :=
  innerAnodyneExtensions_simplexAvoidingFace ({(0 : Fin 3), 2} : Finset (Fin 3))
    (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Non-horn multi-step witness: `J = {0, 3} ⊆ Fin 4` (`i = 0 < j = 1 < k = 3`). -/
example :
    SSet.innerAnodyneExtensions
      (simplexAvoidingFace.{0} ({(0 : Fin 4), 3} : Finset (Fin 4))).ι :=
  innerAnodyneExtensions_simplexAvoidingFace ({(0 : Fin 4), 3} : Finset (Fin 4))
    (i := 0) (j := 1) (k := 3) (by decide) (by decide) (by decide) (by decide) (by decide)

/-! ### Lemma 4.4.5.8 negative control (no interior omitted vertex) -/

/-- Every simplex of `simplexAvoidingFace {0, 1} ⊆ Δ[1]` is constant (`0` or `1`). -/
private theorem simplexAvoidingFace_boundary_const {d : ℕ}
    (f : (Δ[1] : SSet.{0}) _⦋d⦌)
    (hf : f ∈ (simplexAvoidingFace.{0} ({(0 : Fin 2), 1} : Finset (Fin 2))).obj (op ⦋d⦌))
    (a b : Fin (d + 1)) : f a = f b := by
  obtain ⟨c, -, hne⟩ := (mem_simplexAvoidingFace_iff _ f).1 hf
  have hfa : (f a).1 ≠ c.1 := fun h ↦ hne a (Fin.ext h)
  have hfb : (f b).1 ≠ c.1 := fun h ↦ hne b (Fin.ext h)
  have h1 := (f a).2
  have h2 := (f b).2
  apply Fin.ext
  fin_cases c <;> omega

/-- The map `simplexAvoidingFace {0, 1} ⟶ nerve (Fin 2)` swapping `0` and `1`. -/
private def swapBoundaryToFinTwo :
    (simplexAvoidingFace.{0} ({(0 : Fin 2), 1} : Finset (Fin 2)) : SSet.{0}) ⟶ nerve (Fin 2) where
  app d := TypeCat.ofHom fun x ↦
    { obj := fun _ ↦
        if (SSet.stdSimplex.objEquiv x.1).toOrderHom ⟨0, Nat.zero_lt_succ _⟩ = 0 then (1 : Fin 2)
        else 0
      map := fun _ ↦ 𝟙 _
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  naturality := by
    rintro ⟨⟨n⟩⟩ ⟨⟨m⟩⟩ ⟨g⟩
    ext ⟨f, hf⟩
    change (if f (g.toOrderHom 0) = 0 then (1 : Fin 2) else 0).1 =
      (if f 0 = 0 then (1 : Fin 2) else 0).1
    rw [simplexAvoidingFace_boundary_const f hf (g.toOrderHom 0) 0]

/-- Negative control for Lemma 4.4.5.8: for `J = {0, 1} ⊆ Fin 2` (no `j ∉ J` strictly between
two elements of `J`), `simplexAvoidingFace J ⊆ Δ[1]` is NOT inner anodyne. -/
theorem not_innerAnodyne_simplexAvoidingFace_zero_one :
    ¬ SSet.innerAnodyneExtensions
      (simplexAvoidingFace.{0} ({(0 : Fin 2), 1} : Finset (Fin 2))).ι := by
  intro hinner
  have hrlp : HasLiftingProperty
      (simplexAvoidingFace.{0} ({(0 : Fin 2), 1} : Finset (Fin 2))).ι
      (terminal.from (nerve (Fin 2))) := by
    have hq : SSet.innerAnodyneExtensions.rlp (terminal.from (nerve (Fin 2))) := by
      rw [SSet.innerAnodyneExtensions_eq_llp_rlp, MorphismProperty.rlp_llp_rlp]
      exact SSet.mem_innerFibrations (terminal.from (nerve (Fin 2)))
    exact hq _ hinner
  have hsq : CommSq swapBoundaryToFinTwo
      (simplexAvoidingFace.{0} ({(0 : Fin 2), 1} : Finset (Fin 2))).ι
      (terminal.from (nerve (Fin 2))) (terminal.from Δ[1]) :=
    ⟨terminal.hom_ext _ _⟩
  let g : (Δ[1] : SSet.{0}) ⟶ nerve (Fin 2) := hsq.lift
  let σ : ComposableArrows (Fin 2) 1 := SSet.yonedaEquiv g
  have hvertex (k : Fin 2) :
      σ.obj k = (g.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm k)).obj 0 := by
    have hnat := NatTrans.naturality_apply g (SimplexCategory.const ⦋0⦌ ⦋1⦌ k).op
      (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{0})))
    have hconst : (Δ[1] : SSet.{0}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ k).op
        (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{0}))) = SSet.stdSimplex.obj₀Equiv.symm k := by
      apply SSet.stdSimplex.ext
      intro j
      fin_cases j
      rfl
    rw [hconst] at hnat
    exact (congrArg (fun c : ComposableArrows (Fin 2) 0 ↦ c.obj 0) hnat).symm
  have hv0 : σ.obj 0 = 1 := by
    rw [hvertex 0]
    have hfac := ConcreteCategory.congr_hom (congr_app hsq.fac_left (op ⦋0⦌))
      ⟨SSet.stdSimplex.obj₀Equiv.symm 0,
        (mem_simplexAvoidingFace_iff _ _).2 ⟨1, by decide, fun b ↦ by fin_cases b; decide⟩⟩
    exact congrArg (fun c : ComposableArrows (Fin 2) 0 ↦ c.obj 0) hfac
  have hv1 : σ.obj 1 = 0 := by
    rw [hvertex 1]
    have hfac := ConcreteCategory.congr_hom (congr_app hsq.fac_left (op ⦋0⦌))
      ⟨SSet.stdSimplex.obj₀Equiv.symm 1,
        (mem_simplexAvoidingFace_iff _ _).2 ⟨0, by decide, fun b ↦ by fin_cases b; decide⟩⟩
    exact congrArg (fun c : ComposableArrows (Fin 2) 0 ↦ c.obj 0) hfac
  have hle : σ.obj 0 ≤ σ.obj 1 := leOfHom (σ.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))
  rw [hv0, hv1] at hle
  exact absurd hle (by decide)

/-! ### Proposition 4.4.5.6 & Corollary 4.4.5.7 positive witnesses and negative control -/

example : SSet.innerAnodyneExtensions Ret.{0}.ι := innerAnodyneExtensions_ret

example : (monomorphisms SSet.{0}).rlp (strongRetractionToWeakRetraction IdemPlus.{0}) :=
  rlp_monomorphisms_strongRetractionToWeakRetraction IdemPlus.{0}

example : (monomorphisms SSet.{0}).rlp (strongRetractionToWeakRetraction (nerve (Fin 2))) :=
  rlp_monomorphisms_strongRetractionToWeakRetraction (nerve (Fin 2))

example (f : WeakRetractionDiagram (nerve (Fin 2))) :
    ∃ g : StrongRetractionDiagram (nerve (Fin 2)), Ret.{0}.ι ≫ g = f :=
  exists_strongRetractionDiagram_extending f

/-- Negative control for Corollary 4.4.5.7: dropping the quasicategory assumption on `C`, the
identity weak retraction diagram `𝟙 Ret : Ret ⟶ Ret` does NOT extend to `Idem⁺ ⟶ Ret`, because
`Idem⁺` contains the `2`-simplex `X → Y → X` while every `2`-simplex of `Ret` comes from
`Y → X → Y` and cannot have objects `X, Y, X`. -/
theorem not_exists_retraction_idemPlus_to_ret :
    ¬ ∃ g : IdemPlus.{0} ⟶ (Ret.{0} : SSet.{0}), Ret.{0}.ι ≫ g = 𝟙 (Ret.{0} : SSet.{0}) := by
  rintro ⟨g, hg⟩
  let τ : IdemPlus.{0} _⦋2⦌ := ComposableArrows.mk₂ WalkingRetract.r WalkingRetract.i
  obtain ⟨f, hf⟩ := (g.app (op ⦋2⦌) τ).2
  have hgX : (g.app (op ⦋0⦌) (nerveVertex X)).1.obj 0 = X := by
    have h := ConcreteCategory.congr_hom (congr_app hg (op ⦋0⦌))
      ⟨nerveVertex X, nerveVertex_X_mem_ret⟩
    exact congrArg (fun z : (Ret.{0} : SSet.{0}) _⦋0⦌ ↦ z.1.obj 0) h
  have hgY : (g.app (op ⦋0⦌) (nerveVertex Y)).1.obj 0 = Y := by
    have h := ConcreteCategory.congr_hom (congr_app hg (op ⦋0⦌))
      ⟨nerveVertex Y, nerveVertex_Y_mem_ret⟩
    exact congrArg (fun z : (Ret.{0} : SSet.{0}) _⦋0⦌ ↦ z.1.obj 0) h
  have hvertex (k : Fin 3) :
      ((g.app (op ⦋2⦌) τ).1).obj k =
        (g.app (op ⦋0⦌) (IdemPlus.{0}.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ k).op τ)).1.obj 0 := by
    have hnat := NatTrans.naturality_apply g (SimplexCategory.const ⦋0⦌ ⦋2⦌ k).op τ
    exact (congrArg (fun z : (Ret.{0} : SSet.{0}) _⦋0⦌ ↦ z.1.obj 0) hnat).symm
  have hf0 : retractObj (f 0) = X := by
    rw [← retractSimplex_app_obj f 0, hf, hvertex 0]
    have h0 : IdemPlus.{0}.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op τ = nerveVertex X :=
      ComposableArrows.ext₀ rfl
    rw [h0]; exact hgX
  have hf1 : retractObj (f 1) = Y := by
    rw [← retractSimplex_app_obj f 1, hf, hvertex 1]
    have h1 : IdemPlus.{0}.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op τ = nerveVertex Y :=
      ComposableArrows.ext₀ rfl
    rw [h1]; exact hgY
  have hf2 : retractObj (f 2) = X := by
    rw [← retractSimplex_app_obj f 2, hf, hvertex 2]
    have h2 : IdemPlus.{0}.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op τ = nerveVertex X :=
      ComposableArrows.ext₀ rfl
    rw [h2]; exact hgX
  have h01 : f 0 ≤ f 1 := SSet.stdSimplex.monotone_apply f (by decide : (0 : Fin 3) ≤ 1)
  have h12 : f 1 ≤ f 2 := SSet.stdSimplex.monotone_apply f (by decide : (1 : Fin 3) ≤ 2)
  have eq0 : f 0 = 1 := by
    by_contra hne
    exact X_ne_Y (hf0.symm.trans ((retractObj_eq_Y_iff _).2 hne))
  have eq2 : f 2 = 1 := by
    by_contra hne
    exact X_ne_Y (hf2.symm.trans ((retractObj_eq_Y_iff _).2 hne))
  have eq1 : f 1 = 1 := le_antisymm (eq2 ▸ h12) (eq0 ▸ h01)
  simp [eq1, retractObj, X_ne_Y] at hf1

end RetractInnerAnodyneExamples
