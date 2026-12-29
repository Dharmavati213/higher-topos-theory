import HigherToposTheory.Chapter4.Idempotents
import HigherToposTheory.Chapter5.Filtered

/-!
Examples for HTT Definition 4.4.5.2 and Lemmas 4.4.5.9–4.4.5.11.
-/

open CategoryTheory Limits Opposite HigherToposTheory HigherToposTheory.WalkingRetract
open LeanFormalizations.Quasicategories (Idem WalkingIdempotent WalkingIdempotentEnd)
open scoped Simplicial

universe u

namespace IdempotentsTests
noncomputable section

/-! ### Definition 4.4.5.2 -/

-- The composition law of `R` and its consequences.
example : i.{u} ≫ r = 𝟙 Y ∧ r.{u} ≫ i = e ∧ e.{u} ≫ r = r ∧ i.{u} ≫ e = i ∧ e.{u} ≫ e = e :=
  ⟨i_comp_r, r_comp_i, e_comp_r, i_comp_e, e_comp_e⟩

-- `Hom(X, X)` has exactly the two elements `id_X` and `e`.
example : e.{u} ≠ 𝟙 X ∧ ∀ f : (X : WalkingRetract) ⟶ X, f = 𝟙 X ∨ f = e.{u} :=
  ⟨e_ne_id, hom_X_X⟩

-- `Y` is initial in `R`, but `X` is not: `Hom(X, X)` has two elements.
example : Nonempty (IsInitial.{u} (Y : WalkingRetract)) ∧
    IsEmpty (IsInitial.{u} (X : WalkingRetract)) :=
  ⟨⟨isInitialY.{u}⟩, ⟨fun h ↦ e_ne_id.{u} (h.hom_ext _ _)⟩⟩

/-- The vertex of `Idem⁺` at `Y`. -/
abbrev vertexY : IdemPlus.{u} _⦋0⦌ := nerveVertex Y

-- The full subcategory `Idem ⊆ Idem⁺` misses the vertex `Y`, so the inclusion is
-- not surjective.
theorem vertexY_not_mem_range : vertexY.{u} ∉ Set.range (idemToIdemPlus.{u}.app (op ⦋0⦌)) := by
  rw [mem_range_idemToIdemPlus_iff]
  exact fun h ↦ X_ne_Y (h 0).symm

-- The 2-simplex `σ` lies in `Ret` but not in `Idem`: its first vertex is `Y`.
example : SSet.yonedaEquiv retractSimplex.{u} ∈ Ret.{u}.obj (op ⦋2⦌) ∧
    SSet.yonedaEquiv retractSimplex.{u} ∉ Set.range (idemToIdemPlus.{u}.app (op ⦋2⦌)) := by
  refine ⟨⟨SSet.yonedaEquiv (𝟙 _), ?_⟩, ?_⟩
  · rw [← SSet.yonedaEquiv_comp, Category.id_comp]
  · rw [mem_range_idemToIdemPlus_iff]
    intro h
    exact X_ne_Y (h 0).symm

-- `Ret` is the quotient of `Δ²` that collapses the long edge to the vertex `Y`.
example : IsPushout (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}))
    (SSet.stdSimplex.δ (1 : Fin 3)) retVertexY retractSimplexToRet :=
  isPushout_ret

-- Hence a map out of `Ret` is determined by its composite with `σ`, even though the
-- vertex `Y` is a separate leg of the pushout.
example {Z : SSet.{u}} (f g : (Ret.{u} : SSet.{u}) ⟶ Z)
    (h : retractSimplexToRet ≫ f = retractSimplexToRet ≫ g) : f = g := by
  have hY : retVertexY.{u} =
      SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.stdSimplex.δ (1 : Fin 3) ≫ retractSimplexToRet := by
    rw [← retVertexY_w, ← Category.assoc,
      SSet.stdSimplex.isTerminalObj₀.hom_ext (SSet.stdSimplex.δ 1 ≫ _) (𝟙 _), Category.id_comp]
  apply isPushout_ret.hom_ext
  · simp only [hY, Category.assoc, h]
  · exact h

-- `Idem` is the Book full subcategory of `Idem⁺` on `X` (HTT §1.2.11).
example : SSet.Subcomplex.range idemToIdemPlus.{u} =
    fullSubcategory IdemPlus.{u} (fun o ↦ o = SSet.HomotopyCategory.mk (nerveVertex X)) :=
  range_idemToIdemPlus_eq_fullSubcategory

/-! ### Remark 4.4.5.3 -/

/-- The edge of `Idem` classifying `e`. -/
abbrev idempotentEdge : (Idem : SSet.{u}) _⦋1⦌ :=
  ComposableArrows.mk₁ (X₀ := SingleObj.star _) (X₁ := SingleObj.star _)
    (ULift.up WalkingIdempotentEnd.idempotent)

/-- The degenerate edge of `Idem`. -/
abbrev identityEdge : (Idem : SSet.{u}) _⦋1⦌ :=
  ComposableArrows.mk₁ (𝟙 (SingleObj.star (ULift.{u} WalkingIdempotentEnd)))

-- The edge `e` is the nondegenerate edge of `Idem`, and the identity edge is degenerate.
example : idempotentEdge.{u} ∈ (Idem : SSet.{u}).nonDegenerate 1 ∧
    identityEdge.{u} ∈ (Idem : SSet.{u}).degenerate 1 := by
  refine ⟨(idem_mem_nonDegenerate_iff _).2 (ComposableArrows.ext₁ rfl rfl rfl), ?_⟩
  rw [idem_mem_degenerate_iff]
  exact ⟨0, rfl⟩

-- Exactly one nondegenerate simplex in dimension 3, and its faces are nondegenerate.
example : ∃! s : (Idem : SSet.{u}) _⦋3⦌, s ∈ (Idem : SSet.{u}).nonDegenerate 3 :=
  existsUnique_idem_nonDegenerate 3

example (i : Fin 4) : (Idem : SSet.{u}).δ i (idemChainE 3) ∈ (Idem : SSet.{u}).nonDegenerate 2 :=
  idem_δ_mem_nonDegenerate i ((idem_mem_nonDegenerate_iff _).2 rfl)

-- `Idem` is characterized up to unique isomorphism: every automorphism of `Idem` is the
-- identity, and `Idem` is the unique simplicial set with these properties.
example (e : (Idem : SSet.{u}) ≅ Idem) : e = Iso.refl _ :=
  iso_idem_ext idem_hasUniqueNonDegenerateSimplices e _

example {K : SSet.{u}} (hK : HasUniqueNonDegenerateSimplices K)
    (hKf : NonDegenerateClosedUnderFaces K) : Nonempty (Unique (K ≅ Idem)) :=
  nonempty_unique_iso_idem hK hKf

-- `Δ[1]` has two nondegenerate vertices, so it is not of this form.
example : ¬ HasUniqueNonDegenerateSimplices (Δ[1] : SSet.{u}) := by
  intro h
  obtain ⟨x, -, hx⟩ := h 0
  have h0 := hx (SSet.stdSimplex.obj₀Equiv.symm 0) (by simp)
  have h1 := hx (SSet.stdSimplex.obj₀Equiv.symm 1) (by simp)
  exact absurd (SSet.stdSimplex.obj₀Equiv.symm.injective (h0.trans h1.symm)) (by decide)

/-! ### Lemmas 4.4.5.9 and 4.4.5.10 -/

-- `Idem` has a non-degenerate edge, so it is not a point. It is still weakly
-- contractible (Lemma 4.4.5.10).
example : idempotentEdge.{u} ≠ identityEdge ∧
    HigherToposTheory.IsWeaklyContractible (Idem : SSet.{u}) := by
  refine ⟨fun h ↦ ?_, isWeaklyContractible_idem⟩
  have := congrArg (fun s : (Idem : SSet.{u}) _⦋1⦌ ↦
    (s.map' 0 1 : ULift.{u} WalkingIdempotentEnd).down) h
  exact WalkingIdempotentEnd.noConfusion this

-- Lemma 4.4.5.9 on a concrete edge: including the idempotent edge into the right
-- cone and retracting gives the edge back.
example : idemRightConeRetraction.{u}.app (op ⦋1⦌)
    ((simplicialRightConeDiagram.app (Idem : SSet.{u})).app (op ⦋1⦌) idempotentEdge) =
      idempotentEdge := by
  have h := ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T)
    (congr_app simplicialRightConeDiagram_app_idemRightConeRetraction.{u} (op ⦋1⦌)) idempotentEdge
  exact h

-- The cone point of every right cone is cofinal.
example (K : SSet.{u}) : IsCofinal (simplicialRightConePoint.app K) :=
  isCofinal_of_isRightAnodyne (isRightAnodyne_simplicialRightConePoint K)

/-! ### Lemma 4.4.5.11 -/

-- The inclusion `Idem ⊆ Idem⁺` is cofinal but is not an isomorphism.
example : IsCofinal idemToIdemPlus.{u} ∧ ¬ IsIso idemToIdemPlus.{u} := by
  refine ⟨isCofinal_idemToIdemPlus, fun h ↦ vertexY_not_mem_range ?_⟩
  have hs : Function.Surjective (idemToIdemPlus.{u}.app (op ⦋0⦌)) :=
    ((isIso_iff_bijective _).1 (inferInstanceAs (IsIso ((asIso idemToIdemPlus.{u}).app
      (op ⦋0⦌)).hom))).2
  exact hs _

-- By Proposition 4.1.1.3(3) the cofinal inclusion is a weak homotopy equivalence,
-- so `Idem⁺` is weakly contractible as well.
example : HigherToposTheory.IsWeaklyContractible IdemPlus.{u} :=
  (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
    (simplicialGeometricWeakEquivalences_of_isCofinal isCofinal_idemToIdemPlus)).1
    isWeaklyContractible_idem

-- The undercategory of `Idem⁺` at `Y` is `Idem⁺`: its projection is an isomorphism.
example : IsIso (simplicialUndercategoryProjection
    (SSet.const vertexY.{u} : (Δ[0] : SSet.{u}) ⟶ IdemPlus)) :=
  isIso_simplicialUndercategoryProjection_nerve_of_isInitial isInitialY

-- A vertex of `Idem⁺_{Y/}` is an arrow out of `Y`. The arrow `i : Y ⟶ X` lies over `X`.
example : SSet.yonedaEquiv ((nerveUndercategoryHomEquiv Y 0).symm
      ⟨ComposableArrows.mk₁ i.{u}, rfl⟩ ≫ simplicialUndercategoryProjection _) =
      nerveVertex X := by
  rw [nerveUndercategoryHomEquiv_projection, Equiv.apply_symm_apply]
  exact ComposableArrows.ext₀ rfl

end
end IdempotentsTests

/-!
Examples for HTT Definition 4.4.5.2 and Lemmas 4.4.5.9–4.4.5.11.

The retraction of Lemma 4.4.5.9 uses the same right cone as the Book criterion for
filteredness in Example 5.3.1.9. The chain description of undercategories of nerves
is checked on the poset `Fin 2` and on `R`. The comma object of Lemma 4.4.5.11 over
`X` is computed through the undercategory `Idem_{X/}`.
-/

universe v

namespace IdempotentsImportTests
noncomputable section

-- The retraction of Lemma 4.4.5.9 feeds the Book criterion of Example 5.3.1.9.
example {κ : Cardinal.{v}} (hκ : κ.IsRegular) : IsKappaFiltered (Idem : SSet.{u}) κ :=
  isKappaFiltered_of_retraction hκ idemRightConeRetraction
    simplicialRightConeDiagram_app_idemRightConeRetraction

-- Lemma 4.4.5.10 through the general statement for retracts of right cones.
example : HigherToposTheory.IsWeaklyContractible (Idem : SSet.{u}) :=
  isWeaklyContractible_of_simplicialRightCone_retraction idemRightConeRetraction
    simplicialRightConeDiagram_app_idemRightConeRetraction

-- Retracts of weakly contractible simplicial sets: `Δ[0]` is a retract of `Idem`.
example : HigherToposTheory.IsWeaklyContractible (Δ[0] : SSet.{u}) :=
  IsWeaklyContractible.of_retract (SSet.const idemVertex) (SSet.stdSimplex.isTerminalObj₀.from _)
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) isWeaklyContractible_idem

-- Every right cone is weakly contractible, for instance the cone on the boundary `∂Δ[2]`.
example : HigherToposTheory.IsWeaklyContractible (simplicialRightCone (∂Δ[2] : SSet.{u})) :=
  isWeaklyContractible_simplicialRightCone _

/-! ### Undercategories of nerves -/

-- In the poset `Fin 2` the undercategory projection at the initial object `0` is an
-- isomorphism.
example : IsIso (simplicialUndercategoryProjection
    (SSet.const (nerveVertex (0 : Fin 2)) : (Δ[0] : SSet.{0}) ⟶ nerve _)) :=
  isIso_simplicialUndercategoryProjection_nerve_of_isInitial isInitialBot

-- A vertex of the undercategory at `X` of `Idem⁺` is an arrow out of `X`. The arrow
-- `r : X ⟶ Y` lies over `Y`, outside `Idem`.
example : SSet.yonedaEquiv ((nerveUndercategoryHomEquiv X 0).symm
      ⟨ComposableArrows.mk₁ r.{u}, rfl⟩ ≫ simplicialUndercategoryProjection _) =
      nerveVertex Y := by
  rw [nerveUndercategoryHomEquiv_projection, Equiv.apply_symm_apply]
  exact ComposableArrows.ext₀ rfl

-- Changing the ambient category along `Idem ⊆ Idem⁺` composes chains with the
-- inclusion: the vertex `e` of `Idem_{X/}` goes to the vertex `e` of `Idem⁺_{X/}`.
example : ((nerveUndercategoryHomEquiv X 0)
      ((nerveUndercategoryHomEquiv (SingleObj.star _) 0).symm
        ⟨ComposableArrows.mk₁ (X₀ := SingleObj.star _) (X₁ := SingleObj.star _)
          (ULift.up.{u} WalkingIdempotentEnd.idempotent), rfl⟩ ≫ idemUndercategoryChange)).val =
      ComposableArrows.mk₁ e.{u} := by
  rw [nerveUndercategoryHomEquiv_idemUndercategoryChange, Equiv.apply_symm_apply]
  exact ComposableArrows.ext₁ rfl rfl rfl

/-! ### Lemma 4.4.5.11 -/

-- The comma object over `X` is the undercategory `Idem_{X/}`.
example : simplicialUndercategory (SSet.const idemVertex.{u} : Δ[0] ⟶ Idem) ≅
    pullback idemToIdemPlus.{u}
      (simplicialUndercategoryProjection (SSet.const (nerveVertex X) : Δ[0] ⟶ IdemPlus)) :=
  asIso idemCommaComparison

-- Both comma objects are weakly contractible, as Theorem 4.1.3.1 requires.
example (d : IdemPlus.{u} _⦋0⦌) : HigherToposTheory.IsWeaklyContractible
    (pullback idemToIdemPlus
      (simplicialUndercategoryProjection (SSet.const d : (Δ[0] : SSet.{u}) ⟶ IdemPlus))) :=
  (isCofinal_iff_isWeaklyContractible_pullback idemToIdemPlus).1 isCofinal_idemToIdemPlus d

end
end IdempotentsImportTests
