import HigherToposTheory.Chapter4.Idempotents
import HigherToposTheory.Chapter5.Filtered

/-!
Narrow-import witnesses for HTT Definition 4.4.5.2 and Lemmas 4.4.5.9–4.4.5.11.
Run with `lake env lean -DwarningAsError=true tests/IdempotentsImports.lean`
after building the Book.

The retraction of Lemma 4.4.5.9 uses the same right cone as the Book criterion for
filteredness in Example 5.3.1.9. The chain description of undercategories of nerves
is checked on the poset `Fin 2` and on `R`. The comma object of Lemma 4.4.5.11 over
`X` is computed through the undercategory `Idem_{X/}`.
-/

open CategoryTheory Limits Opposite HigherToposTheory HigherToposTheory.WalkingRetract
open LeanFormalizations.Quasicategories (Idem WalkingIdempotent WalkingIdempotentEnd)
open scoped Simplicial

universe u v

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
