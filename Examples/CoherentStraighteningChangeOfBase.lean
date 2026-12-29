module

import HigherToposTheory.Chapter2.CoherentStraighteningChangeOfBase

/-!
Change of simplicial base and change of enriched index along an endpoint of the
standard edge.
-/

open CategoryTheory HigherToposTheory Opposite SSet
open LeanFormalizations.Quasicategories.RightMappingComparison (vertex vertex_map)
open scoped Simplicial

noncomputable section

private abbrev leftEndpoint : (Δ[0] : SSet.{0}) ⟶ Δ[1] := SSet.stdSimplex.δ 1
private abbrev rightEndpoint : (Δ[0] : SSet.{0}) ⟶ Δ[1] := SSet.stdSimplex.δ 0
private abbrev pointProbe : Over (Δ[0] : SSet.{0}) := Over.mk (𝟙 _)

private theorem endpoints_ne : leftEndpoint ≠ rightEndpoint := by
  intro h
  have h' := congrArg (fun g ↦ (SSet.yonedaEquiv g : Δ[1] _⦋0⦌) 0) h
  exact absurd h' (by decide)

private theorem realized_endpoints_ne :
    coherentRealization.map leftEndpoint ≠ coherentRealization.map rightEndpoint := by
  intro h
  let x : (Δ[0] : SSet.{0}) _⦋0⦌ := SSet.yonedaEquiv (𝟙 _)
  have he := congrArg (fun f : coherentRealization.obj (Δ[0] : SSet.{0}) ⟶
      coherentRealization.obj Δ[1] ↦ f.obj (vertex coherentRealization coherentRealizationObjectsIso x)) h
  have hv := (vertex_map coherentRealization coherentRealizationObjectsIso leftEndpoint x).symm.trans
    (he.trans (vertex_map coherentRealization coherentRealizationObjectsIso rightEndpoint x))
  have hi : leftEndpoint.app (op ⦋0⦌) x = rightEndpoint.app (op ⦋0⦌) x :=
    (ConcreteCategory.bijective_of_isIso (coherentRealizationObjectsIso.inv.app Δ[1])).1 hv
  dsimp only [x] at hi
  rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, Category.id_comp, Category.id_comp] at hi
  exact endpoints_ne (SSet.yonedaEquiv.injective hi)

-- The nontrivial base map changes the slice map while leaving the straightened
-- value of the identity point probe unchanged up to the comparison.
example :
    ((Over.map leftEndpoint).obj pointProbe).hom = leftEndpoint ∧
      leftEndpoint ≠ rightEndpoint ∧
      IsIso ((coherentStraighteningSourceChange leftEndpoint (𝟙 _)).hom.app pointProbe) := by
  exact ⟨Category.id_comp _, endpoints_ne, inferInstance⟩

-- The second comparison extends a diagram on the realized point to a diagram
-- on the realized edge. Changing the chosen endpoint changes the enriched map.
example :
    coherentRealization.map leftEndpoint ≠ coherentRealization.map rightEndpoint ∧
      IsIso ((coherentStraighteningTargetChange (𝟙 _) (coherentRealization.map leftEndpoint)).hom.app
        pointProbe) := by
  exact ⟨realized_endpoints_ne, inferInstance⟩

end
