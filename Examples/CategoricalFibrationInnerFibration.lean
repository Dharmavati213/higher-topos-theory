module

import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration

/-!
The forward arrow of the walking isomorphism is a genuine equivalence edge.
The inclusion of its source point fills inner horns, but cannot lift this edge.
-/

open CategoryTheory Opposite SSet HigherToposTheory.SimplicialMap
open scoped Simplicial

namespace HigherToposTheory.Examples.CategoricalFibrationInnerFibration

example : InnerFibration coherentIso.sourceInclusion.{0} ∧
    Nonempty coherentIso.hom.{0}.InvStruct ∧
    ¬ ∃ e : (Δ[0] : SSet.{0}) _⦋1⦌,
      coherentIso.sourceInclusion.app (op ⦋1⦌) e = coherentIso.hom.edge := by
  refine ⟨innerFibration_coherentIso_sourceInclusion, ⟨coherentIso.invStructHom⟩, ?_⟩
  rintro ⟨e, he⟩
  have h := congrArg (fun z ↦ coherentIso.{0}.δ 0 z) he
  rw [coherentIso.hom.tgt_eq] at h
  exact coherentIso_sourceInclusion_app_ne_target ((Δ[0] : SSet.{0}).δ 0 e)
    ((NatTrans.naturality_apply coherentIso.sourceInclusion (SimplexCategory.δ 0).op e).trans h)

end HigherToposTheory.Examples.CategoricalFibrationInnerFibration
