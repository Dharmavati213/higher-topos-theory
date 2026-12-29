import HigherToposTheory.Chapter3.MarkedSliceAdjunctions

/-! The two marking adjunctions on the inclusion of the terminal vertex over the interval. -/

open CategoryTheory HigherToposTheory HigherToposTheory.MarkedSSet
open scoped Simplicial

universe u

namespace MarkedSliceAdjunctionsExamples

private abbrev S : SSet.{u} := Δ[1]

private abbrev endpoint : (Δ[0] : SSet.{u}) ⟶ S.{u} := SSet.stdSimplex.δ 0

private abbrev inclusion : Over.mk endpoint.{u} ⟶ Over.mk (𝟙 S.{u}) := Over.homMk endpoint.{u}

-- The ordinary inclusion corresponds to the same map from the minimally marked vertex.
example : (((flatOverAdjunction S.{u}).homEquiv (Over.mk endpoint.{u})
    ((sharpOver S.{u}).obj (Over.mk (𝟙 S.{u})))).symm inclusion.{u}).left.hom = endpoint.{u} :=
  rfl

-- The other adjunction keeps the underlying inclusion when its codomain becomes marked.
example : (((sharpOverAdjunction S.{u}).homEquiv ((flatOver S.{u}).obj (Over.mk endpoint.{u}))
    ((forgetOver S.{u}).obj ((flatOver S.{u}).obj (Over.mk (𝟙 S.{u})))))
    ((forgetOver S.{u}).map ((flatOver S.{u}).map inclusion.{u}))).left.hom = endpoint.{u} := by
  change endpoint.{u} ≫ 𝟙 S.{u} = endpoint.{u}
  exact Category.comp_id _

-- Over the interval, the counit on the terminal vertex has an inverse in the slice itself.
example : IsIso ((sharpOverAdjunction S.{u}).counit.app (Over.mk endpoint.{u})) := inferInstance

-- Maximally marking the interval over itself adds its nondegenerate edge.
example : ¬ IsIso ((sharpOverAdjunction S.{u}).unit.app ((flatOver S.{u}).obj (Over.mk (𝟙 S.{u})))) := by
  rw [isIso_sharpOverAdjunction_unit_app_iff]
  intro marked
  obtain ⟨v, hv⟩ := (mem_flat_marked_iff S.{u} (𝟙 S.{u})).1 (marked (𝟙 S.{u}))
  have hδ (i : Fin 2) : (SSet.stdSimplex.δ i : (Δ[0] : SSet.{u}) ⟶ S.{u}) = SSet.const (X := (Δ[0] : SSet.{u})) v := by
    calc
      _ = SSet.stdSimplex.δ i ≫ 𝟙 S.{u} := (Category.comp_id _).symm
      _ = _ := by rw [← hv, SSet.comp_const]
  have h : (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ S.{u}) =
      SSet.stdSimplex.δ 1 := (hδ 0).trans (hδ 1).symm
  have hi := SimplexCategory.δ_injective (SSet.stdSimplex.map_injective h)
  exact Fin.zero_ne_one hi

end MarkedSliceAdjunctionsExamples
