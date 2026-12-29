module

import HigherToposTheory.Chapter4.InjectiveSimplexPullback
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

open CategoryTheory CategoryTheory.Limits HigherToposTheory Opposite SSet
open scoped Simplicial

namespace InjectiveSimplexPullbackExamples

noncomputable section

universe u

private abbrev interval := (Δ[1] : SSet.{u})
private abbrev top := CategoryOfSimplices.mk (𝟙 interval.{u})
private abbrev lastFace : ⦋0⦌ ⟶ ⦋1⦌ := SimplexCategory.δ (0 : Fin 2)

private theorem lastFace_mono : Mono lastFace :=
  inferInstanceAs (Mono (SimplexCategory.δ (0 : Fin 2)))

private def lastSemiFace : ⦋0⦌ₛ ⟶ ⦋1⦌ₛ :=
  @SemiSimplexCategory.homOfMono ⦋0⦌ₛ ⦋1⦌ₛ lastFace lastFace_mono

private abbrev face := CategoryOfSimplices.restrictSimplexHom top.{u} lastFace

private def injectiveFace :
    (⟨CategoryOfSimplices.restrictSimplex top.{u} lastFace⟩ : InjectiveSimplexCategory interval.{u}) ⟶
    ⟨top.{u}⟩ :=
  ⟨face.{u}, by
    change Mono (stdSimplex.fullyFaithful.{u}.preimage (stdSimplex.map lastFace))
    rw [Functor.FullyFaithful.preimage_map]
    exact lastFace_mono⟩

private def simplexEdge : (nerve (CategoryOfSimplices interval.{u})ᵒᵖ) _⦋1⦌ :=
  ComposableArrows.mk₁ face.{u}.op

private def semisimplexEdge :
    (nerve (AsSmall.{u} SemiSimplexCategoryᵒᵖ)) _⦋1⦌ :=
  ComposableArrows.mk₁ (AsSmall.up.map lastSemiFace.op)

private def liftedEdge : (nerve (InjectiveSimplexCategory interval.{u})ᵒᵖ) _⦋1⦌ :=
  ComposableArrows.mk₁ injectiveFace.{u}.op

private abbrev topMap :=
  nerveMap (wideSubcategoryInclusion (injectiveSimplexMaps interval.{u})).op

private abbrev leftMap := nerveMap (InjectiveSimplexCategory.oppositeProjection interval.{u})

private theorem projectedLeft :
    leftMap.{u}.app (op ⦋1⦌) liftedEdge.{u} = semisimplexEdge.{u} := by
  unfold liftedEdge semisimplexEdge
  rw [nerveMap_app_mk₁]
  rfl

-- The strict simplicial pullback lifts this concrete face edge and semisimplex edge uniquely.
example : ∃! e : (nerve (InjectiveSimplexCategory interval.{u})ᵒᵖ) _⦋1⦌,
    topMap.{u}.app (op ⦋1⦌) e = simplexEdge.{u} ∧
    leftMap.{u}.app (op ⦋1⦌) e = semisimplexEdge.{u} := by
  have htop : topMap.{u}.app (op ⦋1⦌) liftedEdge.{u} = simplexEdge.{u} := by
    rw [liftedEdge, nerveMap_app_mk₁]
    rfl
  have h := (InjectiveSimplexCategory.oppositeNerve_isPullback interval.{u}).app (op ⦋1⦌)
  exact ⟨liftedEdge.{u}, ⟨htop, projectedLeft.{u}⟩, fun _ he ↦
    Types.ext_of_isPullback h (he.1.trans htop.symm) (he.2.trans projectedLeft.{u}.symm)⟩

end

end InjectiveSimplexPullbackExamples
