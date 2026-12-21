module

import HigherToposTheory

/-! HTT Definition 6.2.4.1 and Proposition 6.2.4.2 are available through the Book root. With the
printed hypothesis that the functor is left exact, the canonical topology is assembled from the
module's names alone. -/

open CategoryTheory HigherToposTheory
open LeanFormalizations.Quasicategories (arrowEndpoint)
open scoped Simplicial

universe u

variable {C X : SSet.{u}} [C.Quasicategory] [X.Quasicategory] (F : C ⟶ X)

/-- A left exact functor gives the canonical topology. -/
noncomputable example (hF : IsLeftExact F) (hC : IsCartesianFibration (arrowEndpoint C 1))
    (hU : HasUniversalColimitsOfShape (simplexCategoryNerve.{u}).op X)
    (hColim : ∀ d : (simplexCategoryNerve.{u}).op ⟶ X, ∃ c, IsInfinityColimit d c)
    (hUA : ∀ A : Type u, HasUniversalColimitsOfShape (nerve (Discrete A)) X)
    (hColimA : ∀ (A : Type u) (d : nerve (Discrete A) ⟶ X), ∃ c, IsInfinityColimit d c) :
    InfinityGrothendieckTopology C :=
  canonicalInfinityGrothendieckTopology F hC (fun σ hσ ↦ hF.isPullbackSquare_comp σ hσ) hU hColim
    hUA hColimA

example : List Lean.Name :=
  [``IsCanonicalCovering, ``isCanonicalCovering_iff_forall_isIso,
    ``canonicalHomotopyGrothendieckTopology, ``mem_canonicalHomotopyGrothendieckTopology_iff,
    ``canonicalInfinityGrothendieckTopology, ``mem_canonicalInfinityGrothendieckTopology_iff,
    ``IsLeftExact.isPullbackSquare_comp, ``isEffectiveEpimorphism_iff_forall_isIso,
    ``isEffectiveEpimorphism_iff_forall_joinConeLeg_comp,
    ``exists_edge_joinConeLeg_comp_of_isColimitDiagram, ``edgeFamilyCone,
    ``simplicialJoinInr_comp_edgeFamilyCone, ``yonedaEquiv_simplicialJoinInr_comp_edgeFamilyCone,
    ``joinConeLeg_edgeFamilyCone_edge, ``edgeFamilyCone_app_discreteNerveVertex]
