module

import HigherToposTheory.Chapter3.FiniteMarkedPresentability

open CategoryTheory Limits SSet Simplicial

namespace HigherToposTheory.MarkedSSet

universe u

-- The minimally marked inner horn over a given base simplex.
example {S : SSet.{u}} {n : ℕ} (i : Fin (n + 1)) (p : (Δ[n] : SSet.{u}) ⟶ S) :
    IsFinitelyPresentable.{u} (MarkedSSetOver.mk (flat.obj (Λ[n, i] : SSet.{u}))
      (Λ[n, i].ι ≫ p)) := isFinitelyPresentableOver_mk _ _

-- The restriction of the final-edge marking to the last horn.
example {S : SSet.{u}} (n : ℕ) (p : (Δ[n + 1] : SSet.{u}) ⟶ S) :
    IsFinitelyPresentable.{u}
      (MarkedSSetOver.mk ((stdSimplexFinalEdgeMarked n).comap Λ[n + 1, Fin.last (n + 1)].ι)
        (Λ[n + 1, Fin.last (n + 1)].ι ≫ p)) := isFinitelyPresentableOver_mk _ _

-- A marked composition horn in the slice factors through a stage of the diagram.
example {S : SSet.{u}} (p : (Δ[2] : SSet.{u}) ⟶ S)
    {J : Type u} [SmallCategory J] [IsFiltered J] {F : J ⥤ MarkedSSetOver S}
    {c : Cocone F} (hc : IsColimit c)
    (f : MarkedSSetOver.mk (markSubcomplex Λ[2, 1]) p ⟶ c.pt) :
    ∃ (j : J) (g : MarkedSSetOver.mk (markSubcomplex Λ[2, 1]) p ⟶ F.obj j),
      g ≫ c.ι.app j = f := by
  let : IsFinitelyPresentable.{u} (MarkedSSetOver.mk (markSubcomplex Λ[2, 1]) p) :=
    isFinitelyPresentableOver_mk _ _
  exact IsFinitelyPresentable.exists_hom_of_isColimit hc f

end HigherToposTheory.MarkedSSet
