module

import all HigherToposTheory.Chapter5.PrintedYoneda
import all HigherToposTheory.Chapter1.CoherentRealizationOpposite

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

open SimplicialCategoryProduct (pair π₁ π₂)
open NativeCoherentOpposite (opOpHom)

private abbrev O := NativeCoherentOpposite.O

/-- Swapping the two variables after passing to the enriched opposite gives
the very same two-variable Hom, with the original Hom action. -/
theorem coherentTwoVariableHom_opSwap (D : SmallSimplicialCategory.{u})
    (hD : ∀ x y : D, (x ⟶[SSet.{u}] y).KanComplex) :
    coherentTwoVariableHom (O D) (fun x y ↦ hD y.unop x.unop) =
      (pair (π₂ (O (O D)) (O D)) (π₁ (O (O D)) (O D) ≫ opOpHom D)).comp SSet.{u}
        (coherentTwoVariableHom D hD) := by
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) (fun a b ↦ ?_)
  let q := pair (π₂ (O (O D)) (O D)) (π₁ (O (O D)) (O D) ≫ opOpHom D)
  change MonoidalClosed.curry (homAction (B := O D) a b) ≫ 𝟙 _ =
    q.map a b ≫ MonoidalClosed.curry (homAction (B := D) (q.obj a) (q.obj b))
  rw [Category.comp_id]
  apply uncurry_injective
  have hL := uncurry_curry (homAction (B := O D) a b)
  have hR := (uncurry_natural_left (q.map a b)
      (MonoidalClosed.curry (homAction (B := D) (q.obj a) (q.obj b)))).trans
    (congrArg (fun f ↦ homValue D (q.obj a) ◁ q.map a b ≫ f)
      (uncurry_curry (homAction (B := D) (q.obj a) (q.obj b))))
  have hh : homAction (B := O D) a b =
      homValue D (q.obj a) ◁ q.map a b ≫ homAction (B := D) (q.obj a) (q.obj b) := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    rintro ⟨h, f, g⟩
    change cmp (x := b.2.unop) (y := a.1.unop.unop) (z := b.1.unop.unop)
      (cmp (x := b.2.unop) (y := a.2.unop) (z := a.1.unop.unop) g h) f =
      cmp (x := b.2.unop) (y := a.2.unop) (z := b.1.unop.unop)
        g (cmp (x := a.2.unop) (y := a.1.unop.unop) (z := b.1.unop.unop) h f)
    exact cmp_assoc (B := D) (w := b.2.unop) (x := a.2.unop)
      (y := a.1.unop.unop) (z := b.1.unop.unop) g h f
  exact hL.trans (hh.trans hR.symm)

end
end HigherToposTheory
