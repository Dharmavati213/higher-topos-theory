module

public import HigherToposTheory.Chapter1.NerveReconstruction

import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import Mathlib.CategoryTheory.Category.Cat.Colimit

/-!
# Ordinary nerves preserve filtered colimits

Finite presentability of the inner horns and standard simplices preserves unique inner
horn filling in a filtered colimit of nerves. Nerve reconstruction then identifies
that colimit with the nerve of the colimit category.
-/

public section

open CategoryTheory Limits Opposite
open scoped Simplicial

universe u

namespace HigherToposTheory

private theorem uniqueInnerHornFillers_of_filtered {J : Type u} [SmallCategory J]
    [IsFiltered J] {F : J ⥤ SSet.{u}} {c : Cocone F} (hc : IsColimit c)
    (hF : ∀ j, HasUniqueInnerHornFillers (F.obj j)) :
    HasUniqueInnerHornFillers c.pt := by
  intro n i h₀ hₙ f
  obtain ⟨j, a, ha⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hc f
  obtain ⟨b, hb, _⟩ := hF j n i h₀ hₙ a
  refine ⟨b ≫ c.ι.app j, by
    change (SSet.horn n i).ι ≫ (b ≫ c.ι.app j) = f
    rw [← Category.assoc, hb, ha], ?_⟩
  intro g hg
  change (SSet.horn n i).ι ≫ g = f at hg
  obtain ⟨k, d, hd⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hc g
  have h : ((SSet.horn n i).ι ≫ d) ≫ c.ι.app k = a ≫ c.ι.app j := by
    rw [Category.assoc, hd, hg, ha]
  obtain ⟨l, p, q, hpq⟩ := IsFinitelyPresentable.exists_eq_of_isColimit hc _ _ h
  obtain ⟨e, _, he⟩ := hF l n i h₀ hₙ (a ≫ F.map q)
  have hd' : d ≫ F.map p = e := he _ (by
    change (SSet.horn n i).ι ≫ (d ≫ F.map p) = a ≫ F.map q
    rwa [← Category.assoc])
  have hb' : b ≫ F.map q = e := he _ (by
    change (SSet.horn n i).ι ≫ (b ≫ F.map q) = a ≫ F.map q
    rw [← Category.assoc, hb])
  rw [← hd, ← c.w p, ← c.w q, ← Category.assoc, ← Category.assoc, hd', hb']

/-- The ordinary nerve of small categories preserves small filtered colimits. -/
theorem preservesColimitsOfShape_ordinaryNerve {J : Type u} [SmallCategory J]
    [IsFiltered J] : PreservesColimitsOfShape J (nerveFunctor.{u, u}) where
  preservesColimit {K} := by
    let c := colimit.cocone (K ⋙ nerveFunctor)
    have hc := colimit.isColimit (K ⋙ nerveFunctor)
    have h : HasUniqueInnerHornFillers c.pt :=
      uniqueInnerHornFillers_of_filtered hc fun _ _ _ h₀ hₙ f ↦
        existsUnique_innerHornFiller_of_iso_nerve (Iso.refl _) h₀ hₙ f
    obtain ⟨C, ⟨e⟩⟩ := (hasUniqueInnerHornFillers_iff_iso_nerve c.pt).mp h
    let s : Cocone K :=
      { pt := C
        ι :=
          { app j := nerveFunctor.fullyfaithful.preimage (c.ι.app j ≫ e.hom)
            naturality j k f := nerveFunctor.fullyfaithful.map_injective (by
              simp only [Functor.map_comp, Functor.FullyFaithful.map_preimage,
                Functor.const_obj_map]
              exact congrArg (· ≫ e.hom) (c.w f)) } }
    have hS : IsColimit (nerveFunctor.mapCocone s) :=
      hc.ofIsoColimit (Cocone.ext e fun _ ↦ (nerveFunctor.fullyfaithful.map_preimage _).symm)
    exact preservesColimit_of_preserves_colimit_cocone (isColimitOfReflects nerveFunctor hS) hS

end HigherToposTheory
