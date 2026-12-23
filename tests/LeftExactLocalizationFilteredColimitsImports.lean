module

import HigherToposTheory.Chapter7.LeftExactLocalizationFilteredColimits

open CategoryTheory MonoidalClosed SSet
open HigherToposTheory HigherToposTheory.FunctorFilteredColimits

universe u v w

noncomputable section

example (C : SSet.{v}) : Prop :=
  IsPresentableWithLeftExactFilteredColimits.{u, v} C

example {C : SSet.{v}} [C.Quasicategory]
    (h : IsPresentableWithLeftExactFilteredColimits.{u, v} C) :
    HasLeftExactFilteredColimits.{v, u} C :=
  h.hasLeftExactFilteredColimits

example {C : SSet.{v}} [C.Quasicategory]
    (hColim : PresheafAmbient.AdmitsSmallColimits.{u, v} C) (hLim : AdmitsFiniteColimits C.op) :
    FilteredColimitsAreLeftExact.{v, u} C ↔ HasLeftExactFilteredColimits.{v, u} C :=
  filteredColimitsAreLeftExact_iff_hasLeftExactFilteredColimits hColim hLim

example {C : SSet.{max u v}} [C.Quasicategory] (h : HasLeftExactFilteredColimits.{max u v, u} C) :
    HasLeftExactFilteredColimits.{max u v w, u} ((SSet.uliftFunctor.{w, max u v}).obj C) :=
  h.ulift

example {C : SSet.{max u v}} [C.Quasicategory]
    (hColim : PresheafAmbient.AdmitsSmallColimits.{u, max u v} C)
    (hLim : AdmitsFiniteColimits C.op)
    (h : FilteredColimitsAreLeftExact.{max u v, u} C) :
    FilteredColimitsAreLeftExact.{max u v w, u} ((SSet.uliftFunctor.{w, max u v}).obj C) :=
  h.ulift hColim hLim

example {C : SSet.{max u v}} [C.Quasicategory] (hLim : AdmitsFiniteColimits C.op)
    (h : IsPresentableWithLeftExactFilteredColimits.{u, max u v} C) :
    IsPresentableWithLeftExactFilteredColimits.{u, max u v + 1}
      ((SSet.uliftFunctor.{max u v + 1, max u v}).obj C) :=
  h.ulift hLim

example {C D : SSet.{v}} [C.Quasicategory] [D.Quasicategory] {e : C ⟶ D}
    (he : categoricalEquivalences e) (hLim : AdmitsFiniteColimits C.op)
    (h : IsPresentableWithLeftExactFilteredColimits.{u, v} C) :
    IsPresentableWithLeftExactFilteredColimits.{u, v} D :=
  h.of_categoricalEquivalences he hLim

example {I C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {L : C ⟶ D} {R : D ⟶ C}
    (hAdj : IsQuasicategoryLeftAdjoint L R) (hR : SimplicialMap.IsFullyFaithful R)
    (M : LeftExactColimit I C)
    {s : functorSimplicialSet I D ⟶ (colimitDiagrams I D : SSet.{u})}
    (hs : s ≫ colimitDiagramRestriction I D = 𝟙 _) :
    AreHomotopic (colimitFunctorFromSection s)
      ((ihom I).map R ≫ colimitFunctorFromSection M.chooseCone ≫ L) :=
  areHomotopic_colimitFunctor_localization hAdj hR M hs

example {I C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {L : C ⟶ D} {R : D ⟶ C}
    (hAdj : IsQuasicategoryLeftAdjoint L R) (hR : SimplicialMap.IsFullyFaithful R)
    (hL : IsLeftExact L) (hC : AdmitsFiniteColimits C.op) (M : LeftExactColimit I C) :
    ∃ N : LeftExactColimit I D,
      AreHomotopic (colimitFunctorFromSection N.chooseCone)
        ((ihom I).map R ≫ colimitFunctorFromSection M.chooseCone ≫ L) :=
  M.exists_localization hAdj hR hL hC

example {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {L : C ⟶ D}
    (hLoc : IsLocalizationFunctor L) (hL : IsLeftExact L) (hC : AdmitsFiniteColimits C.op)
    (h : HasLeftExactFilteredColimits.{u, v} C) : HasLeftExactFilteredColimits.{u, v} D :=
  IsLocalizationFunctor.hasLeftExactFilteredColimits hLoc hL hC h

example {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {L : C ⟶ D}
    (hLoc : IsLocalizationFunctor L) (hL : IsLeftExact L)
    (hColim : PresheafAmbient.AdmitsSmallColimits.{v, u} C) (hLim : AdmitsFiniteColimits C.op)
    (h : FilteredColimitsAreLeftExact.{u, v} C) : FilteredColimitsAreLeftExact.{u, v} D :=
  IsLocalizationFunctor.filteredColimitsAreLeftExact hLoc hL hColim hLim h

example {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {L : C ⟶ D} {R : D ⟶ C}
    (hAdj : IsQuasicategoryLeftAdjoint L R) (hR : SimplicialMap.IsFullyFaithful R)
    (hL : IsLeftExact L) (hColim : PresheafAmbient.AdmitsSmallColimits.{v, u} C)
    (hLim : AdmitsFiniteColimits C.op) (h : FilteredColimitsAreLeftExact.{u, v} C) :
    FilteredColimitsAreLeftExact.{u, v} (fullVertexImage R : SSet.{u}) :=
  h.fullVertexImage_of_leftExactLocalization hAdj hR hL hColim hLim

example {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {e : C ⟶ D}
    (he : categoricalEquivalences e) (hC : AdmitsFiniteColimits C.op)
    (h : HasLeftExactFilteredColimits.{u, v} C) : HasLeftExactFilteredColimits.{u, v} D :=
  h.of_categoricalEquivalences he hC

example {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {e : C ⟶ D}
    (he : categoricalEquivalences e) (hColim : PresheafAmbient.AdmitsSmallColimits.{v, u} C)
    (hLim : AdmitsFiniteColimits C.op) (h : FilteredColimitsAreLeftExact.{u, v} C) :
    FilteredColimitsAreLeftExact.{u, v} D :=
  h.of_categoricalEquivalences he hColim hLim

example (C : SSet.{u}) :
    HasLeftExactFilteredColimits.{max (u + 1) v, u} (PresheafAmbient.presheaves.{u, v} C) ∧
      FilteredColimitsAreLeftExact.{max (u + 1) v, u} (PresheafAmbient.presheaves.{u, v} C) :=
  ⟨PresheafAmbient.hasLeftExactFilteredColimits_presheaves C,
    PresheafAmbient.filteredColimitsAreLeftExact_presheaves C⟩

example {X : SSet.{max (u + 1) v}} (hX : IsInfinityTopos.{u, v} X) :
    HasLeftExactFilteredColimits.{max (u + 1) v, u} X ∧
      FilteredColimitsAreLeftExact.{max (u + 1) v, u} X :=
  ⟨hX.hasLeftExactFilteredColimits, hX.filteredColimitsAreLeftExact⟩

example {n : ℕ} {X : SSet.{max (u + 1) v}} (hX : IsNTopos.{u, v} n X) :
    HasLeftExactFilteredColimits.{max (u + 1) v, u} X ∧
      FilteredColimitsAreLeftExact.{max (u + 1) v, u} X :=
  ⟨hX.hasLeftExactFilteredColimits, hX.filteredColimitsAreLeftExact⟩

end
