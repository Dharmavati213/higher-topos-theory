module

import HigherToposTheory.Chapter7.LeftAdjointableSquares

/-!
Import regression test for `HigherToposTheory.Chapter7.LeftAdjointableSquares`.
Verifies that all public declarations covering HTT Definitions `7.3.1.1` and `7.3.1.2` and
HTT Remark `7.3.1.3` are accessible from a narrow import without extra imports, and that
`@[expose]` definitions unfold definitionally.
-/

open CategoryTheory SSet HigherToposTheory

#check @HigherToposTheory.pushPullTransform
#check @HigherToposTheory.pushPullTransform_app
#check @HigherToposTheory.pushPullTransform_eq_mateEquiv_symm
#check @HigherToposTheory.adj_homEquiv_pushPullTransform
#check @HigherToposTheory.IsLeftAdjointable
#check @HigherToposTheory.isLeftAdjointable_iff_isIso_pushPullTransform
#check @HigherToposTheory.isLeftAdjointable_id_horizontal
#check @HigherToposTheory.isLeftAdjointable_of_isEquivalence
#check @HigherToposTheory.isLeftAdjointable_paste_horizontal
#check @HigherToposTheory.isLeftAdjointable_paste_vertical
#check @HigherToposTheory.homotopyNatTransOfHomotopy
#check @HigherToposTheory.homotopyNatTransOfHomotopy_app
#check @HigherToposTheory.homotopyNatIsoOfHomotopy
#check @HigherToposTheory.IsLeftAdjointableSquare
#check @HigherToposTheory.IsLeftAdjointableHomotopySquare
#check @HigherToposTheory.strictIntervalCorrespondence
#check @HigherToposTheory.correspondenceFiberMap
#check @HigherToposTheory.correspondenceFiberMap_fst
#check @HigherToposTheory.rightCylinderEdge
#check @HigherToposTheory.leftCylinderEdge
#check @HigherToposTheory.correspondenceHomotopyAdjunction
#check @HigherToposTheory.correspondenceMate
#check @HigherToposTheory.isIso_correspondenceMate_iff_preservesCartesian
#check @HigherToposTheory.correspondenceMateIso
#check @HigherToposTheory.correspondencePushPull_factorization
#check @HigherToposTheory.isLeftAdjointable_correspondence_iff_preservesCocartesian

-- Definitional unfolding checks for `@[expose]` definitions:
example {C' D' C D : Type*} [Category C'] [Category D'] [Category C] [Category D]
    {p' : C' ⥤ C} {q' : C' ⥤ D'} {p : D' ⥤ D} {q : C ⥤ D}
    (η : q' ⋙ p ≅ p' ⋙ q) :
    IsLeftAdjointable η =
      (∃ (qL : D ⥤ C) (q'L : D' ⥤ C') (adj : qL ⊣ q) (adj' : q'L ⊣ q'),
        IsIso (pushPullTransform adj adj' η.hom)) :=
  rfl

example {C' D' C D : SSet} {p' : C' ⟶ C} {q' : C' ⟶ D'} {p : D' ⟶ D} {q : C ⟶ D}
    (η : mapHomotopyCategory q' ⋙ mapHomotopyCategory p ≅
      mapHomotopyCategory p' ⋙ mapHomotopyCategory q) :
    IsLeftAdjointableSquare η = IsLeftAdjointable η :=
  rfl

example {M : SSet} (f : M ⟶ SSet.stdSimplex.obj (SimplexCategory.mk 1)) :
    (strictIntervalCorrespondence f).total = M :=
  rfl

example {C' D' C D : Type*} [Category C'] [Category D'] [Category C] [Category D]
    {p' : C' ⥤ C} {q' : C' ⥤ D'} {p : D' ⥤ D} {q : C ⥤ D}
    {qL : D ⥤ C} {q'L : D' ⥤ C'} (adj : qL ⊣ q) (adj' : q'L ⊣ q')
    (η : q' ⋙ p ⟶ p' ⋙ q) (X : D') :
    (pushPullTransform adj adj' η).app X =
      qL.map (p.map (adj'.unit.app X)) ≫ qL.map (η.app (q'L.obj X)) ≫
        adj.counit.app (p'.obj (q'L.obj X)) :=
  rfl

example {C' D' C D : SSet} [D.Quasicategory]
    {p' : C' ⟶ C} {q' : C' ⟶ D'} {p : D' ⟶ D} {q : C ⟶ D}
    (H : SSet.Homotopy (q' ≫ p) (p' ≫ q))
    (hH : ∀ x : C'.obj (Opposite.op (SimplexCategory.mk 0)),
      IsIso (HomotopyCategory.homMk
        (Edge.ofSimplicialObjectHomotopy H.toSimplicialObjectHomotopy x))) :
    IsLeftAdjointableHomotopySquare H hH =
      IsLeftAdjointableSquare (p' := p') (q' := q') (p := p) (q := q)
        (eqToIso (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp q' p)).symm ≪≫
          homotopyNatIsoOfHomotopy H hH ≪≫
          eqToIso (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp p' q))) :=
  rfl
