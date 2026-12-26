module

public import HigherToposTheory.Chapter5.PostnikovTowers
public import HigherToposTheory.Chapter6.LocalicEquivalenceCriterion

import HigherToposTheory.Chapter5.FullyFaithfulLeftAdjoints
import HigherToposTheory.Chapter5.PresheafRecognition
import HigherToposTheory.Chapter6.AdjunctionCounits
import HigherToposTheory.Chapter6.GeometricMorphismTruncation
import HigherToposTheory.Chapter7.InfinityToposTruncationConnectivity
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion

/-!
# Geometric morphisms with fully faithful inverse image and convergent Postnikov towers

[HTT Remark 6.3.6.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=656) (April 9, 2017,
printed p. 638): in the situation of HTT Corollary 6.3.6.7, one can eliminate the hypothesis that
`X` is `n`-localic in the presence of suitable finite-dimensionality assumptions on `X` and `Y`
(see §7.2.1).

The exact property supplied by finite homotopy dimension in §7.2.1 (HTT Proposition 7.2.1.10) is
that Postnikov towers in both `X` and `Y` are convergent
(`PostnikovTowers.HasConvergentPostnikovTowers`, HTT Definition 5.5.6.23). We prove the
convergent-Postnikov-tower step unconditionally
(`GeometricMorphism.categoricalEquivalences_of_hasConvergentPostnikovTowers_of_essSurj`): if
`f : X → Y` is a geometric morphism of ∞-topoi whose inverse image `f^*` is fully faithful and
essentially surjective on `n`-truncated objects for every `n : ℕ`, and both `X` and `Y` have
convergent Postnikov towers, then `f^*` and `f_*` are categorical equivalences.

## Proof outline

1. Any left adjoint `L ⊣ R` where both `L` and `R` preserve `n`-truncated objects preserves
   `τ≤n`-localization morphisms (`isLocalizationMorphism_leftAdjoint`), hence carries Postnikov
   towers in `Y` to Postnikov towers in `X` (`GeometricMorphism.isPostnikovTower_comp_inverseImage`).
2. When `L` is moreover fully faithful, `R` carries any `τ≤n`-localization morphism whose
   endpoints lie in the essential image of `L` to a `τ≤n`-localization morphism
   (`isLocalizationMorphism_rightAdjoint_of_isFullyFaithful`), hence for any Postnikov tower
   `F : N(ℤ_{≥ 0}^∞)^op ⟶ X`, the restricted pushforward `pretowerIndexIncl ≫ F ≫ f_*` is a
   Postnikov pretower in `Y`
   (`GeometricMorphism.isPostnikovPretower_restrict_comp_pushforward`).
3. Given `x : X`, HTT Lemma 7.2.1.11 (`exists_postnikovTower_of_vertex`) gives a Postnikov tower
   `F` in `X` with `F(∞) = x`. Convergence of Postnikov towers in `Y` lifts
   `pretowerIndexIncl ≫ F ≫ f_*` to a Postnikov tower `G` in `Y`. Then `G ≫ f^*` is a Postnikov
   tower in `X` whose underlying pretower is homotopic to `pretowerIndexIncl ≫ F` via the counit
   `f_* ≫ f^* ⟹ 𝟙 X` (which is a pointwise equivalence on the essential image of `f^*`).
   Convergence of Postnikov towers in `X` yields `G ≫ f^* ≃ F`, so `f^*(G(∞)) ≃ F(∞) = x`.

Just as in `HigherToposTheory.Chapter6.LocalicEquivalenceCriterion` for Corollary 6.3.6.7, we also
record the conditional versions relative to HTT Proposition 6.3.6.6 (`TruncatedEssentialSurjectivity`)
and relative to its gerbe-delooping boundary (`HasGerbeDelooping X`).
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory

noncomputable section

local notation "H" => SimplicialGeometricHomotopyCategory
local notation "preHom" => eHomWhiskerRight H
local notation "eEdge'" => fun e ↦ ForgetEnrichment.homOf H (homotopyEnrichmentEdge e)
local notation "eVertex'" => fun C x ↦ ForgetEnrichment.of H (SimplicialMap.homotopyEnrichmentVertex C x)
local notation "hMap'" => fun (f : _ ⟶ _) x y ↦ homotopyHomMap f (x := x) (y := y) rfl rfl

/-! ### Preservation of localization morphisms by adjunctions -/

section AdjunctionLocalization

variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]

omit [D.Quasicategory] in
set_option backward.isDefEq.respectTransparency false in
private theorem eEdge_comm_of_homMk_comm {a b c d : D _⦋0⦌}
    {f : Edge a b} {g : Edge b d} {h : Edge a c} {k : Edge c d}
    (hcomm : homMk f ≫ homMk g = homMk h ≫ homMk k) :
    eEdge' f ≫ eEdge' g = eEdge' h ≫ eEdge' k := by
  have h1 : eEdge' f = eqToHom (hoToForgetEnrichment_obj a).symm ≫
      (hoToForgetEnrichment D).map (homMk f) ≫ eqToHom (hoToForgetEnrichment_obj b) := eEdge_eq f
  have h2 : eEdge' g = eqToHom (hoToForgetEnrichment_obj b).symm ≫
      (hoToForgetEnrichment D).map (homMk g) ≫ eqToHom (hoToForgetEnrichment_obj d) := eEdge_eq g
  have h3 : eEdge' h = eqToHom (hoToForgetEnrichment_obj a).symm ≫
      (hoToForgetEnrichment D).map (homMk h) ≫ eqToHom (hoToForgetEnrichment_obj c) := eEdge_eq h
  have h4 : eEdge' k = eqToHom (hoToForgetEnrichment_obj c).symm ≫
      (hoToForgetEnrichment D).map (homMk k) ≫ eqToHom (hoToForgetEnrichment_obj d) := eEdge_eq k
  rw [h1, h2, h3, h4]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    ← Functor.map_comp_assoc, hcomm]

omit [D.Quasicategory] in
private theorem preHom_comm_of_homMk_comm {a b c d : D _⦋0⦌}
    {f : Edge a b} {g : Edge b d} {h : Edge a c} {k : Edge c d}
    (hcomm : homMk f ≫ homMk g = homMk h ≫ homMk k) (z : D _⦋0⦌) :
    preHom (eEdge' g) (eVertex' D z) ≫ preHom (eEdge' f) (eVertex' D z) =
      preHom (eEdge' k) (eVertex' D z) ≫ preHom (eEdge' h) (eVertex' D z) := by
  have he : eEdge' f ≫ eEdge' g = eEdge' h ≫ eEdge' k := eEdge_comm_of_homMk_comm hcomm
  change ((eHomFunctor H (ForgetEnrichment H _)).map (eEdge' g).op).app (eVertex' D z) ≫
      ((eHomFunctor H (ForgetEnrichment H _)).map (eEdge' f).op).app (eVertex' D z) =
    ((eHomFunctor H (ForgetEnrichment H _)).map (eEdge' k).op).app (eVertex' D z) ≫
      ((eHomFunctor H (ForgetEnrichment H _)).map (eEdge' h).op).app (eVertex' D z)
  rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← Functor.map_comp, ← Functor.map_comp,
    ← op_comp, ← op_comp, he]

omit [C.Quasicategory] [D.Quasicategory] in
set_option backward.isDefEq.respectTransparency false in
private theorem preHom_geometricHomMap {L : C ⟶ D} {R : D ⟶ C}
    (η : AdjunctionUnitTransformation L R) {a b : C _⦋0⦌} (e : Edge a b) (z : D _⦋0⦌) :
    preHom (eEdge' (e.map L)) (eVertex' D z) ≫ η.geometricHomMap a z =
      η.geometricHomMap b z ≫ preHom (eEdge' e) (eVertex' C (R.app (op ⦋0⦌) z)) := by
  dsimp only [AdjunctionUnitTransformation.geometricHomMap]
  rw [← Category.assoc]
  have hmapR : preHom (eEdge' (e.map L)) (eVertex' D z) ≫ hMap' R (L.app (op ⦋0⦌) a) z =
      hMap' R (L.app (op ⦋0⦌) b) z ≫
        preHom (eEdge' ((e.map L).map R)) (eVertex' C (R.app (op ⦋0⦌) z)) :=
    preHom_map R (e.map L) z
  rw [hmapR, Category.assoc, Category.assoc]
  have hnat := SliceClassification.homEdge_naturality η e
  have hEdgeId : e.map (𝟙 C) = e := Edge.ext (by simp [Edge.map_edge])
  have hEdgeLR : e.map (L ≫ R) = (e.map L).map R := Edge.ext (by simp [Edge.map_edge])
  have hηa : SliceClassification.homEdge η a = η.component a := Edge.ext rfl
  have hηb : SliceClassification.homEdge η b = η.component b := Edge.ext rfl
  rw [hEdgeId, hEdgeLR, hηa, hηb] at hnat
  exact congrArg (hMap' R (L.app (op ⦋0⦌) b) z ≫ ·)
    (preHom_comm_of_homMk_comm hnat (R.app (op ⦋0⦌) z)).symm

/-- If `L ⊣ R` is an adjunction of quasicategories such that `L` sends `PC` into `PD` and `R`
sends `PD` into `PC`, then `L` preserves localization morphisms (`PC`-localization morphisms map to
`PD`-localization morphisms). -/
theorem isLocalizationMorphism_leftAdjoint {L : C ⟶ D} {R : D ⟶ C}
    (hLR : IsQuasicategoryLeftAdjoint L R)
    {PC : ObjectProperty C.HomotopyCategory} {PD : ObjectProperty D.HomotopyCategory}
    (hL : ∀ x : C _⦋0⦌, PC (HomotopyCategory.mk x) → PD (HomotopyCategory.mk (L.app (op ⦋0⦌) x)))
    (hR : ∀ y : D _⦋0⦌, PD (HomotopyCategory.mk y) → PC (HomotopyCategory.mk (R.app (op ⦋0⦌) y)))
    {e : (Δ[1] : SSet.{u}) ⟶ C} (he : IsLocalizationMorphism PC e) :
    IsLocalizationMorphism PD (e ≫ L) := by
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation L R).1 hLR
  let a := e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  let b := e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)
  let e' : Edge a b := edgeOfSimplicialMap e
  have he_eq : SSet.yonedaEquiv.symm e'.edge = e := Equiv.symm_apply_apply _ _
  have heL_eq : SSet.yonedaEquiv.symm (e'.map L).edge = e ≫ L := by
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, he_eq]
  rw [← he_eq] at he
  rw [← heL_eq, isLocalizationMorphism_iff_isIso_precompose_edge]
  obtain ⟨hb, hpre⟩ := (isLocalizationMorphism_iff_isIso_precompose_edge PC e').1 he
  refine ⟨hL _ hb, fun z hz ↦ ?_⟩
  have h1 : IsIso (η.geometricHomMap a z) := η.isIso_geometricHomMap hη a z
  have h2 : IsIso (η.geometricHomMap b z) := η.isIso_geometricHomMap hη b z
  have h3 : IsIso (preHom (eEdge' e') (eVertex' C (R.app (op ⦋0⦌) z))) := hpre _ (hR z hz)
  have hsq : preHom (eEdge' (e'.map L)) (eVertex' D z) ≫ η.geometricHomMap a z =
      η.geometricHomMap b z ≫ preHom (eEdge' e') (eVertex' C (R.app (op ⦋0⦌) z)) :=
    preHom_geometricHomMap η e' z
  have hcomp : IsIso (preHom (eEdge' (e'.map L)) (eVertex' D z) ≫ η.geometricHomMap a z) := by
    rw [hsq]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ h2 h3
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ (η.geometricHomMap a z) h1 hcomp

set_option backward.isDefEq.respectTransparency false in
/-- For a fully faithful left adjoint `L ⊣ R`, the counit `ε : R ≫ L ⟹ 𝟙 D` is an equivalence at
every object in the essential image of `L`. -/
private theorem isIso_counit_of_mem_essImage {L : C ⟶ D} {R : D ⟶ C}
    (η : AdjunctionUnitTransformation L R) (hη : η.IsUnit)
    (hFF : SimplicialMap.IsFullyFaithful L)
    (ε : SSet.Homotopy (R ≫ L) (𝟙 D))
    (hTri : ∀ a : C _⦋0⦌,
      (homMk ((SliceClassification.homEdge η a).map L) ≫
        homMk (SliceClassification.homEdge ε (L.app (op ⦋0⦌) a)) :
          HomotopyCategory.mk (L.app (op ⦋0⦌) a) ⟶ HomotopyCategory.mk (L.app (op ⦋0⦌) a)) = 𝟙 _)
    {x : D _⦋0⦌} (hx : (mapHomotopyCategory L).essImage (HomotopyCategory.mk x)) :
    IsIso (homMk (SliceClassification.homEdge ε x)) := by
  obtain ⟨a, ⟨i⟩⟩ := hx
  induction a using HomotopyCategory.rec with
  | mk a =>
    change HomotopyCategory.mk (L.app (op ⦋0⦌) a) ≅ HomotopyCategory.mk x at i
    have hηIso : IsIso (homMk (η.component a)) :=
      (η.isFullyFaithful_iff_isIso_component hη).1 hFF a
    have hηEdge : SliceClassification.homEdge η a = η.component a := Edge.ext rfl
    have hLηIso : IsIso (homMk ((SliceClassification.homEdge η a).map L)) := by
      rw [hηEdge]
      exact (mapHomotopyCategory L).map_isIso (homMk (η.component a))
    have hεLa : IsIso (homMk (SliceClassification.homEdge ε (L.app (op ⦋0⦌) a))) := by
      have hcomp : IsIso (homMk ((SliceClassification.homEdge η a).map L) ≫
          homMk (SliceClassification.homEdge ε (L.app (op ⦋0⦌) a))) := by
        rw [hTri a]
        exact inferInstanceAs (IsIso (𝟙 _))
      exact @IsIso.of_isIso_comp_left _ _ _ _ _ (homMk ((SliceClassification.homEdge η a).map L))
        _ hLηIso hcomp
    obtain ⟨u, hu⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom i.hom
    let u' : Edge (L.app (op ⦋0⦌) a) x := u
    have hnat := SliceClassification.homEdge_naturality ε u'
    rw [← mapHomotopyCategory_map_homMk, ← mapHomotopyCategory_map_homMk] at hnat
    have hu' : homMk u' = i.hom := hu
    rw [hu'] at hnat
    have h1 : IsIso ((mapHomotopyCategory (R ≫ L)).map i.hom) := inferInstance
    have h2 : IsIso ((mapHomotopyCategory (𝟙 D)).map i.hom) := inferInstance
    have hcomp : IsIso ((mapHomotopyCategory (R ≫ L)).map i.hom ≫
        homMk (SliceClassification.homEdge ε x)) := by
      rw [hnat]
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ hεLa h2
    exact @IsIso.of_isIso_comp_left _ _ _ _ _ ((mapHomotopyCategory (R ≫ L)).map i.hom) _ h1 hcomp

/-- If `L ⊣ R` is an adjunction with `L` fully faithful, `L` sends `PC` into `PD`, and `R` sends
`PD` into `PC`, then `R` preserves localization morphisms whose endpoints lie in the essential image
of `L`. -/
theorem isLocalizationMorphism_rightAdjoint_of_isFullyFaithful {L : C ⟶ D} {R : D ⟶ C}
    (hLR : IsQuasicategoryLeftAdjoint L R) (hFF : SimplicialMap.IsFullyFaithful L)
    {PC : ObjectProperty C.HomotopyCategory} {PD : ObjectProperty D.HomotopyCategory}
    (hL : ∀ x : C _⦋0⦌, PC (HomotopyCategory.mk x) → PD (HomotopyCategory.mk (L.app (op ⦋0⦌) x)))
    (hR : ∀ y : D _⦋0⦌, PD (HomotopyCategory.mk y) → PC (HomotopyCategory.mk (R.app (op ⦋0⦌) y)))
    {e : (Δ[1] : SSet.{u}) ⟶ D} (he : IsLocalizationMorphism PD e)
    (hSrc : (mapHomotopyCategory L).essImage
      (HomotopyCategory.mk (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))))
    (hTgt : (mapHomotopyCategory L).essImage
      (HomotopyCategory.mk (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)))) :
    IsLocalizationMorphism PC (e ≫ R) := by
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation L R).1 hLR
  obtain ⟨ε, hTri, -⟩ := SliceClassification.exists_counit η hη
  let a := e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  let b := e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)
  let e' : Edge a b := edgeOfSimplicialMap e
  have he_eq : SSet.yonedaEquiv.symm e'.edge = e := Equiv.symm_apply_apply _ _
  have heR_eq : SSet.yonedaEquiv.symm (e'.map R).edge = e ≫ R := by
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, he_eq]
  rw [← he_eq] at he
  rw [← heR_eq, isLocalizationMorphism_iff_isIso_precompose_edge]
  obtain ⟨hb, hpre⟩ := (isLocalizationMorphism_iff_isIso_precompose_edge PD e').1 he
  refine ⟨hR _ hb, fun z hz ↦ ?_⟩
  have h1 : IsIso (hMap' L (R.app (op ⦋0⦌) a) z) := isIso_hMap_of_fullyFaithful L hFF _ z
  have h2 : IsIso (hMap' L (R.app (op ⦋0⦌) b) z) := isIso_hMap_of_fullyFaithful L hFF _ z
  have hε0 : IsIso (eEdge' (SliceClassification.homEdge ε a)) :=
    (isIso_eEdge_iff _).2 (isIso_counit_of_mem_essImage η hη hFF ε hTri hSrc)
  have hε1 : IsIso (eEdge' (SliceClassification.homEdge ε b)) :=
    (isIso_eEdge_iff _).2 (isIso_counit_of_mem_essImage η hη hFF ε hTri hTgt)
  have hpreε0 : IsIso (preHom (eEdge' (SliceClassification.homEdge ε a))
      (eVertex' D (L.app (op ⦋0⦌) z))) := @isIso_preHom _ _ _ _ _ hε0 _
  have hpreε1 : IsIso (preHom (eEdge' (SliceClassification.homEdge ε b))
      (eVertex' D (L.app (op ⦋0⦌) z))) := @isIso_preHom _ _ _ _ _ hε1 _
  have hpreE : IsIso (preHom (eEdge' e') (eVertex' D (L.app (op ⦋0⦌) z))) := hpre _ (hL z hz)
  have hnat := SliceClassification.homEdge_naturality ε e'
  have hEdgeRL : e'.map (R ≫ L) = (e'.map R).map L := Edge.ext (by simp [Edge.map_edge])
  have hEdgeId : e'.map (𝟙 D) = e' := Edge.ext (by simp [Edge.map_edge])
  rw [hEdgeRL, hEdgeId] at hnat
  have hpreNat := preHom_comm_of_homMk_comm hnat (L.app (op ⦋0⦌) z)
  have hpreRL : IsIso (preHom (eEdge' ((e'.map R).map L)) (eVertex' D (L.app (op ⦋0⦌) z))) := by
    have hcomp : IsIso (preHom (eEdge' (SliceClassification.homEdge ε b))
        (eVertex' D (L.app (op ⦋0⦌) z)) ≫
        preHom (eEdge' ((e'.map R).map L)) (eVertex' D (L.app (op ⦋0⦌) z))) := by
      rw [hpreNat]
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ hpreE hpreε0
    exact @IsIso.of_isIso_comp_left _ _ _ _ _
      (preHom (eEdge' (SliceClassification.homEdge ε b)) (eVertex' D (L.app (op ⦋0⦌) z)))
      _ hpreε1 hcomp
  have hmap : preHom (eEdge' (e'.map R)) (eVertex' C z) ≫ hMap' L (R.app (op ⦋0⦌) a) z =
      hMap' L (R.app (op ⦋0⦌) b) z ≫
        preHom (eEdge' ((e'.map R).map L)) (eVertex' D (L.app (op ⦋0⦌) z)) :=
    preHom_map L (e'.map R) z
  have hcomp2 : IsIso (preHom (eEdge' (e'.map R)) (eVertex' C z) ≫ hMap' L (R.app (op ⦋0⦌) a) z) := by
    rw [hmap]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ h2 hpreRL
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ (hMap' L (R.app (op ⦋0⦌) a) z) h1 hcomp2

end AdjunctionLocalization

/-! ### Action of geometric morphisms on Postnikov towers and pretowers -/

section GeometricPostnikov

/-- The inverse image of any geometric morphism carries Postnikov towers to Postnikov towers. -/
theorem GeometricMorphism.isPostnikovTower_comp_inverseImage {X Y : SSet.{max (u + 1) v}}
    [X.Quasicategory] [Y.Quasicategory] (f : GeometricMorphism.{u, v} X Y)
    {G : PostnikovTowers.Tower Y} (hG : IsPostnikovTower G) :
    IsPostnikovTower (G ≫ f.inverseImage) := by
  intro n
  rw [← Category.assoc]
  exact isLocalizationMorphism_leftAdjoint f.adjunction
    (fun y hy ↦ f.isTruncatedObject_inverseImage (n : ℤ) y hy)
    (fun x hx ↦ f.isTruncatedObject_pushforward (n : ℤ) x hx)
    (hG n)

/-- If `f^*` is fully faithful and essentially surjective on `n`-truncated objects for every
`n : ℕ`, then for every Postnikov tower `F` in `X`, the restricted pushforward
`pretowerIndexIncl ≫ F ≫ f_*` is a Postnikov pretower in `Y`. -/
theorem GeometricMorphism.isPostnikovPretower_restrict_comp_pushforward {X Y : SSet.{max (u + 1) v}}
    [X.Quasicategory] [Y.Quasicategory] (f : GeometricMorphism.{u, v} X Y)
    (hFF : SimplicialMap.IsFullyFaithful f.inverseImage)
    (hEss : ∀ (n : ℕ) (x : X _⦋0⦌), IsTruncatedObject (n : ℤ) x →
      (mapHomotopyCategory f.inverseImage).essImage (HomotopyCategory.mk x))
    {F : PostnikovTowers.Tower X} (hF : IsPostnikovTower F) :
    PostnikovTowers.IsPostnikovPretower
      (PostnikovTowers.pretowerIndexIncl ≫ F ≫ f.pushforward) := by
  have hPre : PostnikovTowers.IsPostnikovPretower (PostnikovTowers.pretowerIndexIncl ≫ F) :=
    PostnikovTowers.IsPostnikovTower.isPostnikovPretower_restrict hF
  intro n
  rw [← Category.assoc, ← Category.assoc]
  refine isLocalizationMorphism_rightAdjoint_of_isFullyFaithful f.adjunction hFF
    (fun y hy ↦ f.isTruncatedObject_inverseImage (n : ℤ) y hy)
    (fun x hx ↦ f.isTruncatedObject_pushforward (n : ℤ) x hx)
    (hPre n) ?_ ?_
  · have hTruncSrc : IsTruncatedObject ((n + 1 : ℕ) : ℤ)
        ((PostnikovTowers.pretowerSuccEdge n ≫
          PostnikovTowers.pretowerIndexIncl ≫ F).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) := by
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply,
        PostnikovTowers.pretowerSuccEdge, PostnikovTowers.pretowerIndexEdge_zero]
      exact hPre.isTruncatedObject (n + 1)
    exact hEss (n + 1) _ hTruncSrc
  · have hTruncTgt : IsTruncatedObject (n : ℤ)
        ((PostnikovTowers.pretowerSuccEdge n ≫
          PostnikovTowers.pretowerIndexIncl ≫ F).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) := by
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply,
        PostnikovTowers.pretowerSuccEdge, PostnikovTowers.pretowerIndexEdge_one]
      exact hPre.isTruncatedObject n
    exact hEss n _ hTruncTgt

end GeometricPostnikov

/-! ### Main theorems (HTT Remark 6.3.6.8) -/

section Main

private theorem exists_homotopyCategory_mk_eq' {A : SSet.{u}} (x : A.HomotopyCategory) :
    ∃ a : A _⦋0⦌, HomotopyCategory.mk a = x :=
  ⟨_, HomotopyCategory.objEquiv.symm_apply_apply x⟩

private theorem exists_pretowerIndexVertex_eq (k : PostnikovTowers.pretowerIndex.{u} _⦋0⦌) :
    ∃ n : ℕ, k = PostnikovTowers.pretowerIndexVertex.{u} n :=
  ⟨PostnikovTowers.pretowerIndexVertexVal k,
    PostnikovTowers.pretowerIndexVertexVal_eq_iff.1 rfl⟩

/-- **The convergent-Postnikov-tower step of HTT Remark 6.3.6.8.**
Let `f : X → Y` be a geometric morphism of ∞-topoi in `SSet.{u + 1}` such that `f^*` is fully
faithful and essentially surjective on `n`-truncated objects for every `n : ℕ`. If Postnikov
towers are convergent in both `X` and `Y` (as holds under finite homotopy dimension via HTT
Proposition 7.2.1.10), then `f^*` and `f_*` are categorical equivalences. -/
theorem GeometricMorphism.categoricalEquivalences_of_hasConvergentPostnikovTowers_of_essSurj
    {X Y : SSet.{u + 1}} [X.Quasicategory] [Y.Quasicategory]
    (f : GeometricMorphism.{u, u + 1} X Y)
    (hConvX : PostnikovTowers.HasConvergentPostnikovTowers X)
    (hConvY : PostnikovTowers.HasConvergentPostnikovTowers Y)
    (hFF : SimplicialMap.IsFullyFaithful f.inverseImage)
    (hEss : ∀ (n : ℕ) (x : X _⦋0⦌), IsTruncatedObject (n : ℤ) x →
      (mapHomotopyCategory f.inverseImage).essImage (HomotopyCategory.mk x)) :
    categoricalEquivalences f.inverseImage ∧ categoricalEquivalences f.pushforward := by
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation
    f.inverseImage f.pushforward).1 f.adjunction
  obtain ⟨ε, hTri, -⟩ := SliceClassification.exists_counit η hη
  have hES : (mapHomotopyCategory f.inverseImage).EssSurj := by
    refine ⟨fun x₀ ↦ ?_⟩
    obtain ⟨x, rfl⟩ := exists_homotopyCategory_mk_eq' x₀
    -- Step 1: Take a Postnikov tower `F` in `X` with `F(∞) = x` (HTT Lemma 7.2.1.11).
    obtain ⟨F, hF, hFtop⟩ := exists_postnikovTower_of_vertex
      (fun n ↦ f.sourceTopos.isReflectiveSubcategory_truncated (by omega)) x
    -- Step 2: `G₀ = pretowerIndexIncl ≫ F ≫ f_*` is a Postnikov pretower in `Y`.
    let G₀ : PostnikovTowers.Pretower Y := PostnikovTowers.pretowerIndexIncl ≫ F ≫ f.pushforward
    have hG₀ : PostnikovTowers.IsPostnikovPretower G₀ :=
      f.isPostnikovPretower_restrict_comp_pushforward hFF hEss hF
    -- Step 3: Lift `G₀` to a Postnikov tower `G` in `Y` via `HasConvergentPostnikovTowers Y`.
    have hForgetY := (SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hConvY)
    let vG₀ : (PostnikovTowers.postnikovPretowers Y : SSet.{u + 1}) _⦋0⦌ :=
      ⟨PostnikovTowers.pretowerDiagramVertex G₀,
        (mem_fullSubcategory_obj_zero _ _).2 (by
          change PostnikovTowers.IsPostnikovPretower
            (PostnikovTowers.pretowerVertexDiagram (PostnikovTowers.pretowerDiagramVertex G₀))
          rwa [PostnikovTowers.pretowerVertexDiagram_pretowerDiagramVertex])⟩
    obtain ⟨w, ⟨α⟩⟩ := hForgetY.2.mem_essImage (HomotopyCategory.mk vG₀)
    obtain ⟨w, rfl⟩ := exists_homotopyCategory_mk_eq' w
    let G : PostnikovTowers.Tower Y := towerVertexDiagram w.val
    have hG : IsPostnikovTower G := (mem_fullSubcategory_obj_zero _ _).1 w.property
    have hResG_hom : AreHomotopic (PostnikovTowers.pretowerIndexIncl ≫ G) G₀ := by
      have hαCat : HomotopyCategory.mk
          ((PostnikovTowers.towerRestriction Y).app (op ⦋0⦌) w.val) ≅
          HomotopyCategory.mk (PostnikovTowers.pretowerDiagramVertex G₀) :=
        (mapHomotopyCategory (PostnikovTowers.postnikovPretowers Y).ι).mapIso α
      rw [AreHomotopic]
      have h1 : (functorSimplicialSetVertexEquiv PostnikovTowers.pretowerIndex Y).symm
          (PostnikovTowers.pretowerIndexIncl ≫ G) =
          (PostnikovTowers.towerRestriction Y).app (op ⦋0⦌) w.val := by
        apply (functorSimplicialSetVertexEquiv PostnikovTowers.pretowerIndex Y).injective
        rw [Equiv.apply_symm_apply]
        exact (PostnikovTowers.pretowerVertexDiagram_towerRestriction w.val).symm
      have h2 : (functorSimplicialSetVertexEquiv PostnikovTowers.pretowerIndex Y).symm G₀ =
          PostnikovTowers.pretowerDiagramVertex G₀ := rfl
      rw [h1, h2]
      exact ⟨hαCat⟩
    -- Step 4: `G ≫ f^*` is a Postnikov tower in `X`.
    have hGf : IsPostnikovTower (G ≫ f.inverseImage) :=
      f.isPostnikovTower_comp_inverseImage hG
    -- Step 5: `pretowerIndexIncl ≫ G ≫ f^*` is homotopic to `pretowerIndexIncl ≫ F`.
    have hCounitHom : AreHomotopic
        ((PostnikovTowers.pretowerIndexIncl ≫ F) ≫ f.pushforward ≫ f.inverseImage)
        ((PostnikovTowers.pretowerIndexIncl ≫ F) ≫ 𝟙 X) := by
      let Hpre := SliceClassification.homotopyPrecomp (PostnikovTowers.pretowerIndexIncl ≫ F) ε
      refine SliceClassification.areHomotopic_of_homotopy Hpre fun k ↦ ?_
      have hPreF : PostnikovTowers.IsPostnikovPretower (PostnikovTowers.pretowerIndexIncl ≫ F) :=
        PostnikovTowers.IsPostnikovTower.isPostnikovPretower_restrict hF
      obtain ⟨n, rfl⟩ := exists_pretowerIndexVertex_eq k
      rw [SliceClassification.homEdge_homotopyPrecomp]
      exact isIso_counit_of_mem_essImage η hη hFF ε hTri (hEss n _ (hPreF.isTruncatedObject n))
    have hResGf : AreHomotopic
        (PostnikovTowers.pretowerIndexIncl ≫ (G ≫ f.inverseImage))
        (PostnikovTowers.pretowerIndexIncl ≫ F) := by
      have hstep1 : AreHomotopic
          ((PostnikovTowers.pretowerIndexIncl ≫ G) ≫ f.inverseImage)
          (G₀ ≫ f.inverseImage) := hResG_hom.comp_right f.inverseImage
      simpa only [G₀, Category.assoc, Category.comp_id] using hstep1.trans hCounitHom
    -- Step 6: Since `HasConvergentPostnikovTowers X`, `G ≫ f^*` is homotopic to `F`.
    let : (towerCategory X).Quasicategory := quasicategory_ihom _ _
    let : (PostnikovTowers.pretowerCategory X).Quasicategory := quasicategory_ihom _ _
    let : (postnikovTowers X : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
    let : (PostnikovTowers.postnikovPretowers X : SSet.{u + 1}).Quasicategory :=
      fullSubcategory_quasicategory _
    have hForgetXFF : SimplicialMap.IsFullyFaithful (PostnikovTowers.postnikovTowerForget X) :=
      ((SimplicialMap.isGeometricEquivalence_iff _).1
        (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hConvX)).1
    obtain ⟨ffX⟩ := hForgetXFF.ordinary
    obtain ⟨ffPre⟩ := (isFullyFaithful_fullSubcategory_ι
      (PostnikovTowers.postnikovPretowerProperty X)).ordinary
    let vGf : (postnikovTowers X : SSet.{u + 1}) _⦋0⦌ :=
      ⟨towerDiagramVertex (G ≫ f.inverseImage),
        (mem_fullSubcategory_obj_zero _ _).2 (by
          change IsPostnikovTower (towerVertexDiagram (towerDiagramVertex (G ≫ f.inverseImage)))
          rwa [towerVertexDiagram_towerDiagramVertex])⟩
    let vF : (postnikovTowers X : SSet.{u + 1}) _⦋0⦌ :=
      ⟨towerDiagramVertex F,
        (mem_fullSubcategory_obj_zero _ _).2 (by
          change IsPostnikovTower (towerVertexDiagram (towerDiagramVertex F))
          rwa [towerVertexDiagram_towerDiagramVertex])⟩
    obtain ⟨β⟩ := hResGf
    have hβ_pre :
        HomotopyCategory.mk ((PostnikovTowers.postnikovTowerForget X).app (op ⦋0⦌) vGf) ≅
        HomotopyCategory.mk ((PostnikovTowers.postnikovTowerForget X).app (op ⦋0⦌) vF) := by
      refine ffPre.preimageIso ?_
      change HomotopyCategory.mk
          ((PostnikovTowers.towerRestriction X).app (op ⦋0⦌)
            (towerDiagramVertex (G ≫ f.inverseImage))) ≅
          HomotopyCategory.mk
          ((PostnikovTowers.towerRestriction X).app (op ⦋0⦌)
            (towerDiagramVertex F))
      have heq1 : (PostnikovTowers.towerRestriction X).app (op ⦋0⦌)
          (towerDiagramVertex (G ≫ f.inverseImage)) =
          (functorSimplicialSetVertexEquiv PostnikovTowers.pretowerIndex X).symm
            (PostnikovTowers.pretowerIndexIncl ≫ G ≫ f.inverseImage) := by
        apply (functorSimplicialSetVertexEquiv PostnikovTowers.pretowerIndex X).injective
        rw [Equiv.apply_symm_apply]
        change PostnikovTowers.pretowerVertexDiagram
            ((PostnikovTowers.towerRestriction X).app (op ⦋0⦌)
              (towerDiagramVertex (G ≫ f.inverseImage))) = _
        rw [PostnikovTowers.pretowerVertexDiagram_towerRestriction,
          towerVertexDiagram_towerDiagramVertex]
      have heq2 : (PostnikovTowers.towerRestriction X).app (op ⦋0⦌)
          (towerDiagramVertex F) =
          (functorSimplicialSetVertexEquiv PostnikovTowers.pretowerIndex X).symm
            (PostnikovTowers.pretowerIndexIncl ≫ F) := by
        apply (functorSimplicialSetVertexEquiv PostnikovTowers.pretowerIndex X).injective
        rw [Equiv.apply_symm_apply]
        change PostnikovTowers.pretowerVertexDiagram
            ((PostnikovTowers.towerRestriction X).app (op ⦋0⦌)
              (towerDiagramVertex F)) = _
        rw [PostnikovTowers.pretowerVertexDiagram_towerRestriction,
          towerVertexDiagram_towerDiagramVertex]
      rw [heq1, heq2]
      exact β
    have hβ_pre' :
        (mapHomotopyCategory (PostnikovTowers.postnikovTowerForget X)).obj
          (HomotopyCategory.mk vGf) ≅
        (mapHomotopyCategory (PostnikovTowers.postnikovTowerForget X)).obj
          (HomotopyCategory.mk vF) := by
      rw [mapHomotopyCategory_obj_mk, mapHomotopyCategory_obj_mk]
      exact hβ_pre
    let hTowerIso := (mapHomotopyCategory (postnikovTowers X).ι).mapIso (ffX.preimageIso hβ_pre')
    rw [mapHomotopyCategory_obj_mk, mapHomotopyCategory_obj_mk] at hTowerIso
    change HomotopyCategory.mk (towerDiagramVertex (G ≫ f.inverseImage)) ≅
      HomotopyCategory.mk (towerDiagramVertex F) at hTowerIso
    -- Step 7: Evaluate at `∞` to get `f^*(G(∞)) ≅ F(∞) = x`.
    let hEval := (mapHomotopyCategory (towerEvalTop X)).mapIso hTowerIso
    rw [mapHomotopyCategory_obj_mk, mapHomotopyCategory_obj_mk] at hEval
    have hsrc_eq : (towerEvalTop X).app (op ⦋0⦌) (towerDiagramVertex (G ≫ f.inverseImage)) =
        f.inverseImage.app (op ⦋0⦌) (G.app (op ⦋0⦌) postnikovTopVertex.{u + 1}) := by
      rw [towerEvalTop_app_zero, towerVertexDiagram_towerDiagramVertex]
      rfl
    have htgt_eq : (towerEvalTop X).app (op ⦋0⦌) (towerDiagramVertex F) = x := by
      rw [towerEvalTop_app_zero, towerVertexDiagram_towerDiagramVertex]
      exact hFtop
    rw [hsrc_eq, htgt_eq] at hEval
    exact ⟨HomotopyCategory.mk (G.app (op ⦋0⦌) postnikovTopVertex.{u + 1}), ⟨hEval⟩⟩
  have hInvEq : categoricalEquivalences f.inverseImage :=
    categoricalEquivalences_of_isFullyFaithful hFF hES
  obtain ⟨s, hs₁, hs₂⟩ := (categoricalEquivalences_iff_exists_inverse f.inverseImage).1 hInvEq
  have hunit : AreHomotopic (f.inverseImage ≫ f.pushforward) (𝟙 Y) :=
    f.adjunction.areHomotopic_id_of_isFullyFaithful hFF
  have hs₂' : AreHomotopic (s ≫ f.inverseImage) (𝟙 X) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hs₂
  have hps : AreHomotopic f.pushforward s := by
    have a₁ := hs₂'.comp_right f.pushforward
    have a₂ := hunit.comp_left s
    rw [Category.id_comp] at a₁
    rw [Category.comp_id, ← Category.assoc] at a₂
    exact a₁.symm.trans a₂
  have hPushInv : AreHomotopic (f.pushforward ≫ f.inverseImage) (𝟙 X) :=
    (hps.comp_right f.inverseImage).trans hs₂'
  exact ⟨hInvEq, (categoricalEquivalences_iff_exists_inverse f.pushforward).2
    ⟨f.inverseImage, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hPushInv,
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hunit⟩⟩

/-- **HTT Remark 6.3.6.8, conditional form**: relative to HTT Proposition 6.3.6.6
(`TruncatedEssentialSurjectivity`).
Let `f : X → Y` be a geometric morphism of ∞-topoi in `SSet.{u + 1}` such that `f^*` is fully
faithful and essentially surjective on `1`-truncated objects, and suppose Postnikov towers are
convergent in both `X` and `Y`. Then `f^*` and `f_*` are categorical equivalences. -/
theorem GeometricMorphism.categoricalEquivalences_of_hasConvergentPostnikovTowers
    {X Y : SSet.{u + 1}} [X.Quasicategory] [Y.Quasicategory]
    (h6366 : TruncatedEssentialSurjectivity.{u, u + 1})
    (f : GeometricMorphism.{u, u + 1} X Y)
    (hConvX : PostnikovTowers.HasConvergentPostnikovTowers X)
    (hConvY : PostnikovTowers.HasConvergentPostnikovTowers Y)
    (hFF : SimplicialMap.IsFullyFaithful f.inverseImage)
    (hEss : ∀ x : X _⦋0⦌, IsTruncatedObject 1 x →
      (mapHomotopyCategory f.inverseImage).essImage (HomotopyCategory.mk x)) :
    categoricalEquivalences f.inverseImage ∧ categoricalEquivalences f.pushforward :=
  f.categoricalEquivalences_of_hasConvergentPostnikovTowers_of_essSurj hConvX hConvY hFF
    fun n x hx ↦ h6366 f hFF hEss (n : ℤ) x hx

/-- **HTT Remark 6.3.6.8, conditional form**: relative to the gerbe-delooping boundary
`HasGerbeDelooping X` of the Book's proof of Proposition 6.3.6.6.
Let `f : X → Y` be a geometric morphism of ∞-topoi in `SSet.{u + 1}` such that `f^*` is fully
faithful and essentially surjective on `1`-truncated objects, and suppose `X` satisfies
`HasGerbeDelooping` and Postnikov towers are convergent in both `X` and `Y`. Then `f^*` and `f_*`
are categorical equivalences. -/
theorem GeometricMorphism.categoricalEquivalences_of_hasConvergentPostnikovTowers_of_hasGerbeDelooping
    {X Y : SSet.{u + 1}} [X.Quasicategory] [Y.Quasicategory]
    (f : GeometricMorphism.{u, u + 1} X Y)
    (hConvX : PostnikovTowers.HasConvergentPostnikovTowers X)
    (hConvY : PostnikovTowers.HasConvergentPostnikovTowers Y)
    (hFF : SimplicialMap.IsFullyFaithful f.inverseImage)
    (hEss : ∀ x : X _⦋0⦌, IsTruncatedObject 1 x →
      (mapHomotopyCategory f.inverseImage).essImage (HomotopyCategory.mk x))
    (hDeloop : HasGerbeDelooping X) :
    categoricalEquivalences f.inverseImage ∧ categoricalEquivalences f.pushforward :=
  f.categoricalEquivalences_of_hasConvergentPostnikovTowers_of_essSurj hConvX hConvY hFF
    fun n x hx ↦ f.essSurj_truncated_of_hasGerbeDelooping hFF hEss hDeloop (n : ℤ) x hx

end Main

end

end HigherToposTheory
