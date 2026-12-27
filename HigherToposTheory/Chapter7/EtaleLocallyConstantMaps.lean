module

public import HigherToposTheory.Chapter5.CompactSpacesFiniteRetracts
public import HigherToposTheory.Chapter6.EffectiveEpimorphismBaseChange
public import HigherToposTheory.Chapter6.ElementaryToposCartesianClosed
public import HigherToposTheory.Chapter6.FinalInfinityTopos
public import HigherToposTheory.Chapter6.SliceGeometricMorphism
public import HigherToposTheory.Chapter6.UniversalColimits
public import HigherToposTheory.Chapter7.FilteredDiagonalBaseChange
public import HigherToposTheory.Chapter7.LeftAdjointableSquares
public import HigherToposTheory.Chapter7.SpacesEffectiveEpimorphisms
public import HigherToposTheory.Chapter7.ToposSpaceTensoring

import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter1.OppositeEdgeHomotopies
import HigherToposTheory.Chapter3.OppositeFunctorSimplicialSets
import HigherToposTheory.Chapter4.CoproductColimits
import HigherToposTheory.Chapter4.OppositeLimitDiagrams
import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.LeftExactLimits
import HigherToposTheory.Chapter5.SiftedColimitProducts
import HigherToposTheory.Chapter6.CanonicalTopologies
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactColimitClosure
import HigherToposTheory.Chapter6.ConnectiveMorphisms
import HigherToposTheory.Chapter6.EffectiveEpimorphismPullbacks
import HigherToposTheory.Chapter6.FilteredToposCartesianSections.ToposExactness
import HigherToposTheory.Chapter6.InfinitySubobjects
import HigherToposTheory.Chapter6.SliceConnectivity
import HigherToposTheory.Chapter6.SliceProducts
import HigherToposTheory.Chapter6.SliceProjectionAdjoint
import HigherToposTheory.Chapter6.SlicePullbackSquares
import HigherToposTheory.Chapter7.TensoringCorepresentedAdjunction
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Product and exponential comparisons for constant sheaves

For the constant-sheaf inverse image of an ∞-topos, we construct the natural product comparison
and its exponential mate on homotopy categories. The product comparison commutes with both
chosen projections. The exponential mate at a retract is invertible whenever it is invertible
at the ambient space. These comparisons are used in the compact-source case of
[Martini–Wolf, Corollary B.3](https://arxiv.org/html/2209.05103).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory
  MorphismProperty Opposite SSet
open HigherToposTheory.ToposSpaceTensoring
open HigherToposTheory.FilteredDiagonalBaseChange
open HigherToposTheory.ElementaryToposCartesianClosed
open LeanFormalizations.Quasicategories (IsFinal IsInitial arrowEndpoint
  exists_edge_of_homotopyCategory_hom quasicategory_op)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory

namespace EtaleLocallyConstantMaps

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Categorical mates and homotopy-category natural isomorphisms -/

section OrdinaryMates

variable {𝒞 𝒟 ℰ ℱ : Type*} [Category 𝒞] [Category 𝒟] [Category ℰ] [Category ℱ]

private theorem map_homEquiv_comp_counit {P : 𝒞 ⥤ 𝒟} {E : 𝒟 ⥤ 𝒞} (adj : P ⊣ E)
    {X : 𝒞} {Y : 𝒟} (f : P.obj X ⟶ Y) :
    P.map (adj.homEquiv X Y f) ≫ adj.counit.app Y = f := by
  have h := (adj.homEquiv X Y).symm_apply_apply f
  rwa [adj.homEquiv_counit] at h

/-- The right-adjoint mate `E₁ ⋙ F' ⟶ F ⋙ E₂` associated to a natural transformation
`α : F' ⋙ P₂ ⟶ P₁ ⋙ F` and adjunctions `adj₁ : P₁ ⊣ E₁`, `adj₂ : P₂ ⊣ E₂`.
Explicitly, at `M : 𝒟`, it is the `adj₂`-transpose of `α.app (E₁.obj M) ≫ F.map (adj₁.counit.app M)`. -/
def rightMate {P₁ : 𝒞 ⥤ 𝒟} {E₁ : 𝒟 ⥤ 𝒞} {P₂ : ℰ ⥤ ℱ} {E₂ : ℱ ⥤ ℰ}
    {F : 𝒟 ⥤ ℱ} {F' : 𝒞 ⥤ ℰ}
    (adj₁ : P₁ ⊣ E₁) (adj₂ : P₂ ⊣ E₂) (α : F' ⋙ P₂ ⟶ P₁ ⋙ F) :
    E₁ ⋙ F' ⟶ F ⋙ E₂ where
  app M := adj₂.homEquiv (F'.obj (E₁.obj M)) (F.obj M)
    (α.app (E₁.obj M) ≫ F.map (adj₁.counit.app M))
  naturality M N f := by
    apply (adj₂.homEquiv _ _).symm.injective
    dsimp only [Functor.comp_obj, Functor.comp_map]
    rw [adj₂.homEquiv_counit, adj₂.homEquiv_counit,
      P₂.map_comp, P₂.map_comp, Category.assoc, Category.assoc]
    have hL : P₂.map (adj₂.homEquiv (F'.obj (E₁.obj N)) (F.obj N)
        (α.app (E₁.obj N) ≫ F.map (adj₁.counit.app N))) ≫ adj₂.counit.app (F.obj N) =
        α.app (E₁.obj N) ≫ F.map (adj₁.counit.app N) :=
      map_homEquiv_comp_counit adj₂ (α.app (E₁.obj N) ≫ F.map (adj₁.counit.app N))
    have hR : P₂.map (adj₂.homEquiv (F'.obj (E₁.obj M)) (F.obj M)
        (α.app (E₁.obj M) ≫ F.map (adj₁.counit.app M))) ≫ adj₂.counit.app (F.obj M) =
        α.app (E₁.obj M) ≫ F.map (adj₁.counit.app M) :=
      map_homEquiv_comp_counit adj₂ (α.app (E₁.obj M) ≫ F.map (adj₁.counit.app M))
    have hnat₁ : P₂.map (F'.map (E₁.map f)) ≫ α.app (E₁.obj N) =
        α.app (E₁.obj M) ≫ F.map (P₁.map (E₁.map f)) :=
      α.naturality (E₁.map f)
    have hnat₂ : P₂.map (E₂.map (F.map f)) ≫ adj₂.counit.app (F.obj N) =
        adj₂.counit.app (F.obj M) ≫ F.map f :=
      adj₂.counit.naturality (F.map f)
    have hnatC₁ : P₁.map (E₁.map f) ≫ adj₁.counit.app N = adj₁.counit.app M ≫ f :=
      adj₁.counit.naturality f
    calc
      P₂.map (F'.map (E₁.map f)) ≫
          P₂.map ((adj₂.homEquiv (F'.obj (E₁.obj N)) (F.obj N))
            (α.app (E₁.obj N) ≫ F.map (adj₁.counit.app N))) ≫
          adj₂.counit.app (F.obj N)
        = P₂.map (F'.map (E₁.map f)) ≫ α.app (E₁.obj N) ≫ F.map (adj₁.counit.app N) := by
          rw [hL]
      _ = α.app (E₁.obj M) ≫ F.map (P₁.map (E₁.map f) ≫ adj₁.counit.app N) := by
          rw [← Category.assoc, hnat₁, Category.assoc, ← F.map_comp]
      _ = (α.app (E₁.obj M) ≫ F.map (adj₁.counit.app M)) ≫ F.map f := by
          rw [hnatC₁, F.map_comp, Category.assoc]
      _ = P₂.map ((adj₂.homEquiv (F'.obj (E₁.obj M)) (F.obj M))
            (α.app (E₁.obj M) ≫ F.map (adj₁.counit.app M))) ≫
          adj₂.counit.app (F.obj M) ≫ F.map f := by
          rw [← Category.assoc, hR]
      _ = P₂.map ((adj₂.homEquiv (F'.obj (E₁.obj M)) (F.obj M))
            (α.app (E₁.obj M) ≫ F.map (adj₁.counit.app M))) ≫
          P₂.map (E₂.map (F.map f)) ≫ adj₂.counit.app (F.obj N) := by
          rw [hnat₂]

theorem adj_homEquiv_symm_rightMate {P₁ : 𝒞 ⥤ 𝒟} {E₁ : 𝒟 ⥤ 𝒞} {P₂ : ℰ ⥤ ℱ} {E₂ : ℱ ⥤ ℰ}
    {F : 𝒟 ⥤ ℱ} {F' : 𝒞 ⥤ ℰ}
    (adj₁ : P₁ ⊣ E₁) (adj₂ : P₂ ⊣ E₂) (α : F' ⋙ P₂ ⟶ P₁ ⋙ F) (M : 𝒟) :
    (adj₂.homEquiv (F'.obj (E₁.obj M)) (F.obj M)).symm ((rightMate adj₁ adj₂ α).app M) =
      α.app (E₁.obj M) ≫ F.map (adj₁.counit.app M) :=
  Equiv.symm_apply_apply _ _

theorem map_rightMate_comp_counit {P₁ : 𝒞 ⥤ 𝒟} {E₁ : 𝒟 ⥤ 𝒞} {P₂ : ℰ ⥤ ℱ} {E₂ : ℱ ⥤ ℰ}
    {F : 𝒟 ⥤ ℱ} {F' : 𝒞 ⥤ ℰ}
    (adj₁ : P₁ ⊣ E₁) (adj₂ : P₂ ⊣ E₂) (α : F' ⋙ P₂ ⟶ P₁ ⋙ F) (M : 𝒟) :
    P₂.map ((rightMate adj₁ adj₂ α).app M) ≫ adj₂.counit.app (F.obj M) =
      α.app (E₁.obj M) ≫ F.map (adj₁.counit.app M) :=
  map_homEquiv_comp_counit adj₂ _

/-- Vertical pasting of right mates along a composition of adjunctions. -/
private theorem rightMate_comp {𝒢 ℋ : Type*} [Category 𝒢] [Category ℋ]
    {P₁ : 𝒞 ⥤ 𝒟} {E₁ : 𝒟 ⥤ 𝒞} {P₁' : 𝒟 ⥤ 𝒢} {E₁' : 𝒢 ⥤ 𝒟}
    {P₂ : ℰ ⥤ ℱ} {E₂ : ℱ ⥤ ℰ} {P₂' : ℱ ⥤ ℋ} {E₂' : ℋ ⥤ ℱ}
    {F_C : 𝒞 ⥤ ℰ} {F_D : 𝒟 ⥤ ℱ} {F_G : 𝒢 ⥤ ℋ}
    (adj₁ : P₁ ⊣ E₁) (adj₁' : P₁' ⊣ E₁')
    (adj₂ : P₂ ⊣ E₂) (adj₂' : P₂' ⊣ E₂')
    (α : F_C ⋙ P₂ ⟶ P₁ ⋙ F_D) (β : F_D ⋙ P₂' ⟶ P₁' ⋙ F_G) :
    rightMate (adj₁.comp adj₁') (adj₂.comp adj₂')
      ((Functor.associator _ _ _).inv ≫ Functor.whiskerRight α P₂' ≫
        (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft P₁ β ≫
        (Functor.associator _ _ _).inv) =
      (Functor.associator _ _ _).hom ≫
        Functor.whiskerLeft E₁' (rightMate adj₁ adj₂ α) ≫
        (Functor.associator _ _ _).inv ≫
        Functor.whiskerRight (rightMate adj₁' adj₂' β) E₂ ≫
        (Functor.associator _ _ _).hom := by
  ext M
  apply ((adj₂.comp adj₂').homEquiv (F_C.obj ((E₁' ⋙ E₁).obj M)) (F_G.obj M)).symm.injective
  have hL := adj_homEquiv_symm_rightMate (adj₁.comp adj₁') (adj₂.comp adj₂')
    ((Functor.associator _ _ _).inv ≫ Functor.whiskerRight α P₂' ≫
      (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft P₁ β ≫
      (Functor.associator _ _ _).inv) M
  rw [hL, (adj₂.comp adj₂').homEquiv_counit]
  dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Functor.comp_obj, Functor.comp_map]
  simp only [Category.id_comp, Category.comp_id, P₂.map_comp, P₂'.map_comp, Category.assoc]
  rw [Adjunction.comp_counit_app, Adjunction.comp_counit_app]
  have h1 : P₂.map (E₂.map ((rightMate adj₁' adj₂' β).app M)) ≫
      adj₂.counit.app (E₂'.obj (F_G.obj M)) =
      adj₂.counit.app (F_D.obj (E₁'.obj M)) ≫ (rightMate adj₁' adj₂' β).app M :=
    adj₂.counit.naturality ((rightMate adj₁' adj₂' β).app M)
  have h2 := map_rightMate_comp_counit adj₁ adj₂ α (E₁'.obj M)
  have h3 := map_rightMate_comp_counit adj₁' adj₂' β M
  have hnat : P₂'.map (F_D.map (adj₁.counit.app (E₁'.obj M))) ≫ β.app (E₁'.obj M) =
      β.app (P₁.obj (E₁.obj (E₁'.obj M))) ≫ F_G.map (P₁'.map (adj₁.counit.app (E₁'.obj M))) :=
    β.naturality (adj₁.counit.app (E₁'.obj M))
  symm
  dsimp only [Functor.comp_obj, Functor.id_obj]
  calc
    P₂'.map (P₂.map ((rightMate adj₁ adj₂ α).app (E₁'.obj M))) ≫
        P₂'.map (P₂.map (E₂.map ((rightMate adj₁' adj₂' β).app M))) ≫
        P₂'.map (adj₂.counit.app (E₂'.obj (F_G.obj M))) ≫ adj₂'.counit.app (F_G.obj M)
      = P₂'.map (P₂.map ((rightMate adj₁ adj₂ α).app (E₁'.obj M))) ≫
          P₂'.map (P₂.map (E₂.map ((rightMate adj₁' adj₂' β).app M)) ≫
            adj₂.counit.app (E₂'.obj (F_G.obj M))) ≫
          adj₂'.counit.app (F_G.obj M) := by
        rw [P₂'.map_comp, Category.assoc]
    _ = P₂'.map (P₂.map ((rightMate adj₁ adj₂ α).app (E₁'.obj M)) ≫
          adj₂.counit.app (F_D.obj (E₁'.obj M))) ≫
          P₂'.map ((rightMate adj₁' adj₂' β).app M) ≫ adj₂'.counit.app (F_G.obj M) := by
        rw [h1, P₂'.map_comp, P₂'.map_comp, Category.assoc, Category.assoc]
    _ = P₂'.map (α.app (E₁.obj (E₁'.obj M))) ≫
          (P₂'.map (F_D.map (adj₁.counit.app (E₁'.obj M))) ≫ β.app (E₁'.obj M)) ≫
          F_G.map (adj₁'.counit.app M) := by
        rw [h2, h3, P₂'.map_comp, Category.assoc, Category.assoc]
    _ = P₂'.map (α.app (E₁.obj (E₁'.obj M))) ≫
          β.app (P₁.obj (E₁.obj (E₁'.obj M))) ≫
          F_G.map (P₁'.map (adj₁.counit.app (E₁'.obj M))) ≫ F_G.map (adj₁'.counit.app M) := by
        rw [hnat, Category.assoc]
    _ = P₂'.map (α.app (E₁.obj (E₁'.obj M))) ≫
          β.app (P₁.obj (E₁.obj (E₁'.obj M))) ≫
          F_G.map (P₁'.map (adj₁.counit.app (E₁'.obj M)) ≫ adj₁'.counit.app M) := by
        rw [F_G.map_comp]

/-- `rightMate adj₁ adj₂` is the left inverse of `pushPullTransform adj₂ adj₁`. -/
private theorem rightMate_pushPullTransform {P₁ : 𝒞 ⥤ 𝒟} {E₁ : 𝒟 ⥤ 𝒞} {P₂ : ℰ ⥤ ℱ} {E₂ : ℱ ⥤ ℰ}
    {F : 𝒟 ⥤ ℱ} {F' : 𝒞 ⥤ ℰ}
    (adj₁ : P₁ ⊣ E₁) (adj₂ : P₂ ⊣ E₂) (η : E₁ ⋙ F' ⟶ F ⋙ E₂) :
    rightMate adj₁ adj₂ (pushPullTransform adj₂ adj₁ η) = η := by
  ext M
  apply (adj₂.homEquiv (F'.obj (E₁.obj M)) (F.obj M)).symm.injective
  rw [adj_homEquiv_symm_rightMate, pushPullTransform_app, adj₂.homEquiv_counit]
  dsimp only [Functor.comp_obj, Functor.comp_map]
  simp only [Category.assoc]
  have hnatC : adj₂.counit.app (F.obj (P₁.obj (E₁.obj M))) ≫ F.map (adj₁.counit.app M) =
      P₂.map (E₂.map (F.map (adj₁.counit.app M))) ≫ adj₂.counit.app (F.obj M) :=
    (adj₂.counit.naturality (F.map (adj₁.counit.app M))).symm
  have hnatEta : η.app (P₁.obj (E₁.obj M)) ≫ E₂.map (F.map (adj₁.counit.app M)) =
      F'.map (E₁.map (adj₁.counit.app M)) ≫ η.app M :=
    (η.naturality (adj₁.counit.app M)).symm
  calc
    P₂.map (F'.map (adj₁.unit.app (E₁.obj M))) ≫
        P₂.map (η.app (P₁.obj (E₁.obj M))) ≫
        adj₂.counit.app (F.obj (P₁.obj (E₁.obj M))) ≫ F.map (adj₁.counit.app M)
      = P₂.map (F'.map (adj₁.unit.app (E₁.obj M))) ≫
          P₂.map (η.app (P₁.obj (E₁.obj M)) ≫ E₂.map (F.map (adj₁.counit.app M))) ≫
          adj₂.counit.app (F.obj M) := by
        rw [hnatC, P₂.map_comp, Category.assoc]
    _ = P₂.map (F'.map (adj₁.unit.app (E₁.obj M) ≫ E₁.map (adj₁.counit.app M))) ≫
          P₂.map (η.app M) ≫ adj₂.counit.app (F.obj M) := by
        rw [hnatEta, P₂.map_comp, Category.assoc, F'.map_comp, P₂.map_comp, Category.assoc]
    _ = P₂.map (η.app M) ≫ adj₂.counit.app (F.obj M) := by
        have htri : adj₁.unit.app (E₁.obj M) ≫ E₁.map (adj₁.counit.app M) = 𝟙 (E₁.obj M) :=
          adj₁.right_triangle_components M
        rw [htri]
        dsimp only [Functor.id_obj]
        rw [F'.map_id, P₂.map_id, Category.id_comp]

/-- `rightMate` is invariant under replacing the left/right adjoints by naturally isomorphic
functors. -/
private theorem rightMate_conjugate {P₁ P₁' : 𝒞 ⥤ 𝒟} {E₁ E₁' : 𝒟 ⥤ 𝒞}
    {P₂ P₂' : ℰ ⥤ ℱ} {E₂ E₂' : ℱ ⥤ ℰ} {F : 𝒟 ⥤ ℱ} {F' : 𝒞 ⥤ ℰ}
    (adj₁ : P₁ ⊣ E₁) (adj₁' : P₁' ⊣ E₁') (adj₂ : P₂ ⊣ E₂) (adj₂' : P₂' ⊣ E₂')
    (e₁ : P₁' ≅ P₁) (e₂ : P₂' ≅ P₂) (α : F' ⋙ P₂ ⟶ P₁ ⋙ F) :
    rightMate adj₁' adj₂'
        (Functor.whiskerLeft F' e₂.hom ≫ α ≫ Functor.whiskerRight e₁.inv F) =
      Functor.whiskerRight (adj₁.rightAdjointUniq (adj₁'.ofNatIsoLeft e₁)).inv F' ≫
        rightMate adj₁ adj₂ α ≫
        Functor.whiskerLeft F (adj₂.rightAdjointUniq (adj₂'.ofNatIsoLeft e₂)).hom := by
  ext M
  let i₁ : E₁ ≅ E₁' := adj₁.rightAdjointUniq (adj₁'.ofNatIsoLeft e₁)
  let i₂ : E₂ ≅ E₂' := adj₂.rightAdjointUniq (adj₂'.ofNatIsoLeft e₂)
  apply (adj₂'.homEquiv (F'.obj (E₁'.obj M)) (F.obj M)).symm.injective
  rw [adj_homEquiv_symm_rightMate]
  dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.comp_obj, Functor.comp_map]
  rw [adj₂'.homEquiv_counit, P₂'.map_comp, P₂'.map_comp, Category.assoc, Category.assoc]
  have hi₂_counit : P₂'.map (i₂.hom.app (F.obj M)) ≫ adj₂'.counit.app (F.obj M) =
      e₂.hom.app (E₂.obj (F.obj M)) ≫ adj₂.counit.app (F.obj M) := by
    have h : P₂.map (i₂.hom.app (F.obj M)) ≫ e₂.inv.app (E₂'.obj (F.obj M)) ≫
        adj₂'.counit.app (F.obj M) = adj₂.counit.app (F.obj M) := by
      have h0 := adj₂.rightAdjointUniq_hom_app_counit (adj₂'.ofNatIsoLeft e₂) (F.obj M)
      dsimp only [Adjunction.ofNatIsoLeft, Adjunction.equivHomsetLeftOfNatIso,
        Functor.comp_obj] at h0
      exact h0
    have hnat : e₂.hom.app (E₂.obj (F.obj M)) ≫ P₂.map (i₂.hom.app (F.obj M)) =
        P₂'.map (i₂.hom.app (F.obj M)) ≫ e₂.hom.app (E₂'.obj (F.obj M)) :=
      (e₂.hom.naturality (i₂.hom.app (F.obj M))).symm
    calc
      P₂'.map (i₂.hom.app (F.obj M)) ≫ adj₂'.counit.app (F.obj M)
        = (P₂'.map (i₂.hom.app (F.obj M)) ≫ e₂.hom.app (E₂'.obj (F.obj M))) ≫
            e₂.inv.app (E₂'.obj (F.obj M)) ≫ adj₂'.counit.app (F.obj M) := by
          rw [Category.assoc, Iso.hom_inv_id_app_assoc]
      _ = e₂.hom.app (E₂.obj (F.obj M)) ≫ P₂.map (i₂.hom.app (F.obj M)) ≫
            e₂.inv.app (E₂'.obj (F.obj M)) ≫ adj₂'.counit.app (F.obj M) := by
          rw [← hnat, Category.assoc]
      _ = e₂.hom.app (E₂.obj (F.obj M)) ≫ adj₂.counit.app (F.obj M) := by
          rw [h]
  have h₂_nat : P₂'.map ((rightMate adj₁ adj₂ α).app M) ≫ e₂.hom.app (E₂.obj (F.obj M)) =
      e₂.hom.app (F'.obj (E₁.obj M)) ≫ P₂.map ((rightMate adj₁ adj₂ α).app M) :=
    e₂.hom.naturality ((rightMate adj₁ adj₂ α).app M)
  have h₁_counit : e₁.inv.app (E₁'.obj M) ≫ adj₁'.counit.app M =
      P₁.map (i₁.inv.app M) ≫ adj₁.counit.app M := by
    have h0 := (adj₁'.ofNatIsoLeft e₁).rightAdjointUniq_hom_app_counit adj₁ M
    dsimp only [Adjunction.ofNatIsoLeft, Adjunction.equivHomsetLeftOfNatIso] at h0
    exact h0.symm
  have hR_eval := map_rightMate_comp_counit adj₁ adj₂ α M
  have h₂_nat' : P₂'.map (F'.map (i₁.inv.app M)) ≫ e₂.hom.app (F'.obj (E₁.obj M)) =
      e₂.hom.app (F'.obj (E₁'.obj M)) ≫ P₂.map (F'.map (i₁.inv.app M)) :=
    e₂.hom.naturality (F'.map (i₁.inv.app M))
  have hα_nat : P₂.map (F'.map (i₁.inv.app M)) ≫ α.app (E₁.obj M) =
      α.app (E₁'.obj M) ≫ F.map (P₁.map (i₁.inv.app M)) :=
    α.naturality (i₁.inv.app M)
  simp only [Category.assoc]
  calc
    e₂.hom.app (F'.obj (E₁'.obj M)) ≫ α.app (E₁'.obj M) ≫ F.map (e₁.inv.app (E₁'.obj M)) ≫
        F.map (adj₁'.counit.app M)
      = e₂.hom.app (F'.obj (E₁'.obj M)) ≫ α.app (E₁'.obj M) ≫
          F.map (e₁.inv.app (E₁'.obj M) ≫ adj₁'.counit.app M) := by
        rw [F.map_comp]
    _ = e₂.hom.app (F'.obj (E₁'.obj M)) ≫ α.app (E₁'.obj M) ≫
          F.map (P₁.map (i₁.inv.app M)) ≫ F.map (adj₁.counit.app M) := by
        rw [h₁_counit, F.map_comp]
    _ = e₂.hom.app (F'.obj (E₁'.obj M)) ≫ (P₂.map (F'.map (i₁.inv.app M)) ≫ α.app (E₁.obj M)) ≫
          F.map (adj₁.counit.app M) := by
        rw [← Category.assoc (α.app (E₁'.obj M)), ← hα_nat, Category.assoc]
    _ = (e₂.hom.app (F'.obj (E₁'.obj M)) ≫ P₂.map (F'.map (i₁.inv.app M))) ≫
          α.app (E₁.obj M) ≫ F.map (adj₁.counit.app M) := by
        simp only [Category.assoc]
    _ = P₂'.map (F'.map (i₁.inv.app M)) ≫ e₂.hom.app (F'.obj (E₁.obj M)) ≫
          P₂.map ((rightMate adj₁ adj₂ α).app M) ≫ adj₂.counit.app (F.obj M) := by
        rw [← h₂_nat', ← hR_eval, Category.assoc]
    _ = P₂'.map (F'.map (i₁.inv.app M)) ≫ P₂'.map ((rightMate adj₁ adj₂ α).app M) ≫
          e₂.hom.app (E₂.obj (F.obj M)) ≫ adj₂.counit.app (F.obj M) := by
        rw [← Category.assoc (e₂.hom.app (F'.obj (E₁.obj M))), ← h₂_nat, Category.assoc]
    _ = P₂'.map (F'.map (i₁.inv.app M)) ≫ P₂'.map ((rightMate adj₁ adj₂ α).app M) ≫
          P₂'.map (i₂.hom.app (F.obj M)) ≫ adj₂'.counit.app (F.obj M) := by
        rw [hi₂_counit]

/-- Naturality of `rightMate` along a morphism of left adjoints. -/
private theorem rightMate_natural_along_leftAdjoint
    {P₁ P₁' : 𝒞 ⥤ 𝒟} {E₁ E₁' : 𝒟 ⥤ 𝒞} {P₂ P₂' : ℰ ⥤ ℱ} {E₂ E₂' : ℱ ⥤ ℰ}
    {F : 𝒟 ⥤ ℱ} {F' : 𝒞 ⥤ ℰ}
    (adj₁ : P₁ ⊣ E₁) (adj₁' : P₁' ⊣ E₁') (adj₂ : P₂ ⊣ E₂) (adj₂' : P₂' ⊣ E₂')
    (τ₁ : P₁ ⟶ P₁') (τ₂ : P₂ ⟶ P₂')
    (α : F' ⋙ P₂ ⟶ P₁ ⋙ F) (α' : F' ⋙ P₂' ⟶ P₁' ⋙ F)
    (hcomm : Functor.whiskerLeft F' τ₂ ≫ α' = α ≫ Functor.whiskerRight τ₁ F) :
    Functor.whiskerRight (conjugateEquiv adj₁' adj₁ τ₁) F' ≫ rightMate adj₁ adj₂ α =
      rightMate adj₁' adj₂' α' ≫ Functor.whiskerLeft F (conjugateEquiv adj₂' adj₂ τ₂) := by
  ext M
  apply (adj₂.homEquiv (F'.obj (E₁'.obj M)) (F.obj M)).symm.injective
  dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.comp_obj, Functor.comp_map]
  rw [adj₂.homEquiv_counit, adj₂.homEquiv_counit, P₂.map_comp, P₂.map_comp,
    Category.assoc, Category.assoc]
  have h1 := map_rightMate_comp_counit adj₁ adj₂ α M
  have h2 : P₂.map ((conjugateEquiv adj₂' adj₂ τ₂).app (F.obj M)) ≫ adj₂.counit.app (F.obj M) =
      τ₂.app (E₂'.obj (F.obj M)) ≫ adj₂'.counit.app (F.obj M) := by
    rw [conjugateEquiv_apply_app, ← E₂.map_comp, ← adj₂.homEquiv_unit]
    exact map_homEquiv_comp_counit adj₂ _
  have h3 : P₁.map ((conjugateEquiv adj₁' adj₁ τ₁).app M) ≫ adj₁.counit.app M =
      τ₁.app (E₁'.obj M) ≫ adj₁'.counit.app M := by
    rw [conjugateEquiv_apply_app, ← E₁.map_comp, ← adj₁.homEquiv_unit]
    exact map_homEquiv_comp_counit adj₁ _
  have h4 : P₂.map ((rightMate adj₁' adj₂' α').app M) ≫ τ₂.app (E₂'.obj (F.obj M)) =
      τ₂.app (F'.obj (E₁'.obj M)) ≫ P₂'.map ((rightMate adj₁' adj₂' α').app M) :=
    τ₂.naturality ((rightMate adj₁' adj₂' α').app M)
  have h5 := map_rightMate_comp_counit adj₁' adj₂' α' M
  have h6 : P₂.map (F'.map ((conjugateEquiv adj₁' adj₁ τ₁).app M)) ≫ α.app (E₁.obj M) =
      α.app (E₁'.obj M) ≫ F.map (P₁.map ((conjugateEquiv adj₁' adj₁ τ₁).app M)) :=
    α.naturality ((conjugateEquiv adj₁' adj₁ τ₁).app M)
  have hc := congrArg (fun t ↦ t.app (E₁'.obj M)) hcomm
  dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app] at hc
  rw [h1, h2, ← Category.assoc, h6, Category.assoc, ← F.map_comp, h3, F.map_comp,
    ← Category.assoc, ← hc, Category.assoc, ← h5, ← Category.assoc, ← h4, Category.assoc]

/-- Retracts of isomorphisms in any category are isomorphisms. -/
private theorem isIso_of_retract_morphism {X₁ Y₁ X₂ Y₂ : 𝒞}
    {f : X₁ ⟶ Y₁} {g : X₂ ⟶ Y₂} [IsIso g]
    (iX : X₁ ⟶ X₂) (rX : X₂ ⟶ X₁) (hX : iX ≫ rX = 𝟙 X₁)
    (iY : Y₁ ⟶ Y₂) (rY : Y₂ ⟶ Y₁) (hY : iY ≫ rY = 𝟙 Y₁)
    (h₁ : f ≫ iY = iX ≫ g) (h₂ : g ≫ rY = rX ≫ f) :
    IsIso f := by
  refine ⟨⟨iY ≫ inv g ≫ rX, ?_, ?_⟩⟩
  · rw [← Category.assoc, h₁, Category.assoc, IsIso.hom_inv_id_assoc, hX]
  · rw [Category.assoc, Category.assoc, ← h₂, IsIso.inv_hom_id_assoc, hY]

end OrdinaryMates

/-! ### Section 2: Homotopy-category opposite equivalence and simplicial homotopies -/

section HomotopyOp

/-- From `AreHomotopic F G` between maps into a quasicategory, extract a natural isomorphism
`mapHomotopyCategory F ≅ mapHomotopyCategory G`. -/
theorem nonempty_natIso_of_areHomotopic {A B : SSet.{v}} [B.Quasicategory] {F G : A ⟶ B}
    (h : AreHomotopic F G) :
    Nonempty (mapHomotopyCategory F ≅ mapHomotopyCategory G) := by
  obtain ⟨H, hH⟩ := h.exists_homotopy
  exact ⟨homotopyNatIsoOfHomotopy H fun x ↦ hH x⟩

/-- Reverse an edge of `X.op` back to an edge of `X`. -/
private def unopEdge {X : SSet.{v}} {x y : X.op _⦋0⦌} (e : SSet.Edge x y) :
    SSet.Edge (SSet.opObjEquiv y) (SSet.opObjEquiv x) :=
  SSet.Edge.mk (SSet.opObjEquiv e.edge)
    (by
      rw [SSet.δ_opObjEquiv]
      exact congrArg SSet.opObjEquiv e.tgt_eq)
    (by
      rw [SSet.δ_opObjEquiv]
      exact congrArg SSet.opObjEquiv e.src_eq)

private theorem hoOpFunctor_map_id (X : SSet.{v})
    (x : ((truncation 2).obj X.op).obj (op ⟨⦋0⦌, by decide⟩)) :
    (HomotopyCategory.homMk (unopEdge (X := X) (Edge.ofTruncated (Truncated.Edge.id x)))).op =
      𝟙 (Opposite.op (HomotopyCategory.mk (SSet.opObjEquiv (X := X) x))) := by
  apply Quiver.Hom.unop_inj
  rw [unop_id, Quiver.Hom.unop_op, ← HomotopyCategory.homMk_id]
  congr 1
  apply Edge.ext
  change SSet.opObjEquiv (X := X) (X.op.σ 0 x) = X.σ 0 (SSet.opObjEquiv (X := X) x)
  exact (SSet.σ_opObjEquiv (X := X) (0 : Fin 1) x).symm

private theorem hoOpFunctor_map_comp (X : SSet.{v})
    {x₀ x₁ x₂ : ((truncation 2).obj X.op).obj (op ⟨⦋0⦌, by decide⟩)}
    {e₀₁ : Truncated.Edge x₀ x₁} {e₁₂ : Truncated.Edge x₁ x₂} {e₀₂ : Truncated.Edge x₀ x₂}
    (h : e₀₁.CompStruct e₁₂ e₀₂) :
    (HomotopyCategory.homMk (unopEdge (X := X) (Edge.ofTruncated e₀₁))).op ≫
        (HomotopyCategory.homMk (unopEdge (X := X) (Edge.ofTruncated e₁₂))).op =
      (HomotopyCategory.homMk (unopEdge (X := X) (Edge.ofTruncated e₀₂))).op := by
  apply Quiver.Hom.unop_inj
  rw [unop_comp, Quiver.Hom.unop_op, Quiver.Hom.unop_op, Quiver.Hom.unop_op]
  refine HomotopyCategory.homMk_comp_homMk ?_
  exact Edge.CompStruct.mk (SSet.opObjEquiv (X := X) h.simplex)
    (by rw [SSet.δ_opObjEquiv]; exact congrArg (SSet.opObjEquiv (X := X)) h.d₀)
    (by rw [SSet.δ_opObjEquiv]; exact congrArg (SSet.opObjEquiv (X := X)) h.d₂)
    (by rw [SSet.δ_opObjEquiv]; exact congrArg (SSet.opObjEquiv (X := X)) h.d₁)

/-- For a simplicial set `X`, the opposite homotopy category functor
`(X.op).HomotopyCategory ⥤ (X.HomotopyCategory)ᵒᵖ`. -/
private def hoOpFunctor (X : SSet.{v}) :
    (X.op).HomotopyCategory ⥤ (X.HomotopyCategory)ᵒᵖ :=
  Truncated.HomotopyCategory.lift (V := (truncation 2).obj X.op)
    (fun x ↦ Opposite.op (HomotopyCategory.mk (SSet.opObjEquiv (X := X) x)))
    (fun e ↦ (HomotopyCategory.homMk (unopEdge (X := X) (Edge.ofTruncated e))).op)
    (hoOpFunctor_map_id X) (fun h ↦ hoOpFunctor_map_comp X h)

private theorem hoOpInv_map_id (X : SSet.{v})
    (x : ((truncation 2).obj X).obj (op ⟨⦋0⦌, by decide⟩)) :
    (HomotopyCategory.homMk (opEdge (Edge.ofTruncated (Truncated.Edge.id x)))).op =
      𝟙 (Opposite.op (HomotopyCategory.mk (SSet.opObjEquiv.symm x))) := by
  apply Quiver.Hom.unop_inj
  rw [unop_id, Quiver.Hom.unop_op, ← HomotopyCategory.homMk_id]
  congr 1
  apply Edge.ext
  change SSet.opObjEquiv.symm (X.σ 0 x) = X.op.σ 0 (SSet.opObjEquiv.symm x)
  simp only [SSet.op_σ, Equiv.apply_symm_apply, show (0 : Fin 1).rev = 0 from rfl]

private theorem hoOpInv_map_comp (X : SSet.{v})
    {x₀ x₁ x₂ : ((truncation 2).obj X).obj (op ⟨⦋0⦌, by decide⟩)}
    {e₀₁ : Truncated.Edge x₀ x₁} {e₁₂ : Truncated.Edge x₁ x₂} {e₀₂ : Truncated.Edge x₀ x₂}
    (h : e₀₁.CompStruct e₁₂ e₀₂) :
    (HomotopyCategory.homMk (opEdge (Edge.ofTruncated e₀₁))).op ≫
        (HomotopyCategory.homMk (opEdge (Edge.ofTruncated e₁₂))).op =
      (HomotopyCategory.homMk (opEdge (Edge.ofTruncated e₀₂))).op := by
  apply Quiver.Hom.unop_inj
  rw [unop_comp, Quiver.Hom.unop_op, Quiver.Hom.unop_op, Quiver.Hom.unop_op]
  refine HomotopyCategory.homMk_comp_homMk ?_
  exact Edge.CompStruct.mk (SSet.opObjEquiv.symm h.simplex)
    (by rw [SSet.op_δ, Equiv.apply_symm_apply]; exact congrArg SSet.opObjEquiv.symm h.d₀)
    (by rw [SSet.op_δ, Equiv.apply_symm_apply]; exact congrArg SSet.opObjEquiv.symm h.d₂)
    (by rw [SSet.op_δ, Equiv.apply_symm_apply]; exact congrArg SSet.opObjEquiv.symm h.d₁)

/-- The inverse equivalence `(X.HomotopyCategory)ᵒᵖ ⥤ (X.op).HomotopyCategory`. -/
private def hoOpInv (X : SSet.{v}) :
    (X.HomotopyCategory)ᵒᵖ ⥤ (X.op).HomotopyCategory :=
  (Truncated.HomotopyCategory.lift (V := (truncation 2).obj X)
    (fun x ↦ Opposite.op (HomotopyCategory.mk (SSet.opObjEquiv.symm x)))
    (fun e ↦ (HomotopyCategory.homMk (opEdge (Edge.ofTruncated e))).op)
    (hoOpInv_map_id X) (fun h ↦ hoOpInv_map_comp X h)).leftOp

private theorem hoOpFunctor_map_homMk {X : SSet.{v}} {x y : X.op _⦋0⦌} (e : SSet.Edge x y) :
    (hoOpFunctor X).map (HomotopyCategory.homMk e) =
      (HomotopyCategory.homMk (unopEdge (X := X) e)).op :=
  Truncated.HomotopyCategory.lift_map_homMk (V := (truncation 2).obj X.op)
    (fun x ↦ Opposite.op (HomotopyCategory.mk (SSet.opObjEquiv (X := X) x)))
    (fun e ↦ (HomotopyCategory.homMk (unopEdge (X := X) (Edge.ofTruncated e))).op)
    (hoOpFunctor_map_id X) (fun h ↦ hoOpFunctor_map_comp X h) e.toTruncated

private theorem hoOpInv_map_homMk {X : SSet.{v}} {x y : X _⦋0⦌} (e : SSet.Edge x y) :
    (hoOpInv X).map (HomotopyCategory.homMk e).op =
      HomotopyCategory.homMk (opEdge e) :=
  congrArg Quiver.Hom.unop (Truncated.HomotopyCategory.lift_map_homMk (V := (truncation 2).obj X)
    (fun x ↦ Opposite.op (HomotopyCategory.mk (SSet.opObjEquiv.symm x)))
    (fun e ↦ (HomotopyCategory.homMk (opEdge (Edge.ofTruncated e))).op)
    (hoOpInv_map_id X) (fun h ↦ hoOpInv_map_comp X h) e.toTruncated)

private theorem eqToHom_homMk_eq_homMk_eqToHom {X : SSet.{v}} {x x' y y' : X _⦋0⦌}
    (hx : x = x') (hy : y = y') {e : SSet.Edge x y} {e' : SSet.Edge x' y'}
    (he : e.edge = e'.edge) :
    HomotopyCategory.homMk e ≫ eqToHom (congrArg HomotopyCategory.mk hy) =
      eqToHom (congrArg HomotopyCategory.mk hx) ≫ HomotopyCategory.homMk e' := by
  subst hx hy
  rw [Edge.ext he, eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]

/-- For any quasicategory `X`, `(X.op).HomotopyCategory ≌ (X.HomotopyCategory)ᵒᵖ`. -/
private def hoOpEquiv (X : SSet.{v}) [X.Quasicategory] :
    (X.op).HomotopyCategory ≌ (X.HomotopyCategory)ᵒᵖ where
  functor := hoOpFunctor X
  inverse := hoOpInv X
  unitIso := NatIso.ofComponents
    (fun x ↦ eqToIso (show x = (hoOpInv X).obj ((hoOpFunctor X).obj x) from
      (congrArg HomotopyCategory.mk (Equiv.symm_apply_apply SSet.opObjEquiv x.as.as).symm)))
    (fun {x y} f ↦ by
      let : X.op.Quasicategory := quasicategory_op
      induction x using HomotopyCategory.rec with
      | mk x =>
        induction y using HomotopyCategory.rec with
        | mk y =>
          obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom f
          dsimp only [Functor.id_obj, Functor.comp_obj, Functor.id_map, Functor.comp_map,
            eqToIso.hom]
          rw [hoOpFunctor_map_homMk, hoOpInv_map_homMk]
          exact eqToHom_homMk_eq_homMk_eqToHom
            (Equiv.symm_apply_apply SSet.opObjEquiv x).symm
            (Equiv.symm_apply_apply SSet.opObjEquiv y).symm
            (Equiv.symm_apply_apply SSet.opObjEquiv e.edge).symm)
  counitIso := NatIso.ofComponents
    (fun x ↦ eqToIso (show (hoOpFunctor X).obj ((hoOpInv X).obj x) = x from
      congrArg (fun z ↦ Opposite.op (HomotopyCategory.mk z))
        (Equiv.apply_symm_apply SSet.opObjEquiv x.unop.as.as)))
    (fun {x y} f ↦ by
      rcases x with ⟨x⟩; rcases y with ⟨y⟩
      induction x using HomotopyCategory.rec with
      | mk x =>
        induction y using HomotopyCategory.rec with
        | mk y =>
          let g : HomotopyCategory.mk y ⟶ HomotopyCategory.mk x := f.unop
          obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom g
          have hf : f = (HomotopyCategory.homMk e).op := by
            apply Quiver.Hom.unop_inj
            exact he.symm
          rw [hf]
          dsimp only [Functor.id_obj, Functor.comp_obj, Functor.id_map, Functor.comp_map,
            eqToIso.hom]
          rw [hoOpInv_map_homMk, hoOpFunctor_map_homMk]
          apply Quiver.Hom.unop_inj
          dsimp only [unop_comp, Quiver.Hom.unop_op]
          have hEq (z : X _⦋0⦌) :
              (eqToHom (congrArg (fun w ↦ Opposite.op (HomotopyCategory.mk w))
                (Equiv.apply_symm_apply SSet.opObjEquiv z))).unop =
              eqToHom (congrArg HomotopyCategory.mk
                (Equiv.apply_symm_apply SSet.opObjEquiv z).symm) := by
            generalize Equiv.apply_symm_apply SSet.opObjEquiv z = h
            cases h; rfl
          rw [hEq x, hEq y]
          exact eqToHom_homMk_eq_homMk_eqToHom
            (Equiv.apply_symm_apply SSet.opObjEquiv y).symm
            (Equiv.apply_symm_apply SSet.opObjEquiv x).symm
            (Equiv.apply_symm_apply SSet.opObjEquiv e.edge).symm)

/-- Naturality of `hoOpFunctor` with respect to `opFunctor.map f`. -/
private def hoOpFunctor_naturality {X Y : SSet.{v}} [X.Quasicategory] [Y.Quasicategory]
    (f : X ⟶ Y) :
    mapHomotopyCategory (SSet.opFunctor.map f) ⋙ hoOpFunctor Y ≅
      hoOpFunctor X ⋙ (mapHomotopyCategory f).op :=
  NatIso.ofComponents
    (fun x ↦ eqToIso (show (hoOpFunctor Y).obj ((mapHomotopyCategory (SSet.opFunctor.map f)).obj x) =
        Opposite.op ((mapHomotopyCategory f).obj ((hoOpFunctor X).obj x).unop) from rfl))
    (fun {x y} g ↦ by
      let : X.op.Quasicategory := quasicategory_op
      induction x using HomotopyCategory.rec with
      | mk x =>
        induction y using HomotopyCategory.rec with
        | mk y =>
          obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom g
          dsimp only [Functor.comp_obj, Functor.comp_map, Functor.op_obj, Functor.op_map,
            eqToIso.hom, eqToHom_refl]
          rw [Category.comp_id, Category.id_comp, mapHomotopyCategory_map_homMk,
            hoOpFunctor_map_homMk, hoOpFunctor_map_homMk]
          apply Quiver.Hom.unop_inj
          dsimp only [Quiver.Hom.unop_op]
          rw [mapHomotopyCategory_map_homMk]
          rfl)

end HomotopyOp

/-! ### Section 3: Tensor comparison and compact exponential mate isomorphism -/

section ExponentialComparison

/-- The identity geometric morphism on `spaces.{u}`. -/
@[expose] def idGeomSpaces : GeometricMorphism.{u, u + 1} spaces.{u} spaces.{u} where
  sourceTopos := isInfinityTopos_spaces
  targetTopos := isInfinityTopos_spaces
  pushforward := 𝟙 spaces.{u}
  inverseImage := 𝟙 spaces.{u}
  adjunction := isQuasicategoryLeftAdjoint_of_iso (Iso.refl spaces.{u})
  leftExact := (isLeftExact_iff_preservesFiniteLimitDiagrams
    isInfinityTopos_spaces.admitsFiniteColimits_op (𝟙 spaces.{u})).2 fun _ _ q hq ↦ by
      simpa only [Category.comp_id] using hq

/-- The canonical tensoring functor `⊗_S : spaces.{u} ⊗ spaces.{u} ⟶ spaces.{u}`. -/
abbrev spacesTensorCone :
    simplicialLeftCone binaryProductShape.{u + 1} ⟶
      functorSimplicialSet (spaces.{u} ⊗ spaces.{u}) spaces.{u} :=
  tensoringCone_geometricMorphism idGeomSpaces.{u}

/-- The canonical binary product functor on `spaces.{u}`. -/
abbrev spacesTensor : spaces.{u} ⊗ spaces.{u} ⟶ spaces.{u} :=
  tensoringFunctor spacesTensorCone.{u}

/-- The tensoring functor `(- × K) : spaces.{u} ⟶ spaces.{u}`. -/
abbrev spacesTensorRight (K : spaces.{u} _⦋0⦌) : spaces.{u} ⟶ spaces.{u} :=
  tensorRight spacesTensor.{u} K

/-- The tensoring functor `(- ⊗_Y K) : Y ⟶ Y` for a geometric morphism `q : Y ⟶ spaces.{u}`. -/
abbrev toposTensorRight {Y : SSet.{u + 1}} (q : GeometricMorphism.{u, u + 1} Y spaces.{u})
    (K : spaces.{u} _⦋0⦌) : Y ⟶ Y :=
  tensorRight (tensoringFunctor_geometricMorphism q) K

/-- Chosen exponential functor `(-)^K : spaces.{u} ⟶ spaces.{u}` right adjoint to
`spacesTensorRight K`. -/
def spacesExp (K : spaces.{u} _⦋0⦌) : spaces.{u} ⟶ spaces.{u} :=
  (isInfinityTopos_spaces.{u}.exists_rightAdjoint isInfinityTopos_spaces.{u}
    (preservesSmallColimits_tensorRight_geometricMorphism idGeomSpaces.{u}
      (isTensoringCone_tensoringCone_geometricMorphism idGeomSpaces.{u}) K)).choose

theorem isQuasicategoryLeftAdjoint_spacesExp (K : spaces.{u} _⦋0⦌) :
    IsQuasicategoryLeftAdjoint (spacesTensorRight K) (spacesExp K) :=
  (isInfinityTopos_spaces.{u}.exists_rightAdjoint isInfinityTopos_spaces.{u}
    (preservesSmallColimits_tensorRight_geometricMorphism idGeomSpaces.{u}
      (isTensoringCone_tensoringCone_geometricMorphism idGeomSpaces.{u}) K)).choose_spec

/-- Chosen exponential functor `(-)^{Δ K} : Y ⟶ Y` right adjoint to `toposTensorRight q K`. -/
def toposExp {Y : SSet.{u + 1}} (q : GeometricMorphism.{u, u + 1} Y spaces.{u})
    (K : spaces.{u} _⦋0⦌) : Y ⟶ Y :=
  (q.sourceTopos.exists_rightAdjoint q.sourceTopos
    (preservesSmallColimits_tensorRight_geometricMorphism q
      (isTensoringCone_tensoringCone_geometricMorphism q) K)).choose

theorem isQuasicategoryLeftAdjoint_toposExp {Y : SSet.{u + 1}}
    (q : GeometricMorphism.{u, u + 1} Y spaces.{u}) (K : spaces.{u} _⦋0⦌) :
    IsQuasicategoryLeftAdjoint (toposTensorRight q K) (toposExp q K) :=
  (q.sourceTopos.exists_rightAdjoint q.sourceTopos
    (preservesSmallColimits_tensorRight_geometricMorphism q
      (isTensoringCone_tensoringCone_geometricMorphism q) K)).choose_spec

/-- Homotopy-category adjunction `(- ⊗_S K) ⊣ (-)^K` in `spaces.{u}`. -/
def spacesExpAdj (K : spaces.{u} _⦋0⦌) :
    mapHomotopyCategory (spacesTensorRight K) ⊣ mapHomotopyCategory (spacesExp K) :=
  (isQuasicategoryLeftAdjoint_spacesExp K).nonempty_adjunction.some

/-- Homotopy-category adjunction `(- ⊗_Y K) ⊣ (-)^{Δ K}` in `Y`. -/
def toposExpAdj {Y : SSet.{u + 1}} (q : GeometricMorphism.{u, u + 1} Y spaces.{u})
    (K : spaces.{u} _⦋0⦌) :
    mapHomotopyCategory (toposTensorRight q K) ⊣ mapHomotopyCategory (toposExp q K) :=
  have := q.sourceTopos.quasicategory_ambient
  (isQuasicategoryLeftAdjoint_toposExp q K).nonempty_adjunction.some

private theorem evalAtVertex_comp_ihom_map {A C D : SSet.{v}} (F : C ⟶ D) (a : A _⦋0⦌) :
    (ihom A).map F ≫ evalAtVertex a D = evalAtVertex a C ≫ F := by
  unfold evalAtVertex LeanFormalizations.Quasicategories.PointwiseIsomorphisms.evaluation
  have h1 : (ihom A).map F ≫ lift (SSet.const a) (𝟙 ((ihom A).obj D)) =
      lift (SSet.const a) (𝟙 ((ihom A).obj C)) ≫ (A ◁ (ihom A).map F) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [SSet.comp_const]
    · simp
  rw [← Category.assoc, h1, Category.assoc]
  exact congrArg (lift (SSet.const a) (𝟙 ((ihom A).obj C)) ≫ ·) ((ihom.ev A).naturality F)

private theorem const_functorVertex_comp_ihom_map {K A C D : SSet.{v}} (g : A ⟶ C) (F : C ⟶ D) :
    (SSet.const ((functorSimplicialSetVertexEquiv A C).symm g) : K ⟶ (ihom A).obj C) ≫
      (ihom A).map F =
      SSet.const ((functorSimplicialSetVertexEquiv A D).symm (g ≫ F)) := by
  rw [SSet.const_comp]
  exact congrArg SSet.const ((functorSimplicialSetVertexEquiv A D).injective (by
    rw [Equiv.apply_symm_apply]; rfl))

private theorem const_functorVertex_comp_pre {K A B C : SSet.{v}} (g : B ⟶ C) (h : A ⟶ B) :
    (SSet.const ((functorSimplicialSetVertexEquiv B C).symm g) : K ⟶ (ihom B).obj C) ≫
      (pre h).app C =
      SSet.const ((functorSimplicialSetVertexEquiv A C).symm (h ≫ g)) := by
  rw [SSet.const_comp]
  exact congrArg SSet.const ((functorSimplicialSetVertexEquiv A C).injective (by
    rw [Equiv.apply_symm_apply]; rfl))

private theorem edge_ofSimplicialObjectHomotopy_edge {A B : SSet.{v}} {f g : A ⟶ B}
    (H : SSet.Homotopy f g) (z : A _⦋0⦌) :
    (Edge.ofSimplicialObjectHomotopy H.toSimplicialObjectHomotopy z).edge =
      SSet.yonedaEquiv (lift (SSet.const z) (𝟙 (Δ[1] : SSet.{v})) ≫ H.h) := by
  rw [Edge.ofSimplicialObjectHomotopy_edge]
  change ((SSet.yonedaEquiv.symm z ▷ (Δ[1] : SSet.{v})) ≫ H.h).app (op ⦋1⦌)
      (SSet.prodStdSimplex₁.nonDegenerateEquiv (0 : Fin 1)).1 =
    SSet.yonedaEquiv (lift (SSet.const z) (𝟙 (Δ[1] : SSet.{v})) ≫ H.h)
  have hp : (SSet.prodStdSimplex₁.nonDegenerateEquiv (0 : Fin 1)).1 =
      SSet.yonedaEquiv
        (lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1))) (𝟙 (Δ[1] : SSet.{v}))) := by
    refine Prod.ext ?_ ?_
    · ext k : 1; fin_cases k <;> rfl
    · ext k : 1; fin_cases k <;> rfl
  rw [hp, ← SSet.yonedaEquiv_comp, ← Category.assoc]
  refine congrArg (fun m ↦ SSet.yonedaEquiv (m ≫ H.h)) ?_
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, whiskerRight_fst, ← Category.assoc, lift_fst, SSet.const_comp]
    congr 1
    have h0 : stdSimplex.obj₀Equiv.symm (0 : Fin 1) = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{v})) := by
      ext k : 1; fin_cases k; rfl
    rw [h0, ← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
  · simp

private theorem projTriangle_of_coneJoin {F Y : SSet.{u + 1}}
    {c₁ c₂ : simplicialLeftCone binaryProductShape.{u + 1} ⟶ F}
    {coneJoin : simplicialJoin (Δ[1] : SSet.{u + 1}) binaryProductShape.{u + 1} ⟶ F}
    {eApex : (Δ[1] : SSet.{u + 1}) ⟶ F}
    (hd0 : simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 _) ≫ coneJoin = c₂)
    (hd1 : simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 _) ≫ coneJoin = c₁)
    (hinl : simplicialJoinInl (Δ[1] : SSet.{u + 1}) binaryProductShape.{u + 1} ≫ coneJoin = eApex)
    (ι : (Δ[0] : SSet.{u + 1}) ⟶ binaryProductShape.{u + 1}) (ev : F ⟶ Y) :
    let τ : (Δ[2] : SSet.{u + 1}) ⟶ Y :=
      (simplicialJoinStdIso 1 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u + 1}) ×ₘ ι) ≫ coneJoin ≫ ev
    Y.δ 2 (SSet.yonedaEquiv τ) = SSet.yonedaEquiv (eApex ≫ ev) ∧
      Y.δ 0 (SSet.yonedaEquiv τ) =
        SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ ι) ≫ c₂ ≫ ev) ∧
      Y.δ 1 (SSet.yonedaEquiv τ) =
        SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ ι) ≫ c₁ ≫ ev) := by
  intro τ
  have hδ2 : stdSimplex.δ (2 : Fin 3) ≫ (simplicialJoinStdIso.{u + 1} 1 0).inv =
      simplicialJoinInl (Δ[1] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) := by
    rw [Iso.comp_inv_eq]
    refine Eq.trans ?_ (simplicialJoinStdIso_inl 1 0).symm
    change stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) =
      stdSimplex.map (AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌)
    congr 1; apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i <;> rfl
  have hδi (i : Fin 2) :
      stdSimplex.δ.{u + 1} i.castSucc ≫ (simplicialJoinStdIso 1 0).inv =
        (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) := by
    have h : AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ i) (𝟙 ⦋0⦌) =
        SimplexCategory.δ i.castSucc := by fin_cases i <;> decide
    have hn := simplicialJoinStdIso_naturality.{u + 1} (SimplexCategory.δ i) (𝟙 ⦋0⦌)
    rw [h, CategoryTheory.Functor.map_id] at hn
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact hn.symm
  refine ⟨?_, ?_, ?_⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp]
    dsimp only [τ]
    rw [← Category.assoc, hδ2, ← Category.assoc, simplicialJoinInl_naturality, Category.id_comp,
      ← Category.assoc, hinl]
  · rw [← stdSimplex.yonedaEquiv_δ_comp]
    dsimp only [τ]
    have hδ0 : stdSimplex.δ (0 : Fin 3) ≫ (simplicialJoinStdIso.{u + 1} 1 0).inv =
        (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) :=
      hδi 0
    have hfac : simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u + 1}) ×ₘ ι) =
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ ι) ≫
          simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 _) := by
      rw [← Functor.map_comp, ← Functor.map_comp]
      refine congrArg simplicialJoinBifunctor.map ?_
      ext <;> simp
    rw [← Category.assoc, hδ0, Category.assoc, ← Category.assoc (simplicialJoinBifunctor.map _),
      hfac, Category.assoc]
    have hmid : simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 binaryProductShape.{u + 1}) ≫
        coneJoin ≫ ev = c₂ ≫ ev := by
      rw [← Category.assoc, hd0]
    exact congrArg (fun m ↦ SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ ι) ≫ m)) hmid
  · rw [← stdSimplex.yonedaEquiv_δ_comp]
    dsimp only [τ]
    have hδ1 : stdSimplex.δ (1 : Fin 3) ≫ (simplicialJoinStdIso.{u + 1} 1 0).inv =
        (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) :=
      hδi 1
    have hfac : simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u + 1}) ×ₘ ι) =
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ ι) ≫
          simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 _) := by
      rw [← Functor.map_comp, ← Functor.map_comp]
      refine congrArg simplicialJoinBifunctor.map ?_
      ext <;> simp
    rw [← Category.assoc, hδ1, Category.assoc, ← Category.assoc (simplicialJoinBifunctor.map _),
      hfac, Category.assoc]
    have hmid : simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 binaryProductShape.{u + 1}) ≫
        coneJoin ≫ ev = c₁ ≫ ev := by
      rw [← Category.assoc, hd1]
    exact congrArg (fun m ↦ SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ ι) ≫ m)) hmid

/-- Simplicial homotopy comparing `spacesTensor ≫ q.inverseImage` with
`(q.inverseImage ⊗ₘ 𝟙 spaces.{u}) ≫ tensoringFunctor_geometricMorphism q`, together with
invertibility at all vertices and compatibility with both projections. -/
private theorem exists_tensorComparison_homotopy {Y : SSet.{u + 1}}
    (q : GeometricMorphism.{u, u + 1} Y spaces.{u}) :
    ∃ H : SSet.Homotopy (spacesTensor.{u} ≫ q.inverseImage)
        ((q.inverseImage ⊗ₘ 𝟙 spaces.{u}) ≫ tensoringFunctor_geometricMorphism q),
      (∀ z : (spaces.{u} ⊗ spaces.{u}) _⦋0⦌,
        have := q.sourceTopos.quasicategory_ambient
        IsIso (homMk (Edge.ofSimplicialObjectHomotopy H.toSimplicialObjectHomotopy z))) ∧
      (∀ (x s : spaces.{u} _⦋0⦌),
        have := q.sourceTopos.quasicategory_ambient
        homMk (Edge.ofSimplicialObjectHomotopy H.toSimplicialObjectHomotopy (x, s)) ≫
          homMk (leftProjectionEdge (isTensoringCone_tensoringCone_geometricMorphism q)
            (q.inverseImage.app (op ⦋0⦌) x) s) =
          (mapHomotopyCategory q.inverseImage).map
            (homMk (leftProjectionEdge (isTensoringCone_tensoringCone_geometricMorphism
              idGeomSpaces.{u}) x s))) ∧
      (∀ (x s : spaces.{u} _⦋0⦌),
        have := q.sourceTopos.quasicategory_ambient
        homMk (Edge.ofSimplicialObjectHomotopy H.toSimplicialObjectHomotopy (x, s)) ≫
          homMk (rightProjectionEdge (isTensoringCone_tensoringCone_geometricMorphism q)
            (q.inverseImage.app (op ⦋0⦌) x) s) =
          (mapHomotopyCategory q.inverseImage).map
            (homMk (rightProjectionEdge (isTensoringCone_tensoringCone_geometricMorphism
              idGeomSpaces.{u}) x s))) := by
  let : Y.Quasicategory := q.sourceTopos.quasicategory_ambient
  let S := spaces.{u}
  let SS := S ⊗ S
  let Δ := q.inverseImage
  let F := (ihom SS).obj Y
  let : F.Quasicategory := functorSimplicialSet_quasicategory SS Y
  let cS := spacesTensorCone.{u}
  let hcS := isTensoringCone_tensoringCone_geometricMorphism idGeomSpaces.{u}
  let cY := tensoringCone_geometricMorphism q
  let hcY := isTensoringCone_tensoringCone_geometricMorphism q
  let c₁ : simplicialLeftCone binaryProductShape.{u + 1} ⟶ F :=
    cS ≫ (ihom SS).map Δ
  let c₂ : simplicialLeftCone binaryProductShape.{u + 1} ⟶ F :=
    cY ≫ (pre (Δ ⊗ₘ 𝟙 S)).app Y
  let b : binaryProductShape.{u + 1} ⟶ F :=
    coprod.desc
      (SSet.const ((functorSimplicialSetVertexEquiv SS Y).symm (fst S S ≫ Δ)))
      (SSet.const ((functorSimplicialSetVertexEquiv SS Y).symm (snd S S ≫ Δ)))
  have hb₁ : simplicialLeftConeDiagram.app binaryProductShape.{u + 1} ≫ c₁ = b := by
    dsimp only [c₁, b]
    rw [← Category.assoc, hcS.diagram_eq]
    apply coprod.hom_ext
    · dsimp only [tensorPairDiagram]
      rw [coprod.inl_desc_assoc, coprod.inl_desc]
      exact const_functorVertex_comp_ihom_map (fst S S) Δ
    · dsimp only [tensorPairDiagram]
      rw [coprod.inr_desc_assoc, coprod.inr_desc]
      have hid : idGeomSpaces.{u}.inverseImage = 𝟙 S := rfl
      rw [hid, Category.comp_id]
      exact const_functorVertex_comp_ihom_map (snd S S) Δ
  have hb₂ : simplicialLeftConeDiagram.app binaryProductShape.{u + 1} ≫ c₂ = b := by
    dsimp only [c₂, b]
    rw [← Category.assoc, hcY.diagram_eq]
    apply coprod.hom_ext
    · dsimp only [tensorPairDiagram]
      rw [coprod.inl_desc_assoc, coprod.inl_desc]
      simpa only [tensorHom_fst] using const_functorVertex_comp_pre (fst Y S) (Δ ⊗ₘ 𝟙 S)
    · dsimp only [tensorPairDiagram]
      rw [coprod.inr_desc_assoc, coprod.inr_desc]
      simpa only [tensorHom_snd_assoc, Category.id_comp] using
        const_functorVertex_comp_pre (snd Y S ≫ Δ) (Δ ⊗ₘ 𝟙 S)
  have hlim₁ : IsLimitDiagram c₁ := by
    refine isLimitDiagram_functorSimplicialSet_of_pointwise c₁ fun z ↦ ?_
    dsimp only [c₁]
    rw [Category.assoc, evalAtVertex_comp_ihom_map, ← Category.assoc]
    have hfin : (binaryProductShape.{u + 1}).Finite := by
      dsimp only [binaryProductShape]
      infer_instance
    exact (isLeftExact_iff_preservesFiniteLimitDiagrams
      isInfinityTopos_spaces.admitsFiniteColimits_op Δ).1 q.leftExact
      binaryProductShape.{u + 1} (cS ≫ evalAtVertex z S)
      (isLimit_eval_geometricMorphism idGeomSpaces.{u} hcS z.1 z.2)
  have hlim₂ : IsLimitDiagram c₂ := by
    refine isLimitDiagram_functorSimplicialSet_of_pointwise c₂ fun z ↦ ?_
    dsimp only [c₂]
    rw [Category.assoc, pre_comp_evalAtVertex]
    exact isLimit_eval_geometricMorphism q hcY (Δ.app (op ⦋0⦌) z.1) z.2
  -- Both cones are final objects of `simplicialOvercategory b`, so there is an invertible edge
  -- `e_cone` between them in `simplicialOvercategory b`.
  let : (simplicialOvercategory b).Quasicategory := quasicategory_simplicialOvercategory b
  let v₁ : (simplicialOvercategory b) _⦋0⦌ := (simplicialOvercategoryVertexEquiv b).symm ⟨c₁, hb₁⟩
  let v₂ : (simplicialOvercategory b) _⦋0⦌ := (simplicialOvercategoryVertexEquiv b).symm ⟨c₂, hb₂⟩
  have hv₁ : IsFinal (simplicialOvercategory b) v₁ :=
    (isInfinityLimit_iff_isLimitDiagram b v₁).2 (by
      rw [Equiv.apply_symm_apply]; exact hlim₁)
  have hv₂ : IsFinal (simplicialOvercategory b) v₂ :=
    (isInfinityLimit_iff_isLimitDiagram b v₂).2 (by
      rw [Equiv.apply_symm_apply]; exact hlim₂)
  obtain ⟨ht₁⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 hv₁).isTerminal_homotopyCategory
  obtain ⟨ht₂⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 hv₂).isTerminal_homotopyCategory
  let isoCone : HomotopyCategory.mk v₁ ≅ HomotopyCategory.mk v₂ := ht₁.uniqueUpToIso ht₂
  obtain ⟨eCone, heCone⟩ := exists_edge_of_homotopyCategory_hom isoCone.hom
  have heConeIso : IsIso (homMk eCone) := heCone.symm ▸ inferInstanceAs (IsIso isoCone.hom)
  -- The projection of `eCone` to `F = Fun(S ⊗ S, Y)` is an invertible edge between the apexes.
  let proj := simplicialOvercategoryProjection b
  let eApex0 : F.Edge (proj.app (op ⦋0⦌) v₁) (proj.app (op ⦋0⦌) v₂) := eCone.map proj
  have hApex₁ : proj.app (op ⦋0⦌) v₁ =
      (functorSimplicialSetVertexEquiv SS Y).symm (spacesTensor.{u} ≫ Δ) := by
    have h1 : proj.app (op ⦋0⦌) v₁ = limitConeApex c₁ := by
      have hv := (simplicialOvercategoryVertexEquiv b).apply_symm_apply ⟨c₁, hb₁⟩
      have hpy : SSet.yonedaEquiv (SSet.yonedaEquiv.symm v₁ ≫ proj) = proj.app (op ⦋0⦌) v₁ := by
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rw [← hpy, simplicialOvercategoryProjection_homEquiv,
        ← simplicialOvercategoryVertexEquiv_apply_val, hv]
      rfl
    rw [h1]
    have h2 : limitConeApex c₁ = ((ihom SS).map Δ).app (op ⦋0⦌) (limitConeApex cS) := by
      dsimp only [limitConeApex, c₁]
      rw [← Category.assoc, SSet.yonedaEquiv_comp]
      rfl
    rw [h2]
    have h3 : limitConeApex cS = (functorSimplicialSetVertexEquiv SS S).symm spacesTensor.{u} :=
      (Equiv.symm_apply_apply (functorSimplicialSetVertexEquiv SS S) (limitConeApex cS)).symm
    exact (congrArg (((ihom SS).map Δ).app (op ⦋0⦌)) h3).trans
      (congrArg (fun m ↦ m.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
        (const_functorVertex_comp_ihom_map (K := Δ[0]) spacesTensor.{u} Δ))
  have hApex₂ : proj.app (op ⦋0⦌) v₂ =
      (functorSimplicialSetVertexEquiv SS Y).symm ((Δ ⊗ₘ 𝟙 S) ≫ tensoringFunctor_geometricMorphism q) := by
    have h1 : proj.app (op ⦋0⦌) v₂ = limitConeApex c₂ := by
      have hv := (simplicialOvercategoryVertexEquiv b).apply_symm_apply ⟨c₂, hb₂⟩
      have hpy : SSet.yonedaEquiv (SSet.yonedaEquiv.symm v₂ ≫ proj) = proj.app (op ⦋0⦌) v₂ := by
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rw [← hpy, simplicialOvercategoryProjection_homEquiv,
        ← simplicialOvercategoryVertexEquiv_apply_val, hv]
      rfl
    rw [h1]
    have h2 : limitConeApex c₂ = ((pre (Δ ⊗ₘ 𝟙 S)).app Y).app (op ⦋0⦌) (limitConeApex cY) := by
      dsimp only [limitConeApex, c₂]
      rw [← Category.assoc, SSet.yonedaEquiv_comp]
      rfl
    rw [h2]
    have h3 : limitConeApex cY =
        (functorSimplicialSetVertexEquiv (Y ⊗ S) Y).symm (tensoringFunctor_geometricMorphism q) :=
      (Equiv.symm_apply_apply (functorSimplicialSetVertexEquiv (Y ⊗ S) Y) (limitConeApex cY)).symm
    exact (congrArg (((pre (Δ ⊗ₘ 𝟙 S)).app Y).app (op ⦋0⦌)) h3).trans
      (congrArg (fun m ↦ m.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
        (const_functorVertex_comp_pre (K := Δ[0]) (tensoringFunctor_geometricMorphism q) (Δ ⊗ₘ 𝟙 S)))
  let eApex : F.Edge ((functorSimplicialSetVertexEquiv SS Y).symm (spacesTensor.{u} ≫ Δ))
      ((functorSimplicialSetVertexEquiv SS Y).symm ((Δ ⊗ₘ 𝟙 S) ≫ tensoringFunctor_geometricMorphism q)) :=
    eApex0.ofEq hApex₁ hApex₂
  let H : SSet.Homotopy (spacesTensor.{u} ≫ Δ) ((Δ ⊗ₘ 𝟙 S) ≫ tensoringFunctor_geometricMorphism q) :=
    (functorSimplicialSetEdgeEquiv (spacesTensor.{u} ≫ Δ)
      ((Δ ⊗ₘ 𝟙 S) ≫ tensoringFunctor_geometricMorphism q)) eApex
  -- The vertex edge of `H` at `z` equals `eApex.map (evalAtVertex z Y)` on underlying 1-simplices.
  have hHedge (z : SS _⦋0⦌) :
      (Edge.ofSimplicialObjectHomotopy H.toSimplicialObjectHomotopy z).edge =
        (eApex.map (evalAtVertex z Y)).edge := by
    have hcur : curry H.h = SSet.yonedaEquiv.symm eApex.edge := by
      change curry (uncurry (SSet.yonedaEquiv.symm eApex.edge)) = _
      exact curry_uncurry _
    rw [edge_ofSimplicialObjectHomotopy_edge]
    have hev : (eApex.map (evalAtVertex z Y)).edge =
        SSet.yonedaEquiv (SSet.yonedaEquiv.symm eApex.edge ≫ evalAtVertex z Y) := by
      rw [Edge.map_edge, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [hev]
    refine congrArg SSet.yonedaEquiv ?_
    rw [← hcur]
    unfold evalAtVertex LeanFormalizations.Quasicategories.PointwiseIsomorphisms.evaluation
    rw [← Category.assoc]
    have hl : curry H.h ≫ lift (SSet.const z) (𝟙 ((ihom SS).obj Y)) =
        lift (SSet.const z) (𝟙 Δ[1]) ≫ (SS ◁ curry H.h) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.comp_const]
        rw [lift_fst]
      · simp
        exact Category.comp_id _
    rw [hl, Category.assoc, ← uncurry_eq, uncurry_curry]
  -- Helper for both projections using the 2-simplex in `F` obtained from `eCone`.
  let coneJoin : simplicialJoin (Δ[1] : SSet.{u + 1}) binaryProductShape.{u + 1} ⟶ F :=
    (simplicialOvercategoryHomEquiv b Δ[1] (SSet.yonedaEquiv.symm eCone.edge)).val
  have hconeJoin_d0 :
      simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 _) ≫ coneJoin = c₂ := by
    have h1 := simplicialOvercategoryHomEquiv_naturality b (stdSimplex.δ (0 : Fin 2))
      (SSet.yonedaEquiv.symm eCone.edge)
    have h2 : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm eCone.edge =
        SSet.yonedaEquiv.symm v₂ := by
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact eCone.tgt_eq
    rw [h2] at h1
    rw [← h1, ← simplicialOvercategoryVertexEquiv_apply_val]
    exact congrArg Subtype.val ((simplicialOvercategoryVertexEquiv b).apply_symm_apply ⟨c₂, hb₂⟩)
  have hconeJoin_d1 :
      simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 _) ≫ coneJoin = c₁ := by
    have h1 := simplicialOvercategoryHomEquiv_naturality b (stdSimplex.δ (1 : Fin 2))
      (SSet.yonedaEquiv.symm eCone.edge)
    have h2 : stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm eCone.edge =
        SSet.yonedaEquiv.symm v₁ := by
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact eCone.src_eq
    rw [h2] at h1
    rw [← h1, ← simplicialOvercategoryVertexEquiv_apply_val]
    exact congrArg Subtype.val ((simplicialOvercategoryVertexEquiv b).apply_symm_apply ⟨c₁, hb₁⟩)
  have hconeJoin_inl :
      simplicialJoinInl (Δ[1] : SSet.{u + 1}) binaryProductShape.{u + 1} ≫ coneJoin =
        SSet.yonedaEquiv.symm eApex.edge := by
    have hp := simplicialOvercategoryProjection_homEquiv b (SSet.yonedaEquiv.symm eCone.edge)
    change _ = SSet.yonedaEquiv.symm (proj.app (op ⦋1⦌) eCone.edge)
    rw [← SSet.yonedaEquiv_symm_comp, ← hp]
  refine ⟨H, ?_, ?_, ?_⟩
  · intro z
    have hIso0 : IsIso (homMk eApex0) := by
      have := (mapHomotopyCategory proj).map_isIso (homMk eCone)
      rwa [mapHomotopyCategory_map_homMk] at this
    have hIsoApex : IsIso (homMk eApex) := by
      have : ∀ {a a' b b' : F _⦋0⦌} (ha : a = a') (hb : b = b') (e : F.Edge a b),
          IsIso (homMk e) → IsIso (homMk (e.ofEq ha hb)) := by
        rintro a _ b _ rfl rfl e h; exact h
      exact this hApex₁ hApex₂ eApex0 hIso0
    have hIsoEv : IsIso (homMk (eApex.map (evalAtVertex z Y))) := by
      have := (mapHomotopyCategory (evalAtVertex z Y)).map_isIso (homMk eApex)
      rwa [mapHomotopyCategory_map_homMk] at this
    have hEdgeEq : Edge.ofSimplicialObjectHomotopy H.toSimplicialObjectHomotopy z =
        (eApex.map (evalAtVertex z Y)).ofEq
          (by rw [← (Edge.ofSimplicialObjectHomotopy H.toSimplicialObjectHomotopy z).src_eq,
              hHedge z, Edge.src_eq])
          (by rw [← (Edge.ofSimplicialObjectHomotopy H.toSimplicialObjectHomotopy z).tgt_eq,
              hHedge z, Edge.tgt_eq]) := Edge.ext (hHedge z)
    rw [hEdgeEq]
    have : ∀ {a a' b b' : Y _⦋0⦌} (ha : a = a') (hb : b = b') (e : Y.Edge a b),
        IsIso (homMk e) → IsIso (homMk (e.ofEq ha hb)) := by
      rintro a _ b _ rfl rfl e h; exact h
    exact this _ _ _ hIsoEv
  · intro x s
    obtain ⟨hd2, hd0, hd1⟩ := projTriangle_of_coneJoin hconeJoin_d0 hconeJoin_d1 hconeJoin_inl
      (coprod.inl : (Δ[0] : SSet.{u + 1}) ⟶ _) (evalAtVertex (x, s) Y)
    rw [mapHomotopyCategory_map_homMk]
    refine HomotopyCategory.homMk_comp_homMk
      (Edge.CompStruct.mk _ (hd2.trans ?_) (hd0.trans ?_) (hd1.trans ?_))
    · rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact (hHedge (x, s)).symm
    · have hc2 : c₂ ≫ evalAtVertex (x, s) Y =
          cY ≫ evalAtVertex (Δ.app (op ⦋0⦌) x, s) Y := by
        dsimp only [c₂, functorSimplicialSet]
        rw [Category.assoc, pre_comp_evalAtVertex]
        rfl
      rw [hc2]
      rfl
    · have hc1 : c₁ ≫ evalAtVertex (x, s) Y = (cS ≫ evalAtVertex (x, s) S) ≫ Δ := by
        dsimp only [c₁, functorSimplicialSet]
        rw [Category.assoc, evalAtVertex_comp_ihom_map, ← Category.assoc]
      rw [hc1, ← Category.assoc, ← Category.assoc, SSet.yonedaEquiv_comp]
      rfl
  · intro x s
    obtain ⟨hd2, hd0, hd1⟩ := projTriangle_of_coneJoin hconeJoin_d0 hconeJoin_d1 hconeJoin_inl
      (coprod.inr : (Δ[0] : SSet.{u + 1}) ⟶ _) (evalAtVertex (x, s) Y)
    rw [mapHomotopyCategory_map_homMk]
    refine HomotopyCategory.homMk_comp_homMk
      (Edge.CompStruct.mk _ (hd2.trans ?_) (hd0.trans ?_) (hd1.trans ?_))
    · rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact (hHedge (x, s)).symm
    · have hc2 : c₂ ≫ evalAtVertex (x, s) Y =
          cY ≫ evalAtVertex (Δ.app (op ⦋0⦌) x, s) Y := by
        dsimp only [c₂, functorSimplicialSet]
        rw [Category.assoc, pre_comp_evalAtVertex]
        rfl
      rw [hc2]
      rfl
    · have hc1 : c₁ ≫ evalAtVertex (x, s) Y = (cS ≫ evalAtVertex (x, s) S) ≫ Δ := by
        dsimp only [c₁, functorSimplicialSet]
        rw [Category.assoc, evalAtVertex_comp_ihom_map, ← Category.assoc]
      rw [hc1, ← Category.assoc, ← Category.assoc, SSet.yonedaEquiv_comp]
      rfl

/-- Chosen simplicial homotopy witnessing `spacesTensor ≫ q.inverseImage ≃ (q.inverseImage ⊗ₘ 𝟙) ≫ ⊗_Y`. -/
def tensorCompHomotopy {Y : SSet.{u + 1}} (q : GeometricMorphism.{u, u + 1} Y spaces.{u}) :
    SSet.Homotopy (spacesTensor.{u} ≫ q.inverseImage)
      ((q.inverseImage ⊗ₘ 𝟙 spaces.{u}) ≫ tensoringFunctor_geometricMorphism q) :=
  (exists_tensorComparison_homotopy q).choose

theorem tensorCompHomotopy_isIso {Y : SSet.{u + 1}}
    (q : GeometricMorphism.{u, u + 1} Y spaces.{u}) (z : (spaces.{u} ⊗ spaces.{u}) _⦋0⦌) :
    have := q.sourceTopos.quasicategory_ambient
    IsIso (homMk (Edge.ofSimplicialObjectHomotopy (tensorCompHomotopy q).toSimplicialObjectHomotopy z)) :=
  (exists_tensorComparison_homotopy q).choose_spec.1 z

theorem tensorCompHomotopy_leftProjection {Y : SSet.{u + 1}}
    (q : GeometricMorphism.{u, u + 1} Y spaces.{u}) (x s : spaces.{u} _⦋0⦌) :
    have := q.sourceTopos.quasicategory_ambient
    homMk (Edge.ofSimplicialObjectHomotopy (tensorCompHomotopy q).toSimplicialObjectHomotopy (x, s)) ≫
      homMk (leftProjectionEdge (isTensoringCone_tensoringCone_geometricMorphism q)
        (q.inverseImage.app (op ⦋0⦌) x) s) =
      (mapHomotopyCategory q.inverseImage).map
        (homMk (leftProjectionEdge (isTensoringCone_tensoringCone_geometricMorphism
          idGeomSpaces.{u}) x s)) :=
  (exists_tensorComparison_homotopy q).choose_spec.2.1 x s

theorem tensorCompHomotopy_rightProjection {Y : SSet.{u + 1}}
    (q : GeometricMorphism.{u, u + 1} Y spaces.{u}) (x s : spaces.{u} _⦋0⦌) :
    have := q.sourceTopos.quasicategory_ambient
    homMk (Edge.ofSimplicialObjectHomotopy (tensorCompHomotopy q).toSimplicialObjectHomotopy (x, s)) ≫
      homMk (rightProjectionEdge (isTensoringCone_tensoringCone_geometricMorphism q)
        (q.inverseImage.app (op ⦋0⦌) x) s) =
      (mapHomotopyCategory q.inverseImage).map
        (homMk (rightProjectionEdge (isTensoringCone_tensoringCone_geometricMorphism
          idGeomSpaces.{u}) x s)) :=
  (exists_tensorComparison_homotopy q).choose_spec.2.2 x s

private theorem tensorLeft_app_zero {X : SSet.{u + 1}} (t : X ⊗ spaces.{u} ⟶ X)
    (x : X _⦋0⦌) (K : spaces.{u} _⦋0⦌) :
    (tensorLeft t x).app (op ⦋0⦌) K = t.app (op ⦋0⦌) (x, K) := by
  change t.app (op ⦋0⦌) (X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x, K) = _
  rw [SimplexCategory.const_eq_id, op_id, X.map_id_apply]

private theorem tensorRight_app_zero {X : SSet.{u + 1}} (t : X ⊗ spaces.{u} ⟶ X)
    (K : spaces.{u} _⦋0⦌) (x : X _⦋0⦌) :
    (tensorRight t K).app (op ⦋0⦌) x = t.app (op ⦋0⦌) (x, K) := by
  change t.app (op ⦋0⦌) (x, spaces.{u}.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op K) = _
  rw [SimplexCategory.const_eq_id, op_id, spaces.{u}.map_id_apply]

/-- Restricting `tensorCompHomotopy q` to a fixed second variable `K : spaces.{u} _⦋0⦌` yields a
simplicial homotopy `spacesTensorRight K ≫ q.inverseImage ≃ q.inverseImage ≫ toposTensorRight q K`. -/
private def tensorCompHomotopyAt {Y : SSet.{u + 1}}
    (q : GeometricMorphism.{u, u + 1} Y spaces.{u}) (K : spaces.{u} _⦋0⦌) :
    SSet.Homotopy (spacesTensorRight K ≫ q.inverseImage)
      (q.inverseImage ≫ toposTensorRight q K) where
  h := (lift (𝟙 spaces.{u}) (SSet.const K) ▷ Δ[1]) ≫ (tensorCompHomotopy q).h
  h₀ := by
    have h0 : SSet.ι₀ ≫ (lift (𝟙 spaces.{u}) (SSet.const K) ▷ (Δ[1] : SSet.{u + 1})) =
        lift (𝟙 spaces.{u}) (SSet.const K) ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀, SSet.comp_const]
    rw [← Category.assoc, h0, Category.assoc, (tensorCompHomotopy q).h₀]
    rfl
  h₁ := by
    have h1 : SSet.ι₁ ≫ (lift (𝟙 spaces.{u}) (SSet.const K) ▷ (Δ[1] : SSet.{u + 1})) =
        lift (𝟙 spaces.{u}) (SSet.const K) ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁, SSet.comp_const]
    rw [← Category.assoc, h1, Category.assoc, (tensorCompHomotopy q).h₁,
      ← Category.assoc]
    change (lift (𝟙 spaces.{u}) (SSet.const K) ≫ (q.inverseImage ⊗ₘ 𝟙 spaces.{u})) ≫
        tensoringFunctor_geometricMorphism q =
      (q.inverseImage ≫ lift (𝟙 Y) (SSet.const K)) ≫ tensoringFunctor_geometricMorphism q
    refine congrArg (· ≫ tensoringFunctor_geometricMorphism q) ?_
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp [SSet.comp_const]
  rel := by
    apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; rintro ⟨⟨_, h⟩, _⟩
    exact h.elim

private theorem tensorCompHomotopyAt_edge {Y : SSet.{u + 1}}
    (q : GeometricMorphism.{u, u + 1} Y spaces.{u}) (K x : spaces.{u} _⦋0⦌) :
    (Edge.ofSimplicialObjectHomotopy (tensorCompHomotopyAt q K).toSimplicialObjectHomotopy x).edge =
      (Edge.ofSimplicialObjectHomotopy (tensorCompHomotopy q).toSimplicialObjectHomotopy (x, K)).edge := by
  rw [edge_ofSimplicialObjectHomotopy_edge, edge_ofSimplicialObjectHomotopy_edge]
  change SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫
      (lift (𝟙 spaces.{u}) (SSet.const K) ▷ Δ[1]) ≫ (tensorCompHomotopy q).h) =
    SSet.yonedaEquiv (lift (SSet.const (x, K)) (𝟙 Δ[1]) ≫ (tensorCompHomotopy q).h)
  rw [← Category.assoc]
  refine congrArg (fun m ↦ SSet.yonedaEquiv (m ≫ (tensorCompHomotopy q).h)) ?_
  apply CartesianMonoidalCategory.hom_ext
  · apply CartesianMonoidalCategory.hom_ext
    · simp [SSet.comp_const]; rfl
    · simp [SSet.comp_const]; rfl
  · simp

/-- Natural isomorphism `mapHo (spacesTensorRight K) ⋙ mapHo Δ ≅ mapHo Δ ⋙ mapHo (toposTensorRight q K)`
induced by `tensorCompHomotopy q`. -/
def tensorAlpha {Y : SSet.{u + 1}} (q : GeometricMorphism.{u, u + 1} Y spaces.{u})
    (K : spaces.{u} _⦋0⦌) :
    mapHomotopyCategory (spacesTensorRight K) ⋙ mapHomotopyCategory q.inverseImage ≅
      mapHomotopyCategory q.inverseImage ⋙ mapHomotopyCategory (toposTensorRight q K) :=
  let : Y.Quasicategory := q.sourceTopos.quasicategory_ambient
  haveI : IsIso (homotopyNatTransOfHomotopy (tensorCompHomotopyAt q K)) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro x
    induction x using HomotopyCategory.rec with
    | mk x =>
      rw [homotopyNatTransOfHomotopy_app]
      have hEdge := tensorCompHomotopyAt_edge q K x
      have hSrc : ((spacesTensorRight K ≫ q.inverseImage).app (op ⦋0⦌)) x =
          ((spacesTensor.{u} ≫ q.inverseImage).app (op ⦋0⦌)) (x, K) :=
        congrArg (q.inverseImage.app (op ⦋0⦌)) (tensorRight_app_zero spacesTensor.{u} K x)
      have hTgt : ((q.inverseImage ≫ toposTensorRight q K).app (op ⦋0⦌)) x =
          (((q.inverseImage ⊗ₘ 𝟙 spaces.{u}) ≫ tensoringFunctor_geometricMorphism q).app (op ⦋0⦌))
            (x, K) :=
        tensorRight_app_zero (tensoringFunctor_geometricMorphism q) K (q.inverseImage.app (op ⦋0⦌) x)
      have hEq : Edge.ofSimplicialObjectHomotopy (tensorCompHomotopyAt q K).toSimplicialObjectHomotopy x =
          (Edge.ofSimplicialObjectHomotopy (tensorCompHomotopy q).toSimplicialObjectHomotopy (x, K)).ofEq
            hSrc.symm hTgt.symm := Edge.ext hEdge
      rw [hEq]
      have : ∀ {a a' b b' : Y _⦋0⦌} (ha : a = a') (hb : b = b') (e : Y.Edge a b),
          IsIso (homMk e) → IsIso (homMk (e.ofEq ha hb)) := by
        rintro a _ b _ rfl rfl e h; exact h
      exact this hSrc.symm hTgt.symm _ (tensorCompHomotopy_isIso q (x, K))
  eqToIso (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp _ _)).symm ≪≫
    asIso (homotopyNatTransOfHomotopy (tensorCompHomotopyAt q K)) ≪≫
    eqToIso (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp _ _))

private theorem tensorAlpha_hom_app_eq {Y : SSet.{u + 1}}
    (q : GeometricMorphism.{u, u + 1} Y spaces.{u}) (K x : spaces.{u} _⦋0⦌) :
    have := q.sourceTopos.quasicategory_ambient
    (tensorAlpha q K).hom.app (HomotopyCategory.mk x) ≫
        eqToHom (congrArg HomotopyCategory.mk
          (tensorRight_app_zero (tensoringFunctor_geometricMorphism q) K
            (q.inverseImage.app (op ⦋0⦌) x))) =
      eqToHom (congrArg HomotopyCategory.mk
          (congrArg (q.inverseImage.app (op ⦋0⦌)) (tensorRight_app_zero spacesTensor.{u} K x))) ≫
        homMk (Edge.ofSimplicialObjectHomotopy (tensorCompHomotopy q).toSimplicialObjectHomotopy
          (x, K)) := by
  let : Y.Quasicategory := q.sourceTopos.quasicategory_ambient
  dsimp only [tensorAlpha, Iso.trans_hom, NatTrans.comp_app, eqToIso.hom, asIso_hom]
  rw [eqToHom_app, eqToHom_app, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id,
    homotopyNatTransOfHomotopy_app]
  exact eqToHom_homMk_eq_homMk_eqToHom
    (congrArg (q.inverseImage.app (op ⦋0⦌)) (tensorRight_app_zero spacesTensor.{u} K x))
    (tensorRight_app_zero (tensoringFunctor_geometricMorphism q) K (q.inverseImage.app (op ⦋0⦌) x))
    (tensorCompHomotopyAt_edge q K x)

/-- The canonical exponential comparison mate
`expMate q K : mapHo (spacesExp K) ⋙ mapHo q.inverseImage ⟶ mapHo q.inverseImage ⋙ mapHo (toposExp q K)`. -/
def expMate {Y : SSet.{u + 1}} (q : GeometricMorphism.{u, u + 1} Y spaces.{u})
    (K : spaces.{u} _⦋0⦌) :
    mapHomotopyCategory (spacesExp K) ⋙ mapHomotopyCategory q.inverseImage ⟶
      mapHomotopyCategory q.inverseImage ⋙ mapHomotopyCategory (toposExp q K) :=
  rightMate (spacesExpAdj K) (toposExpAdj q K) (tensorAlpha q K).inv

/-- Any edge `u : K₁ ⟶ K₂` in `spaces.{u}` induces a natural transformation
`tensorRight t K₁ ⟶ tensorRight t K₂` on homotopy categories for any bifunctor
`t : X ⊗ spaces.{u} ⟶ X`. -/
private def tensorRightEdgeHomotopy {X : SSet.{u + 1}} (t : X ⊗ spaces.{u} ⟶ X)
    {K₁ K₂ : spaces.{u} _⦋0⦌} (u : spaces.{u}.Edge K₁ K₂) :
    SSet.Homotopy (tensorRight t K₁) (tensorRight t K₂) where
  h := lift (fst X Δ[1]) (snd X Δ[1] ≫ SSet.yonedaEquiv.symm u.edge) ≫ t
  h₀ := by
    change SSet.ι₀ ≫ lift (fst X Δ[1]) (snd X Δ[1] ≫ SSet.yonedaEquiv.symm u.edge) ≫ t =
      lift (𝟙 X) (SSet.const K₁) ≫ t
    rw [← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp [SSet.ι₀]
    · simp only [comp_lift, lift_snd]
      have h0 : SSet.ι₀ ≫ snd X (Δ[1] : SSet.{u + 1}) =
          SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
        simp [SSet.ι₀]
      rw [← Category.assoc, h0, SSet.const_comp]
      congr 1
      have hδ : SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) =
          stdSimplex.δ (1 : Fin 2) := (stdSimplex.δ_one_eq_const).symm
      rw [← SSet.yonedaEquiv_const (X := spaces.{u})
        ((SSet.yonedaEquiv.symm u.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)),
        ← SSet.const_comp, hδ, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
      exact u.src_eq
  h₁ := by
    change SSet.ι₁ ≫ lift (fst X Δ[1]) (snd X Δ[1] ≫ SSet.yonedaEquiv.symm u.edge) ≫ t =
      lift (𝟙 X) (SSet.const K₂) ≫ t
    rw [← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp [SSet.ι₁]
    · simp only [comp_lift, lift_snd]
      have h1 : SSet.ι₁ ≫ snd X (Δ[1] : SSet.{u + 1}) =
          SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
        simp [SSet.ι₁]
      rw [← Category.assoc, h1, SSet.const_comp]
      congr 1
      have hδ : SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) =
          stdSimplex.δ (0 : Fin 2) := (stdSimplex.δ_zero_eq_const).symm
      rw [← SSet.yonedaEquiv_const (X := spaces.{u})
        ((SSet.yonedaEquiv.symm u.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)),
        ← SSet.const_comp, hδ, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
      exact u.tgt_eq
  rel := by
    apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; rintro ⟨⟨_, h⟩, _⟩
    exact h.elim

private theorem tensorRightEdgeHomotopy_app {X : SSet.{u + 1}} [X.Quasicategory]
    (t : X ⊗ spaces.{u} ⟶ X) {K₁ K₂ : spaces.{u} _⦋0⦌} (u : spaces.{u}.Edge K₁ K₂)
    (x : X _⦋0⦌) :
    (homotopyNatTransOfHomotopy (tensorRightEdgeHomotopy t u)).app (HomotopyCategory.mk x) ≫
        eqToHom (congrArg HomotopyCategory.mk
          ((tensorRight_app_zero t K₂ x).trans (tensorLeft_app_zero t x K₂).symm)) =
      eqToHom (congrArg HomotopyCategory.mk
          ((tensorRight_app_zero t K₁ x).trans (tensorLeft_app_zero t x K₁).symm)) ≫
        (mapHomotopyCategory (tensorLeft t x)).map (homMk u) := by
  rw [homotopyNatTransOfHomotopy_app, mapHomotopyCategory_map_homMk]
  refine eqToHom_homMk_eq_homMk_eqToHom
    ((tensorRight_app_zero t K₁ x).trans (tensorLeft_app_zero t x K₁).symm)
    ((tensorRight_app_zero t K₂ x).trans (tensorLeft_app_zero t x K₂).symm) ?_
  rw [edge_ofSimplicialObjectHomotopy_edge]
  have hr : (u.map (tensorLeft t x)).edge =
      SSet.yonedaEquiv (SSet.yonedaEquiv.symm u.edge ≫ tensorLeft t x) := by
    rw [Edge.map_edge, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rw [hr]
  refine congrArg SSet.yonedaEquiv ?_
  change lift (SSet.const x) (𝟙 Δ[1]) ≫
      (lift (fst X Δ[1]) (snd X Δ[1] ≫ SSet.yonedaEquiv.symm u.edge) ≫ t) =
    SSet.yonedaEquiv.symm u.edge ≫ (lift (SSet.const x) (𝟙 spaces.{u}) ≫ t)
  rw [← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ t) ?_
  apply CartesianMonoidalCategory.hom_ext
  · simp [SSet.comp_const]
  · simp

/-- `IsIso (expMate q K)` is closed under retracts of `K` in `spaces.HomotopyCategory`. -/
theorem isIso_expMate_of_retract {Y : SSet.{u + 1}}
    (q : GeometricMorphism.{u, u + 1} Y spaces.{u}) {K L : spaces.{u} _⦋0⦌}
    (r : Retract (HomotopyCategory.mk K) (HomotopyCategory.mk L))
    [IsIso (expMate q L)] :
    IsIso (expMate q K) := by
  let : Y.Quasicategory := q.sourceTopos.quasicategory_ambient
  obtain ⟨ei0, hei0⟩ := exists_edge_of_homotopyCategory_hom r.i
  obtain ⟨er0, her0⟩ := exists_edge_of_homotopyCategory_hom r.r
  let ei : spaces.{u}.Edge K L := Edge.mk ei0.edge ei0.src_eq ei0.tgt_eq
  let er : spaces.{u}.Edge L K := Edge.mk er0.edge er0.src_eq er0.tgt_eq
  have hei : homMk ei = r.i := hei0
  have her : homMk er = r.r := her0
  let τS_i : mapHomotopyCategory (spacesTensorRight K) ⟶ mapHomotopyCategory (spacesTensorRight L) :=
    homotopyNatTransOfHomotopy (tensorRightEdgeHomotopy spacesTensor.{u} ei)
  let τS_r : mapHomotopyCategory (spacesTensorRight L) ⟶ mapHomotopyCategory (spacesTensorRight K) :=
    homotopyNatTransOfHomotopy (tensorRightEdgeHomotopy spacesTensor.{u} er)
  let τY_i : mapHomotopyCategory (toposTensorRight q K) ⟶ mapHomotopyCategory (toposTensorRight q L) :=
    homotopyNatTransOfHomotopy (tensorRightEdgeHomotopy (tensoringFunctor_geometricMorphism q) ei)
  let τY_r : mapHomotopyCategory (toposTensorRight q L) ⟶ mapHomotopyCategory (toposTensorRight q K) :=
    homotopyNatTransOfHomotopy (tensorRightEdgeHomotopy (tensoringFunctor_geometricMorphism q) er)
  have hτ_ret {X : SSet.{u + 1}} [X.Quasicategory] (t : X ⊗ spaces.{u} ⟶ X) :
      homotopyNatTransOfHomotopy (tensorRightEdgeHomotopy t ei) ≫
        homotopyNatTransOfHomotopy (tensorRightEdgeHomotopy t er) = 𝟙 _ := by
    ext x
    induction x using HomotopyCategory.rec with
    | mk x =>
      dsimp only [NatTrans.comp_app, NatTrans.id_app]
      have hK := tensorRightEdgeHomotopy_app t er x
      have hI := tensorRightEdgeHomotopy_app t ei x
      apply (cancel_mono (eqToHom (congrArg HomotopyCategory.mk
        ((tensorRight_app_zero t K x).trans (tensorLeft_app_zero t x K).symm)))).1
      rw [Category.id_comp, Category.assoc, hK, ← Category.assoc, hI,
        Category.assoc, ← Functor.map_comp, hei, her, r.retract]
      simp [CategoryTheory.Functor.map_id]
  have hτS_ret : τS_i ≫ τS_r = 𝟙 _ := hτ_ret spacesTensor.{u}
  have hτY_ret : τY_i ≫ τY_r = 𝟙 _ := hτ_ret (tensoringFunctor_geometricMorphism q)
  -- Naturality of `tensorAlpha` along any edge `u : K₁ ⟶ K₂`.
  have hAlphaNat {K₁ K₂ : spaces.{u} _⦋0⦌} (u : spaces.{u}.Edge K₁ K₂) :
      Functor.whiskerLeft (mapHomotopyCategory q.inverseImage)
          (homotopyNatTransOfHomotopy (tensorRightEdgeHomotopy (tensoringFunctor_geometricMorphism q) u)) ≫
          (tensorAlpha q K₂).inv =
        (tensorAlpha q K₁).inv ≫
          Functor.whiskerRight
            (homotopyNatTransOfHomotopy (tensorRightEdgeHomotopy spacesTensor.{u} u))
            (mapHomotopyCategory q.inverseImage) := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    ext x
    induction x using HomotopyCategory.rec with
    | mk x =>
      dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
        Functor.comp_obj]
      let yx := q.inverseImage.app (op ⦋0⦌) x
      let hY₁ := tensorRight_app_zero (tensoringFunctor_geometricMorphism q) K₁ yx
      let hY₂ := tensorRight_app_zero (tensoringFunctor_geometricMorphism q) K₂ yx
      let hS₁ := congrArg (q.inverseImage.app (op ⦋0⦌)) (tensorRight_app_zero spacesTensor.{u} K₁ x)
      let hS₂ := congrArg (q.inverseImage.app (op ⦋0⦌)) (tensorRight_app_zero spacesTensor.{u} K₂ x)
      let eu : (spaces.{u} ⊗ spaces.{u}).Edge (x, K₁) (x, K₂) :=
        Edge.mk (SSet.yonedaEquiv (lift (SSet.const x) (SSet.yonedaEquiv.symm u.edge)))
          (by
            rw [← stdSimplex.yonedaEquiv_δ_comp, comp_lift, SSet.comp_const]
            have hu : stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm u.edge = SSet.const K₁ := by
              apply SSet.yonedaEquiv.injective
              rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
              exact u.src_eq
            have hconst : lift (SSet.const x) (SSet.const K₁) =
                (SSet.const (x, K₁) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u} ⊗ spaces.{u}) := by
              apply CartesianMonoidalCategory.hom_ext <;> (simp; rfl)
            rw [hu, hconst, SSet.yonedaEquiv_const])
          (by
            rw [← stdSimplex.yonedaEquiv_δ_comp, comp_lift, SSet.comp_const]
            have hu : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm u.edge = SSet.const K₂ := by
              apply SSet.yonedaEquiv.injective
              rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
              exact u.tgt_eq
            have hconst : lift (SSet.const x) (SSet.const K₂) =
                (SSet.const (x, K₂) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u} ⊗ spaces.{u}) := by
              apply CartesianMonoidalCategory.hom_ext <;> (simp; rfl)
            rw [hu, hconst, SSet.yonedaEquiv_const])
      have hnat := (homotopyNatTransOfHomotopy (tensorCompHomotopy q)).naturality (homMk eu)
      rw [homotopyNatTransOfHomotopy_app, homotopyNatTransOfHomotopy_app,
        mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk] at hnat
      have hEdgeS : (mapHomotopyCategory q.inverseImage).map
            ((homotopyNatTransOfHomotopy (tensorRightEdgeHomotopy spacesTensor.{u} u)).app
              (HomotopyCategory.mk x)) ≫
          eqToHom (congrArg HomotopyCategory.mk hS₂) =
          eqToHom (congrArg HomotopyCategory.mk hS₁) ≫
            homMk (eu.map (spacesTensor.{u} ≫ q.inverseImage)) := by
        rw [homotopyNatTransOfHomotopy_app, mapHomotopyCategory_map_homMk]
        refine eqToHom_homMk_eq_homMk_eqToHom hS₁ hS₂ ?_
        rw [Edge.map_edge, edge_ofSimplicialObjectHomotopy_edge]
        have hr : (eu.map (spacesTensor.{u} ≫ q.inverseImage)).edge =
            SSet.yonedaEquiv (SSet.yonedaEquiv.symm eu.edge ≫ spacesTensor.{u} ≫ q.inverseImage) := by
          rw [Edge.map_edge, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        have heu : SSet.yonedaEquiv.symm eu.edge =
            lift (SSet.const x) (SSet.yonedaEquiv.symm u.edge) :=
          Equiv.symm_apply_apply SSet.yonedaEquiv _
        rw [← SSet.yonedaEquiv_comp, hr, heu]
        refine congrArg SSet.yonedaEquiv ?_
        change (lift (SSet.const x) (𝟙 Δ[1]) ≫
            lift (fst spaces.{u} Δ[1]) (snd spaces.{u} Δ[1] ≫ SSet.yonedaEquiv.symm u.edge) ≫
              spacesTensor.{u}) ≫ q.inverseImage =
          lift (SSet.const x) (SSet.yonedaEquiv.symm u.edge) ≫ spacesTensor.{u} ≫ q.inverseImage
        rw [Category.assoc, Category.assoc, ← Category.assoc (lift (SSet.const x) (𝟙 Δ[1]))]
        refine congrArg (· ≫ spacesTensor.{u} ≫ q.inverseImage) ?_
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · simp
      have hEdgeY : (homotopyNatTransOfHomotopy
            (tensorRightEdgeHomotopy (tensoringFunctor_geometricMorphism q) u)).app
              (HomotopyCategory.mk yx) ≫
          eqToHom (congrArg HomotopyCategory.mk hY₂) =
          eqToHom (congrArg HomotopyCategory.mk hY₁) ≫
            homMk (eu.map ((q.inverseImage ⊗ₘ 𝟙 spaces.{u}) ≫
              tensoringFunctor_geometricMorphism q)) := by
        rw [homotopyNatTransOfHomotopy_app]
        refine eqToHom_homMk_eq_homMk_eqToHom hY₁ hY₂ ?_
        rw [edge_ofSimplicialObjectHomotopy_edge]
        have hr : (eu.map ((q.inverseImage ⊗ₘ 𝟙 spaces.{u}) ≫
            tensoringFunctor_geometricMorphism q)).edge =
            SSet.yonedaEquiv (SSet.yonedaEquiv.symm eu.edge ≫
              (q.inverseImage ⊗ₘ 𝟙 spaces.{u}) ≫ tensoringFunctor_geometricMorphism q) := by
          rw [Edge.map_edge, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        have heu : SSet.yonedaEquiv.symm eu.edge =
            lift (SSet.const x) (SSet.yonedaEquiv.symm u.edge) :=
          Equiv.symm_apply_apply SSet.yonedaEquiv _
        rw [hr, heu]
        refine congrArg SSet.yonedaEquiv ?_
        change lift (SSet.const yx) (𝟙 Δ[1]) ≫
            (lift (fst Y Δ[1]) (snd Y Δ[1] ≫ SSet.yonedaEquiv.symm u.edge) ≫
              tensoringFunctor_geometricMorphism q) =
          lift (SSet.const x) (SSet.yonedaEquiv.symm u.edge) ≫
            ((q.inverseImage ⊗ₘ 𝟙 spaces.{u}) ≫ tensoringFunctor_geometricMorphism q)
        rw [← Category.assoc, ← Category.assoc]
        refine congrArg (· ≫ tensoringFunctor_geometricMorphism q) ?_
        apply CartesianMonoidalCategory.hom_ext
        · simp [yx]
        · simp
      have hA₁ := tensorAlpha_hom_app_eq q K₁ x
      have hA₂ := tensorAlpha_hom_app_eq q K₂ x
      apply (cancel_mono (eqToHom (congrArg HomotopyCategory.mk hY₂))).1
      rw [Category.assoc, Category.assoc]
      calc
        (tensorAlpha q K₁).hom.app (HomotopyCategory.mk x) ≫
            (homotopyNatTransOfHomotopy
              (tensorRightEdgeHomotopy (tensoringFunctor_geometricMorphism q) u)).app
              (HomotopyCategory.mk yx) ≫
            eqToHom (congrArg HomotopyCategory.mk hY₂)
          = (tensorAlpha q K₁).hom.app (HomotopyCategory.mk x) ≫
              eqToHom (congrArg HomotopyCategory.mk hY₁) ≫
              homMk (eu.map ((q.inverseImage ⊗ₘ 𝟙 spaces.{u}) ≫
                tensoringFunctor_geometricMorphism q)) := by rw [hEdgeY]
        _ = (eqToHom (congrArg HomotopyCategory.mk hS₁) ≫
              homMk (Edge.ofSimplicialObjectHomotopy (tensorCompHomotopy q).toSimplicialObjectHomotopy
                (x, K₁))) ≫
              homMk (eu.map ((q.inverseImage ⊗ₘ 𝟙 spaces.{u}) ≫
                tensoringFunctor_geometricMorphism q)) := by rw [← Category.assoc, hA₁]
        _ = eqToHom (congrArg HomotopyCategory.mk hS₁) ≫
              homMk (eu.map (spacesTensor.{u} ≫ q.inverseImage)) ≫
              homMk (Edge.ofSimplicialObjectHomotopy (tensorCompHomotopy q).toSimplicialObjectHomotopy
                (x, K₂)) := by rw [Category.assoc, ← hnat]
        _ = ((mapHomotopyCategory q.inverseImage).map
              ((homotopyNatTransOfHomotopy (tensorRightEdgeHomotopy spacesTensor.{u} u)).app
                (HomotopyCategory.mk x)) ≫
              eqToHom (congrArg HomotopyCategory.mk hS₂)) ≫
              homMk (Edge.ofSimplicialObjectHomotopy (tensorCompHomotopy q).toSimplicialObjectHomotopy
                (x, K₂)) := by rw [← Category.assoc, ← hEdgeS]
        _ = (mapHomotopyCategory q.inverseImage).map
              ((homotopyNatTransOfHomotopy (tensorRightEdgeHomotopy spacesTensor.{u} u)).app
                (HomotopyCategory.mk x)) ≫
            (tensorAlpha q K₂).hom.app (HomotopyCategory.mk x) ≫
            eqToHom (congrArg HomotopyCategory.mk hY₂) := by rw [Category.assoc, ← hA₂]
  -- Apply `rightMate_natural_along_leftAdjoint` to `ei` and `er` and deduce `IsIso (expMate q K)`.
  have h1 := rightMate_natural_along_leftAdjoint (spacesExpAdj K) (spacesExpAdj L)
    (toposExpAdj q K) (toposExpAdj q L) τS_i τY_i (tensorAlpha q K).inv (tensorAlpha q L).inv
    (hAlphaNat ei)
  have h2 := rightMate_natural_along_leftAdjoint (spacesExpAdj L) (spacesExpAdj K)
    (toposExpAdj q L) (toposExpAdj q K) τS_r τY_r (tensorAlpha q L).inv (tensorAlpha q K).inv
    (hAlphaNat er)
  have hConjS : conjugateEquiv (spacesExpAdj K) (spacesExpAdj L) τS_r ≫
      conjugateEquiv (spacesExpAdj L) (spacesExpAdj K) τS_i = 𝟙 _ := by
    rw [conjugateEquiv_comp, hτS_ret, conjugateEquiv_id]
  have hConjY : conjugateEquiv (toposExpAdj q K) (toposExpAdj q L) τY_r ≫
      conjugateEquiv (toposExpAdj q L) (toposExpAdj q K) τY_i = 𝟙 _ := by
    rw [conjugateEquiv_comp, hτY_ret, conjugateEquiv_id]
  have : IsIso (rightMate (spacesExpAdj L) (toposExpAdj q L) (tensorAlpha q L).inv) :=
    inferInstanceAs (IsIso (expMate q L))
  unfold expMate
  refine isIso_of_retract_morphism
    (Functor.whiskerRight (conjugateEquiv (spacesExpAdj K) (spacesExpAdj L) τS_r)
      (mapHomotopyCategory q.inverseImage))
    (Functor.whiskerRight (conjugateEquiv (spacesExpAdj L) (spacesExpAdj K) τS_i)
      (mapHomotopyCategory q.inverseImage))
    (by
      ext x
      dsimp only [NatTrans.comp_app, Functor.whiskerRight_app, NatTrans.id_app, Functor.comp_obj]
      rw [← Functor.map_comp, ← NatTrans.comp_app, hConjS, NatTrans.id_app,
        CategoryTheory.Functor.map_id])
    (Functor.whiskerLeft (mapHomotopyCategory q.inverseImage)
      (conjugateEquiv (toposExpAdj q K) (toposExpAdj q L) τY_r))
    (Functor.whiskerLeft (mapHomotopyCategory q.inverseImage)
      (conjugateEquiv (toposExpAdj q L) (toposExpAdj q K) τY_i))
    (by
      ext x
      dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app, NatTrans.id_app, Functor.comp_obj]
      rw [← NatTrans.comp_app, hConjY, NatTrans.id_app])
    h2.symm h1.symm

end ExponentialComparison

end

end EtaleLocallyConstantMaps

end HigherToposTheory
