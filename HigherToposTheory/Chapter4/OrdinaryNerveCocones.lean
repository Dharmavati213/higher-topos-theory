module

public import HigherToposTheory.Chapter2.InfinityColimits
public import Mathlib.CategoryTheory.Limits.ConeCategory
public import Mathlib.CategoryTheory.Join.Basic
import HigherToposTheory.Chapter2.InitialFinalObjects
import LeanFormalizations.Quasicategories.NerveJoin
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction

/-!
# Ordinary cocones and colimits in the simplicial nerve

This is the ordinary-category comparison for
[HTT Definition 1.2.13.4 and Remark 1.2.13.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=65)
(April 2017, printed pp. 46–47). For an ordinary functor `F : I ⥤ C`, the
nerve of the category of cocones on `F` is the undercategory of `nerveMap F`.
The comparison respects the projection and the ordinary cocone legs.

The categories `I` and `C` are both small in the same universe. This is the
scope of the pinned fully faithful ordinary nerve functor used in the proof.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped CategoryTheory.Join CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {I C : Type u} [SmallCategory I] [SmallCategory C]

/-- The categorical join functor evaluating every ordinary cocone on its apex and legs. -/
@[expose]
def coconeJoinEvaluation (F : I ⥤ C) : I ⋆ Cocone F ⥤ C :=
  Join.mkFunctor F (Cocone.forget F)
    { app := fun (i, c) ↦ c.ι.app i
      naturality := by
        rintro ⟨i, c⟩ ⟨j, d⟩ ⟨f, g⟩
        change F.map f ≫ d.ι.app j = c.ι.app i ≫ g.hom
        have h := d.ι.naturality f
        change F.map f ≫ d.ι.app j = d.ι.app i ≫ 𝟙 d.pt at h
        exact h.trans ((Category.comp_id _).trans (g.w i).symm) }

variable {B : Type u} [SmallCategory B]

/-- A diagram of ordinary cocones gives a functor on the categorical join, with
the original diagram as its left restriction. -/
@[expose]
def coconeJoinExtension {F : I ⥤ C} (H : B ⥤ Cocone F) : I ⋆ B ⥤ C :=
  Join.mapPair (𝟭 I) H ⋙ coconeJoinEvaluation F

@[simp]
theorem inclLeft_coconeJoinExtension {F : I ⥤ C} (H : B ⥤ Cocone F) :
    Join.inclLeft I B ⋙ coconeJoinExtension H = F := rfl

@[simp]
theorem inclRight_coconeJoinExtension {F : I ⥤ C} (H : B ⥤ Cocone F) :
    Join.inclRight I B ⋙ coconeJoinExtension H = H ⋙ Cocone.forget F := rfl

@[simp]
theorem coconeJoinExtension_map_edge {F : I ⥤ C} (H : B ⥤ Cocone F)
    (i : I) (b : B) : (coconeJoinExtension H).map (Join.edge i b) = (H.obj b).ι.app i :=
  rfl

private def coconeFamilyOfJoin (G : I ⋆ B ⥤ C) : B ⥤ Cocone (Join.inclLeft I B ⋙ G) where
  obj b :=
    { pt := G.obj (Join.right b)
      ι :=
        { app := fun i ↦ G.map (Join.edge i b)
          naturality := by
            intro i j f
            change G.map ((Join.inclLeft I B).map f) ≫ G.map (Join.edge j b) =
              G.map (Join.edge i b) ≫ 𝟙 _
            rw [Category.comp_id]
            exact (G.map_comp ((Join.inclLeft I B).map f) (Join.edge j b)).symm } }
  map {a b} f :=
    { hom := G.map ((Join.inclRight I B).map f)
      w := by
        intro i
        change G.map (Join.edge i a) ≫ G.map ((Join.inclRight I B).map f) =
          G.map (Join.edge i b)
        exact (G.map_comp (Join.edge i a) ((Join.inclRight I B).map f)).symm }
  map_id b := by
    apply CoconeMorphism.ext
    exact (Join.inclRight I B ⋙ G).map_id b
  map_comp f g := by
    apply CoconeMorphism.ext
    exact (Join.inclRight I B ⋙ G).map_comp f g

private theorem coconeJoinExtension_family (G : I ⋆ B ⥤ C) :
    coconeJoinExtension (coconeFamilyOfJoin G) = G := by
  refine CategoryTheory.Functor.ext (fun i ↦ by cases i <;> rfl) ?_
  intro i j f
  cases f using Join.homInduction with
  | left x y f =>
    change _ = 𝟙 _ ≫ G.map ((Join.inclLeft I B).map f) ≫ 𝟙 _
    rw [Category.comp_id, Category.id_comp]
    rfl
  | right x y f =>
    change _ = 𝟙 _ ≫ G.map ((Join.inclRight I B).map f) ≫ 𝟙 _
    rw [Category.comp_id, Category.id_comp]
    rfl
  | edge x y =>
    change _ = 𝟙 _ ≫ G.map (Join.edge x y) ≫ 𝟙 _
    rw [Category.comp_id, Category.id_comp]
    rfl

private theorem cocone_eq_of_components {F : I ⥤ C} {c d : Cocone F} (h : c.pt = d.pt)
    (w : ∀ i, c.ι.app i ≫ eqToHom h = d.ι.app i) : c = d := by
  obtain ⟨x, f⟩ := c
  obtain ⟨y, g⟩ := d
  change x = y at h
  subst y
  congr 1
  apply NatTrans.ext
  funext i
  simpa only [eqToHom_refl, Category.comp_id] using w i

private theorem cocone_hom_eqToHom {F : I ⥤ C} {c d : Cocone F} (h : c = d) :
    (eqToHom h).hom = eqToHom (congrArg Cocone.pt h) := by
  subst d
  rfl

private theorem coconeFamilyOfJoin_extension {F : I ⥤ C} (H : B ⥤ Cocone F) :
    coconeFamilyOfJoin (coconeJoinExtension H) = H := by
  have hObj (b : B) : (coconeFamilyOfJoin (coconeJoinExtension H)).obj b = H.obj b := by
    refine cocone_eq_of_components rfl fun i ↦ ?_
    change (H.obj b).ι.app i ≫ 𝟙 _ = _
    exact Category.comp_id _
  refine CategoryTheory.Functor.ext hObj ?_
  intro a b f
  apply CoconeMorphism.ext
  rw [Cocone.category_comp_hom, Cocone.category_comp_hom, cocone_hom_eqToHom,
    cocone_hom_eqToHom]
  change (H.map f).hom = 𝟙 _ ≫ (H.map f).hom ≫ 𝟙 _
  rw [Category.comp_id, Category.id_comp]

/-- Ordinary diagrams of cocones are functors on the categorical join with fixed
left restriction. -/
def coconeJoinExtensionEquiv (F : I ⥤ C) (B : Type u) [SmallCategory B] :
    (B ⥤ Cocone F) ≃ { G : I ⋆ B ⥤ C // Join.inclLeft I B ⋙ G = F } :=
  Equiv.ofBijective (fun H ↦ ⟨coconeJoinExtension H, inclLeft_coconeJoinExtension H⟩)
    ⟨fun H K h ↦ by
      have hh := congrArg Subtype.val h
      rw [← coconeFamilyOfJoin_extension H, ← coconeFamilyOfJoin_extension K]
      have h' := congrArg
        (fun (G : I ⋆ B ⥤ C) ↦
          (⟨Join.inclLeft I B ⋙ G, coconeFamilyOfJoin G⟩ :
            Σ F' : I ⥤ C, B ⥤ Cocone F')) hh
      exact eq_of_heq (Sigma.mk.inj_iff.mp h').2,
     fun ⟨G, hG⟩ ↦ by
      subst F
      exact ⟨coconeFamilyOfJoin G, Subtype.ext (coconeJoinExtension_family G)⟩⟩

open LeanFormalizations.Quasicategories (nerveJoinIso nerveJoinIso_inl nerveJoinIso_inr
  nerveJoinIso_naturality)

private theorem bookNerveJoinIso_inl (A D : Type u) [SmallCategory A] [SmallCategory D] :
    simplicialJoinInl _ _ ≫ (nerveJoinIso A D).inv = nerveMap (Join.inclLeft A D) :=
  nerveJoinIso_inl A D

private theorem bookNerveJoinIso_inr (A D : Type u) [SmallCategory A] [SmallCategory D] :
    simplicialJoinInr _ _ ≫ (nerveJoinIso A D).inv = nerveMap (Join.inclRight A D) :=
  nerveJoinIso_inr A D

private def ordinaryNerveMapEquiv (A D : Type u) [SmallCategory A] [SmallCategory D] :
    (A ⥤ D) ≃ (nerve A ⟶ nerve D) :=
  (Functor.equivCatHom A D).trans nerveFunctor.fullyfaithful.homEquiv

private def ordinaryNerveJoinMapEquiv (I B C : Type u)
    [SmallCategory I] [SmallCategory B] [SmallCategory C] :
    (I ⋆ B ⥤ C) ≃ (simplicialJoin (nerve I) (nerve B) ⟶ nerve C) :=
  (ordinaryNerveMapEquiv (I ⋆ B) C).trans ((nerveJoinIso I B).homCongr (Iso.refl _))

private theorem ordinaryNerveJoinMapEquiv_apply (G : I ⋆ B ⥤ C) :
    ordinaryNerveJoinMapEquiv I B C G = (nerveJoinIso I B).inv ≫ nerveMap G := by
  change (nerveJoinIso I B).inv ≫ nerveMap G ≫ 𝟙 _ = _
  rw [Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
private theorem ordinaryNerveJoinMapEquiv_inl (G : I ⋆ B ⥤ C) :
    simplicialJoinInl _ _ ≫ ordinaryNerveJoinMapEquiv I B C G =
      nerveMap (Join.inclLeft I B ⋙ G) := by
  rw [ordinaryNerveJoinMapEquiv_apply, ← Category.assoc, bookNerveJoinIso_inl]
  rfl

private def ordinaryNerveJoinRestrictedEquiv (F : I ⥤ C) (B : Type u)
    [SmallCategory B] :
    { G : I ⋆ B ⥤ C // Join.inclLeft I B ⋙ G = F } ≃
    { q : simplicialJoin (nerve I) (nerve B) ⟶ nerve C //
      simplicialJoinInl _ _ ≫ q = nerveMap F } :=
  (ordinaryNerveJoinMapEquiv I B C).subtypeEquiv fun G ↦ by
    rw [ordinaryNerveJoinMapEquiv_inl]
    exact (ordinaryNerveMapEquiv I C).injective.eq_iff.symm

private def nerveCoconeJoin (F : I ⥤ C) :
    simplicialJoin (nerve I) (nerve (Cocone F)) ⟶ nerve C :=
  (nerveJoinIso I (Cocone F)).inv ≫ nerveMap (coconeJoinEvaluation F)

set_option backward.isDefEq.respectTransparency false in
private theorem inl_nerveCoconeJoin (F : I ⥤ C) :
    simplicialJoinInl _ _ ≫ nerveCoconeJoin F = nerveMap F := by
  rw [nerveCoconeJoin, ← Category.assoc, bookNerveJoinIso_inl]
  rfl

/-- The canonical map from the nerve of ordinary cocones on `F` to the
simplicial undercategory of its nerve diagram. -/
def nerveCoconeComparison (F : I ⥤ C) :
    nerve (Cocone F) ⟶ simplicialUndercategory (nerveMap F) :=
  (simplicialUndercategoryHomEquiv _ _).symm ⟨nerveCoconeJoin F, inl_nerveCoconeJoin F⟩

set_option backward.isDefEq.respectTransparency false in
/-- The comparison projects to the nerve of the ordinary cocone-point functor. -/
@[reassoc]
theorem nerveCoconeComparison_projection (F : I ⥤ C) :
    nerveCoconeComparison F ≫ simplicialUndercategoryProjection _ =
      nerveMap (Cocone.forget F) := by
  rw [simplicialUndercategoryProjection_homEquiv, nerveCoconeComparison,
    Equiv.apply_symm_apply]
  change simplicialJoinInr _ _ ≫ ((nerveJoinIso I (Cocone F)).inv ≫
    nerveMap (coconeJoinEvaluation F)) = _
  rw [← Category.assoc, bookNerveJoinIso_inr]
  rfl

private def nerveCoconeProbeEquiv (F : I ⥤ C) (B : Type u) [SmallCategory B] :
    (nerve B ⟶ nerve (Cocone F)) ≃ (nerve B ⟶ simplicialUndercategory (nerveMap F)) :=
  (ordinaryNerveMapEquiv B (Cocone F)).symm.trans
    ((coconeJoinExtensionEquiv F B).trans ((ordinaryNerveJoinRestrictedEquiv F B).trans
      (simplicialUndercategoryHomEquiv _ _).symm))

set_option backward.isDefEq.respectTransparency false in
private theorem nerveCoconeProbeEquiv_apply (F : I ⥤ C) (H : B ⥤ Cocone F) :
    nerveCoconeProbeEquiv F B (nerveMap H) = nerveMap H ≫ nerveCoconeComparison F := by
  apply (simplicialUndercategoryHomEquiv _ _).injective
  apply Subtype.ext
  change (simplicialUndercategoryHomEquiv _ _
    ((simplicialUndercategoryHomEquiv _ _).symm
      ((ordinaryNerveJoinRestrictedEquiv F B)
        ((coconeJoinExtensionEquiv F B) ((ordinaryNerveMapEquiv B (Cocone F)).symm
          ((ordinaryNerveMapEquiv B (Cocone F)) H)))))).val = _
  rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply,
    simplicialUndercategoryHomEquiv_naturality, nerveCoconeComparison, Equiv.apply_symm_apply]
  change ordinaryNerveJoinMapEquiv I B C (coconeJoinExtension H) =
    simplicialJoinBifunctor.map (𝟙 (nerve I) ×ₘ nerveMap H) ≫ nerveCoconeJoin F
  rw [ordinaryNerveJoinMapEquiv_apply, nerveCoconeJoin]
  have h := nerveJoinIso_naturality (𝟭 I) H
  rw [show nerveMap (𝟭 I) = 𝟙 (nerve I) by rfl] at h
  have h' : (nerveJoinIso I B).inv ≫ nerveMap (Join.mapPair (𝟭 I) H) =
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (nerve I) ×ₘ nerveMap H) ≫
        (nerveJoinIso I (Cocone F)).inv := by
    apply (cancel_epi (nerveJoinIso I B).hom).mp
    rw [Iso.hom_inv_id_assoc, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  change ((nerveJoinIso I B).inv ≫ nerveMap (Join.mapPair (𝟭 I) H)) ≫
      nerveMap (coconeJoinEvaluation F) = _
  rw [h', Category.assoc]
  rfl

private theorem nerveCoconeComparison_bijective_probe (F : I ⥤ C) (B : Type u)
    [SmallCategory B] : Function.Bijective (fun f : nerve B ⟶ nerve (Cocone F) ↦
      f ≫ nerveCoconeComparison F) := by
  have he (f : nerve B ⟶ nerve (Cocone F)) :
      nerveCoconeProbeEquiv F B f = f ≫ nerveCoconeComparison F := by
    obtain ⟨H, rfl⟩ := (ordinaryNerveMapEquiv B (Cocone F)).surjective f
    exact nerveCoconeProbeEquiv_apply F H
  simp only [← he]
  exact (nerveCoconeProbeEquiv F B).bijective

instance (F : I ⥤ C) : IsIso (nerveCoconeComparison F) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
  rintro ⟨⟨n⟩⟩
  apply (CategoryTheory.isIso_iff_bijective _).2
  let e := SSet.stdSimplex.isoNerve.{u} n
  have h := nerveCoconeComparison_bijective_probe F (ULift.{u} (Fin (n + 1)))
  have h' : Function.Bijective (fun f : (Δ[n] : SSet.{u}) ⟶ nerve (Cocone F) ↦
      f ≫ nerveCoconeComparison F) := by
    constructor
    · intro f g hfg
      apply (cancel_epi e.inv).mp
      apply h.injective
      simpa only [Category.assoc] using congrArg (e.inv ≫ ·) hfg
    · intro f
      obtain ⟨g, hg⟩ := h.surjective (e.inv ≫ f)
      change g ≫ nerveCoconeComparison F = e.inv ≫ f at hg
      refine ⟨e.hom ≫ g, ?_⟩
      change (e.hom ≫ g) ≫ nerveCoconeComparison F = f
      rw [Category.assoc, hg, Iso.hom_inv_id_assoc]
  let E := (SSet.yonedaEquiv (X := nerve (Cocone F)) (n := ⦋n⦌)).symm
  let D := SSet.yonedaEquiv (X := simplicialUndercategory (nerveMap F)) (n := ⦋n⦌)
  have hc := D.bijective.comp (h'.comp E.bijective)
  have hcomp : ((nerveCoconeComparison F).app (op ⦋n⦌)) =
      D ∘ (fun f ↦ f ≫ nerveCoconeComparison F) ∘ E := by
    ext x
    change _ = D (E x ≫ nerveCoconeComparison F)
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rw [hcomp]
  exact hc

/-- The nerve of the category of ordinary cocones is the Book undercategory of
the nerve diagram. -/
def nerveCoconeIso (F : I ⥤ C) :
    nerve (Cocone F) ≅ simplicialUndercategory (nerveMap F) :=
  asIso (nerveCoconeComparison F)

/-- The forward isomorphism is the comparison constructed from cocone evaluation. -/
theorem nerveCoconeIso_hom (F : I ⥤ C) :
    (nerveCoconeIso F).hom = nerveCoconeComparison F := by
  unfold nerveCoconeIso
  rfl

/-- The actual right-cone diagram corresponding to an ordinary cocone. -/
def nerveCoconeDiagram {F : I ⥤ C} (c : Cocone F) :
    simplicialJoin (nerve I) Δ[0] ⟶ nerve C :=
  (simplicialUndercategoryVertexEquiv (nerveMap F)
    ((nerveCoconeComparison F).app (op ⦋0⦌) (nerveEquiv.symm c))).val

/-- The diagram is the right cone represented by the image of the cocone vertex. -/
theorem nerveCoconeDiagram_eq_vertexEquiv {F : I ⥤ C} (c : Cocone F) :
    nerveCoconeDiagram c = (simplicialUndercategoryVertexEquiv (nerveMap F)
      ((nerveCoconeIso F).hom.app (op ⦋0⦌) (nerveEquiv.symm c))).val := by
  rw [nerveCoconeIso_hom]
  unfold nerveCoconeDiagram
  rfl

private theorem nerveCoconeDiagram_homEquiv {F : I ⥤ C} (c : Cocone F) :
    nerveCoconeDiagram c = (simplicialUndercategoryHomEquiv (nerveMap F) _
      (SSet.yonedaEquiv.symm ((nerveCoconeComparison F).app (op ⦋0⦌) (nerveEquiv.symm c)))).val := by
  unfold nerveCoconeDiagram
  apply congrArg Subtype.val
  apply (simplicialUndercategoryVertexEquiv (nerveMap F)).symm.injective
  rw [Equiv.symm_apply_apply, simplicialUndercategoryVertexEquiv_symm_apply,
    Equiv.symm_apply_apply, Equiv.apply_symm_apply]

/-- The ordinary cocone diagram extends the original nerve diagram. -/
@[reassoc]
theorem nerveCoconeDiagram_inl {F : I ⥤ C} (c : Cocone F) :
    simplicialJoinInl _ _ ≫ nerveCoconeDiagram c = nerveMap F :=
  (simplicialUndercategoryVertexEquiv (nerveMap F)
    ((nerveCoconeComparison F).app (op ⦋0⦌) (nerveEquiv.symm c))).property

set_option backward.isDefEq.respectTransparency false in
/-- The right vertex of the ordinary cocone diagram is the actual ordinary apex. -/
@[reassoc]
theorem nerveCoconeDiagram_inr {F : I ⥤ C} (c : Cocone F) :
    simplicialJoinInr _ _ ≫ nerveCoconeDiagram c =
      SSet.yonedaEquiv.symm (nerveEquiv.symm c.pt) := by
  have h := SSet.yonedaEquiv_symm_comp (X := nerve (Cocone F)) (n := ⦋0⦌)
    (nerveEquiv.symm c) (nerveCoconeComparison F)
  rw [nerveCoconeDiagram_homEquiv, ← simplicialUndercategoryProjection_homEquiv,
    ← h, Category.assoc, nerveCoconeComparison_projection, SSet.yonedaEquiv_symm_comp]
  exact congrArg SSet.yonedaEquiv.symm (nerveMap_app_mk₀ (Cocone.forget F) c)

private abbrev pointCategory := ULift.{u} (Fin 1)

private theorem isoNerve_zero_inv_comp_nerveVertex (A : Type u) [SmallCategory A] (a : A) :
    (SSet.stdSimplex.isoNerve.{u} 0).inv ≫ SSet.yonedaEquiv.symm (nerveEquiv.symm a) =
      nerveMap ((Functor.const (pointCategory.{u})).obj a) := by
  apply (cancel_epi (SSet.stdSimplex.isoNerve.{u} 0).hom).mp
  rw [Iso.hom_inv_id_assoc]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  refine ((SSet.yonedaEquiv (X := nerve A) (n := ⦋0⦌)).apply_symm_apply _).trans ?_
  apply ComposableArrows.ext₀
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem nerveCoconeDiagram_on_join {F : I ⥤ C} (c : Cocone F) :
    simplicialJoinBifunctor.map (𝟙 (nerve I) ×ₘ (SSet.stdSimplex.isoNerve.{u} 0).inv) ≫
      nerveCoconeDiagram c =
    (nerveJoinIso I (pointCategory.{u})).inv ≫
      nerveMap (coconeJoinExtension ((Functor.const (pointCategory.{u})).obj c)) := by
  have h := SSet.yonedaEquiv_symm_comp (X := nerve (Cocone F)) (n := ⦋0⦌)
    (nerveEquiv.symm c) (nerveCoconeComparison F)
  rw [nerveCoconeDiagram_homEquiv, ← simplicialUndercategoryHomEquiv_naturality,
    ← h, ← Category.assoc, isoNerve_zero_inv_comp_nerveVertex,
    ← nerveCoconeProbeEquiv_apply]
  change (simplicialUndercategoryHomEquiv _ _
    ((simplicialUndercategoryHomEquiv _ _).symm
      ((ordinaryNerveJoinRestrictedEquiv F (pointCategory.{u}))
        ((coconeJoinExtensionEquiv F (pointCategory.{u}))
          ((ordinaryNerveMapEquiv (pointCategory.{u}) (Cocone F)).symm
            ((ordinaryNerveMapEquiv (pointCategory.{u}) (Cocone F)) _)))))).val = _
  rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  apply ordinaryNerveJoinMapEquiv_apply

/-- The edge in the right cone from the vertex named by `i` to the cone point. -/
def ordinaryNerveCoconeLeg (i : I) :
    Δ[1] ⟶ simplicialJoin (nerve I) Δ[0] :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (Join.edge i (ULift.up 0 : pointCategory.{u}))) ≫
    (nerveJoinIso I (pointCategory.{u})).hom ≫
    simplicialJoinBifunctor.map (𝟙 (nerve I) ×ₘ (SSet.stdSimplex.isoNerve.{u} 0).inv)

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation on the cone edge gives the literal ordinary cocone leg. -/
theorem nerveCoconeDiagram_leg {F : I ⥤ C} (c : Cocone F) (i : I) :
    SSet.yonedaEquiv (ordinaryNerveCoconeLeg i ≫ nerveCoconeDiagram c) =
      ComposableArrows.mk₁ (c.ι.app i) := by
  let t : (nerve (I ⋆ pointCategory.{u})) _⦋1⦌ :=
    ComposableArrows.mk₁ (Join.edge i (ULift.up 0 : pointCategory.{u}))
  have h : ordinaryNerveCoconeLeg i ≫ nerveCoconeDiagram c =
      SSet.yonedaEquiv.symm t ≫ nerveMap (coconeJoinExtension ((Functor.const _).obj c)) := by
    change (SSet.yonedaEquiv.symm t ≫ _ ≫ _) ≫ nerveCoconeDiagram c = _
    rw [Category.assoc]
    rw [Category.assoc (nerveJoinIso I (pointCategory.{u})).hom]
    rw [nerveCoconeDiagram_on_join, Iso.hom_inv_id_assoc]
  rw [h, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  exact nerveMap_app_mk₁ _ _


private theorem nerveCoconeIso_initial_iff {F : I ⥤ C} (c : Cocone F) :
    LeanFormalizations.Quasicategories.IsInitial (nerve (Cocone F)) (nerveEquiv.symm c) ↔
      IsInfinityColimit (nerveMap F)
        ((nerveCoconeComparison F).app (op ⦋0⦌) (nerveEquiv.symm c)) := by
  let e := nerveCoconeIso F
  change _ ↔ LeanFormalizations.Quasicategories.IsInitial _
    (e.hom.app (op ⦋0⦌) (nerveEquiv.symm c))
  constructor
  · intro h
    exact LeanFormalizations.Quasicategories.IsFinal.map_iso h (SSet.opFunctor.mapIso e)
  · intro h
    have h' := LeanFormalizations.Quasicategories.IsFinal.map_iso h
      (SSet.opFunctor.mapIso e.symm)
    change LeanFormalizations.Quasicategories.IsInitial (nerve (Cocone F))
      ((e.hom ≫ e.inv).app (op ⦋0⦌) (nerveEquiv.symm c)) at h'
    rwa [Iso.hom_inv_id] at h'

/-- An ordinary cocone is colimiting exactly when its actual right-cone diagram
in the ordinary nerve is a Book colimit diagram. -/
theorem isColimitDiagram_nerveCoconeDiagram_iff {F : I ⥤ C} (c : Cocone F) :
    IsColimitDiagram (nerveCoconeDiagram c) ↔ Nonempty (IsColimit c) :=
  (isInfinityColimit_iff_isColimitDiagram _ _).symm.trans
    ((nerveCoconeIso_initial_iff c).symm.trans
      ((isInitial_nerve_iff_nonempty_isInitial c).trans
        ⟨Nonempty.map c.isColimitEquivIsInitial.symm, Nonempty.map c.isColimitEquivIsInitial⟩))

end

end HigherToposTheory
