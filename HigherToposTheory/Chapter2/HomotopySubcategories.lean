module

public import HigherToposTheory.Chapter1.FullSubcategory
public import LeanFormalizations.Quasicategories.EquivalenceCore
public import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration
public import Mathlib.CategoryTheory.Widesubcategory

import HigherToposTheory.Chapter2.NerveInnerFibrations
import all HigherToposTheory.Chapter2.NCategories
import all LeanFormalizations.Quasicategories.NerveJoin
import LeanFormalizations.Quasicategories.SimplicialSubcomplexPullbacks

/-!
# Subcategories specified in the homotopy category

[HTT §1.2.11, printed p. 44](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=62).
Pulling the nerve of a subcategory of the ordinary homotopy category
back along the nerve unit gives an actual simplicial subcomplex. For a
wide subcategory, which contains every object and restricts morphisms,
membership is the condition on the homotopy classes of all edges.

An ordinary full inclusion gives the existing Book full subcategory.
Restricting to isomorphisms gives the equivalence core of a quasicategory.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

variable {C : SSet.{u}} {D : Type u} [Category.{u} D]

/-- The nerve pullback along the inclusion into the ordinary homotopy category. -/
noncomputable abbrev homotopySubcategoryPullback (F : D ⥤ C.HomotopyCategory) : SSet.{u} :=
  pullback (nerveAdjunction.unit.app C) (nerveMap F)

/-- The simplicial subset whose image under the nerve unit lies in the
nerve of the specified subcategory. -/
@[expose]
noncomputable def homotopySubcategory (F : D ⥤ C.HomotopyCategory) : C.Subcomplex :=
  (Subcomplex.range (nerveMap F)).preimage (nerveAdjunction.unit.app C)

private noncomputable def nerveRangeIso (F : D ⥤ C.HomotopyCategory) [F.Faithful]
    (hF : Function.Injective F.obj) : nerve D ≅ (Subcomplex.range (nerveMap F) : SSet.{u}) :=
  letI : Mono (nerveMap F) := LeanFormalizations.Quasicategories.nerveMap_mono_of_injective F hF
  asIso (Subcomplex.toRange (nerveMap F))

private theorem homotopySubcategory_isPullback (F : D ⥤ C.HomotopyCategory) [F.Faithful]
    (hF : Function.Injective F.obj) :
    IsPullback (homotopySubcategory F).ι
      ((Subcomplex.range (nerveMap F)).fromPreimage (nerveAdjunction.unit.app C) ≫
        (nerveRangeIso F hF).inv) (nerveAdjunction.unit.app C) (nerveMap F) := by
  let U : C ⟶ nerve C.HomotopyCategory := nerveAdjunction.unit.app C
  let R := Subcomplex.range (nerveMap F)
  let e := nerveRangeIso F hF
  change IsPullback (R.preimage U).ι (R.fromPreimage U ≫ e.inv) U (nerveMap F)
  refine (R.isPullback_fromPreimage U).flip.of_iso'
    (Iso.refl _) (Iso.refl _) e (Iso.refl _) ?_ ?_ ?_ ?_
  · exact (Category.id_comp _).trans (Category.comp_id _).symm
  · simp only [Iso.refl_hom, Category.id_comp, Iso.inv_hom_id, Category.assoc, Category.comp_id]
  · exact (Category.id_comp _).trans (Category.comp_id _).symm
  · change e.hom ≫ R.ι = nerveMap F ≫ 𝟙 (nerve C.HomotopyCategory)
    rw [Category.comp_id]
    exact Subcomplex.toRange_ι _

/-- The subcomplex model coincides with the literal pullback. -/
noncomputable def homotopySubcategoryIsoPullback (F : D ⥤ C.HomotopyCategory) [F.Faithful]
    (hF : Function.Injective F.obj) :
    (homotopySubcategory F : SSet.{u}) ≅ homotopySubcategoryPullback F :=
  (homotopySubcategory_isPullback F hF).isoPullback

/-- The comparison with the pullback is over the original simplicial set. -/
@[reassoc (attr := simp)]
theorem homotopySubcategoryIsoPullback_hom_fst (F : D ⥤ C.HomotopyCategory) [F.Faithful]
    (hF : Function.Injective F.obj) :
    (homotopySubcategoryIsoPullback F hF).hom ≫ pullback.fst _ _ =
      (homotopySubcategory F).ι :=
  (homotopySubcategory_isPullback F hF).isoPullback_hom_fst

/-- A subcategory inclusion is an inner fibration, even before asking for
the ambient simplicial set to be a quasicategory. -/
theorem innerFibration_homotopySubcategory_ι (F : D ⥤ C.HomotopyCategory) [F.Faithful]
    (hF : Function.Injective F.obj) : InnerFibration (homotopySubcategory F).ι := by
  rw [← homotopySubcategoryIsoPullback_hom_fst F hF, innerFibration_iff]
  apply innerFibrations.comp_mem
  · exact innerFibrations.of_isIso _
  · exact innerFibrations.pullback_fst _ _ (innerFibration_nerveMap F).mem

/-- The subcategory of a quasicategory supplied by this construction is
a quasicategory. -/
theorem quasicategory_homotopySubcategory [C.Quasicategory]
    (F : D ⥤ C.HomotopyCategory) [F.Faithful] (hF : Function.Injective F.obj) :
    (homotopySubcategory F : SSet.{u}).Quasicategory :=
  letI := innerFibration_homotopySubcategory_ι F hF
  quasicategory_of_innerFibration (homotopySubcategory F).ι

/-- For an ordinary full inclusion the general construction recovers the
Book's vertex-defined full subcategory as the same subcomplex. -/
theorem homotopySubcategory_fullInclusion (P : ObjectProperty C.HomotopyCategory) :
    homotopySubcategory P.ι = fullSubcategory C P := by
  have hi : Function.Injective P.ι.obj := fun _ _ h ↦ ObjectProperty.FullSubcategory.ext h
  let e := homotopySubcategoryIsoPullback P.ι hi ≪≫
    (fullSubcategoryPullbackIso C P).symm
  have he : e.hom ≫ (fullSubcategory C P).ι = (homotopySubcategory P.ι).ι := by
    let e₁ := homotopySubcategoryIsoPullback P.ι hi
    let e₂ := fullSubcategoryPullbackIso C P
    have h₂ : e₂.inv ≫ (fullSubcategory C P).ι = pullback.fst _ _ :=
      (congrArg (e₂.inv ≫ ·) (fullSubcategoryPullbackIso_hom_fst C P)).symm.trans
        (e₂.inv_hom_id_assoc _)
    exact (Category.assoc e₁.hom e₂.inv _).trans
      ((congrArg (e₁.hom ≫ ·) h₂).trans (homotopySubcategoryIsoPullback_hom_fst P.ι hi))
  calc
    _ = Subcomplex.range (homotopySubcategory P.ι).ι :=
      (Subfunctor.range_ι (homotopySubcategory P.ι)).symm
    _ = Subcomplex.range (e.hom ≫ (fullSubcategory C P).ι) := congrArg Subcomplex.range he.symm
    _ = _ := by
      rw [Subcomplex.range_comp, Subcomplex.range_eq_top, Subcomplex.image_top]
      exact Subfunctor.range_ι _

section Wide

variable (C : SSet.{u}) (W : MorphismProperty C.HomotopyCategory) [W.IsMultiplicative]

/-- The subcategory obtained by selecting a class of morphisms of the
homotopy category closed under identities and composition. -/
noncomputable abbrev wideHomotopySubcategory : C.Subcomplex :=
  homotopySubcategory (wideSubcategoryInclusion W)

private theorem mem_nerveRange_wide_iff {n : SimplexCategoryᵒᵖ}
    (σ : (nerve C.HomotopyCategory).obj n) :
    σ ∈ (Subcomplex.range (nerveMap (wideSubcategoryInclusion W))).obj n ↔
      ∀ ⦃a b : Fin (n.unop.len + 1)⦄ (f : a ⟶ b), W (σ.map f) := by
  constructor
  · rintro ⟨r, rfl⟩ a b f
    exact (r.map f).property
  · intro h
    let r : (nerve (WideSubcategory W)).obj n :=
      { obj a := ⟨σ.obj a⟩
        map f := ⟨σ.map f, h f⟩
        map_id a := WideSubcategory.hom_ext W (σ.map_id a)
        map_comp f g := WideSubcategory.hom_ext W (σ.map_comp f g) }
    refine ⟨r, ?_⟩
    change r ⋙ wideSubcategoryInclusion W = σ
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
    intro a b f
    simp [r]
    exact (Category.id_comp _).symm

/-- A simplex of the wide subcategory has all its arrows in the selected
class, as read in the nerve of the actual homotopy category. -/
theorem mem_wideHomotopySubcategory_iff_nerve {n : SimplexCategoryᵒᵖ}
    (x : C.obj n) :
    x ∈ (wideHomotopySubcategory C W).obj n ↔
      ∀ ⦃a b : Fin (n.unop.len + 1)⦄ (f : a ⟶ b),
        W (((nerveAdjunction.unit.app C).app n x).map f) :=
  mem_nerveRange_wide_iff C W _

/-- The wide subcategory contains every vertex. -/
theorem mem_wideHomotopySubcategory_vertex (x : C _⦋0⦌) :
    x ∈ (wideHomotopySubcategory C W).obj (op ⦋0⦌) := by
  apply (mem_wideHomotopySubcategory_iff_nerve C W x).2
  intro a b f
  have h : b = a := @Subsingleton.elim (Fin 1) inferInstance b a
  subst b
  have hf : f = 𝟙 a := Subsingleton.elim _ _
  let s : ComposableArrows C.HomotopyCategory 0 := (nerveAdjunction.unit.app C).app _ x
  change W (s.map f)
  rw [hf, s.map_id]
  exact W.id_mem _

private theorem mem_nerveRange_wide_mk₁_iff {a b : C.HomotopyCategory} (f : a ⟶ b) :
    ComposableArrows.mk₁ f ∈
      (Subcomplex.range (nerveMap (wideSubcategoryInclusion W))).obj (op ⦋1⦌) ↔ W f := by
  constructor
  · intro h
    exact (mem_nerveRange_wide_iff C W _).1 h (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
  · intro h
    let g : (⟨a⟩ : WideSubcategory W) ⟶ ⟨b⟩ := ⟨f, h⟩
    exact ⟨ComposableArrows.mk₁ g, nerveMap_app_mk₁ _ g⟩

private def edgeOfOrdinalArrow {n : SimplexCategory} {a b : Fin (n.len + 1)} (f : a ⟶ b) :
    ⦋1⦌ ⟶ n :=
  let F := ComposableArrows.mk₁ f
  SimplexCategory.Hom.mk ⟨F.obj, fun _ _ h ↦ leOfHom (F.map (homOfLE h))⟩

private theorem nerve_map_edgeOfOrdinalArrow {A : Type u} [Category.{u} A]
    {n : SimplexCategoryᵒᵖ} (σ : (nerve A).obj n) {a b : Fin (n.unop.len + 1)} (f : a ⟶ b) :
    (nerve A).map (edgeOfOrdinalArrow f).op σ = ComposableArrows.mk₁ (σ.map f) := by
  refine ComposableArrows.ext₁ rfl rfl ?_
  let F : Fin 2 ⥤ Fin (n.unop.len + 1) :=
    (SimplexCategory.toCat.map (edgeOfOrdinalArrow f)).toFunctor
  have h : F.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide)) = f :=
    Subsingleton.elim _ _
  change σ.map (F.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))) =
    𝟙 (σ.obj a) ≫ σ.map f ≫ 𝟙 (σ.obj b)
  simp only [h, Category.id_comp, Category.comp_id]
  rfl

/-- The wide subcategory keeps exactly the simplices whose edges represent
morphisms in the chosen class of the homotopy category. -/
theorem mem_wideHomotopySubcategory_iff_edges {n : SimplexCategoryᵒᵖ} (x : C.obj n) :
    x ∈ (wideHomotopySubcategory C W).obj n ↔
      ∀ e : ⦋1⦌ ⟶ n.unop, W (HomotopyCategory.homMk (Edge.mk' (C.map e.op x))) := by
  constructor
  · intro h e
    have he := (wideHomotopySubcategory C W).map e.op h
    change (nerveAdjunction.unit.app C).app (op ⦋1⦌) (C.map e.op x) ∈
      (Subcomplex.range (nerveMap (wideSubcategoryInclusion W))).obj (op ⦋1⦌) at he
    rw [nerveAdjunction_unit_edge] at he
    exact (mem_nerveRange_wide_mk₁_iff C W _).1 he
  · intro h
    apply (mem_wideHomotopySubcategory_iff_nerve C W x).2
    intro a b f
    let e := edgeOfOrdinalArrow f
    let rangeN := Subcomplex.range (nerveMap (wideSubcategoryInclusion W))
    have he : ((nerveAdjunction.unit.app C).app (op ⦋1⦌) (C.map e.op x)) ∈
        rangeN.obj (op ⦋1⦌) := by
      rw [nerveAdjunction_unit_edge]
      exact (mem_nerveRange_wide_mk₁_iff C W _).2 (h e)
    have hNat : (nerveAdjunction.unit.app C).app (op ⦋1⦌) (C.map e.op x) =
        (nerve C.HomotopyCategory).map e.op ((nerveAdjunction.unit.app C).app n x) :=
      NatTrans.naturality_apply _ _ _
    have hFace : (nerve C.HomotopyCategory).map e.op ((nerveAdjunction.unit.app C).app n x) =
        ComposableArrows.mk₁ (((nerveAdjunction.unit.app C).app n x).map f) :=
      nerve_map_edgeOfOrdinalArrow _ f
    have hArrow := (hNat.trans hFace) ▸ he
    exact (mem_nerveRange_wide_mk₁_iff C W _).1 hArrow

end Wide

/-- For a quasicategory, the wide subcategory of invertible morphisms of
its homotopy category gives its equivalence core. -/
theorem wideHomotopySubcategory_isomorphisms_eq_equivalenceCore
    (C : SSet.{u}) [C.Quasicategory] :
    wideHomotopySubcategory C (isomorphisms C.HomotopyCategory) = SSet.equivalenceCore C := by
  ext n x
  rw [mem_wideHomotopySubcategory_iff_edges]
  exact forall_congr' fun e ↦ isIso_homMk_iff_nonempty_invStruct (Edge.mk' (C.map e.op x))

end HigherToposTheory
