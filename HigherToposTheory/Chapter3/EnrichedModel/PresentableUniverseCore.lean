module

public import Mathlib.CategoryTheory.Functor.KanExtension.DenseIff
public import Mathlib.CategoryTheory.Functor.KanExtension.DenseAtYoneda
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Opposites
public import Mathlib.CategoryTheory.Limits.Preserves.Ulift
public import Mathlib.CategoryTheory.Limits.Preserves.Yoneda
public import Mathlib.CategoryTheory.Limits.Types.PreservesLimit
public import Mathlib.CategoryTheory.Presentable.Dense
public import Mathlib.CategoryTheory.Presentable.OrthogonalReflection
public import Mathlib.CategoryTheory.Presentable.Presheaf
public import Mathlib.CategoryTheory.Presentable.Type

/-!
# The presentable core of an ordinary universe enlargement

The original category embeds by restricted Yoneda into larger presheaves on
its small category of `κ`-presentable objects. The target consists of presheaves
that send the core's colimits of size less than `κ` to limits, as in Low's
construction of accessible universe extensions.
-/

public section

open CategoryTheory Limits Opposite Presheaf

namespace HigherToposTheory.PresentableUniverseCore

universe w v u

noncomputable section

variable (C : Type u) [Category.{w} C] (κ : Cardinal.{w}) [Fact κ.IsRegular]
  [IsCardinalLocallyPresentable C κ]

/-- An original-small category equivalent to the full subcategory of
`κ`-presentable objects. -/
abbrev Core := SmallModel.{w} (isCardinalPresentable C κ).FullSubcategory

/-- The core's full inclusion in the original category. -/
abbrev inclusion : Core C κ ⥤ C :=
  (equivSmallModel.{w} (isCardinalPresentable C κ).FullSubcategory).inverse ⋙
    (isCardinalPresentable C κ).ι

/-- The small core admits colimits indexed by categories with fewer than `κ` arrows. -/
theorem hasColimitsOfShape_core {I : Type w} [SmallCategory I]
    (hI : HasCardinalLT (Arrow I) κ) : HasColimitsOfShape I (Core C κ) := by
  let := isClosedUnderColimitsOfShape_isCardinalPresentable C hI
  exact Adjunction.hasColimitsOfShape_of_equivalence
    (equivSmallModel.{w} (isCardinalPresentable C κ).FullSubcategory).inverse

/-- The source presentability bound also bounds the colimits computed by the core. -/
theorem preservesColimitsOfShape_inclusion {I : Type w} [SmallCategory I]
    (hI : HasCardinalLT (Arrow I) κ) : PreservesColimitsOfShape I (inclusion C κ) := by
  let := isClosedUnderColimitsOfShape_isCardinalPresentable C hI
  infer_instance

/-- The enlarged presheaves sending all of the core's colimits of size less
than `κ` to limits. -/
def isContinuous : ObjectProperty ((Core C κ)ᵒᵖ ⥤ Type (max w v)) := fun P ↦
  ∀ (I : Type w) [SmallCategory I], HasCardinalLT (Arrow I) κ → PreservesLimitsOfShape Iᵒᵖ P

/-- Restriction of a representable on the original category gives a continuous
presheaf even after lifting its values to the enlarged universe. -/
theorem restrictedULiftYoneda_isContinuous (X : C) :
    isContinuous.{w, v} C κ ((restrictedULiftYoneda.{v} (inclusion C κ)).obj X) := by
  intro I _ hI
  let := preservesColimitsOfShape_inclusion C κ hI
  let := preservesColimitsOfShape_of_equiv (opOpEquivalence I).symm (inclusion C κ)
  let := preservesLimitsOfShape_op Iᵒᵖ (inclusion C κ)
  change PreservesLimitsOfShape Iᵒᵖ (((inclusion C κ).op ⋙ yoneda.obj X) ⋙ uliftFunctor.{v, w})
  infer_instance

/-- The actual comparison into the enlarged continuous presheaves. -/
def toContinuousPresheaves : C ⥤ (isContinuous.{w, v} C κ).FullSubcategory :=
  (isContinuous.{w, v} C κ).lift (restrictedULiftYoneda.{v} (inclusion C κ))
    (restrictedULiftYoneda_isContinuous C κ)

/-- The comparison is fully faithful since the original presentable core is dense. -/
def fullyFaithful_toContinuousPresheaves : (toContinuousPresheaves.{w, v} C κ).FullyFaithful := by
  unfold toContinuousPresheaves
  exact .ofFullyFaithful _

/-- Old `κ`-filtered colimits already agree in the enlarged presheaf category. -/
theorem preservesColimitsOfShape_toContinuousPresheaves (I : Type w)
    [SmallCategory I] [IsCardinalFiltered I κ] :
    PreservesColimitsOfShape I (toContinuousPresheaves.{w, v} C κ) := by
  let R := restrictedULiftYoneda.{v} (inclusion C κ)
  have hR : PreservesColimitsOfShape I R := by
    apply preservesColimitsOfShape_of_evaluation
    intro X
    let Y := (inclusion C κ).obj X.unop
    have : IsCardinalPresentable Y κ :=
      ((equivSmallModel.{w} (isCardinalPresentable C κ).FullSubcategory).inverse.obj X.unop).property
    let := preservesColimitsOfShape_of_isCardinalPresentable Y κ I
    change PreservesColimitsOfShape I (coyoneda.obj (op Y) ⋙ uliftFunctor.{v, w})
    infer_instance
  let : PreservesColimitsOfShape I (toContinuousPresheaves.{w, v} C κ ⋙
      (isContinuous.{w, v} C κ).ι) := hR
  exact preservesColimitsOfShape_of_reflects_of_preserves
    (toContinuousPresheaves.{w, v} C κ) (isContinuous.{w, v} C κ).ι

private structure BoundedShape (κ : Cardinal.{w}) where
  carrier : Type w
  category : SmallCategory carrier
  bounded : letI := category; HasCardinalLT (Arrow carrier) κ

attribute [local instance] BoundedShape.category

private abbrev EnlargedPresheaf := (Core C κ)ᵒᵖ ⥤ Type (max (w + 1) v)

private def comparisonMaps : MorphismProperty (EnlargedPresheaf.{w, v} C κ) :=
  ⨆ I : BoundedShape κ, ⨆ F : I.carrierᵒᵖ ⥤ (Core C κ)ᵒᵖ,
    MorphismProperty.ofHoms (preservesLimitHomFamily.{max (w + 1) v} F)

private theorem isContinuous_eq_isLocal :
    isContinuous.{w, max (w + 1) v} C κ = (comparisonMaps.{w, v} C κ).isLocal := by
  unfold comparisonMaps
  rw [MorphismProperty.isLocal_iSup]
  ext P
  simp only [iInf_apply, iInf_Prop_eq]
  constructor
  · intro h I
    rw [← Presheaf.preservesLimitsOfShape_eq_isLocal]
    exact h I.carrier I.bounded
  · intro h I cat hI
    have hI' := h (BoundedShape.mk I cat hI)
    rw [← Presheaf.preservesLimitsOfShape_eq_isLocal] at hI'
    exact hI'

private theorem comparisonMaps_presentable {X Y : EnlargedPresheaf.{w, v} C κ} (f : X ⟶ Y)
    (hf : comparisonMaps.{w, v} C κ f) :
    letI : Fact (Cardinal.lift.{max (w + 1) v} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
    IsCardinalPresentable X (Cardinal.lift.{max (w + 1) v} κ) ∧
    IsCardinalPresentable Y (Cardinal.lift.{max (w + 1) v} κ) := by
  let : Fact (Cardinal.lift.{max (w + 1) v} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  simp only [comparisonMaps, MorphismProperty.iSup_iff] at hf
  obtain ⟨I, F, ⟨h⟩⟩ := hf
  let rank := Cardinal.lift.{max (w + 1) v} κ
  have hrepresentable (A : Core C κ) :
      IsCardinalPresentable ((shrinkYoneda.{max (w + 1) v}).obj A) rank := by
    exact isCardinalPresentable_of_iso (uliftYonedaIsoShrinkYoneda.{max (w + 1) v}.app A) rank
  have hI : HasCardinalLT (Arrow I.carrierᵒᵖᵒᵖ) rank := by
    rw [hasCardinalLT_arrow_op_iff, hasCardinalLT_arrow_op_iff]
    simpa [rank, HasCardinalLT] using I.bounded
  have (i : I.carrierᵒᵖᵒᵖ) : IsCardinalPresentable
      ((F.leftOp ⋙ shrinkYoneda.{max (w + 1) v}).obj i) rank := hrepresentable _
  let := h.down
  exact ⟨isCardinalPresentable_of_isColimit _ (colimit.isColimit _) rank hI, hrepresentable _⟩

/-- In a universe that contains the original universe, the continuous
presheaves are locally presentable at the lifted original rank. -/
theorem isCardinalLocallyPresentable_continuousPresheaves :
    letI : Fact (Cardinal.lift.{max (w + 1) v} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
    IsCardinalLocallyPresentable (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory
      (Cardinal.lift.{max (w + 1) v} κ) := by
  let : Fact (Cardinal.lift.{max (w + 1) v} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  rw [isContinuous_eq_isLocal]
  let : (comparisonMaps.{w, v} C κ).IsSmall.{max (w + 1) v} := by
    unfold comparisonMaps
    let : Small.{max (w + 1) v} (BoundedShape κ) :=
      small_of_injective (f := ULift.up.{v}) ULift.up_injective
    let (I : BoundedShape κ) : Small.{max (w + 1) v} (I.carrierᵒᵖ ⥤ (Core C κ)ᵒᵖ) :=
      small_of_injective (f := ULift.up.{max (w + 1) v}) ULift.up_injective
    exact MorphismProperty.isSmall_iSup _
  refine MorphismProperty.isLocallyPresentable_isLocal _ _ ?_
  intro X Y f hf
  exact comparisonMaps_presentable.{w, v} C κ f hf

private def inclusionCompRestrictedULiftYonedaIso :
    inclusion C κ ⋙ restrictedULiftYoneda.{v} (inclusion C κ) ≅
      uliftYoneda.{v} (C := Core C κ) := by
  let i := inclusion C κ
  let ff := Functor.FullyFaithful.ofFullyFaithful i
  refine NatIso.ofComponents (fun X ↦ NatIso.ofComponents
    (fun Y ↦ Equiv.toIso (Equiv.ulift.trans (ff.homEquiv.symm.trans Equiv.ulift.symm))) ?_) ?_
  · intro X Y f
    ext g
    change ULift.up (ff.preimage (i.map f.unop ≫ g.down)) =
      ULift.up (f.unop ≫ ff.preimage g.down)
    apply congrArg ULift.up
    apply ff.map_injective
    rw [ff.map_preimage, i.map_comp, ff.map_preimage]
  · intro X Y f
    ext Z g
    change ULift.up (ff.preimage (g.down ≫ i.map f)) =
      ULift.up (ff.preimage g.down ≫ f)
    apply congrArg ULift.up
    apply ff.map_injective
    rw [ff.map_preimage, i.map_comp, ff.map_preimage]

private def coreColimitOfDenseComp {K A B : Type*}
    [Category* K] [Category* A] [Category* B] (G : K ⥤ A) (H : A ⥤ B) [H.Full] [H.Faithful]
    [(G ⋙ H).IsDense] (X : A) :
    (ObjectProperty.ofObj G.obj).ColimitOfShape (CostructuredArrow (G ⋙ H) (H.obj X)) X := by
  let E := G ⋙ H
  let ff := Functor.FullyFaithful.ofFullyFaithful H
  let F := CostructuredArrow.proj E (H.obj X) ⋙ G
  let c : Cocone F := Cocone.mk X
    { app := fun j ↦ ff.preimage j.hom
      naturality := by
        intro j k e
        apply ff.map_injective
        change H.map (F.map e ≫ ff.preimage k.hom) = H.map (ff.preimage j.hom ≫ 𝟙 X)
        rw [Category.comp_id, H.map_comp, ff.map_preimage, ff.map_preimage]
        exact CostructuredArrow.w e }
  have hc : IsColimit (H.mapCocone c) :=
    (E.denseAt (H.obj X)).ofIsoColimit (Cocone.ext (Iso.refl _) (fun j ↦ by
      simp [c, Functor.LeftExtension.coconeAt]))
  exact { diag := F
          ι := c.ι
          isColimit := isColimitOfReflects H hc
          prop_diag_obj := fun j ↦ ObjectProperty.ofObj_apply G.obj j.left }

private theorem isStrongGenerator_of_dense_comp {K A B : Type*}
    [Category* K] [Category* A] [Category* B] (G : K ⥤ A) (H : A ⥤ B) [H.Full] [H.Faithful]
    [(G ⋙ H).IsDense] : (ObjectProperty.ofObj G.obj).IsStrongGenerator :=
  ObjectProperty.IsStrongGenerator.mk_of_exists_colimitsOfShape fun X ↦
    ⟨_, inferInstance, ⟨coreColimitOfDenseComp G H X⟩⟩

/-- The original rank-presentable core strongly generates the original category. -/
theorem isStrongGenerator_core : (ObjectProperty.ofObj (inclusion C κ).obj).IsStrongGenerator := by
  let : ((inclusion C κ) ⋙ 𝟭 C).IsDense := inferInstance
  exact isStrongGenerator_of_dense_comp (inclusion C κ) (𝟭 C)

/-- The same small core strongly generates the enlarged continuous presheaves. -/
theorem isStrongGenerator_coreImage :
    (ObjectProperty.ofObj (inclusion C κ ⋙ toContinuousPresheaves.{w, v} C κ).obj).IsStrongGenerator := by
  let G := inclusion C κ ⋙ toContinuousPresheaves.{w, v} C κ
  let H := (isContinuous.{w, v} C κ).ι
  have : (G ⋙ H).IsDense := Functor.IsDense.of_iso (inclusionCompRestrictedULiftYonedaIso.{w, v} C κ).symm
  exact isStrongGenerator_of_dense_comp G H

/-- The images of the original core objects are presentable at the same lifted rank. -/
theorem isCardinalPresentable_coreImage (A : Core C κ) :
    letI : Fact (Cardinal.lift.{max (w + 1) v} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
    IsCardinalPresentable ((inclusion C κ ⋙ toContinuousPresheaves.{w, max (w + 1) v} C κ).obj A)
      (Cardinal.lift.{max (w + 1) v} κ) := by
  let rank := Cardinal.lift.{max (w + 1) v} κ
  let : Fact rank.IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  let G := inclusion C κ ⋙ toContinuousPresheaves.{w, max (w + 1) v} C κ
  let H := (isContinuous.{w, max (w + 1) v} C κ).ι
  have : H.IsCardinalAccessible rank := by
    dsimp only [H]
    rw [isContinuous_eq_isLocal]
    exact MorphismProperty.isCardinalAccessible_ι_isLocal _ _
      (fun {_ _} f hf ↦ comparisonMaps_presentable.{w, v} C κ f hf)
  have : IsCardinalPresentable (H.obj (G.obj A)) rank :=
    isCardinalPresentable_of_iso
      ((inclusionCompRestrictedULiftYonedaIso.{w, max (w + 1) v} C κ).symm.app A) rank
  let ff := Functor.FullyFaithful.ofFullyFaithful H
  let e : coyoneda.obj (op (G.obj A)) ≅ H ⋙ coyoneda.obj (op (H.obj (G.obj A))) :=
    NatIso.ofComponents (fun _ ↦ Equiv.toIso ff.homEquiv) (by
      intro X Y f
      ext g
      exact H.map_comp _ _)
  exact Functor.isCardinalAccessible_of_natIso e.symm rank

private def coreCoyonedaIso (P : (isContinuous.{w, v} C κ).FullSubcategory) :
    (inclusion C κ ⋙ toContinuousPresheaves.{w, v} C κ).op ⋙ coyoneda.flip.obj P ≅ P.obj := by
  let G := inclusion C κ ⋙ toContinuousPresheaves.{w, v} C κ
  let H := (isContinuous.{w, v} C κ).ι
  let ff := Functor.FullyFaithful.ofFullyFaithful H
  let e : G ⋙ H ≅ uliftYoneda.{v} := inclusionCompRestrictedULiftYonedaIso.{w, v} C κ
  refine NatIso.ofComponents (fun X ↦ Equiv.toIso
    (ff.homEquiv.trans ((Iso.homCongr (e.app X.unop) (Iso.refl (H.obj P))).trans uliftYonedaEquiv))) ?_
  intro X Y f
  ext g
  change uliftYonedaEquiv ((e.app Y.unop).inv ≫ H.map (G.map f.unop ≫ g) ≫ 𝟙 _) =
    P.obj.map f (uliftYonedaEquiv ((e.app X.unop).inv ≫ H.map g ≫ 𝟙 _))
  rw [Category.comp_id, Category.comp_id, H.map_comp, ← Category.assoc]
  change uliftYonedaEquiv ((e.inv.app Y.unop ≫ (G ⋙ H).map f.unop) ≫ H.map g) = _
  rw [← e.inv.naturality f.unop, Category.assoc]
  exact (uliftYonedaEquiv_naturality _ _).symm

/-- The image of a colimit with fewer than `κ` arrows in the small core is
still a colimit in the enlarged continuous presheaves. -/
theorem preservesColimitsOfShape_coreImage {I : Type w} [SmallCategory I]
    (hI : HasCardinalLT (Arrow I) κ) :
    PreservesColimitsOfShape I (inclusion C κ ⋙ toContinuousPresheaves.{w, v} C κ) := by
  let G := inclusion C κ ⋙ toContinuousPresheaves.{w, v} C κ
  constructor
  intro D
  constructor
  intro c hc
  refine ⟨isColimitOfOp ?_⟩
  apply isLimitOfReflects coyoneda
  apply evaluationJointlyReflectsLimits
  intro P
  change IsLimit ((G.op ⋙ coyoneda.flip.obj P).mapCone c.op)
  let : PreservesLimitsOfShape Iᵒᵖ P.obj := P.property I hI
  let := preservesLimitsOfShape_of_natIso (coreCoyonedaIso C κ P).symm (J := Iᵒᵖ)
  exact isLimitOfPreserves _ hc.op

/-- The representables over each continuous presheaf form a category filtered
at the lifted rank. Every smaller diagram of representables has a cocone
obtained from its colimit in the original core. -/
theorem isCardinalFiltered_coreImage (P : (isContinuous.{w, v} C κ).FullSubcategory) :
    letI : Fact (Cardinal.lift.{v} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
    IsCardinalFiltered (CostructuredArrow (inclusion C κ ⋙ toContinuousPresheaves.{w, v} C κ) P)
      (Cardinal.lift.{v} κ) := by
  let : Fact (Cardinal.lift.{v} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  let G := inclusion C κ ⋙ toContinuousPresheaves.{w, v} C κ
  constructor
  intro I _ D hI
  have hI₀ : HasCardinalLT (Arrow I) κ := (hasCardinalLT_lift_iff (Arrow I) κ).1 hI
  let : Small.{w} (Arrow I) := hI₀.small
  let : Small.{w} I := small_of_small_arrow I
  let : LocallySmall.{w} I := locallySmall_of_small_arrow I
  let J := ShrinkHoms.{w} (Shrink.{w} I)
  let e : I ≌ J := (Shrink.equivalence.{w} I).trans (ShrinkHoms.equivalence.{w} (Shrink.{w} I))
  have hJ : HasCardinalLT (Arrow J) κ := by simpa [J] using hI₀
  let F := e.inverse ⋙ D
  let d := F ⋙ CostructuredArrow.proj G P
  let := hasColimitsOfShape_core C κ hJ
  let := preservesColimitsOfShape_coreImage.{w, v} C κ hJ
  let t : Cocone (d ⋙ G) := Cocone.mk P
    { app := fun j ↦ (F.obj j).hom
      naturality := by
        intro j k f
        change G.map (d.map f) ≫ (F.obj k).hom = (F.obj j).hom ≫ 𝟙 P
        rw [Category.comp_id]
        exact CostructuredArrow.w (F.map f) }
  let hc := isColimitOfPreserves G (colimit.isColimit d)
  let c : Cocone F := Cocone.mk (CostructuredArrow.mk (hc.desc t))
    { app := fun j ↦ CostructuredArrow.homMk (colimit.ι d j) (hc.fac t j)
      naturality := by
        intro j k f
        ext
        change d.map f ≫ colimit.ι d k = colimit.ι d j ≫ 𝟙 _
        rw [Category.comp_id, colimit.w] }
  exact ⟨(Cocone.equivalenceOfReindexing e.symm (Iso.refl _)).inverse.obj c⟩

/-- Every enlarged continuous presheaf is a lifted-rank filtered colimit of
images of the original presentable core. -/
theorem exists_cardinalFilteredCoreImagePresentation
    (P : (isContinuous.{w, v} C κ).FullSubcategory) :
    letI : Fact (Cardinal.lift.{v} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
    ∃ (I : Type (max w v)) (_ : SmallCategory I) (_ : IsCardinalFiltered I (Cardinal.lift.{v} κ)),
      Nonempty (ObjectProperty.ColimitOfShape
        (ObjectProperty.ofObj (inclusion C κ ⋙ toContinuousPresheaves.{w, v} C κ).obj) I P) := by
  let rank := Cardinal.lift.{v} κ
  let : Fact rank.IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  let G := inclusion C κ ⋙ toContinuousPresheaves.{w, v} C κ
  let H := (isContinuous.{w, v} C κ).ι
  let : (G ⋙ H).IsDense := Functor.IsDense.of_iso (inclusionCompRestrictedULiftYonedaIso.{w, v} C κ).symm
  let : IsCardinalFiltered (CostructuredArrow G P) rank := isCardinalFiltered_coreImage C κ P
  let J := CostructuredArrow (G ⋙ H) (H.obj P)
  let : IsCardinalFiltered J rank :=
    IsCardinalFiltered.of_equivalence rank (CostructuredArrow.post G H P).asEquivalence
  let e : J ≌ AsSmall.{max w v} J := AsSmall.equiv
  exact ⟨AsSmall.{max w v} J, inferInstance, IsCardinalFiltered.of_equivalence rank e,
    ⟨(coreColimitOfDenseComp G H P).reindex e.inverse⟩⟩

end

end HigherToposTheory.PresentableUniverseCore
