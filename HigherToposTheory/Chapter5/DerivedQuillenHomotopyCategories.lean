module

public import HigherToposTheory.Chapter5.CorrespondenceHomotopyCategories
public import HigherToposTheory.Chapter5.DerivedQuillenObjectUniverses
public import HigherToposTheory.Chapter5.ModelNerveHomotopyCategory

/-!
# Nonabelian derived functors and total derived functors

This file proves HTT Remark 5.2.4.7 (April 2017, PDF p. 372). A simplicial Quillen adjunction
`F ⊣ G` between simplicial model categories `C` and `D` gives an adjunction between `N(C°)` and
`N(D°)`, by HTT Proposition 5.2.4.6. On homotopy categories its two functors are the total derived
functors of `F` and `G`.

## Main definitions and results

- `foldFunctor`: the enriched functor from the collage to `D` given by `F` and the identity. It
  induces `collageToLocalization`, a functor from the homotopy category of the nerve of the collage
  to the localization of `D` at the weak equivalences.
- `exists_derivedFunctor_comparison`: the comparison for all functors `f` and `g` associated to the
  correspondence of HTT 5.2.4.6, together with the compatibility with the derived adjunction.
- `exists_derivedFunctor_comparison_onNerves`: the same for the literal nerves, if the objects of
  `C` and `D` lie in one universe.
-/

public section

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits MonoidalCategory Opposite SSet
open HigherToposTheory.CollageComparison
open LeanFormalizations.Quasicategories
open scoped Simplicial

noncomputable section

universe u v w a

namespace HigherToposTheory.SplitUniverseQuillen.ObjectPresentation

set_option hygiene false in
set_option quotPrecheck false in
local notation "V" => SSet.{u}
set_option hygiene false in
set_option quotPrecheck false in
local notation "U" => ForgetEnrichment V

variable {C : Type v} {D : Type w} [EnrichedCategory V C] [EnrichedCategory V D]
  [ModelCategory (U C)] [ModelCategory (U D)] (F : EnrichedFunctor V C D)

omit [EnrichedCategory V C] [EnrichedCategory V D] [ModelCategory (U C)] [ModelCategory (U D)] in
private theorem comp_id_eq_id_tensorHom_id_comp {X Y Z : V} (m : X ⊗ Y ⟶ Z) :
    m ≫ 𝟙 Z = (𝟙 X ⊗ₘ 𝟙 Y) ≫ m := by
  simp

/-- The enriched functor from the collage of `F` to the target category which is `F` on the source
block, the inclusion on the target block, and the identity on the mixed Homs. -/
@[expose] def foldFunctor : EnrichedFunctor V (Collage F) D where
  obj x := Sum.elim F.obj id x.val
  map
    | ⟨.inl c, _⟩, ⟨.inl c', _⟩ => F.map c c'
    | ⟨.inl c, _⟩, ⟨.inr d, _⟩ => 𝟙 (F.obj c ⟶[V] d)
    | ⟨.inr _, _⟩, ⟨.inl _, _⟩ => SimplicialEnrichedCollage.emptyIsInitial.to _
    | ⟨.inr d, _⟩, ⟨.inr d', _⟩ => 𝟙 (d ⟶[V] d')
  map_id := by
    rintro ⟨c | d, _⟩
    · exact F.map_id c
    · exact Category.comp_id _
  map_comp := by
    rintro ⟨a | a, _⟩ ⟨b | b, _⟩ ⟨c | c, _⟩
    · exact F.map_comp a b c
    · exact (Category.comp_id _).trans (congrArg (· ≫ eComp V (F.obj a) (F.obj b) c)
        (tensorHom_id (F.map a b) (F.obj b ⟶[V] c)).symm)
    · apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      rintro ⟨f, g⟩
      exact g.property.elim
    · exact comp_id_eq_id_tensorHom_id_comp _
    · apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      rintro ⟨f, g⟩
      exact f.property.elim
    · apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      rintro ⟨f, g⟩
      exact f.property.elim
    · apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      rintro ⟨f, g⟩
      exact g.property.elim
    · exact comp_id_eq_id_tensorHom_id_comp _

variable {F} {G : EnrichedFunctor V D C}
  {adj : F.forget ⊣ G.forget} (q : IsQuillenAdjunction adj) (A : Adjunction F G)
  (hC : IsSimplicialModelCategory.{u} (U C)) (hD : IsSimplicialModelCategory.{u} (U D))

include q in
theorem foldFunctor_isCofibrant (x : U (Collage F)) :
    IsCofibrant ((foldFunctor F).forget.obj x) := by
  obtain ⟨c | d, h⟩ := x
  · have : IsCofibrant (ForgetEnrichment.of V c) := h.1
    exact DerivedQuillenAdjunction.quillenLeft_isCofibrant q (ForgetEnrichment.of V c)
  · exact h.1

/-- The comparison of the homotopy category of the collage with the localization of the target. -/
@[expose] def collageToLocalization : (nerve (Collage F)).HomotopyCategory ⥤
    (weakEquivalences (U D)).Localization :=
  nerveToLocalization (foldFunctor F) hD (foldFunctor_isCofibrant q)

theorem targetInclusion_comp_foldFunctor :
    (targetInclusion F).comp V (foldFunctor F) = bifibrantInclusion D := by
  refine EnrichedFunctor.ext V (fun _ ↦ rfl) fun a b ↦ ?_
  change (𝟙 _ ≫ 𝟙 _) ≫ eqToHom _ = 𝟙 _
  simp

/-- The comparison `κ` of the homotopy category of `N(C°)` with the localization of `C` at the weak
equivalences, where the simplices of the nerve are lifted to a larger universe. -/
@[expose] def liftedNerveToLocalization (hC : IsSimplicialModelCategory.{u} (U C)) :
    ((SSet.uliftFunctor.{a, max u v}).obj (nerve (BifibrantCategory C))).HomotopyCategory ⥤
      (weakEquivalences (U C)).Localization :=
  homotopyCategoryULiftDown.{a} _ ⋙ bifibrantNerveToLocalization hC

instance : (liftedNerveToLocalization.{u, v, a} hC).IsEquivalence :=
  Functor.isEquivalence_trans _ _

/-- The left derived functor on a bifibrant object is computed by `F` itself. -/
def leftDerivedNerveIso : bifibrantNerveToLocalization hC ⋙ q.leftDerived ≅
    nerveToLocalization ((sourceInclusion F).comp V (foldFunctor F)) hD
      (fun x ↦ foldFunctor_isCofibrant q ((sourceInclusion F).forget.obj x)) :=
  Truncated.HomotopyCategory.mkNatIso
    (fun x ↦
      haveI : IsCofibrant (ForgetEnrichment.of V
        ((simplicialNerveVertexEquiv (U (BifibrantCategory C))) x).val) :=
          (simplicialNerveVertexEquiv (U (BifibrantCategory C)) x).property.1
      @asIso _ _ _ _ (q.leftComparison.app (ForgetEnrichment.of V
        ((simplicialNerveVertexEquiv (U (BifibrantCategory C))) x).val))
          (q.isIso_leftComparison _))
    fun x y e ↦ by
      let f := (bifibrantInclusion C).forget.map
        (simplicialNerveHom (Edge.ofTruncated (X := nerve (BifibrantCategory C)) e))
      have h₁ : (bifibrantNerveToLocalization hC).map
          (HomotopyCategory.homMk (Edge.ofTruncated e)) = (weakEquivalences (U C)).Q.map f :=
        nerveToLocalization_map_homMk _ _ _ _
      have h₂ := nerveToLocalization_map_homMk ((sourceInclusion F).comp V (foldFunctor F)) hD
        (fun x ↦ foldFunctor_isCofibrant q ((sourceInclusion F).forget.obj x))
        (Edge.ofTruncated (X := nerve (BifibrantCategory C)) e)
      refine (congrArg (fun k ↦ q.leftDerived.map k ≫ _) h₁).trans
        ((q.leftComparison.naturality f).trans (congrArg (_ ≫ ·) (Eq.trans ?_ h₂.symm)))
      exact congrArg (weakEquivalences (U D)).Q.map (Category.assoc (obj := V) _ _ _)

/-- On the source block, the comparison of the collage is the left derived functor. -/
def sourceBlockIso : liftedNerveToLocalization.{u, v, max u v w} hC ⋙ q.leftDerived ≅
    mapHomotopyCategory (correspondence F).sourceInclusion ⋙ collageToLocalization q hD :=
  Functor.isoWhiskerLeft (homotopyCategoryULiftDown.{max u v w} _) (leftDerivedNerveIso q hC hD) ≪≫
    (nerveMapLocalizationIso.{u, v, w} hD (foldFunctor F) (sourceInclusion F) _ _).symm ≪≫
    Functor.isoWhiskerRight (eqToIso (congrArg mapHomotopyCategory
      (correspondence_sourceInclusion F).symm)) _

/-- On the target block, the comparison of the collage is the comparison of `N(D°)`. -/
def targetBlockIso :
    mapHomotopyCategory (correspondence F).targetInclusion ⋙ collageToLocalization q hD ≅
      liftedNerveToLocalization.{u, w, max u v w} hD :=
  Functor.isoWhiskerRight (eqToIso (congrArg mapHomotopyCategory
      (correspondence_targetInclusion F))) _ ≪≫
    nerveMapLocalizationIso.{u, w, v} hD (foldFunctor F) (targetInclusion F) _
      (fun x ↦ foldFunctor_isCofibrant q ((targetInclusion F).forget.obj x)) ≪≫
    Functor.isoWhiskerLeft _ (eqToIso
      (nerveToLocalization_congr hD _ targetInclusion_comp_foldFunctor _))

/-- The comparison of the collage is bijective on mixed morphisms. -/
theorem collageToLocalization_bijective (x y) :
    Function.Bijective fun φ : (mapHomotopyCategory (correspondence F).sourceInclusion).obj x ⟶
      (mapHomotopyCategory (correspondence F).targetInclusion).obj y ↦
        (collageToLocalization q hD).map φ := by
  rw [correspondence_sourceInclusion, correspondence_targetInclusion]
  induction x using HomotopyCategory.rec with | mk x
  induction y using HomotopyCategory.rec with | mk y
  exact nerveToLocalization_map_bijective_of_vertices (foldFunctor F) hD
    (foldFunctor_isCofibrant q) ((sourceMap F).app (op ⦋0⦌) x) ((targetMap F).app (op ⦋0⦌) y)
    (simplicialNerveVertexEquiv (U (BifibrantCategory D)) y.down).property.2
    (inferInstanceAs (IsIso (𝟙 _)))

section Comparison

include q A hC hD

/-- The projection of the collage is an inner fibration, as part of HTT 5.2.4.6. -/
theorem correspondence_innerFibration : InnerFibration (correspondence F).projection :=
  (originalAdjunction q A hC hD).cartesian.innerFibration

theorem correspondence_total_quasicategory : (correspondence F).total.Quasicategory :=
  have := correspondence_innerFibration q A hC hD
  quasicategory_of_innerFibration (correspondence F).projection

variable {f : (SSet.uliftFunctor.{max u v w, max u v}).obj (nerve (BifibrantCategory C)) ⟶
    (SSet.uliftFunctor.{max u v w, max u w}).obj (nerve (BifibrantCategory D))}
  {g : (SSet.uliftFunctor.{max u v w, max u w}).obj (nerve (BifibrantCategory D)) ⟶
    (SSet.uliftFunctor.{max u v w, max u v}).obj (nerve (BifibrantCategory C))}

/-- **HTT Remark 5.2.4.7.** Let `f : N(C°) ⟶ N(D°)` and `g : N(D°) ⟶ N(C°)` be the functors
associated to the correspondence `N(M°)` of a simplicial Quillen adjunction `(F, G)`. Under the
comparison of the homotopy category of the nerve with the localization at the weak equivalences,
`hf` is the total left derived functor of `F` and `hg` is the total right derived functor of `G`.
The two identifications carry the adjunction between `hf` and `hg` to the derived adjunction. -/
theorem exists_derivedFunctor_comparison (hf : (correspondence F).IsAssociatedLeft f)
    (hg : (correspondence F).IsAssociatedRight g) :
    ∃ (α : liftedNerveToLocalization.{u, v, max u v w} hC ⋙ q.leftDerived ≅
        mapHomotopyCategory f ⋙ liftedNerveToLocalization.{u, w, max u v w} hD)
      (β : mapHomotopyCategory g ⋙ liftedNerveToLocalization.{u, v, max u v w} hC ≅
        liftedNerveToLocalization.{u, w, max u v w} hD ⋙ q.rightDerived)
      (B : mapHomotopyCategory f ⊣ mapHomotopyCategory g),
      ∀ (x) (y) (φ : (mapHomotopyCategory f).obj x ⟶ y),
        q.derivedAdjunction.homEquiv _ _
            (α.hom.app x ≫ (liftedNerveToLocalization.{u, w, max u v w} hD).map φ) =
          (liftedNerveToLocalization.{u, v, max u v w} hC).map (B.homEquiv x y φ) ≫
            β.hom.app y := by
  have := correspondence_innerFibration q A hC hD
  have := correspondence_total_quasicategory q A hC hD
  exact IntervalCorrespondence.exists_homotopyCategory_comparison q.derivedAdjunction
    (sourceBlockIso q hC hD) (targetBlockIso q hD) (collageToLocalization_bijective q hD) hf hg

/-- The left adjoint of HTT Remark 5.2.4.7 alone: `hf` is the total left derived functor. -/
theorem nonempty_leftDerivedIso (hf : (correspondence F).IsAssociatedLeft f) :
    Nonempty (liftedNerveToLocalization.{u, v, max u v w} hC ⋙ q.leftDerived ≅
      mapHomotopyCategory f ⋙ liftedNerveToLocalization.{u, w, max u v w} hD) := by
  obtain ⟨_, _, -, hg⟩ := exists_originalDerivedTransitions q A hC hD
  obtain ⟨α, -⟩ := exists_derivedFunctor_comparison q A hC hD hf hg
  exact ⟨α⟩

/-- The right adjoint of HTT Remark 5.2.4.7 alone: `hg` is the total right derived functor. -/
theorem nonempty_rightDerivedIso (hg : (correspondence F).IsAssociatedRight g) :
    Nonempty (mapHomotopyCategory g ⋙ liftedNerveToLocalization.{u, v, max u v w} hC ≅
      liftedNerveToLocalization.{u, w, max u v w} hD ⋙ q.rightDerived) := by
  obtain ⟨_, _, hf, -⟩ := exists_originalDerivedTransitions q A hC hD
  obtain ⟨-, β, -⟩ := exists_derivedFunctor_comparison q A hC hD hf hg
  exact ⟨β⟩

end Comparison

section LiteralNerves

/-- Removing a universe lift within the same universe, on homotopy categories. -/
private def mapSimplifyInvIso (X : SSet.{a}) :
    mapHomotopyCategory (simplifyNerveLift X).inv ⋙ homotopyCategoryULiftDown.{a} X ≅ 𝟭 _ :=
  Truncated.HomotopyCategory.mkNatIso (fun _ ↦ Iso.refl _) fun _ _ e ↦
    (Category.comp_id _).trans (Eq.trans
      (homotopyCategoryULiftDown_map X
        ((Edge.ofTruncated (X := X) e).map (simplifyNerveLift X).inv)) (Category.id_comp _).symm)

variable {C D : Type v} [EnrichedCategory V C] [EnrichedCategory V D]
  [ModelCategory (U C)] [ModelCategory (U D)] {F : EnrichedFunctor V C D}
  {G : EnrichedFunctor V D C} {adj : F.forget ⊣ G.forget} (q : IsQuillenAdjunction adj)
  (A : Adjunction F G)
  (hC : IsSimplicialModelCategory.{u} (U C)) (hD : IsSimplicialModelCategory.{u} (U D))

/-- **HTT Remark 5.2.4.7 on the nerves themselves.** If the objects of `C` and `D` lie in one
universe, the functors `f` and `g` of the adjunction of HTT Proposition 5.2.4.6 are maps between
`N(C°)` and `N(D°)`, and the comparison holds without a universe lift. -/
theorem exists_derivedFunctor_comparison_onNerves
    {f : nerve (BifibrantCategory C) ⟶ nerve (BifibrantCategory D)}
    {g : nerve (BifibrantCategory D) ⟶ nerve (BifibrantCategory C)}
    (hf : (originalAdjunctionOnNerves q A hC hD).IsAssociatedLeft f)
    (hg : (originalAdjunctionOnNerves q A hC hD).IsAssociatedRight g) :
    ∃ (α : bifibrantNerveToLocalization hC ⋙ q.leftDerived ≅
        mapHomotopyCategory f ⋙ bifibrantNerveToLocalization hD)
      (β : mapHomotopyCategory g ⋙ bifibrantNerveToLocalization hC ≅
        bifibrantNerveToLocalization hD ⋙ q.rightDerived)
      (B : mapHomotopyCategory f ⊣ mapHomotopyCategory g),
      ∀ (x) (y) (φ : (mapHomotopyCategory f).obj x ⟶ y),
        q.derivedAdjunction.homEquiv _ _
            (α.hom.app x ≫ (bifibrantNerveToLocalization hD).map φ) =
          (bifibrantNerveToLocalization hC).map (B.homEquiv x y φ) ≫ β.hom.app y := by
  let N := (originalAdjunctionOnNerves q A hC hD).toIntervalCorrespondence
  let e := simplifyNerveLift (nerve (BifibrantCategory C))
  let d := simplifyNerveLift (nerve (BifibrantCategory D))
  have : InnerFibration N.projection := correspondence_innerFibration q A hC hD
  have : N.total.Quasicategory := correspondence_total_quasicategory q A hC hD
  have : IsIso N.source := inferInstanceAs (IsIso (e.inv ≫ (correspondence F).source))
  have : IsIso N.target := inferInstanceAs (IsIso (d.inv ≫ (correspondence F).target))
  have hs : N.sourceInclusion = e.inv ≫ (correspondence F).sourceInclusion := Category.assoc _ _ _
  have ht : N.targetInclusion = d.inv ≫ (correspondence F).targetInclusion := Category.assoc _ _ _
  let s : mapHomotopyCategory N.sourceInclusion ≅
      mapHomotopyCategory e.inv ⋙ mapHomotopyCategory (correspondence F).sourceInclusion :=
    eqToIso (congrArg mapHomotopyCategory hs) ≪≫
      IntervalCorrespondence.mapHomotopyCategoryCompIso _ _
  let t : mapHomotopyCategory N.targetInclusion ≅
      mapHomotopyCategory d.inv ⋙ mapHomotopyCategory (correspondence F).targetInclusion :=
    eqToIso (congrArg mapHomotopyCategory ht) ≪≫
      IntervalCorrespondence.mapHomotopyCategoryCompIso _ _
  refine IntervalCorrespondence.exists_homotopyCategory_comparison (M := N) q.derivedAdjunction
    (Ψ := collageToLocalization q hD) ?_ ?_ ?_ hf hg
  · exact Functor.isoWhiskerRight (mapSimplifyInvIso _).symm
      (bifibrantNerveToLocalization hC ⋙ q.leftDerived) ≪≫
        Functor.isoWhiskerLeft (mapHomotopyCategory e.inv) (sourceBlockIso q hC hD) ≪≫
          Functor.isoWhiskerRight s.symm (collageToLocalization q hD)
  · exact Functor.isoWhiskerRight t (collageToLocalization q hD) ≪≫
      Functor.isoWhiskerLeft (mapHomotopyCategory d.inv) (targetBlockIso q hD) ≪≫
        Functor.isoWhiskerRight (mapSimplifyInvIso _) (bifibrantNerveToLocalization hD)
  · intro x y
    induction x using HomotopyCategory.rec with | mk x
    induction y using HomotopyCategory.rec with | mk y
    exact collageToLocalization_bijective q hD (HomotopyCategory.mk (e.inv.app (op ⦋0⦌) x))
      (HomotopyCategory.mk (d.inv.app (op ⦋0⦌) y))

end LiteralNerves

end HigherToposTheory.SplitUniverseQuillen.ObjectPresentation
