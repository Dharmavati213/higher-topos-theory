module

public import HigherToposTheory.Chapter7.ProOpenNestedCollage
import all HigherToposTheory.Chapter7.ProOpenNestedCollage
import HigherToposTheory.Chapter4.SpacesColimitExistence
import HigherToposTheory.Chapter5.PresentableRightLimitSections
import LeanFormalizations.Quasicategories.PointwiseIsomorphisms
import all HigherToposTheory.Chapter5.AdjunctionUnitComparison
import all HigherToposTheory.Chapter5.FixedShapeLimitCompletion
import all HigherToposTheory.Chapter6.AdjunctionCounits
import all HigherToposTheory.Chapter7.CoherentSpaceSheaves
import all HigherToposTheory.Chapter7.EffectiveEpimorphismLocalSections
import all HigherToposTheory.Chapter7.IrreducibleSpaceShape
import all HigherToposTheory.Chapter7.ProOpenCollapseUnit
import all HigherToposTheory.Chapter7.ProOpenSmallerCoreComparison

/-!
# Transport of the nested pro-open colimit cocones

The prism on the original collage compares colimits in the same homotopy category as
the prism on the actual unit. Restriction from colimit cocones to base diagrams is
fully faithful on homotopy categories. This identifies the pasted prism over the
chosen inverse-image unit and proves that its apex map is an equivalence.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet TopologicalSpace
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod
open SSet.HomotopyCategory (homMk)

namespace HigherToposTheory
universe u

noncomputable section

private abbrev coneBase (J : SSet.{u + 1}) : J ⟶ simplicialRightCone J :=
  simplicialRightConeDiagram.app J

set_option backward.isDefEq.respectTransparency false in
private def colimitPrismVertex {J : SSet.{u + 1}} (q : simplicialRightCone J ⟶ spaces.{u})
    (hq : IsColimitDiagram q) : (colimitCones J spaces.{u} : SSet.{u + 1}) _⦋0⦌ :=
  ⟨functionSpaceVertexEquiv _ _ q, (mem_fullSubcategory_obj_zero _ _).2 (by
    change IsColimitDiagram ((functionSpaceVertexEquiv _ _).symm (functionSpaceVertexEquiv _ _ q))
    rwa [Equiv.symm_apply_apply])⟩

private abbrev colimitIncl (J : SSet.{u + 1}) :=
  mapHomotopyCategory (colimitCones J spaces.{u}).ι

set_option backward.isDefEq.respectTransparency false in
private def colimitPrismFF {J : SSet.{u + 1}} : (colimitIncl J).FullyFaithful :=
  (isFullyFaithful_fullSubcategory_ι (colimitConeObjects J spaces.{u})).ordinary.some

set_option backward.isDefEq.respectTransparency false in
private theorem colimitPrismHom_faithful_restriction {J : SSet.{u + 1}}
    [J.Quasicategory] [FunctorToTypes.Small.{u} J]
    {q r : simplicialRightCone J ⟶ spaces.{u}} (hq : IsColimitDiagram q)
    (hr : IsColimitDiagram r)
    (φ ψ : functorHomotopyObj q ⟶ functorHomotopyObj r)
    (h : natTransWhiskerLeft (coneBase J) rfl rfl φ =
      natTransWhiskerLeft (coneBase J) rfl rfl ψ) : φ = ψ := by
  let i := colimitPrismFF (J := J)
  let vq := HomotopyCategory.mk (colimitPrismVertex q hq)
  let vr := HomotopyCategory.mk (colimitPrismVertex r hr)
  let φ' : vq ⟶ vr := i.preimage φ
  let ψ' : vq ⟶ vr := i.preimage ψ
  have hφ : (colimitIncl J).map φ' = φ := i.map_preimage _
  have hψ : (colimitIncl J).map ψ' = ψ := i.map_preimage _
  let p := completeColimitRestriction J spaces.{u}
  let d := (MonoidalClosed.pre (coneBase J)).app spaces.{u}
  have hp : categoricalEquivalences p := categoricalEquivalences_of_trivialKanFibrations'
    (trivial_colimitRestriction_quasicategory (fun d : J ⟶ spaces.{u} ↦ admitsSmallColimits_spaces d))
  obtain ⟨ff⟩ := (categoricalEquivalences.fullyFaithful hp).ordinary
  have hf : mapHomotopyCategory p = colimitIncl J ⋙ mapHomotopyCategory d := by
    exact congrArg Cat.Hom.toFunctor
      (hoFunctor.map_comp (colimitCones J spaces.{u}).ι d)
  suffices hh : (mapHomotopyCategory d).map φ = (mapHomotopyCategory d).map ψ by
    have := ff.map_injective (f := φ') (g := ψ') (by
      rw [hf, Functor.comp_map, Functor.comp_map, hφ, hψ, hh])
    rw [← hφ, ← hψ, this]
  change _ ≫ (mapHomotopyCategory d).map φ ≫ _ = _ ≫ (mapHomotopyCategory d).map ψ ≫ _ at h
  exact (cancel_mono _).1 ((cancel_epi _).1 h)

set_option backward.isDefEq.respectTransparency false in
private theorem exists_colimitPrism_paste {J : SSet.{u + 1}}
    [J.Quasicategory] [FunctorToTypes.Small.{u} J]
    {q r s : simplicialRightCone J ⟶ spaces.{u}} (hq : IsColimitDiagram q)
    (hs : IsColimitDiagram s)
    {D E G : J ⟶ spaces.{u}}
    (hd : coneBase J ≫ q = D) (he : coneBase J ≫ r = E) (hg : coneBase J ≫ s = G)
    (H₁ : SSet.Homotopy q r) (H₂ : SSet.Homotopy r s)
    (β : SSet.Homotopy D E) (α : SSet.Homotopy E G) (γ : SSet.Homotopy D G)
    (hβ : β.h = (coneBase J ▷ Δ[1]) ≫ H₁.h) (hα : α.h = (coneBase J ▷ Δ[1]) ≫ H₂.h)
    (hγ : natTransHom β ≫ natTransHom α = natTransHom γ) :
    ∃ H : SSet.Homotopy q s, (coneBase J ▷ Δ[1]) ≫ H.h = γ.h ∧
      natTransHom H₁ ≫ natTransHom H₂ = natTransHom H := by
  obtain ⟨H, hH⟩ := ProOpenSheafRestriction.CompactOpenFilter.exists_colimitPrism γ hd hg hq hs
  refine ⟨H, hH, ?_⟩
  subst D; subst E; subst G
  apply colimitPrismHom_faithful_restriction hq hs
  rw [natTransWhiskerLeft_comp (coneBase J) rfl rfl rfl,
    natTransWhiskerLeft_natTransHom _ rfl rfl H₁ β hβ,
    natTransWhiskerLeft_natTransHom _ rfl rfl H₂ α hα,
    natTransWhiskerLeft_natTransHom _ rfl rfl H γ hH.symm, hγ]

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_colimitPrism_of_base {J : SSet.{u + 1}}
    [J.Quasicategory] [FunctorToTypes.Small.{u} J]
    {q r : simplicialRightCone J ⟶ spaces.{u}} (hq : IsColimitDiagram q) (hr : IsColimitDiagram r)
    (H : SSet.Homotopy q r) {D E : J ⟶ spaces.{u}}
    (hd : coneBase J ≫ q = D) (he : coneBase J ≫ r = E)
    (α : SSet.Homotopy D E) (hα : α.h = (coneBase J ▷ Δ[1]) ≫ H.h)
    (hi : IsIso (natTransHom α)) : IsIso (natTransHom H) := by
  subst D; subst E
  let i := colimitPrismFF (J := J)
  let h : HomotopyCategory.mk (colimitPrismVertex q hq) ⟶
      HomotopyCategory.mk (colimitPrismVertex r hr) := i.preimage (natTransHom H)
  have hh : (colimitIncl J).map h = natTransHom H := i.map_preimage _
  let p := completeColimitRestriction J spaces.{u}
  let d := (MonoidalClosed.pre (coneBase J)).app spaces.{u}
  have hp : categoricalEquivalences p := categoricalEquivalences_of_trivialKanFibrations'
    (trivial_colimitRestriction_quasicategory (fun d : J ⟶ spaces.{u} ↦ admitsSmallColimits_spaces d))
  obtain ⟨ff⟩ := (categoricalEquivalences.fullyFaithful hp).ordinary
  have hf : mapHomotopyCategory p = colimitIncl J ⋙ mapHomotopyCategory d :=
    congrArg Cat.Hom.toFunctor (hoFunctor.map_comp (colimitCones J spaces.{u}).ι d)
  have heq := natTransWhiskerLeft_natTransHom (coneBase J) rfl rfl H α hα
  have hm : IsIso ((mapHomotopyCategory d).map (natTransHom H)) := by
    let x := eqToHom (functorHomotopyObj_pre (coneBase J) q).symm
    let y := eqToHom (functorHomotopyObj_pre (coneBase J) r)
    change x ≫ (mapHomotopyCategory d).map (natTransHom H) ≫ y = natTransHom α at heq
    have : IsIso (x ≫ (mapHomotopyCategory d).map (natTransHom H) ≫ y) := heq.symm ▸ hi
    have : IsIso ((mapHomotopyCategory d).map (natTransHom H) ≫ y) :=
      IsIso.of_isIso_comp_left x _
    exact IsIso.of_isIso_comp_right _ y
  have hp' : IsIso ((mapHomotopyCategory p).map h) := by
    rw [hf, Functor.comp_map, hh]
    exact hm
  let := ff.reflectsIsomorphisms
  let := hp'
  let : IsIso h := isIso_of_reflects_iso h (mapHomotopyCategory p)
  rw [← hh]
  infer_instance

end
end HigherToposTheory

namespace HigherToposTheory.ProOpenSheafRestriction.CompactOpenFilter

open SliceClassification (homEdge homEdge_yoneda homEdge_homotopyPostcomp)

universe u
noncomputable section

private def uncurryEdgeAt {J C : SSet.{u}} {f g : J ⟶ C}
    (e : SSet.Edge (functionSpaceVertexEquiv J C f) (functionSpaceVertexEquiv J C g)) :
    SSet.Homotopy f g :=
  (functorSimplicialSetEdgeEquiv f g)
    (e.ofEq (functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv _ _ _).symm
      (functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv _ _ _).symm)

private theorem uncurryEdgeAt_h {J C : SSet.{u}} {f g : J ⟶ C}
    (e : SSet.Edge (functionSpaceVertexEquiv J C f) (functionSpaceVertexEquiv J C g)) :
    (uncurryEdgeAt e).h = uncurry (SSet.yonedaEquiv.symm e.edge) := rfl

private theorem uncurryEdgeAt_class {J C : SSet.{u}} {f g : J ⟶ C}
    (e : SSet.Edge (functionSpaceVertexEquiv J C f) (functionSpaceVertexEquiv J C g)) :
    natTransHom (uncurryEdgeAt e) = homMk e := by
  apply congrArg homMk
  apply Edge.ext
  change SSet.yonedaEquiv (curry (uncurryEdgeAt e).h) = e.edge
  rw [uncurryEdgeAt_h, curry_uncurry, Equiv.apply_symm_apply]

variable {X : Type (u + 1)} [TopologicalSpace X] [SpectralSpace X] [Small.{u} X]
variable (𝓕 : CompactOpenFilter X) (𝓖 : CompactOpenFilter 𝓕.core)
variable (F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌) (K : CompactOpen 𝓖.core)

private abbrev ambientSource := compactOpensInclusion X ≫ sheafDiagram F

private abbrev collageTarget :=
  𝓕.targetNerve ≫ 𝓕.extensionDiagram (ambientSource F)

private abbrev j := CategoryTheory.nerveMap (posetSubIncl
  (fun U : CompactOpen X ↦ K ≤ 𝓖.trace (𝓕.trace U)))

private abbrev j' := CategoryTheory.nerveMap (posetSubIncl
  (fun V : CompactOpen 𝓕.core ↦ K ≤ 𝓖.trace V))

private abbrev compactDiagramsAt {Y : Type (u + 1)} [TopologicalSpace Y] [PrespectralSpace Y]
    [QuasiSeparatedSpace Y] {J : SSet.{u + 1}} (i : J ⟶ nerve (CompactOpen Y)ᵒᵖ) :=
  (compactOpenSheaves Y spaces.{u}).ι ≫ (MonoidalClosed.pre i).app spaces.{u}

set_option backward.isDefEq.respectTransparency false in
omit [Small.{u} X] in
private theorem compactDiagramsAt_source :
    (coherentSheafRestriction X spaces.{u} ≫ compactDiagramsAt (j 𝓕 𝓖 K)).app (op ⦋0⦌) F =
      functionSpaceVertexEquiv _ spaces.{u} (𝓕.ambientNeighborhoodDiagram 𝓖 F K) := by
  change ((coherentSheafRestriction X spaces.{u} ≫ (compactOpenSheaves X spaces.{u}).ι) ≫
    (MonoidalClosed.pre (j 𝓕 𝓖 K)).app _).app _ F = _
  rw [coherentSheafRestriction_ι]
  change ((MonoidalClosed.pre (j 𝓕 𝓖 K)).app spaces.{u}).app _
    (((MonoidalClosed.pre (compactOpensInclusion X)).app spaces.{u}).app _ F.val) = _
  rw [show F.val = functionSpaceVertexEquiv _ spaces.{u} (sheafDiagram F) from
    (Equiv.apply_symm_apply _ _).symm, functionSpaceVertexEquiv_pre, functionSpaceVertexEquiv_pre]

set_option backward.isDefEq.respectTransparency false in
private theorem compactDiagramsAt_trace :
    ((coherentSheafRestriction X spaces.{u} ≫ 𝓕.compactOpenExtension) ≫
      compactDiagramsAt (j' 𝓕 𝓖 K)).app (op ⦋0⦌) F =
      functionSpaceVertexEquiv _ spaces.{u} (j' 𝓕 𝓖 K ≫ collageTarget 𝓕 F) := by
  change (coherentSheafRestriction X spaces.{u} ≫
    (𝓕.compactOpenExtension ≫ (compactOpenSheaves 𝓕.core spaces.{u}).ι) ≫
    (MonoidalClosed.pre (j' 𝓕 𝓖 K)).app _).app _ F = _
  rw [𝓕.compactOpenExtension_ι]
  simp only [← Category.assoc]
  rw [show coherentSheafRestriction X spaces.{u} ≫ (compactOpenSheaves X spaces.{u}).ι =
    (sheavesOfSpace X spaces.{u}).ι ≫ (MonoidalClosed.pre (compactOpensInclusion X)).app _ from
      coherentSheafRestriction_ι _ _]
  change ((MonoidalClosed.pre (j' 𝓕 𝓖 K)).app spaces.{u}).app _
    ((𝓕.traceExtension.app _)
      (((MonoidalClosed.pre (compactOpensInclusion X)).app spaces.{u}).app _ F.val)) = _
  rw [show F.val = functionSpaceVertexEquiv _ spaces.{u} (sheafDiagram F) from
    (Equiv.apply_symm_apply _ _).symm, functionSpaceVertexEquiv_pre]
  change ((MonoidalClosed.pre (j' 𝓕 𝓖 K)).app spaces.{u}).app _
    (((MonoidalClosed.pre 𝓕.targetNerve).app spaces.{u}).app _
      (𝓕.extension.app _ (functionSpaceVertexEquiv _ spaces.{u} (ambientSource F)))) = _
  rw [show 𝓕.extension.app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ (ambientSource F)) =
    functionSpaceVertexEquiv _ _ (𝓕.extensionDiagram (ambientSource F)) from
      (Equiv.apply_symm_apply _ _).symm, functionSpaceVertexEquiv_pre, functionSpaceVertexEquiv_pre]
  rw [Category.assoc]

private abbrev pullback := sheafPullback 𝓕.inclusion

private abbrev A := coherentSheafRestriction X spaces.{u}
private abbrev B := coherentSheafRestriction 𝓕.core spaces.{u}
private abbrev iA := compactDiagramsAt (j 𝓕 𝓖 K)
private abbrev iB := compactDiagramsAt (j' 𝓕 𝓖 K)
private abbrev t := 𝓕.neighborhoodTrace 𝓖 K
private abbrev p := (MonoidalClosed.pre (t 𝓕 𝓖 K)).app spaces.{u}

set_option backward.isDefEq.respectTransparency false in
omit [Small.{u} X] in
private theorem compactDiagramsAt_square :
    𝓕.compactOpenTrace ≫ iA 𝓕 𝓖 K = iB 𝓕 𝓖 K ≫ p 𝓕 𝓖 K := by
  change _ ≫ (_ ≫ _) = (_ ≫ _) ≫ _
  rw [← Category.assoc, 𝓕.compactOpenTrace_ι, Category.assoc, Category.assoc,
    ← NatTrans.comp_app, ← NatTrans.comp_app, ← MonoidalClosed.pre_map, ← MonoidalClosed.pre_map]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem compactDiagramsAt_actual :
    ((pullback 𝓕 ≫ B 𝓕) ≫ iB 𝓕 𝓖 K).app (op ⦋0⦌) F =
      functionSpaceVertexEquiv _ spaces.{u}
        (𝓕.coreNeighborhoodDiagram 𝓖 ((pullback 𝓕).app (op ⦋0⦌) F) K) := by
  change (B 𝓕 ≫ iB 𝓕 𝓖 K).app _ ((pullback 𝓕).app _ F) = _
  dsimp only [iB, compactDiagramsAt, B]
  rw [← Category.assoc, coherentSheafRestriction_ι]
  let G := (pullback 𝓕).app (op ⦋0⦌) F
  change ((MonoidalClosed.pre (j' 𝓕 𝓖 K)).app spaces.{u}).app _
    (((MonoidalClosed.pre (compactOpensInclusion 𝓕.core)).app spaces.{u}).app _ G.val) = _
  rw [show G.val = functionSpaceVertexEquiv _ spaces.{u} (sheafDiagram G) from
    (Equiv.apply_symm_apply _ _).symm, functionSpaceVertexEquiv_pre, functionSpaceVertexEquiv_pre]

private theorem homMk_ofEq_comp {C : SSet.{u}} {a b c a' b' c' : C _⦋0⦌}
    {e : Edge a b} {f : Edge b c} {g : Edge a c} (h : homMk e ≫ homMk f = homMk g)
    (ha : a = a') (hb : b = b') (hc : c = c') :
    homMk (e.ofEq ha hb) ≫ homMk (f.ofEq hb hc) = homMk (g.ofEq ha hc) := by
  subst a'; subst b'; subst c'
  exact h

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
private theorem exists_nestedUnitTriangle
    (η : AdjunctionUnitTransformation (pullback 𝓕) (sheafDirectImage 𝓕.inclusion spaces.{u}))
    (hη : η.IsUnit) :
    let D := 𝓕.ambientNeighborhoodDiagram 𝓖 F K
    let E := j' 𝓕 𝓖 K ≫ collageTarget 𝓕 F
    let G := 𝓕.coreNeighborhoodDiagram 𝓖 ((pullback 𝓕).app (op ⦋0⦌) F) K
    ∃ (β : SSet.Homotopy D (t 𝓕 𝓖 K ≫ E))
      (α : SSet.Homotopy E G) (γ : SSet.Homotopy D (t 𝓕 𝓖 K ≫ G)),
      natTransHom β ≫ natTransHom (SliceClassification.homotopyPrecomp (t 𝓕 𝓖 K) α) = natTransHom γ ∧
      IsIso (natTransHom α) ∧
      β.h = ((j 𝓕 𝓖 K) ▷ (Δ[1] : SSet.{u + 1})) ≫
        uncurry (SSet.yonedaEquiv.symm
          (𝓕.tracePrecompositionUnit.component
            (functionSpaceVertexEquiv _ spaces.{u} (ambientSource F))).edge) ∧
      γ.h = uncurry (SSet.yonedaEquiv.symm ((η.component F).map
        ((sheavesOfSpace X spaces.{u}).ι ≫
          (MonoidalClosed.pre (j 𝓕 𝓖 K ≫ compactOpensInclusion X)).app spaces.{u})).edge) := by
  intro D E G
  obtain ⟨β, γ, α, hβ, hγ, _, htriangle, hα⟩ := 𝓕.exists_pullbackUnitComparisonHomotopy η hη
  let d := iA 𝓕 𝓖 K
  let e := iB 𝓕 𝓖 K
  let p₀ := p 𝓕 𝓖 K
  have hR : 𝓕.compactOpenTrace ≫ d = e ≫ p₀ := 𝓕.compactDiagramsAt_square 𝓖 K
  have hd : d.app (op ⦋0⦌) ((A (X := X)).app (op ⦋0⦌) F) =
      functionSpaceVertexEquiv _ spaces.{u} D := 𝓕.compactDiagramsAt_source 𝓖 F K
  have he : e.app (op ⦋0⦌) ((A (X := X) ≫ 𝓕.compactOpenExtension).app (op ⦋0⦌) F) =
      functionSpaceVertexEquiv _ spaces.{u} E := 𝓕.compactDiagramsAt_trace 𝓖 F K
  have hg : e.app (op ⦋0⦌) ((pullback 𝓕 ≫ B 𝓕).app (op ⦋0⦌) F) =
      functionSpaceVertexEquiv _ spaces.{u} G := 𝓕.compactDiagramsAt_actual 𝓖 F K
  have he' : p₀.app (op ⦋0⦌) (e.app (op ⦋0⦌) ((A (X := X) ≫
      𝓕.compactOpenExtension).app (op ⦋0⦌) F)) =
        functionSpaceVertexEquiv _ spaces.{u} (t 𝓕 𝓖 K ≫ E) :=
    (congrArg (p₀.app (op ⦋0⦌)) he).trans (functionSpaceVertexEquiv_pre _ _)
  have hg' : p₀.app (op ⦋0⦌) (e.app (op ⦋0⦌) ((pullback 𝓕 ≫ B 𝓕).app (op ⦋0⦌) F)) =
      functionSpaceVertexEquiv _ spaces.{u} (t 𝓕 𝓖 K ≫ G) :=
    (congrArg (p₀.app (op ⦋0⦌)) hg).trans (functionSpaceVertexEquiv_pre _ _)
  have heR : d.app (op ⦋0⦌) (((A (X := X) ≫ 𝓕.compactOpenExtension) ≫
      𝓕.compactOpenTrace).app (op ⦋0⦌) F) = _ :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hR (op ⦋0⦌)) _).trans he'
  have hgR : d.app (op ⦋0⦌) (((pullback 𝓕 ≫ B 𝓕) ≫ 𝓕.compactOpenTrace).app (op ⦋0⦌) F) = _ :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hR (op ⦋0⦌)) _).trans hg'
  let β' := uncurryEdgeAt (((homEdge β F).map d).ofEq hd heR)
  let α' := uncurryEdgeAt (((homEdge α F).map e).ofEq he hg)
  let γ' := uncurryEdgeAt (((homEdge γ F).map d).ofEq hd hgR)
  refine ⟨β', α', γ', ?_, ?_, ?_, ?_⟩
  · have h := homMk_homEdge_comp_of_natTransHom_comp htriangle F
    rw [homEdge_homotopyPostcomp] at h
    have h' := congrArg (mapHomotopyCategory d).map h
    simp only [Functor.map_comp, mapHomotopyCategory_map_homMk] at h'
    have h'' := homMk_ofEq_comp h' hd heR hgR
    rw [uncurryEdgeAt_class, uncurryEdgeAt_class]
    have hmid : homMk (((homEdge α F).map (𝓕.compactOpenTrace ≫ d)).ofEq heR hgR) =
        natTransHom (SliceClassification.homotopyPrecomp (t 𝓕 𝓖 K) α') := by
      have hcol : (((homEdge α F).map (𝓕.compactOpenTrace ≫ d)).ofEq heR hgR).edge =
          ((((homEdge α F).map e).map p₀).ofEq he' hg').edge :=
        ConcreteCategory.congr_hom (NatTrans.congr_app hR (op ⦋1⦌)) _
      have hl : SliceClassification.homotopyPrecomp (t 𝓕 𝓖 K) α' =
          uncurryEdgeAt ((((homEdge α F).map e).map p₀).ofEq he' hg') := by
        apply SSet.RelativeMorphism.Homotopy.ext
        change (t 𝓕 𝓖 K ▷ Δ[1]) ≫ α'.h = _
        rw [uncurryEdgeAt_h, uncurryEdgeAt_h]
        change _ = uncurry (SSet.yonedaEquiv.symm (((homEdge α F).map e).map p₀).edge)
        rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
        exact (uncurry_pre_app _ _).symm
      rw [hl, uncurryEdgeAt_class]
      exact congrArg homMk (Edge.ext hcol)
    change homMk (((homEdge β F).map d).ofEq hd heR) ≫
        homMk (((homEdge α F).map (𝓕.compactOpenTrace ≫ d)).ofEq heR hgR) =
      homMk (((homEdge γ F).map d).ofEq hd hgR) at h''
    rwa [hmid] at h''
  · rw [uncurryEdgeAt_class]
    exact isIso_homMk_of_edge_eq ((homEdge α F).map e) _ rfl
      (((mapHomotopyCategory_map_homMk e (homEdge α F)).symm) ▸
        (by let := hα F; infer_instance))
  · rw [uncurryEdgeAt_h]
    let i := (compactOpenSheaves X spaces.{u}).ι
    let preJ := (MonoidalClosed.pre (j 𝓕 𝓖 K)).app spaces.{u}
    change uncurry (SSet.yonedaEquiv.symm (((homEdge β F).map i).map preJ).edge) = _
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, uncurry_pre_app,
      Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, homEdge_yoneda]
    change _ ≫ uncurry (vertexEvaluation F β.h ≫ i) = _
    rw [← vertexEvaluation_postcomp, hβ, Category.assoc, vertexEvaluation_whiskerRight,
      𝓕.compactOpenUnit_h, vertexEvaluation_whiskerRight,
      AdjunctionUnitTransformation.component_yoneda]
    have hx : i.app (op ⦋0⦌) ((A (X := X)).app (op ⦋0⦌) F) =
        functionSpaceVertexEquiv _ spaces.{u} (ambientSource F) := by
      change (coherentSheafRestriction X spaces.{u} ≫
        (compactOpenSheaves X spaces.{u}).ι).app _ F = _
      rw [coherentSheafRestriction_ι]
      change ((MonoidalClosed.pre (compactOpensInclusion X)).app spaces.{u}).app _ F.val = _
      rw [show F.val = functionSpaceVertexEquiv _ spaces.{u} (sheafDiagram F) from
        (Equiv.apply_symm_apply _ _).symm, functionSpaceVertexEquiv_pre]
    rw [hx]
    rfl
  · rw [uncurryEdgeAt_h]
    change uncurry (SSet.yonedaEquiv.symm ((homEdge γ F).map d).edge) = _
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, homEdge_yoneda]
    change uncurry (vertexEvaluation F γ.h ≫ d) = _
    rw [hγ, vertexEvaluation_postcomp, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp,
      AdjunctionUnitTransformation.component_yoneda, Category.assoc]
    have h : coherentSheafRestriction X spaces.{u} ≫ d =
        (sheavesOfSpace X spaces.{u}).ι ≫
          (MonoidalClosed.pre (j 𝓕 𝓖 K ≫ compactOpensInclusion X)).app spaces.{u} := by
      change _ ≫ ((compactOpenSheaves X spaces.{u}).ι ≫ _) = _
      rw [← Category.assoc, coherentSheafRestriction_ι, Category.assoc,
        ← NatTrans.comp_app, ← MonoidalClosed.pre_map]
    rw [h]
    rfl

end
end HigherToposTheory.ProOpenSheafRestriction.CompactOpenFilter

namespace HigherToposTheory.ProOpenSheafRestriction.CompactOpenFilter

universe u

variable {X : Type (u + 1)} [TopologicalSpace X] [SpectralSpace X] [Small.{u} X]
variable (𝓕 : CompactOpenFilter X) (𝓖 : CompactOpenFilter 𝓕.core)
variable (F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌) (K : CompactOpen 𝓖.core)

set_option backward.isDefEq.respectTransparency false in
private theorem coneApex_vertex {J : SSet.{u}} {C : SSet.{u}} (q : simplicialRightCone J ⟶ C) :
    q.app (op ⦋0⦌) (simplicialRightConeVertex J) = colimitConeApex q := by
  rw [simplicialRightConeVertex, ← SSet.yonedaEquiv_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_prism_apex_of_id {J C : SSet.{u}} [C.Quasicategory]
    {q r : simplicialRightCone J ⟶ C} (H : SSet.Homotopy q r)
    (h : (SliceClassification.homEdge H (simplicialRightConeVertex J)).edge =
      (Edge.id (q.app (op ⦋0⦌) (simplicialRightConeVertex J))).edge) :
    IsIso (homMk (SliceClassification.homEdge H (simplicialRightConeVertex J))) :=
  isIso_homMk_of_edge_eq _ _ h.symm (by rw [HomotopyCategory.homMk_id]; infer_instance)

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_prism_apex_of_class {J C : SSet.{u}} [C.Quasicategory]
    {q r : simplicialRightCone J ⟶ C} (H : SSet.Homotopy q r) (h : IsIso (natTransHom H)) :
    IsIso (homMk (SliceClassification.homEdge H (simplicialRightConeVertex J))) := by
  let x := simplicialRightConeVertex J
  let ev := evalAtVertex x C
  have he : ((natTransEdge H).map ev).edge = (SliceClassification.homEdge H x).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [SSet.Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, SliceClassification.homEdge_yoneda]
    change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (curry H.h)) ≫ ev = _
    rw [Equiv.symm_apply_apply, comp_evalAtVertex, uncurry_curry]
  refine isIso_homMk_of_edge_eq _ _ he ?_
  rw [← mapHomotopyCategory_map_homMk]
  let := h
  exact inferInstanceAs (IsIso ((mapHomotopyCategory ev).map (natTransHom H)))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- The specified outer unit induces an equivalence of the colimit apexes, with the
actual chosen iterated pullback value at the end of the prism. -/
theorem exists_nestedPrismEquivalence
    (η : AdjunctionUnitTransformation (sheafPullback 𝓕.inclusion)
      (sheafDirectImage 𝓕.inclusion spaces.{u})) (hη : η.IsUnit) :
    let J := nerve (𝓕.ambientNbhds 𝓖 K)ᵒᵖ
    let J' := nerve (𝓕.coreNbhds 𝓖 K)ᵒᵖ
    let c := simplicialRightConeFunctor.map (𝓕.neighborhoodTrace 𝓖 K)
    ∃ (q : simplicialRightCone J ⟶ spaces.{u}) (r : simplicialRightCone J' ⟶ spaces.{u})
      (H : SSet.Homotopy q (c ≫ r)),
      IsColimitDiagram q ∧ IsColimitDiagram r ∧
      simplicialRightConeDiagram.app J ≫ q = 𝓕.ambientNeighborhoodDiagram 𝓖 F K ∧
      simplicialRightConeDiagram.app J' ≫ r =
        𝓕.coreNeighborhoodDiagram 𝓖 ((sheafPullback 𝓕.inclusion).app (op ⦋0⦌) F) K ∧
      (c ≫ r).app (op ⦋0⦌) (simplicialRightConeVertex J) =
        sheafValue ((sheafPullback 𝓖.inclusion).app (op ⦋0⦌)
          ((sheafPullback 𝓕.inclusion).app (op ⦋0⦌) F)) K.1 ∧
      (simplicialRightConeDiagram.app J ▷ Δ[1]) ≫ H.h =
        uncurry (SSet.yonedaEquiv.symm ((η.component F).map
          ((sheavesOfSpace X spaces.{u}).ι ≫
            (MonoidalClosed.pre (CategoryTheory.nerveMap (posetSubIncl
              (fun U : CompactOpen X ↦ K ≤ 𝓖.trace (𝓕.trace U))) ≫ compactOpensInclusion X)).app spaces.{u})).edge) ∧
      IsIso (homMk (SliceClassification.homEdge H (simplicialRightConeVertex J))) := by
  intro J J' c
  let t := 𝓕.neighborhoodTrace 𝓖 K
  let b := simplicialRightConeDiagram.app J
  let b' := simplicialRightConeDiagram.app J'
  let : J.Quasicategory := inferInstanceAs ((nerve (𝓕.ambientNbhds 𝓖 K)ᵒᵖ).Quasicategory)
  let : FunctorToTypes.Small.{u} J := small_nerve_op
  have hnat : b ≫ c = t ≫ b' := (simplicialRightConeDiagram.naturality t).symm
  obtain ⟨q, r₀, hq, hr₀, hqb, hr₀b, H₁, hH₁, hi₁⟩ :=
    𝓕.exists_nestedCollageCoconeComparison 𝓖 K (ambientSource F)
  obtain ⟨r, hrb, hr, hra⟩ := 𝓕.exists_isColimitDiagram_nestedTrace_of_ambientSheaf 𝓖 F K
  obtain ⟨β, α, γ, hγ, hα, hβh, hγh⟩ := 𝓕.exists_nestedUnitTriangle 𝓖 F K η hη
  have hrc := (isColimitDiagram_restrict_iff (𝓕.isCofinal_traceNbhds 𝓖 K) r).2 hr
  have hr₀c := (isColimitDiagram_restrict_iff (𝓕.isCofinal_traceNbhds 𝓖 K) r₀).1 hr₀
  have hr₀t : b ≫ (c ≫ r₀) = t ≫ (j' 𝓕 𝓖 K ≫ collageTarget 𝓕 F) := by
    rw [← Category.assoc, hnat, Category.assoc, hr₀b]
  have hrt : b ≫ (c ≫ r) =
      t ≫ 𝓕.coreNeighborhoodDiagram 𝓖 ((sheafPullback 𝓕.inclusion).app (op ⦋0⦌) F) K := by
    rw [← Category.assoc, hnat, Category.assoc, hrb]
  let αt := SliceClassification.homotopyPrecomp t α
  obtain ⟨H₂, hH₂⟩ := exists_colimitPrism αt hr₀t hrt hr₀c hr
  have hβ : β.h = (b ▷ Δ[1]) ≫ H₁.h := hβh.trans hH₁.symm
  obtain ⟨H, hH, happ⟩ := exists_colimitPrism_paste hq hr hqb hr₀t hrt H₁ H₂ β αt γ
    hβ hH₂.symm hγ
  have hiα : IsIso (natTransHom αt) := by
    rw [← natTransWhiskerLeft_natTransHom t rfl rfl α αt rfl]
    dsimp only [natTransWhiskerLeft]
    let := hα
    infer_instance
  have hi₂ : IsIso (natTransHom H₂) := isIso_colimitPrism_of_base (J := J) hr₀c hr H₂ hr₀t hrt αt hH₂.symm hiα
  refine ⟨q, r, H, hq, hrc, hqb, hrb, (coneApex_vertex _).trans hra, hH.trans hγh, ?_⟩
  rw [← homMk_homEdge_comp_of_natTransHom_comp happ]
  let := isIso_prism_apex_of_id H₁ hi₁
  let := isIso_prism_apex_of_class H₂ hi₂
  infer_instance

end HigherToposTheory.ProOpenSheafRestriction.CompactOpenFilter
