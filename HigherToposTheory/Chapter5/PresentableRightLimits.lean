module

public import HigherToposTheory.Chapter3.CartesianClassifierLimitSections
public import HigherToposTheory.Chapter4.SubcategoryLimits
public import HigherToposTheory.Chapter5.PresentableSectionLocalization
public import HigherToposTheory.Chapter5.PresentableSubcategories
public import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexOp
public import HigherToposTheory.Chapter4.OppositeLimitDiagrams
import all HigherToposTheory.Chapter6.ToposFibrations
import all HigherToposTheory.Chapter3.FlatJoyalCartesianModel
import HigherToposTheory.Chapter3.MarkedAnodyneOvercategories
import HigherToposTheory.Chapter6.SlicePresentability

/-!
# Limits in `Pr^R` (HTT Theorem 5.5.3.18)

Formalization of [HTT Theorem 5.5.3.18](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=490)
(April 9, 2017, printed p. 472):

> The ∞-category `Pr^R` admits small limits, and the inclusion functor `Pr^R ⊆ Ĉat∞` preserves
> small limits.

Here `Pr^R = prR.{u} ⊆ largeCatInfinity.{u}` is the subcategory of HTT Definition 5.5.3.1, and
"small" means `u`-small (`FunctorToTypes.Small.{u}`).
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

/-! ### `Pr^R` is determined by its edges -/

/-- A simplex of `catInfinity` lies in `prRAt` as soon as each of its edges does: membership is
defined by conditions on vertices and edges, and every vertex is the source of a degenerate
edge. -/
theorem isEdgeDeterminedSubcomplex_prRAt.{v} :
    IsEdgeDeterminedSubcomplex (prRAt.{u, v} : (catInfinity.{max u v}).Subcomplex) := by
  intro n σ hσ
  have hMap (k : SimplexCategory) (θ : ⦋1⦌ ⟶ n.unop) (β : k ⟶ ⦋1⦌) :
      stdSimplex.map β ≫ SSet.yonedaEquiv.symm (catInfinity.{max u v}.map θ.op σ) =
        stdSimplex.map (β ≫ θ) ≫ SSet.yonedaEquiv.symm σ := by
    have hα : SSet.yonedaEquiv.symm (catInfinity.{max u v}.map θ.op σ) =
        stdSimplex.map θ ≫ SSet.yonedaEquiv.symm σ := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
    rw [hα, ← Category.assoc, ← stdSimplex.map_comp]
  refine ⟨fun i ↦ ?_, fun θ ↦ ?_⟩
  · let θ : ⦋1⦌ ⟶ n.unop := SimplexCategory.σ 0 ≫ i
    have h := (hσ θ).1 (SimplexCategory.δ 1)
    rw [hMap] at h
    have hθ : SimplexCategory.δ 1 ≫ θ = i := by
      dsimp only [θ]
      rw [← Category.assoc, show SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.σ (0 : Fin 1) =
        𝟙 _ from SimplexCategory.δ_comp_σ_succ (i := 0), Category.id_comp]
    rwa [hθ] at h
  · have h := (hσ θ).2 (𝟙 ⦋1⦌)
    rwa [hMap, Category.id_comp] at h

/-- `Pr^R ⊆ Ĉat∞` is determined by its edges. -/
theorem isEdgeDeterminedSubcomplex_prR :
    IsEdgeDeterminedSubcomplex (prR.{u} : (largeCatInfinity.{u}).Subcomplex) :=
  isEdgeDeterminedSubcomplex_prRAt.{u, u + 1}

/-! ### Results cited by the printed proof -/

open PresentableSectionLocalization in
/-- **HTT Proposition 5.5.3.3(1)**, for Cartesian fibrations classified by maps to
`(Ĉat∞)ᵒᵖ = largeCatInfinity.{u}ᵒᵖ`. A Cartesian fibration `p : X → S` (a marked object over
`S♯` with the right lifting property against marked anodyne maps) classified by
`χ : S → (Ĉat∞)ᵒᵖ` is a presentable fibration if and only if `χ` factors through
`(Pr^R)ᵒᵖ ⊆ (Ĉat∞)ᵒᵖ`. -/
@[expose] def PresentableFibrationClassification : Prop :=
  ∀ {S : SSet.{u + 2}} (Z : MarkedSSetOver S) (χ : S ⟶ largeCatInfinity.{u}.op),
    MarkedSSet.markedAnodyne.rlp Z.hom → CartesianFibrationClassifiedBy Z χ →
      (IsPresentableFibration.{u, u + 2} Z.hom.hom ↔
        ∃ χ₀ : S ⟶ ((prR.{u}).op : SSet.{u + 2}), χ₀ ≫ (prR.{u}).op.ι = χ)

open PresentableSectionLocalization in
/-- **HTT Proposition 5.5.3.17**, in the form of its formalized assembly: for a presentable
fibration `p : X → S` over a `u`-small simplicial set, the ∞-category of sections is presentable
and the full subcategory of Cartesian sections is strongly reflective. -/
@[expose] def SectionPresentability : Prop :=
  ∀ {X S : SSet.{u + 2}} (p : X ⟶ S), IsPresentableFibration.{u, u + 2} p →
    FunctorToTypes.Small.{u} S →
      IsPresentableQuasicategory.{u, u + 2} (sectionSpace p (𝟙 S)) ∧
        IsStronglyReflectiveSubcategory.{u, u + 2} (cartesianSectionsProperty p)

open PresentableSectionLocalization in
/-- The assembly of HTT Proposition 5.5.3.17 supplies `SectionPresentability` from the results
of §5.4.7, §5.5.2 and §5.5.4 that its printed proof cites: accessibility of section
∞-categories (HTT Corollary 5.4.7.17), left adjoints of the edge restrictions (HTT
Corollary 5.5.2.9), preimages of strongly reflective subcategories under right adjoints (HTT
Lemma 5.5.4.17), and small intersections of strongly reflective subcategories (HTT
Lemma 5.5.4.18). -/
theorem sectionPresentability_of_upstream
    (hAcc : ∀ {X S : SSet.{u + 2}} (p : X ⟶ S), IsPresentableFibration.{u, u + 2} p →
      FunctorToTypes.Small.{u} S →
      ∃ κ : Cardinal.{u}, IsKappaAccessibleQuasicategory.{u + 2, u, u} (sectionSpace p (𝟙 S)) κ)
    (hAccEdge : ∀ {X S : SSet.{u + 2}} (p : X ⟶ S), IsPresentableFibration.{u, u + 2} p →
      FunctorToTypes.Small.{u} S → ∀ e : (Δ[1] : SSet.{u + 2}) ⟶ S,
      ∃ κ : Cardinal.{u},
        IsKappaAccessibleQuasicategory.{u + 2, u, u} (sectionSpace (pullback.snd p e) (𝟙 Δ[1])) κ)
    (hLeft : ∀ {X S : SSet.{u + 2}} (p : X ⟶ S), IsPresentableFibration.{u, u + 2} p →
      FunctorToTypes.Small.{u} S → ∀ e : (Δ[1] : SSet.{u + 2}) ⟶ S,
      ∃ L, IsQuasicategoryLeftAdjoint L (edgeRestriction p e))
    (h17 : ∀ {C D : SSet.{u + 2}} [C.Quasicategory] [D.Quasicategory] {f : C ⟶ D} {g : D ⟶ C},
      IsPresentableQuasicategory.{u, u + 2} C → IsPresentableQuasicategory.{u, u + 2} D →
      IsQuasicategoryLeftAdjoint f g → ∀ P : ObjectProperty C.HomotopyCategory,
      IsStronglyReflectiveSubcategory.{u, u + 2} P →
      IsStronglyReflectiveSubcategory.{u, u + 2} (P.inverseImage (mapHomotopyCategory g)))
    (hInter : ∀ {X S : SSet.{u + 2}} (p : X ⟶ S) {I : Type (u + 2)} [Small.{u} I]
      (P : I → ObjectProperty (sectionSpace p (𝟙 S)).HomotopyCategory),
      IsPresentableQuasicategory.{u, u + 2} (sectionSpace p (𝟙 S)) →
      (∀ i, IsStronglyReflectiveSubcategory.{u, u + 2} (P i)) →
      IsStronglyReflectiveSubcategory.{u, u + 2} (fun x ↦ ∀ i, P i x)) :
    SectionPresentability.{u} := by
  intro X S p hp hS
  exact proposition_5_5_3_17_of_upstream hp (hAcc p hp hS) (hAccEdge p hp hS) (hLeft p hp hS)
    h17 (hInter p)

/-! ### The cone point of a limit of presentable ∞-categories -/

set_option backward.isDefEq.respectTransparency false in
private theorem simplicialRightConePoint_comp_simplicialLeftConeOpIso_inv (K : SSet.{u}) :
    simplicialRightConePoint.app K.op ≫ (simplicialLeftConeOpIso K).inv =
      (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (simplicialLeftConePoint.app K) := by
  rw [Iso.comp_inv_eq]
  change simplicialJoinInr K.op Δ[0] = ((stdSimplex.opIso ⦋0⦌).inv ≫
    opFunctor.map (simplicialJoinInl Δ[0] K)) ≫ (simplicialJoinOpIso Δ[0] K).hom ≫
      simplicialJoinBifunctor.map (𝟙 K.op ×ₘ (stdSimplex.opIso ⦋0⦌).hom)
  rw [Category.assoc, ← Category.assoc (opFunctor.map _)]
  change _ = _ ≫ (opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinInl Δ[0] K) ≫
    (simplicialJoinOpIso Δ[0] K).hom) ≫ _
  rw [simplicialJoinOpIso_inl]
  have hn := simplicialJoinInr_naturality (𝟙 K.op) (stdSimplex.opIso.{u} ⦋0⦌).hom
  erw [hn, Iso.inv_hom_id_assoc]

/-- The cone point of the actual opposite of a cone is the opposite of its cone point. -/
theorem oppositeLimitConeDiagram_app_vertex {K C : SSet.{u}} (q : simplicialLeftCone K ⟶ C) :
    (oppositeLimitConeDiagram q).app (op ⦋0⦌) (simplicialRightConeVertex K.op) =
      opObjEquiv.symm (q.app (op ⦋0⦌) (simplicialLeftConeVertex K)) := by
  have h : SSet.yonedaEquiv (simplicialRightConePoint.app K.op ≫ oppositeLimitConeDiagram q) =
      opObjEquiv.symm (SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ q)) := by
    rw [oppositeLimitConeDiagram, ← Category.assoc,
      simplicialRightConePoint_comp_simplicialLeftConeOpIso_inv, Category.assoc,
      ← Functor.map_comp, yonedaEquiv_map_op]
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp] at h
  exact h

private theorem sharpDiagram_id_eq (S : SSet.{u}) :
    MarkedSSet.sharpDiagram (𝟙 S) = MarkedSSetOver.mk (MarkedSSet.sharp.obj S) (𝟙 S) := by
  rw [MarkedSSet.sharpDiagram, MarkedSSet.sharp.map_id]
  rfl

/-- The sections of a Cartesian fibrant object `Z` over `S♯` are the Cartesian sections of its
underlying Cartesian fibration. -/
private theorem nonempty_cartesianSections_iso_flatMapOver {S : SSet.{u}} (Z : MarkedSSetOver S)
    (hZ : MarkedSSet.markedAnodyne.rlp Z.hom) :
    ∃ _ : IsCartesianFibration Z.hom.hom,
      Nonempty ((cartesianSections Z.hom.hom : SSet.{u}) ≅
        (MarkedSSet.flatMapOver (MarkedSSet.sharpDiagram (𝟙 S)) Z : SSet.{u})) := by
  obtain ⟨hp, hm⟩ := (MarkedSSet.rlp_markedAnodyne_toSharp_iff Z.left Z.hom.hom).1 hZ
  refine ⟨hp, ⟨cartesianSectionsIsoFlatMapOver Z.hom.hom hp ≪≫ ?_⟩⟩
  let N := MarkedSSet.natural Z.hom.hom hp
  let f : N ⟶ Z.left :=
    { hom := 𝟙 _
      map_mem := fun {e} he ↦ by
        exact (hm e).2 he }
  let g : Z.left ⟶ N :=
    { hom := 𝟙 _
      map_mem := fun {e} he ↦ by
        exact (hm e).1 he }
  let e : MarkedSSetOver.mk N Z.hom.hom ≅ Z :=
    Over.isoMk { hom := f, inv := g, hom_inv_id := rfl, inv_hom_id := rfl } rfl
  exact eqToIso (congrArg (fun A ↦ (MarkedSSet.flatMapOver A
      (MarkedSSetOver.mk (MarkedSSet.natural Z.hom.hom hp) Z.hom.hom) : SSet.{u}))
    (sharpDiagram_id_eq S).symm) ≪≫
      (MarkedSSet.flatMapOverFunctor (MarkedSSet.sharpDiagram (𝟙 S))).mapIso e

open PresentableSectionLocalization in
/-- **The first step of the printed proof of HTT Theorem 5.5.3.18.** The cone point of a small
limit cone in `Ĉat∞` over a diagram in `Pr^R` is a presentable ∞-category. By HTT
Corollary 3.3.3.2 the cone point is equivalent to the ∞-category of Cartesian sections of the
classified Cartesian fibration, which is a presentable fibration by HTT Proposition 5.5.3.3(1);
its ∞-category of Cartesian sections is presentable by HTT Proposition 5.5.3.17. -/
theorem conePoint_mem_prR (h3 : PresentableFibrationClassification.{u})
    (h17 : SectionPresentability.{u}) {K : SSet.{u + 2}} [hK : FunctorToTypes.Small.{u} K]
    (q : simplicialLeftCone K ⟶ largeCatInfinity.{u}) (d : K ⟶ (prR.{u} : SSet.{u + 2}))
    (hd : simplicialLeftConeDiagram.app K ≫ q = d ≫ prR.{u}.ι) (hq : IsLimitDiagram q) :
    q.app (op ⦋0⦌) (simplicialLeftConeVertex K) ∈ prR.{u}.obj (op ⦋0⦌) := by
  have hlim : IsLimitDiagram (oppositeCoconeDiagram (oppositeLimitConeDiagram q)) :=
    (isColimitDiagram_iff_isLimitDiagram_opposite _).1
      ((isLimitDiagram_iff_isColimitDiagram_opposite q).1 hq)
  let χ := simplicialRightConeDiagram.app K.op ≫ oppositeLimitConeDiagram q
  have hχ : χ = opFunctor.map (d ≫ prR.{u}.ι) := by
    dsimp only [χ, oppositeLimitConeDiagram]
    rw [simplicialLeftConeOpIso_inv_diagram_assoc, ← Functor.map_comp, hd]
  have hχ₀ : ∃ χ₀ : K.op ⟶ ((prR.{u}).op : SSet.{u + 2}), χ₀ ≫ (prR.{u}).op.ι = χ := by
    refine ⟨Subcomplex.lift χ ?_, Subcomplex.lift_ι _ _⟩
    rintro n _ ⟨x, rfl⟩
    rw [hχ]
    exact (d.app _ x).2
  let Z := cartesianClassifierPullback χ
  have hZ : MarkedSSet.markedAnodyne.rlp Z.hom := cartesianClassifierPullback_rlp χ
  have hpres : IsPresentableFibration.{u, u + 2} Z.hom.hom :=
    (h3 Z χ hZ (cartesianFibrationClassifiedBy_cartesianClassifierPullback χ)).2 hχ₀
  have hKop : FunctorToTypes.Small.{u} K.op := fun n ↦ hK _
  have hC := (h17 Z.hom.hom hpres hKop).2.2.2
  obtain ⟨f, hf⟩ := exists_categoricalEquivalence_limit_cartesianSections χ Z hZ
    (cartesianFibrationClassifiedBy_cartesianClassifierPullback χ) _ rfl hlim
  obtain ⟨hp, ⟨e⟩⟩ := nonempty_cartesianSections_iso_flatMapOver Z hZ
  let : (cartesianSections Z.hom.hom : SSet.{u + 2}).Quasicategory :=
    quasicategory_cartesianSections_of_isCartesianFibration hp
  have hfe : SSet.categoricalEquivalences (f ≫ e.inv) :=
    SSet.categoricalEquivalences.comp_mem _ _ hf (SSet.categoricalEquivalences.of_isIso _)
  have hlift := (isPresentableQuasicategory_iff_of_categoricalEquivalences hfe).2 hC
  erw [oppositeLimitConeDiagram_app_vertex, Equiv.apply_symm_apply] at hlift
  rw [mem_prR_obj_zero_iff]
  have := (catInfinity.vertexEquiv (q.app (op ⦋0⦌) (simplicialLeftConeVertex K))).2
  exact (IsPresentableQuasicategory.ulift_iff.{u, u + 1} _).1 hlift

/-! ### The reduction of the printed proof -/

/-- **HTT Corollary 4.2.4.8, as used in HTT §3.3.3** (printed p. 214: "It follows from
Corollary 4.2.4.8 that `Cat∞` admits (small) limits"), for the ∞-category
`Ĉat∞ = largeCatInfinity.{u} = catInfinity.{u + 1}` and its own smallness universe `u + 1`. -/
@[expose] def LargeCatInfinityAdmitsSmallLimits : Prop :=
  PresentableSectionLocalization.AdmitsSmallLimits.{u + 1, u + 2} (largeCatInfinity.{u} : SSet.{u + 2})

private theorem small_succ_of_small {K : SSet.{u + 2}} (hK : FunctorToTypes.Small.{u} K) :
    FunctorToTypes.Small.{u + 1} K :=
  fun j ↦ by
    have := hK j
    exact small_lift.{u + 2, u + 1, u} (K.obj j)

/-- The reduction made at the start and at the end of the printed proof of HTT Theorem 5.5.3.18.
Suppose that every small limit cone in `Ĉat∞` over a diagram in `Pr^R` factors through `Pr^R`,
and that for every cone in `Pr^R` over the same diagram the cone point component of each
comparison map lies in `Pr^R`. Since `Ĉat∞` admits small limits, `Pr^R` admits small limits and
the inclusion `Pr^R ⊆ Ĉat∞` preserves them. -/
theorem prR_admitsSmallLimits_and_preservesSmallLimits_of_cones
    (hLim : LargeCatInfinityAdmitsSmallLimits.{u})
    (hcone : ∀ {K : SSet.{u + 2}} [FunctorToTypes.Small.{u} K]
      (q : simplicialLeftCone K ⟶ largeCatInfinity.{u}) (d : K ⟶ (prR.{u} : SSet.{u + 2})),
      simplicialLeftConeDiagram.app K ≫ q = d ≫ prR.{u}.ι → IsLimitDiagram q →
        (∃ q₀ : simplicialLeftCone K ⟶ (prR.{u} : SSet.{u + 2}), q₀ ≫ prR.{u}.ι = q) ∧
        ∀ (r : simplicialJoin (Δ[1] : SSet.{u + 2}) K ⟶ largeCatInfinity.{u})
          (r₀ : simplicialLeftCone K ⟶ (prR.{u} : SSet.{u + 2})),
          simplicialJoinBifunctor.map (stdSimplex.δ 0 ×ₘ 𝟙 K) ≫ r = q →
          simplicialJoinBifunctor.map (stdSimplex.δ 1 ×ₘ 𝟙 K) ≫ r = r₀ ≫ prR.{u}.ι →
          SSet.yonedaEquiv (simplicialJoinInl (Δ[1] : SSet.{u + 2}) K ≫ r) ∈
            prR.{u}.obj (op ⦋1⦌)) :
    PresentableSectionLocalization.AdmitsSmallLimits.{u, u + 2} (prR.{u} : SSet.{u + 2}) ∧
      PreservesSmallLimits.{u, u + 2} prR.{u}.ι := by
  -- Every small diagram in `Pr^R` has a limit cone in `Pr^R` which is a limit cone in `Ĉat∞`.
  have hExists : ∀ {K : SSet.{u + 2}} [FunctorToTypes.Small.{u} K] (d : K ⟶ (prR.{u} : SSet.{u + 2})),
      ∃ q₀ : simplicialLeftCone K ⟶ (prR.{u} : SSet.{u + 2}),
        simplicialLeftConeDiagram.app K ≫ q₀ = d ∧ IsLimitDiagram q₀ ∧
          IsLimitDiagram (q₀ ≫ prR.{u}.ι) := by
    intro K hK d
    have : FunctorToTypes.Small.{u + 1} K := small_succ_of_small hK
    obtain ⟨q, hqd, hq⟩ := hLim (d ≫ prR.{u}.ι)
    obtain ⟨⟨q₀, rfl⟩, hedge⟩ := hcone q d hqd hq
    refine ⟨q₀, ?_, ?_, hq⟩
    · rw [← cancel_mono prR.{u}.ι, Category.assoc]
      exact hqd
    · exact isLimitDiagram_of_isLimitDiagram_comp_ι isEdgeDeterminedSubcomplex_prR q₀ hq
        (fun r r₀ h₀ h₁ ↦ hedge r r₀ h₀ h₁)
  let : (prR.{u} : SSet.{u + 2}).Quasicategory := quasicategory_prR
  refine ⟨fun {K} _ d ↦ ?_, fun {K} _ q' hq' ↦ ?_⟩
  · obtain ⟨q₀, hd, hq₀, -⟩ := hExists d
    exact ⟨q₀, hd, hq₀⟩
  · have : FunctorToTypes.Small.{u} ((𝟭 SSet.{u + 2}).obj K) := ‹FunctorToTypes.Small.{u} K›
    obtain ⟨q₀, hd, hq₀, hq₀S⟩ := hExists (simplicialLeftConeDiagram.app K ≫ q')
    exact isLimitDiagram_comp_ι_of_isLimitDiagram q₀ q' hd.symm hq₀ hq₀S hq'

end

end HigherToposTheory
