module

public import HigherToposTheory.Chapter4.SmallSubcomplexColimitAssembly
public import LeanFormalizations.Quasicategories.RightExactColimits
import HigherToposTheory.Chapter2.UndercategoryFiberHomotopy
import HigherToposTheory.Chapter2.UndercategoryFiberPushouts
import HigherToposTheory.Chapter4.DiagramDecompositionRightAnodyne

/-!
# Preservation of colimits via small subcomplexes

[HTT Corollary 4.2.3.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=271),
printed p. 253. The comparison uses the two restriction maps of Corollary
4.2.3.10 for the decomposition by small subcomplexes. Proposition 4.2.3.8
proves that the nerve of the indexing poset is right anodyne in that decomposition.
-/

public section

open CategoryTheory MorphismProperty Opposite SSet
open scoped Cardinal Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

open DiagramDecomposition
open LeanFormalizations.Quasicategories (PreservesKappaSmallColimits joinExtensionsPostcomp)

/-- The preservation of each colimit whose shape is the nerve of a
`κ`-small `τ`-filtered poset. -/
@[expose]
def PreservesSmallFilteredPosetColimits {C D : SSet.{u}} (f : C ⟶ D)
    (τ κ : Cardinal.{v}) : Prop :=
  ∀ (I : Type u) [PartialOrder I], HasCardinalLT I κ → IsKappaFiltered (nerve I) τ →
    ∀ ⦃p : nerve I ⟶ C⦄ ⦃c : (simplicialUndercategory p) _⦋0⦌⦄, IsInfinityColimit p c →
      IsInfinityColimit (p ≫ f) ((simplicialUndercategoryPostcomp p f).app (op ⦋0⦌) c)

/-- The shared small-colimit preservation predicate in the Book undercategory. -/
theorem preservesKappaSmallColimits_iff_isInfinityColimit {C D : SSet.{u}}
    (f : C ⟶ D) (κ : Cardinal.{v}) :
    PreservesKappaSmallColimits f κ ↔
      ∀ ⦃K : SSet.{u}⦄, HasCardinalLT K.N κ →
        ∀ ⦃p : K ⟶ C⦄ ⦃c : (simplicialUndercategory p) _⦋0⦌⦄, IsInfinityColimit p c →
          IsInfinityColimit (p ≫ f) ((simplicialUndercategoryPostcomp p f).app (op ⦋0⦌) c) := by
  have postcomp (K : SSet.{u}) (p : K ⟶ C) (c : (simplicialUndercategory p) _⦋0⦌) :
      (simplicialUndercategoryIsoShared (p ≫ f)).hom.app (op ⦋0⦌)
          ((simplicialUndercategoryPostcomp p f).app (op ⦋0⦌) c) =
        (joinExtensionsPostcomp p f).app (op ⦋0⦌)
          ((simplicialUndercategoryIsoShared p).hom.app (op ⦋0⦌) c) :=
    ConcreteCategory.congr_hom (congr_app (simplicialUndercategoryIsoShared_postcomp p f) _) c
  constructor
  · intro h K hK p c hc
    apply (isInfinityColimit_iff_isColimitCocone _ _).2
    rw [postcomp]
    exact h hK ((isInfinityColimit_iff_isColimitCocone p c).1 hc)
  · intro h K hK p c hc
    let e := simplicialUndercategoryIsoShared p
    let b := e.inv.app (op ⦋0⦌) c
    have hb : e.hom.app (op ⦋0⦌) b = c := by
      change (e.inv ≫ e.hom).app (op ⦋0⦌) c = c
      rw [e.inv_hom_id]
      rfl
    have hColim := (isInfinityColimit_iff_isColimitCocone p b).2 (hb.symm ▸ hc)
    have hImage := (isInfinityColimit_iff_isColimitCocone (p ≫ f) _).1 (h hK hColim)
    rw [postcomp] at hImage
    exact hb ▸ hImage

/-- Postcomposition sends an actual colimiting join cone of small shape to
a colimiting join cone under small-colimit preservation. -/
theorem isColimitDiagram_postcomp_of_preservesKappaSmallColimits_stage
    {K C D : SSet.{u}} {κ : Cardinal.{v}} {f : C ⟶ D}
    (hf : PreservesKappaSmallColimits f κ) (hK : HasCardinalLT K.N κ)
    {c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C} (hc : IsColimitDiagram c) :
    IsColimitDiagram (c ≫ f) := by
  let p := simplicialJoinInl K Δ[0] ≫ c
  let e := simplicialUndercategoryVertexEquiv p
  let z := e.symm ⟨c, rfl⟩
  have hz : (e z).val = c := congrArg Subtype.val (e.apply_symm_apply ⟨c, rfl⟩)
  have hColim : IsInfinityColimit p z := by
    apply (isInfinityColimit_iff_isColimitDiagram p z).2
    change IsColimitDiagram (e z).val
    rwa [hz]
  have hImage := (isInfinityColimit_iff_isColimitDiagram _ _).1
    ((preservesKappaSmallColimits_iff_isInfinityColimit f κ).1 hf hK hColim)
  rw [simplicialUndercategoryVertexEquiv_postcomp] at hImage
  change IsColimitDiagram ((e z).val ≫ f) at hImage
  rwa [hz] at hImage

/-- Restricting the shape of an undercategory commutes strictly with
postcomposing its ambient diagram. -/
theorem simplicialUndercategoryRestriction_postcomp
    {A K C D : SSet.{u}} (q : K ⟶ C) {p : A ⟶ C} (i : A ⟶ K)
    (h : i ≫ q = p) (f : C ⟶ D) :
    simplicialUndercategoryChange q i (𝟙 C) (by rw [Category.comp_id, h]) ≫
        simplicialUndercategoryPostcomp p f =
      simplicialUndercategoryPostcomp q f ≫
        simplicialUndercategoryChange (q ≫ f) i (𝟙 D)
          (by rw [Category.comp_id, ← Category.assoc, h]) := by
  simp only [simplicialUndercategoryPostcomp, simplicialUndercategoryChange_comp,
    Category.id_comp, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Corollary 4.2.3.12.** If the source is `κ`-cocomplete, preserving
`κ`-small colimits is equivalent to preserving `τ`-small colimits and colimits
over `κ`-small `τ`-filtered posets. Here the small-subcomplex instances of the
right-anodyne conclusion of Proposition 4.2.3.8 are supplied as a hypothesis. -/
theorem preservesKappaSmallColimits_iff_smallFilteredPosetColimits_of_rightAnodyne
    {C D : SSet.{u}} [D.Quasicategory] {τ κ : Cardinal.{v}}
    (hC : IsKappaClosed C κ) (hτ : τ.IsRegular)
    (hpow : ∀ a < τ, ∀ b < κ, b ^ a < κ)
    (hRight : ∀ K : SSet.{u},
      IsRightAnodyne (nerveInclusion (subcomplexDiagram (smallSubcomplexFamily K τ))))
    (f : C ⟶ D) :
    PreservesKappaSmallColimits f κ ↔
      PreservesKappaSmallColimits f τ ∧ PreservesSmallFilteredPosetColimits f τ κ := by
  let := hC.quasicategory
  have hκ := hC.isRegular
  have hle : τ ≤ κ := by
    by_contra! hlt
    have htwo : (2 : Cardinal.{v}) < κ := (Cardinal.ofNat_lt_aleph0).trans_le hκ.aleph0_le
    exact (Cardinal.cantor κ).not_ge (hpow κ hlt 2 htwo).le
  rw [preservesKappaSmallColimits_iff_isInfinityColimit f κ]
  constructor
  · intro hf
    constructor
    · apply (preservesKappaSmallColimits_iff_isInfinityColimit f τ).2
      intro K hK p c hc
      exact hf (hK.of_le hle) hc
    · intro I _ hI _ p c hc
      exact hf (hasCardinalLT_nerve_of_partialOrder hκ.aleph0_le hI) hc
  · rintro ⟨hsmall, hfiltered⟩ K hK p c hc
    let F := subcomplexDiagram (smallSubcomplexFamily K τ)
    have hCτ : IsKappaClosed C τ :=
      ⟨hC.quasicategory, hτ, fun hA r ↦ hC.exists_colimit (hA.of_le hle) r⟩
    obtain ⟨q, hp, hstage⟩ := exists_smallSubcomplexDecompositionExtension hCτ p
    have hn := hRight K
    let R := prefixUndercategoryRestriction F p q hp
    have hR : (monomorphisms SSet.{u}).rlp R := by
      rw [SSet.rlp_monomorphisms]
      exact (trivialKanFibrations_colimitComparison F p q hp hstage hn).1
    obtain ⟨s, _, hs, _⟩ := SSet.exists_coherentSection_of_rlp_monomorphisms hR
    let b := s.app (op ⦋0⦌) c
    have hbc : R.app (op ⦋0⦌) b = c :=
      ConcreteCategory.congr_hom (congr_app hs (op ⦋0⦌)) c
    let d := nerveInclusion F ≫ q
    let a := (nerveUndercategoryRestriction F q).app (op ⦋0⦌) b
    obtain ⟨hprefix, hnerve⟩ := isHInitial_colimitComparison_iff F p q hp hstage hn b
    have hb : SimplicialMap.IsHInitial b :=
      hprefix.2 (hbc.symm ▸ (isInfinityColimit_iff_isHInitial p c).1 hc)
    have ha : IsInfinityColimit d a := (isInfinityColimit_iff_isHInitial d a).2 (hnerve.1 hb)
    have haImage := hfiltered (SmallSubcomplex K τ)
      (SmallSubcomplex.hasCardinalLT hτ hκ hK hpow) (SmallSubcomplex.isKappaFiltered_nerve hτ) ha
    have hp' : prefixInclusion F ≫ (q ≫ f) = p ≫ f := by rw [← Category.assoc, hp]
    have hstage' (i : SmallSubcomplex K τ) : IsColimitDiagram (coneMap F i ≫ (q ≫ f)) := by
      rw [← Category.assoc]
      exact isColimitDiagram_postcomp_of_preservesKappaSmallColimits_stage hsmall i.property (hstage i)
    let b' := (simplicialUndercategoryPostcomp q f).app (op ⦋0⦌) b
    have hnerveEq :
        (nerveUndercategoryRestriction F (q ≫ f)).app (op ⦋0⦌) b' =
          (simplicialUndercategoryPostcomp d f).app (op ⦋0⦌) a :=
      ConcreteCategory.congr_hom
        (congr_app (simplicialUndercategoryRestriction_postcomp q (nerveInclusion F) rfl f).symm
          (op ⦋0⦌)) b
    have hprefixEq :
        (prefixUndercategoryRestriction F (p ≫ f) (q ≫ f) hp').app (op ⦋0⦌) b' =
          (simplicialUndercategoryPostcomp p f).app (op ⦋0⦌) c :=
      (ConcreteCategory.congr_hom
        (congr_app (simplicialUndercategoryRestriction_postcomp q (prefixInclusion F) hp f).symm
          (op ⦋0⦌)) b).trans (congrArg ((simplicialUndercategoryPostcomp p f).app (op ⦋0⦌)) hbc)
    obtain ⟨hprefix', hnerve'⟩ :=
      isHInitial_colimitComparison_iff F (p ≫ f) (q ≫ f) hp' hstage' hn b'
    apply (isInfinityColimit_iff_isHInitial _ _).2
    have hImage := (isInfinityColimit_iff_isHInitial _ _).1 haImage
    exact hprefixEq ▸ hprefix'.1 (hnerve'.2 (hnerveEq.symm ▸ hImage))

/-- **HTT Corollary 4.2.3.12.** For regular cardinals `τ` and `κ` satisfying
the printed power bound, a functor from a `κ`-cocomplete quasicategory preserves
`κ`-small colimits exactly when it preserves `τ`-small colimits and colimits
indexed by nerves of `κ`-small `τ`-filtered posets. -/
theorem preservesKappaSmallColimits_iff_smallFilteredPosetColimits
    {C D : SSet.{u}} [D.Quasicategory] {τ κ : Cardinal.{v}}
    (hC : IsKappaClosed C κ) (hτ : τ.IsRegular)
    (hpow : ∀ a < τ, ∀ b < κ, b ^ a < κ) (f : C ⟶ D) :
    PreservesKappaSmallColimits f κ ↔
      PreservesKappaSmallColimits f τ ∧ PreservesSmallFilteredPosetColimits f τ κ := by
  apply preservesKappaSmallColimits_iff_smallFilteredPosetColimits_of_rightAnodyne hC hτ hpow _ f
  intro K
  obtain ⟨hnd, hdeg⟩ := smallSubcomplexFamily_simplexLiftConditions K hτ
  exact isRightAnodyne_nerveInclusion
    (subcomplexDiagram (smallSubcomplexFamily K τ)) hnd hdeg

end

end HigherToposTheory
