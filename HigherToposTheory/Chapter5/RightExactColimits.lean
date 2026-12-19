module

public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter5.KappaClosed
public import HigherToposTheory.Chapter5.RightExact
import LeanFormalizations.Quasicategories.RightExactColimits
import LeanFormalizations.Quasicategories.RightExactUndercategories

/-!
# Right exactness and small colimits

HTT Lemma 5.3.2.8 and Proposition 5.3.2.9 for the Book undercategory and
colimit cocone. The Book comparison transports the shared undercategory
theorem and the converse colimit criterion along actual postcomposition.
At `ℵ₀`, the two directions give the finite-colimit criterion in
[HTT Remark 5.3.2.3, printed p. 389](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=407).
-/

public section

open CategoryTheory Opposite
open scoped Simplicial

universe u v

namespace HigherToposTheory

/-- **HTT Lemma 5.3.2.8.** A `κ`-right exact map induces a `κ`-right exact
map on undercategories of a `κ`-small diagram and its image. -/
theorem IsKappaRightExact.simplicialUndercategoryPostcomp
    {K C D : SSet.{u}} {κ : Cardinal.{v}} {f : C ⟶ D}
    (hf : IsKappaRightExact f κ) (hK : HasCardinalLT K.N κ) (p : K ⟶ C) :
    IsKappaRightExact (HigherToposTheory.simplicialUndercategoryPostcomp p f) κ := by
  let e := simplicialUndercategoryIsoShared p
  let e' := simplicialUndercategoryIsoShared (p ≫ f)
  let g := LeanFormalizations.Quasicategories.joinExtensionsPostcomp p f
  have hShared := ((isKappaRightExact_iff_shared f κ).1 hf).joinExtensionsPostcomp hK p
  have hg : IsKappaRightExact g κ := (isKappaRightExact_iff_shared g κ).2 hShared
  have : C.Quasicategory := hf.1
  have : D.Quasicategory := hf.2.1
  have : (simplicialUndercategory p).Quasicategory := quasicategory_simplicialUndercategory p
  have : (simplicialUndercategory (p ≫ f)).Quasicategory :=
    quasicategory_simplicialUndercategory (p ≫ f)
  have : (LeanFormalizations.Quasicategories.joinExtensions p).Quasicategory := hg.1
  have : (LeanFormalizations.Quasicategories.joinExtensions (p ≫ f)).Quasicategory := hg.2.1
  have hPostcomp : HigherToposTheory.simplicialUndercategoryPostcomp p f =
      e.hom ≫ g ≫ e'.inv := by
    apply (cancel_mono e'.hom).1
    rw [Category.assoc, Category.assoc, e'.inv_hom_id, Category.comp_id]
    exact simplicialUndercategoryIsoShared_postcomp p f
  rw [hPostcomp]
  exact (isKappaRightExact_of_isIso hf.2.2.1 e.hom).comp
    (hg.comp (isKappaRightExact_of_isIso hf.2.2.1 e'.inv))

/-- **HTT Proposition 5.3.2.9(1).** A `κ`-right exact map preserves each
existing colimit of a `κ`-small diagram. -/
theorem IsKappaRightExact.isInfinityColimit_postcomp
    {K C D : SSet.{u}} {κ : Cardinal.{v}} {f : C ⟶ D}
    (hf : IsKappaRightExact f κ) (hK : HasCardinalLT K.N κ) {p : K ⟶ C}
    {c : (simplicialUndercategory p) _⦋0⦌} (hc : IsInfinityColimit p c) :
    IsInfinityColimit (p ≫ f)
      ((HigherToposTheory.simplicialUndercategoryPostcomp p f).app (op ⦋0⦌) c) :=
  (hf.simplicialUndercategoryPostcomp hK p).isInitial_image hc

/-- The cone formulation of **HTT Proposition 5.3.2.9(1)**. -/
theorem IsKappaRightExact.isColimitDiagram_postcomp
    {K C D : SSet.{u}} {κ : Cardinal.{v}} {f : C ⟶ D}
    (hf : IsKappaRightExact f κ) (hK : HasCardinalLT K.N κ)
    {c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C} (hc : IsColimitDiagram c) :
    IsColimitDiagram (c ≫ f) := by
  let p := simplicialJoinInl K Δ[0] ≫ c
  let e := simplicialUndercategoryVertexEquiv p
  let z := e.symm ⟨c, rfl⟩
  have hz : (e z).val = c := congrArg Subtype.val (e.apply_symm_apply ⟨c, rfl⟩)
  have hzColimit : IsInfinityColimit p z := by
    apply (isInfinityColimit_iff_isColimitDiagram p z).2
    change IsColimitDiagram (e z).val
    rwa [hz]
  have hImage := (isInfinityColimit_iff_isColimitDiagram _ _).1
    (hf.isInfinityColimit_postcomp hK hzColimit)
  rw [simplicialUndercategoryVertexEquiv_postcomp] at hImage
  change IsColimitDiagram ((e z).val ≫ f) at hImage
  rwa [hz] at hImage

/-- **HTT Proposition 5.3.2.9(2).** A map that preserves `κ`-small colimits
is `κ`-right exact if its source has all such colimits. -/
theorem isKappaRightExact_of_preservesKappaSmallColimits
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {κ : Cardinal.{v}}
    (hκ : κ.IsRegular) {f : C ⟶ D}
    (hC : ∀ ⦃K : SSet.{u}⦄, HasCardinalLT K.N κ → ∀ p : K ⟶ C, ∃ c, IsInfinityColimit p c)
    (hf : ∀ ⦃K : SSet.{u}⦄, HasCardinalLT K.N κ →
      ∀ ⦃p : K ⟶ C⦄ ⦃c : (simplicialUndercategory p) _⦋0⦌⦄, IsInfinityColimit p c →
        IsInfinityColimit (p ≫ f) ((simplicialUndercategoryPostcomp p f).app (op ⦋0⦌) c)) :
    IsKappaRightExact f κ := by
  apply (isKappaRightExact_iff_shared f κ).2
  apply LeanFormalizations.Quasicategories.isKappaRightExact_of_preservesKappaSmallColimits hκ
  · intro K hK p
    obtain ⟨c, hc⟩ := hC hK p
    exact ⟨_, (isInfinityColimit_iff_isColimitCocone p c).1 hc⟩
  · intro K hK p c hc
    let e := simplicialUndercategoryIsoShared p
    let a := e.inv.app (op ⦋0⦌) c
    have ha : e.hom.app (op ⦋0⦌) a = c := by
      change (e.inv ≫ e.hom).app (op ⦋0⦌) c = c
      rw [e.inv_hom_id]
      rfl
    have hColim : IsInfinityColimit p a := by
      apply (isInfinityColimit_iff_isColimitCocone p a).2
      exact ha ▸ hc
    have hImage := (isInfinityColimit_iff_isColimitCocone (p ≫ f) _).1 (hf hK hColim)
    have hImageEq := ConcreteCategory.congr_hom
      (congr_app (simplicialUndercategoryIsoShared_postcomp p f) (op ⦋0⦌)) a
    change (simplicialUndercategoryIsoShared (p ≫ f)).hom.app (op ⦋0⦌)
        ((simplicialUndercategoryPostcomp p f).app (op ⦋0⦌) a) =
      (LeanFormalizations.Quasicategories.joinExtensionsPostcomp p f).app (op ⦋0⦌)
        (e.hom.app (op ⦋0⦌) a) at hImageEq
    rw [ha] at hImageEq
    rwa [hImageEq] at hImage

/-- **HTT Remark 5.3.2.3.** If the source admits finite colimits, a functor is
right exact precisely when it preserves every colimit diagram of finite shape. -/
theorem isRightExact_iff_preservesFiniteColimits
    {C D : SSet.{u}} [D.Quasicategory] (hC : IsKappaClosed C Cardinal.aleph0.{u})
    (F : C ⟶ D) :
    IsRightExact F ↔ ∀ ⦃K : SSet.{u}⦄, K.Finite →
      ∀ ⦃c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C⦄, IsColimitDiagram c →
        IsColimitDiagram (c ≫ F) := by
  have small (K : SSet.{u}) : HasCardinalLT K.N Cardinal.aleph0.{u} ↔ K.Finite :=
    LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff K
  constructor
  · intro h K hK _ hc
    exact h.isColimitDiagram_postcomp ((small K).2 hK) hc
  · intro h
    let := hC.quasicategory
    apply isKappaRightExact_of_preservesKappaSmallColimits hC.isRegular
      (fun {K} hK p ↦ hC.exists_colimit (K := K) hK p)
    intro K hK p c hc
    apply (isInfinityColimit_iff_isColimitDiagram (p ≫ F) _).2
    rw [simplicialUndercategoryVertexEquiv_postcomp]
    exact h ((small K).1 hK) ((isInfinityColimit_iff_isColimitDiagram p c).1 hc)

end HigherToposTheory
