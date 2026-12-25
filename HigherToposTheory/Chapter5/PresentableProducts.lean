module

public import HigherToposTheory.Chapter5.AccessibleProducts
public import HigherToposTheory.Chapter5.AccessibleCoproducts
public import HigherToposTheory.Chapter5.LiteralAccessibleProducts
import HigherToposTheory.Chapter6.AccessibleDiagramCategories

/-!
# Small products of presentable quasicategories

[HTT Proposition 5.5.3.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=485)
(April 9, 2017, printed p. 467): if `{C α}` is a small family of presentable ∞-categories,
then the product `∏ α, C α` is presentable.

Presentability is the Book's `IsPresentableQuasicategory` (HTT Definition 5.5.0.1) at smallness
universe `u`, for quasicategories in `SSet.{u + 1}`, and the product is the actual product of
simplicial sets.

The proof follows HTT. The product is accessible by HTT Lemma 5.4.7.2
(`AccessibleProducts.isAccessibleQuasicategory_pi`). A small diagram `p : K ⟶ ∏ α, C α` has
a colimit in each factor `C α`; these colimit cones assemble to a cone in the product, which
is a colimit because colimits in a product are detected by the projections
(`isColimitDiagram_pi_iff`).

## Main results

* `isPresentableQuasicategory_pi_of_small`: the index type lies in the ambient universe and is
  `u`-small.
* `isPresentableQuasicategory_pi`: **HTT Proposition 5.5.3.5**, for an index type `A : Type u`.
* `IsIndAccessible.pi_admitsSmallColimits`: the same, for accessibility in the literal
  `Ind_κ`-presentation form of HTT Definition 5.4.2.1.
-/

public section

open CategoryTheory Limits SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- A small diagram in a product of quasicategories has a colimit as soon as each projected
diagram has one in its factor. The projections of the colimit cone are the given cones. -/
theorem exists_colimitDiagram_pi {I : Type (u + 1)} {C : I → SSet.{u + 1}}
    [∀ i, (C i).Quasicategory] {K : SSet.{u + 1}} (p : K ⟶ ∏ᶜ C)
    (h : ∀ i, ∃ c : simplicialRightCone K ⟶ C i,
      simplicialRightConeDiagram.app K ≫ c = p ≫ Pi.π C i ∧ IsColimitDiagram c) :
    ∃ c : simplicialRightCone K ⟶ ∏ᶜ C,
      simplicialRightConeDiagram.app K ≫ c = p ∧ IsColimitDiagram c ∧
        ∀ i, IsColimitDiagram (c ≫ Pi.π C i) := by
  choose c hc hcol using h
  have hπ (i : I) : IsColimitDiagram (Pi.lift c ≫ Pi.π C i) :=
    (congrArg (fun q : simplicialRightCone K ⟶ C i ↦ IsColimitDiagram q)
      (Pi.lift_comp_π c i)).mpr (hcol i)
  refine ⟨Pi.lift c, ?_, (isColimitDiagram_pi_iff _).2 hπ, hπ⟩
  apply Pi.hom_ext
  intro i
  rw [Category.assoc, Pi.lift_comp_π, hc]

/-- The product indexed by `A` agrees with the product indexed by `ULift A`. -/
private def piULiftIso {A : Type u} (C : A → SSet.{u + 1}) :
    ∏ᶜ C ≅ ∏ᶜ fun a : ULift.{u + 1} A ↦ C a.down where
  hom := Pi.lift fun a ↦ Pi.π C a.down
  inv := Pi.lift fun a ↦ Pi.π (fun b : ULift.{u + 1} A ↦ C b.down) (ULift.up a)
  hom_inv_id := by
    apply Pi.hom_ext
    intro a
    rw [Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π, Category.id_comp]
  inv_hom_id := by
    apply Pi.hom_ext
    rintro ⟨a⟩
    rw [Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π, Category.id_comp]

/-- A small diagram in a product indexed by `A : Type u` has a colimit as soon as each
projected diagram has one in its factor. This is the colimit step of the proof of HTT
Proposition 5.5.3.5. -/
theorem exists_colimitDiagram_pi_of_smallIndex {A : Type u} {C : A → SSet.{u + 1}}
    [hQ : ∀ a, (C a).Quasicategory] {K : SSet.{u + 1}} (p : K ⟶ ∏ᶜ C)
    (h : ∀ a, ∃ c : simplicialRightCone K ⟶ C a,
      simplicialRightConeDiagram.app K ≫ c = p ≫ Pi.π C a ∧ IsColimitDiagram c) :
    ∃ c : simplicialRightCone K ⟶ ∏ᶜ C,
      simplicialRightConeDiagram.app K ≫ c = p ∧ IsColimitDiagram c ∧
        ∀ a, IsColimitDiagram (c ≫ Pi.π C a) := by
  let C' : ULift.{u + 1} A → SSet.{u + 1} := fun a ↦ C a.down
  let e := piULiftIso C
  let : ∀ a, (C' a).Quasicategory := fun a ↦ hQ a.down
  let : (∏ᶜ C').Quasicategory := quasicategory_pi_of_factors inferInstance
  let : (∏ᶜ C).Quasicategory := quasicategory_pi_of_smallIndex C
  have he (a : ULift.{u + 1} A) : e.hom ≫ Pi.π C' a = Pi.π C a.down := Pi.lift_comp_π _ a
  have he' (a : A) : e.inv ≫ Pi.π C a = Pi.π C' (ULift.up a) := Pi.lift_comp_π _ a
  obtain ⟨c', hc', hcol', hπ'⟩ := exists_colimitDiagram_pi (p ≫ e.hom) fun a ↦ by
    rw [Category.assoc, he]
    exact h a.down
  refine ⟨c' ≫ e.inv, ?_, ?_, fun a ↦ ?_⟩
  · rw [← Category.assoc, hc', Category.assoc, e.hom_inv_id, Category.comp_id]
  · exact (isColimitDiagram_comp_iff_of_categoricalEquivalences
      (categoricalEquivalences.of_isIso e.inv) c').2 hcol'
  · have hq : ((c' ≫ e.inv) ≫ Pi.π C a : simplicialRightCone K ⟶ C a) =
        c' ≫ Pi.π C' (ULift.up a) := by
      rw [Category.assoc, he']
    exact (congrArg (fun q : simplicialRightCone K ⟶ C a ↦ IsColimitDiagram q) hq).mpr (hπ' _)

/-- A product of quasicategories admits small colimits if each factor does. -/
theorem admitsSmallColimits_pi {I : Type (u + 1)} {C : I → SSet.{u + 1}}
    [∀ i, (C i).Quasicategory]
    (hC : ∀ i, PresheafAmbient.AdmitsSmallColimits.{u, u + 1} (C i)) :
    PresheafAmbient.AdmitsSmallColimits.{u, u + 1} (∏ᶜ C) := fun p ↦ by
  obtain ⟨c, hc, hcol, -⟩ := exists_colimitDiagram_pi p fun i ↦ hC i (p ≫ Pi.π C i)
  exact ⟨c, hc, hcol⟩

/-- **HTT Proposition 5.5.3.5**, for an index type in the ambient universe that is `u`-small:
the product of a small family of presentable quasicategories is presentable. -/
theorem isPresentableQuasicategory_pi_of_small {I : Type (u + 1)} [Small.{u} I]
    {C : I → SSet.{u + 1}} (hC : ∀ i, IsPresentableQuasicategory.{u, u + 1} (C i)) :
    IsPresentableQuasicategory.{u, u + 1} (∏ᶜ C) := by
  let : ∀ i, (C i).Quasicategory := fun i ↦ (hC i).1.2.choose_spec.1.quasicategory
  exact ⟨AccessibleProducts.isAccessibleQuasicategory_pi fun i ↦ (hC i).1,
    admitsSmallColimits_pi fun i ↦ (hC i).2⟩

/-- **HTT Proposition 5.5.3.5.** Let `{C α}` be a family of presentable quasicategories indexed
by a small set `A`. Then the product `∏ α, C α` is presentable. -/
theorem isPresentableQuasicategory_pi {A : Type u} {C : A → SSet.{u + 1}}
    (hC : ∀ a, IsPresentableQuasicategory.{u, u + 1} (C a)) :
    IsPresentableQuasicategory.{u, u + 1} (∏ᶜ C) := by
  let : ∀ a, (C a).Quasicategory := fun a ↦ (hC a).1.2.choose_spec.1.quasicategory
  refine ⟨AccessibleProducts.isAccessibleQuasicategory_pi_of_smallIndex C fun a ↦ (hC a).1,
    fun p ↦ ?_⟩
  obtain ⟨c, hc, hcol, -⟩ := exists_colimitDiagram_pi_of_smallIndex p fun a ↦ (hC a).2 _
  exact ⟨c, hc, hcol⟩

/-- **HTT Proposition 5.5.3.5** for accessibility in the literal sense of HTT Definition 5.4.2.1:
if each `C α` is equivalent to `Ind_κ` of a small quasicategory and admits small colimits, then
the same holds for the product. -/
theorem IsIndAccessible.pi_admitsSmallColimits {A : Type u} {C : A → SSet.{u + 1}}
    [∀ a, (C a).Quasicategory] (hC : ∀ a, IsIndAccessible.{u} (C a))
    (hcol : ∀ a, PresheafAmbient.AdmitsSmallColimits.{u, u + 1} (C a)) :
    IsIndAccessible.{u} (∏ᶜ C) ∧ PresheafAmbient.AdmitsSmallColimits.{u, u + 1} (∏ᶜ C) := by
  let := quasicategory_pi_of_smallIndex C
  have h := isPresentableQuasicategory_pi fun a ↦ ⟨(hC a).isAccessibleQuasicategory, hcol a⟩
  obtain ⟨-, τ, hτ⟩ := h.1
  exact ⟨⟨τ, hτ.1.isRegular, hτ.exists_categoricalEquivalence_indObjects⟩, h.2⟩

end

end HigherToposTheory
