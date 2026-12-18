module

public import HigherToposTheory.Chapter2.SkeletalDiagramRepresentability

/-!
# The homotopy 1-category and the nerve

HTT Remark 2.3.4.14, April 2017, printed p. 112. The representing
simplicial set for `n = 1` is canonically isomorphic to the nerve
of the ordinary homotopy category.
-/

public section

open CategoryTheory HigherToposTheory SSet

noncomputable section

universe u

namespace HigherToposTheory

private theorem nerveUnit_precomp_injective (C : SSet.{u}) (E : Cat.{u, u}) :
    Function.Injective (fun f : nerveFunctor.obj (hoFunctor.obj C) ⟶ nerveFunctor.obj E ↦ nerveAdjunction.unit.app C ≫ f) := by
  intro f g h
  obtain ⟨f', rfl⟩ := nerveFunctor.map_surjective f
  obtain ⟨g', rfl⟩ := nerveFunctor.map_surjective g
  apply congrArg nerveFunctor.map
  apply (nerveAdjunction.homEquiv C E).injective
  simpa only [Adjunction.homEquiv_unit] using h

/-- The map to the nerve induced by the unit of the homotopy-category adjunction. -/
def skeletalHomotopyCategoryOneToNerve (C : SSet.{u}) [C.Quasicategory] :
    skeletalHomotopyCategory 1 C ⟶ nerve C.HomotopyCategory :=
  Function.surjInv (bijective_comp_skeletalHomotopyUnit (C := C) (n := 1) (by decide)
    (isNCategory_one_nerve C.HomotopyCategory)).2 (nerveAdjunction.unit.app C)

@[reassoc]
theorem skeletalHomotopyUnit_comp_toNerve (C : SSet.{u}) [C.Quasicategory] :
    skeletalHomotopyUnit 1 C ≫ skeletalHomotopyCategoryOneToNerve C = nerveAdjunction.unit.app C :=
  Function.surjInv_eq (bijective_comp_skeletalHomotopyUnit (C := C) (n := 1) (by decide)
    (isNCategory_one_nerve C.HomotopyCategory)).2 (nerveAdjunction.unit.app C)

/-- HTT Remark 2.3.4.14. The homotopy 1-category is the nerve of the ordinary homotopy category. -/
def skeletalHomotopyCategoryOneIsoNerve (C : SSet.{u}) [C.Quasicategory] :
    skeletalHomotopyCategory 1 C ≅ nerve C.HomotopyCategory := by
  let H := skeletalHomotopyCategory 1 C
  let θ : C ⟶ H := skeletalHomotopyUnit 1 C
  let N := nerveFunctor.obj (hoFunctor.obj C)
  let η : C ⟶ N := nerveAdjunction.unit.app C
  have hH : IsNCategory 1 H := isNCategory_skeletalHomotopyCategory (by decide : 0 < 1) C
  let i : H ≅ nerveFunctor.obj (hoFunctor.obj H) :=
    @asIso _ _ _ _ (nerveAdjunction.unit.app H) hH.isIso_nerveAdjunction_unit
  let a : H ⟶ N := skeletalHomotopyCategoryOneToNerve C
  have ha : θ ≫ a = η := skeletalHomotopyUnit_comp_toNerve C
  let b' := (nerveAdjunction.homEquiv C (hoFunctor.obj H)).symm (θ ≫ i.hom)
  let b := nerveFunctor.map b' ≫ i.inv
  have hb : η ≫ b = θ := by
    have h := (nerveAdjunction.homEquiv C (hoFunctor.obj H)).apply_symm_apply (θ ≫ i.hom)
    rw [Adjunction.homEquiv_unit] at h
    change η ≫ nerveFunctor.map b' = θ ≫ i.hom at h
    change η ≫ nerveFunctor.map b' ≫ i.inv = θ
    rw [← Category.assoc, h, Category.assoc, i.hom_inv_id, Category.comp_id]
  refine ⟨a, b, ?_, ?_⟩
  · apply (bijective_comp_skeletalHomotopyUnit (C := C) (n := 1) (by decide) hH).1
    change θ ≫ (a ≫ b) = θ ≫ 𝟙 H
    rw [← Category.assoc, ha, hb, Category.comp_id]
  · apply nerveUnit_precomp_injective C (hoFunctor.obj C)
    change η ≫ (b ≫ a) = η ≫ 𝟙 N
    rw [← Category.assoc, hb, ha, Category.comp_id]

@[simp]
theorem skeletalHomotopyCategoryOneIsoNerve_hom (C : SSet.{u}) [C.Quasicategory] :
    (skeletalHomotopyCategoryOneIsoNerve C).hom = skeletalHomotopyCategoryOneToNerve C := by rfl

end HigherToposTheory
