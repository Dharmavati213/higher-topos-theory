module

public import HigherToposTheory.Chapter1.SimplicialCategoryProducts
public import HigherToposTheory.Chapter4.CoherentNerveUnitEquivalence
public import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse

import all HigherToposTheory.Chapter1.CoherentRealizationJoin
import LeanFormalizations.Quasicategories.CategoricalProducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Subterminal

/-!
# Product invariance of categorical equivalences and coherent realization of products

This module formalizes:

* [HTT Corollary 2.2.5.4, printed p. 92](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=110):
  categorical equivalences in the sense of HTT Definition 1.1.5.14
  (`SimplicialMap.IsCategoricalEquivalence`) are preserved by right whiskering
  `f ▷ K : A ⊗ K ⟶ B ⊗ K`, left whiskering `K ◁ f`, and binary products `f ⊗ₘ g`.
  The proof transports the Book notion along the unconditional identification with Joyal's
  weak categorical equivalences in HTT Proposition 2.2.5.8
  (`SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences`) and applies the
  shared product-invariance lemmas.
* [HTT Corollary 2.2.5.6, printed p. 93](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=111):
  for arbitrary simplicial sets `X` and `Y`, the canonical comparison
  `coherentRealizationProductComparison X Y : C[X ⊗ Y] ⟶ C[X] × C[Y]` is an equivalence of
  simplicial categories (`isGeometricEquivalence_coherentRealizationProductComparison`),
  hence fully faithful, essentially surjective, and a geometric equivalence after CG realization.
  The parametric reduction from `IsofibrationKernel` is preserved and discharged unconditionally
  by `HigherToposTheory.isofibrationKernel`.
* Failure of strict commutation with products (the remark preceding HTT Corollary 2.2.5.6):
  `coherentRealizationProduct_not_nonempty_iso` and
  `coherentRealizationProductComparison_not_isIso` witness that `C[Δ¹ ⊗ Δ¹]` is not isomorphic
  to `C[Δ¹] × C[Δ¹]`, because `Δ²` is a retract of `Δ¹ ⊗ Δ¹` while every hom of
  `C[Δ¹] × C[Δ¹]` is subterminal.

The Kan product argument adapts Keima Akasaka's
[`kanComplex_tensor`](https://github.com/higher-category-formalization/lean-formalizations/blob/cab5938018ba82844075142585ec2e1c2a4d73a9/LeanFormalizations/Quasicategories/KanReplacement.lean#L256)
from lean-formalizations under Apache-2.0 (see `LICENSES/lean-formalizations-Apache-2.0.txt`).
-/

open CategoryTheory EnrichedCategory Limits MonoidalCategory HomotopicalAlgebra SSet
open CartesianMonoidalCategory (fst snd)
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison (vertex)
open scoped Simplicial SSet.modelCategoryQuillen

public section

universe u

namespace HigherToposTheory

noncomputable section

open SimplicialCategoryProduct

/-- The product comparison induced by the two original simplicial projections. -/
def coherentRealizationProductComparison (X Y : SSet.{u}) :
    coherentRealization.obj (X ⊗ Y) ⟶
      SimplicialCategoryProduct.obj (coherentRealization.obj X) (coherentRealization.obj Y) :=
  SimplicialCategoryProduct.pair (coherentRealization.map (fst X Y)) (coherentRealization.map (snd X Y))

@[reassoc (attr := simp)]
theorem coherentRealizationProductComparison_π₁ (X Y : SSet.{u}) :
    coherentRealizationProductComparison X Y ≫ SimplicialCategoryProduct.π₁ _ _ = coherentRealization.map (fst X Y) :=
  SimplicialCategoryProduct.pair_π₁ _ _

@[reassoc (attr := simp)]
theorem coherentRealizationProductComparison_π₂ (X Y : SSet.{u}) :
    coherentRealizationProductComparison X Y ≫ SimplicialCategoryProduct.π₂ _ _ = coherentRealization.map (snd X Y) :=
  SimplicialCategoryProduct.pair_π₂ _ _

@[reassoc]
theorem coherentRealizationProductComparison_naturality {X X' Y Y' : SSet.{u}}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    coherentRealization.map (f ⊗ₘ g) ≫ coherentRealizationProductComparison X' Y' =
      coherentRealizationProductComparison X Y ≫
        SimplicialCategoryProduct.map (coherentRealization.map f) (coherentRealization.map g) := by
  apply BinaryFan.IsLimit.hom_ext (SimplicialCategoryProduct.isLimit _ _)
  · simp only [BinaryFan.mk_fst, Category.assoc, coherentRealizationProductComparison_π₁,
      SimplicialCategoryProduct.map_π₁, coherentRealizationProductComparison_π₁_assoc,
      ← Functor.map_comp, CartesianMonoidalCategory.tensorHom_fst]
  · simp only [BinaryFan.mk_snd, Category.assoc, coherentRealizationProductComparison_π₂,
      SimplicialCategoryProduct.map_π₂, coherentRealizationProductComparison_π₂_assoc,
      ← Functor.map_comp, CartesianMonoidalCategory.tensorHom_snd]

/-- The coherent nerve takes the chosen enriched binary product to the simplicial product. -/
def coherentNerveProductIso (C D : SmallSimplicialCategory.{u}) :
    simplicialNerveFunctor.obj C ⊗ simplicialNerveFunctor.obj D ≅
      simplicialNerveFunctor.obj (SimplicialCategoryProduct.obj C D) := by
  let : PreservesLimits simplicialNerveFunctor.{u} := coherentRealizationAdjunction.rightAdjoint_preservesLimits
  exact (CartesianMonoidalCategory.tensorProductIsBinaryProduct
    (simplicialNerveFunctor.obj C) (simplicialNerveFunctor.obj D)).conePointUniqueUpToIso
    (mapIsLimitOfPreservesOfIsLimit simplicialNerveFunctor _ _ (SimplicialCategoryProduct.isLimit C D))

@[reassoc (attr := simp)]
theorem coherentNerveProductIso_π₁ (C D : SmallSimplicialCategory.{u}) :
    (coherentNerveProductIso C D).hom ≫ simplicialNerveFunctor.map (SimplicialCategoryProduct.π₁ C D) =
      fst (simplicialNerveFunctor.obj C) (simplicialNerveFunctor.obj D) := by
  let : PreservesLimits simplicialNerveFunctor.{u} := coherentRealizationAdjunction.rightAdjoint_preservesLimits
  exact (CartesianMonoidalCategory.tensorProductIsBinaryProduct
    (simplicialNerveFunctor.obj C) (simplicialNerveFunctor.obj D)).conePointUniqueUpToIso_hom_comp
      (mapIsLimitOfPreservesOfIsLimit simplicialNerveFunctor _ _ (SimplicialCategoryProduct.isLimit C D))
      ⟨WalkingPair.left⟩

@[reassoc (attr := simp)]
theorem coherentNerveProductIso_π₂ (C D : SmallSimplicialCategory.{u}) :
    (coherentNerveProductIso C D).hom ≫ simplicialNerveFunctor.map (SimplicialCategoryProduct.π₂ C D) =
      snd (simplicialNerveFunctor.obj C) (simplicialNerveFunctor.obj D) := by
  let : PreservesLimits simplicialNerveFunctor.{u} := coherentRealizationAdjunction.rightAdjoint_preservesLimits
  exact (CartesianMonoidalCategory.tensorProductIsBinaryProduct
    (simplicialNerveFunctor.obj C) (simplicialNerveFunctor.obj D)).conePointUniqueUpToIso_hom_comp
      (mapIsLimitOfPreservesOfIsLimit simplicialNerveFunctor _ _ (SimplicialCategoryProduct.isLimit C D))
      ⟨WalkingPair.right⟩

private theorem productKanComplex (X Y : SSet.{u}) [X.KanComplex] [Y.KanComplex] :
    (X ⊗ Y).KanComplex := by
  have hY : Fibration (terminal.from Y) := inferInstance
  let : Fibration (fst X Y) := (SSet.modelCategoryQuillen.fibration_iff _).2
    ((SSet.modelCategoryQuillen.J.rlp).of_isPullback
      (IsPullback.of_isLimit_binaryFan_of_isTerminal
        (CartesianMonoidalCategory.tensorProductIsBinaryProduct X Y) terminalIsTerminal).flip
      ((SSet.modelCategoryQuillen.fibration_iff _).1 hY))
  exact isFibrant_of_fibration (fst X Y)

private theorem geometricEquivalence_comp_iff {A B C : SmallSimplicialCategory.{u}} (F : A ⟶ B) (G : B ⟶ C)
    (hG : SimplicialFunctor.IsGeometricEquivalence G) :
    SimplicialFunctor.IsGeometricEquivalence (F ≫ G) ↔ SimplicialFunctor.IsGeometricEquivalence F := by
  have h := SimplicialFunctor.postcomp_geometricEquivalence_iff F G hG
  exact (SimplicialFunctor.isGeometricEquivalence_iff (F ≫ G)).trans
    ((and_congr h.1 h.2).trans (SimplicialFunctor.isGeometricEquivalence_iff F).symm)

private theorem productMap_geometricEquivalence {A B C D : SmallSimplicialCategory.{u}} (F : A ⟶ C) (G : B ⟶ D)
    (hf : SimplicialFunctor.IsGeometricEquivalence F)
    (hg : SimplicialFunctor.IsGeometricEquivalence G)
    (hF : Function.Surjective F.obj) (hG : Function.Surjective G.obj) :
    SimplicialFunctor.IsGeometricEquivalence (SimplicialCategoryProduct.map F G) := by
  refine (SimplicialFunctor.isGeometricEquivalence_iff (SimplicialCategoryProduct.map F G)).2 ⟨?_, ?_⟩
  · rw [SimplicialFunctor.isFullyFaithful_iff toKanHomotopyCategory]
    intro x y
    rw [SimplicialCategoryProduct.map_hom]
    apply (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map
      (F.map x.1 y.1 ⊗ₘ G.map x.2 y.2)).1
    have f := (SimplicialFunctor.isFullyFaithful_iff toKanHomotopyCategory F).1
      ((SimplicialFunctor.isGeometricEquivalence_iff F).1 hf).1 x.1 y.1
    have g := (SimplicialFunctor.isFullyFaithful_iff toKanHomotopyCategory G).1
      ((SimplicialFunctor.isGeometricEquivalence_iff G).1 hg).1 x.2 y.2
    exact simplicialGeometricWeakEquivalences_tensor _ _
      ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2 f)
      ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2 g)
  · apply Functor.essSurj_of_surj
    intro z
    let z' : C × D := z
    obtain ⟨x, hx⟩ := hF z'.1
    obtain ⟨y, hy⟩ := hG z'.2
    change ∃ p : A × B, (F.obj p.1, G.obj p.2) = z'
    exact ⟨(x, y), Prod.ext hx hy⟩

private theorem coherentNerveCounit_surjective (C : SmallSimplicialCategory.{u}) :
    Function.Surjective (coherentRealizationAdjunction.counit.app C).obj := by
  intro x
  let v := (coherentNerveVertexEquiv C).symm x
  exact ⟨vertex coherentRealization coherentRealizationObjectsIso v,
    (coherentNerveVertexEquiv_apply v).symm.trans ((coherentNerveVertexEquiv C).apply_symm_apply x)⟩

/-- The coherent-realization product comparison is a geometric equivalence
on a pair of nerves of locally Kan simplicial categories. -/
theorem coherentRealizationProductComparison_of_locallyKan (C D : SmallSimplicialCategory.{u})
    [hC : ∀ x y : C, (x ⟶[SSet.{u}] y).KanComplex]
    [hD : ∀ x y : D, (x ⟶[SSet.{u}] y).KanComplex] :
    SimplicialFunctor.IsGeometricEquivalence
      (coherentRealizationProductComparison (simplicialNerveFunctor.obj C) (simplicialNerveFunctor.obj D)) := by
  let ε := coherentRealizationAdjunction.counit
  let e := coherentNerveProductIso C D
  let cmp := coherentRealizationProductComparison (simplicialNerveFunctor.obj C) (simplicialNerveFunctor.obj D)
  let (x y : SimplicialCategoryProduct.obj C D) : (x ⟶[SSet.{u}] y).KanComplex := by
    change ((x.1 ⟶[SSet.{u}] y.1) ⊗ (x.2 ⟶[SSet.{u}] y.2)).KanComplex
    exact productKanComplex _ _
  have hCmp :
      cmp ≫ SimplicialCategoryProduct.map (ε.app C) (ε.app D) =
        coherentRealization.map e.hom ≫ ε.app (SimplicialCategoryProduct.obj C D) := by
    apply BinaryFan.IsLimit.hom_ext (SimplicialCategoryProduct.isLimit C D)
    · have h := ε.naturality (π₁ C D)
      change coherentRealization.map (simplicialNerveFunctor.map (π₁ C D)) ≫ ε.app C =
        ε.app (obj C D) ≫ π₁ C D at h
      change (cmp ≫ map (ε.app C) (ε.app D)) ≫ π₁ C D =
        (coherentRealization.map e.hom ≫ ε.app (obj C D)) ≫ π₁ C D
      calc
        _ = cmp ≫ (π₁ _ _ ≫ ε.app C) :=
          (Category.assoc _ _ _).trans (congrArg (fun k => cmp ≫ k) (map_π₁ (ε.app C) (ε.app D)))
        _ = coherentRealization.map (fst (simplicialNerveFunctor.obj C) (simplicialNerveFunctor.obj D)) ≫
            ε.app C :=
          coherentRealizationProductComparison_π₁_assoc _ _ _
        _ = _ := by
          simp only [Category.assoc, ← h, ← Functor.map_comp_assoc, e, coherentNerveProductIso_π₁]
    · have h := ε.naturality (π₂ C D)
      change coherentRealization.map (simplicialNerveFunctor.map (π₂ C D)) ≫ ε.app D =
        ε.app (obj C D) ≫ π₂ C D at h
      change (cmp ≫ map (ε.app C) (ε.app D)) ≫ π₂ C D =
        (coherentRealization.map e.hom ≫ ε.app (obj C D)) ≫ π₂ C D
      calc
        _ = cmp ≫ (π₂ _ _ ≫ ε.app D) :=
          (Category.assoc _ _ _).trans (congrArg (fun k => cmp ≫ k) (map_π₂ (ε.app C) (ε.app D)))
        _ = coherentRealization.map (snd (simplicialNerveFunctor.obj C) (simplicialNerveFunctor.obj D)) ≫
            ε.app D :=
          coherentRealizationProductComparison_π₂_assoc _ _ _
        _ = _ := by
          simp only [Category.assoc, ← h, ← Functor.map_comp_assoc, e, coherentNerveProductIso_π₂]
  apply (geometricEquivalence_comp_iff _ _
      (productMap_geometricEquivalence (ε.app C) (ε.app D)
        (coherentNerveCounit_isGeometricEquivalence C) (coherentNerveCounit_isGeometricEquivalence D)
        (coherentNerveCounit_surjective C) (coherentNerveCounit_surjective D))).1
  rw [hCmp]
  exact (geometricEquivalence_comp_iff _ _
      (coherentNerveCounit_isGeometricEquivalence (SimplicialCategoryProduct.obj C D))).2
    ((SimplicialMap.isCategoricalEquivalence_iff_simplicial _).1
      (SimplicialMap.IsCategoricalEquivalence.of_isIso e.hom))

private theorem topologicalUnit_realization_surjective (X : SSet.{u}) :
    Function.Surjective (coherentRealization.map (topologicalCoherentRealizationAdjunction.unit.app X)).obj := by
  let a := topologicalCoherentRealizationAdjunction
  let ε := a.counit.app (topologicalCoherentRealization.obj X)
  have hinj : Function.Injective ε.obj := by
    intro x y h
    obtain ⟨vx, rfl⟩ := coherentRealization_vertex_surjective _ x
    obtain ⟨vy, rfl⟩ := coherentRealization_vertex_surjective _ y
    let A := topologicalCoherentRealization.obj X
    have hx := topologicalCoherentRealizationCounit_obj A vx
    have hy := topologicalCoherentRealizationCounit_obj A vy
    exact congrArg _ ((topologicalNerveVertexEquiv A).injective (hx.symm.trans (h.trans hy)))
  intro z
  refine ⟨ε.obj z, hinj ?_⟩
  exact congrArg
    (fun f : topologicalCoherentRealization.obj X ⟶ topologicalCoherentRealization.obj X =>
      f.obj (ε.obj z)) (a.left_triangle_components X)

/-- HTT Corollary 2.2.5.6, using the isofibration kernel for the comparison of
the categorical and weak categorical equivalences of the replacement maps. -/
theorem IsofibrationKernel.coherentRealizationProductComparison_isGeometricEquivalence
    (hK : IsofibrationKernel.{u}) (X Y : SSet.{u}) :
    SimplicialFunctor.IsGeometricEquivalence (coherentRealizationProductComparison X Y) := by
  let X' := cgSingularEnrichmentFunctor.obj (topologicalCoherentRealization.obj X)
  let Y' := cgSingularEnrichmentFunctor.obj (topologicalCoherentRealization.obj Y)
  let f : X ⟶ simplicialNerveFunctor.obj X' := topologicalCoherentRealizationAdjunction.unit.app X
  let g : Y ⟶ simplicialNerveFunctor.obj Y' := topologicalCoherentRealizationAdjunction.unit.app Y
  let hX (x y : X') : (x ⟶[SSet.{u}] y).KanComplex :=
    singularEnrichmentHom_kanComplex (topologicalCoherentRealization.obj X) x y
  let hY (x y : Y') : (x ⟶[SSet.{u}] y).KanComplex :=
    singularEnrichmentHom_kanComplex (topologicalCoherentRealization.obj Y) x y
  have hf : SimplicialMap.IsCategoricalEquivalence f :=
    topologicalCoherentRealizationUnit_isCategoricalEquivalence X
  have hg : SimplicialMap.IsCategoricalEquivalence g :=
    topologicalCoherentRealizationUnit_isCategoricalEquivalence Y
  have hfg : SimplicialMap.IsCategoricalEquivalence (f ⊗ₘ g) :=
    SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      (categoricalEquivalences.tensorHom
        (hK.categoricalEquivalences_of_isCategoricalEquivalence f hf)
        (hK.categoricalEquivalences_of_isCategoricalEquivalence g hg))
  apply (geometricEquivalence_comp_iff _ _
    (productMap_geometricEquivalence (coherentRealization.map f) (coherentRealization.map g) hf hg
      (topologicalUnit_realization_surjective X) (topologicalUnit_realization_surjective Y))).1
  rw [← coherentRealizationProductComparison_naturality]
  exact (geometricEquivalence_comp_iff _ _
      (@coherentRealizationProductComparison_of_locallyKan X' Y' hX hY)).2 hfg

/-! ### HTT Corollary 2.2.5.4: product invariance of categorical equivalences -/

namespace SimplicialMap.IsCategoricalEquivalence

/-- **HTT Corollary 2.2.5.4.** If `f : A ⟶ B` is a categorical equivalence of simplicial sets
in the sense of HTT Definition 1.1.5.14 and `K` is an arbitrary simplicial set, then
`f ▷ K : A ⊗ K ⟶ B ⊗ K` is a categorical equivalence. -/
theorem whiskerRight {A B : SSet.{u}} {f : A ⟶ B} (hf : IsCategoricalEquivalence f)
    (K : SSet.{u}) : IsCategoricalEquivalence (f ▷ K) :=
  (isCategoricalEquivalence_iff_categoricalEquivalences _).2
    (categoricalEquivalences.whiskerRight hf.categoricalEquivalences K)

/-- Left-whiskered form of HTT Corollary 2.2.5.4: if `f : A ⟶ B` is a categorical equivalence
and `K` is an arbitrary simplicial set, then `K ◁ f : K ⊗ A ⟶ K ⊗ B` is a categorical
equivalence. -/
theorem whiskerLeft (K : SSet.{u}) {A B : SSet.{u}} {f : A ⟶ B}
    (hf : IsCategoricalEquivalence f) : IsCategoricalEquivalence (K ◁ f) :=
  (isCategoricalEquivalence_iff_categoricalEquivalences _).2
    (categoricalEquivalences.whiskerLeft hf.categoricalEquivalences K)

/-- Binary-product form of HTT Corollary 2.2.5.4: the product `f ⊗ₘ g` of two categorical
equivalences is a categorical equivalence. -/
theorem tensorHom {A B A' B' : SSet.{u}} {f : A ⟶ B} {g : A' ⟶ B'}
    (hf : IsCategoricalEquivalence f) (hg : IsCategoricalEquivalence g) :
    IsCategoricalEquivalence (f ⊗ₘ g) :=
  (isCategoricalEquivalence_iff_categoricalEquivalences _).2
    (categoricalEquivalences.tensorHom hf.categoricalEquivalences hg.categoricalEquivalences)

end SimplicialMap.IsCategoricalEquivalence

/-! ### HTT Corollary 2.2.5.6: unconditional coherent realization of products -/

/-- **HTT Corollary 2.2.5.6.** For arbitrary simplicial sets `X` and `Y`, the canonical
comparison `C[X ⊗ Y] ⟶ C[X] × C[Y]` is an equivalence of simplicial categories. -/
theorem isGeometricEquivalence_coherentRealizationProductComparison (X Y : SSet.{u}) :
    SimplicialFunctor.IsGeometricEquivalence (coherentRealizationProductComparison X Y) :=
  isofibrationKernel.coherentRealizationProductComparison_isGeometricEquivalence X Y

/-- The product comparison `C[X ⊗ Y] ⟶ C[X] × C[Y]` is homotopically fully faithful. -/
theorem isFullyFaithful_coherentRealizationProductComparison (X Y : SSet.{u}) :
    SimplicialFunctor.IsFullyFaithful (coherentRealizationProductComparison X Y) :=
  ((SimplicialFunctor.isGeometricEquivalence_iff _).1
    (isGeometricEquivalence_coherentRealizationProductComparison X Y)).1

/-- The product comparison `C[X ⊗ Y] ⟶ C[X] × C[Y]` is essentially surjective on homotopy
categories. -/
theorem isEssentiallySurjective_coherentRealizationProductComparison (X Y : SSet.{u}) :
    SimplicialFunctor.IsEssentiallySurjective (coherentRealizationProductComparison X Y) :=
  ((SimplicialFunctor.isGeometricEquivalence_iff _).1
    (isGeometricEquivalence_coherentRealizationProductComparison X Y)).2

/-- After compactly generated geometric realization, the product comparison
`C[X ⊗ Y] ⟶ C[X] × C[Y]` is a geometric enriched equivalence. -/
theorem isCGGeometricEquivalence_coherentRealizationProductComparison (X Y : SSet.{u}) :
    EnrichedEquivalence.IsEquivalence
      (geometricHomotopyFunctor
        (cgRealizationEnrichedFunctor (coherentRealizationProductComparison X Y))) :=
  (SimplicialFunctor.isGeometricEquivalence_iff_realization _).1
    (isGeometricEquivalence_coherentRealizationProductComparison X Y)

/-! ### Failure of strict commutation with products (remark before HTT Corollary 2.2.5.6) -/

private theorem homsSubterminal_of_retract {C D : SmallSimplicialCategory.{u}}
    (i : C ⟶ D) (r : D ⟶ C) (hir : i ≫ r = 𝟙 C) (h : homsSubterminal D) :
    homsSubterminal C := by
  intro x y Z f g
  have hcomp : Mono ((i ≫ r).map x y) := by
    rw [hir]
    exact inferInstanceAs (Mono (𝟙 (x ⟶[SSet.{u}] y)))
  change Mono (i.map x y ≫ r.map (i.obj x) (i.obj y)) at hcomp
  have : Mono (i.map x y) := mono_of_mono _ (r.map (i.obj x) (i.obj y))
  exact (cancel_mono (i.map x y)).mp (h _ _ _ _)

private theorem homsSubterminal_prod {C D : SmallSimplicialCategory.{u}}
    (hc : homsSubterminal C) (hd : homsSubterminal D) :
    homsSubterminal (SimplicialCategoryProduct.obj C D) := by
  intro x y Z f g
  apply CartesianMonoidalCategory.hom_ext
  · exact hc x.1 y.1 _ _
  · exact hd x.2 y.2 _ _

private def triangleToSquare : (Δ[2] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] :=
  CartesianMonoidalCategory.lift
    (stdSimplex.map (SimplexCategory.Hom.mk ⟨fun i : Fin 3 ↦ if i = 2 then 1 else 0, by decide⟩))
    (stdSimplex.map (SimplexCategory.Hom.mk ⟨fun i : Fin 3 ↦ if i = 0 then 0 else 1, by decide⟩))

private def squareToTriangle : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[2] where
  app n := TypeCat.ofHom fun p : (Δ[1] : SSet.{u}).obj n × (Δ[1] : SSet.{u}).obj n ↦
    stdSimplex.objEquiv.symm
      (SimplexCategory.Hom.mk
        ⟨fun i ↦ ⟨((stdSimplex.objEquiv p.1).toOrderHom i).1 +
            ((stdSimplex.objEquiv p.2).toOrderHom i).1, by
              have h1 : ((stdSimplex.objEquiv p.1).toOrderHom i).1 < 2 :=
                ((stdSimplex.objEquiv p.1).toOrderHom i).2
              have h2 : ((stdSimplex.objEquiv p.2).toOrderHom i).1 < 2 :=
                ((stdSimplex.objEquiv p.2).toOrderHom i).2
              change _ < 3
              omega⟩,
          fun i j hij ↦ by
            change ((stdSimplex.objEquiv p.1).toOrderHom i).1 +
                ((stdSimplex.objEquiv p.2).toOrderHom i).1 ≤
              ((stdSimplex.objEquiv p.1).toOrderHom j).1 +
                ((stdSimplex.objEquiv p.2).toOrderHom j).1
            exact Nat.add_le_add ((stdSimplex.objEquiv p.1).toOrderHom.monotone hij)
              ((stdSimplex.objEquiv p.2).toOrderHom.monotone hij)⟩)
  naturality _ _ _ := by
    ext p
    apply stdSimplex.objEquiv.injective
    ext i
    rfl

private theorem triangleToSquare_comp_squareToTriangle :
    triangleToSquare.{u} ≫ squareToTriangle.{u} = 𝟙 (Δ[2] : SSet.{u}) := by
  ext ⟨n⟩ x
  apply stdSimplex.objEquiv.injective
  simp only [NatTrans.comp_app, TypeCat.Fun.toFun_apply, ConcreteCategory.comp_apply,
    triangleToSquare, squareToTriangle, NatTrans.id_app, ConcreteCategory.id_apply]
  ext i
  change (if (stdSimplex.objEquiv x).toOrderHom i = 2 then (1 : Fin 2) else 0).1 +
      (if (stdSimplex.objEquiv x).toOrderHom i = 0 then (0 : Fin 2) else 1).1 =
    ((stdSimplex.objEquiv x).toOrderHom i).1
  generalize (stdSimplex.objEquiv x).toOrderHom i = k
  fin_cases k <;> rfl

/-- Coherent realization does not commute with binary products, even up to isomorphism of
simplicial categories (the remark preceding HTT Corollary 2.2.5.6). Every hom of
`C[Δ¹] × C[Δ¹]` is subterminal, whereas `Δ²` is a retract of `Δ¹ ⊗ Δ¹` and `C[Δ²]` has two
distinct paths from `0` to `2`. -/
theorem coherentRealizationProduct_not_nonempty_iso :
    ¬ Nonempty (coherentRealization.obj ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ≅
      SimplicialCategoryProduct.obj (coherentRealization.obj Δ[1])
        (coherentRealization.obj Δ[1])) := by
  rintro ⟨e⟩
  apply not_homsSubterminal_triangle.{u}
  have hsq : homsSubterminal (coherentRealization.obj ((Δ[1] : SSet.{u}) ⊗ Δ[1])) :=
    homsSubterminal_of_iso e (homsSubterminal_prod homsSubterminal_edge homsSubterminal_edge)
  have htri : homsSubterminal (coherentRealization.obj (Δ[2] : SSet.{u})) :=
    homsSubterminal_of_retract
      (coherentRealization.map triangleToSquare)
      (coherentRealization.map squareToTriangle)
      (by rw [← CategoryTheory.Functor.map_comp, triangleToSquare_comp_squareToTriangle,
        CategoryTheory.Functor.map_id])
      hsq
  exact homsSubterminal_of_iso (coherentRealizationStdSimplexIso.app ⦋2⦌).symm htri

/-- In particular, the canonical comparison `C[Δ¹ ⊗ Δ¹] ⟶ C[Δ¹] × C[Δ¹]` is not an
isomorphism of simplicial categories. -/
theorem coherentRealizationProductComparison_not_isIso :
    ¬ IsIso (coherentRealizationProductComparison (Δ[1] : SSet.{u}) Δ[1]) := by
  intro h
  exact coherentRealizationProduct_not_nonempty_iso.{u}
    ⟨asIso (coherentRealizationProductComparison (Δ[1] : SSet.{u}) Δ[1])⟩

end

end HigherToposTheory
