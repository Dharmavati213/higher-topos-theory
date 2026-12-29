module

public import HigherToposTheory.Chapter1.CGGeometricRealization
public import HigherToposTheory.Chapter1.SingularKanComplex
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct

/-!
# Continuous families and the simplicial exponential

The n-simplices of the mapping space from X to Y are continuous maps
from X times the realized n-simplex to Y. When X is the realization
of A, the realization–singular adjunction and the actual product
comparison identify this simplicial set with the exponential
`(Sing Y)^A`.

This uses the product-preserving adjunction in
[HTT §1.1.4, printed pp. 18–19](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=37).
It supplies the mapping comparison at realized sources for
[HTT Remark 1.2.16.3, printed p. 52](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=70).
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open scoped Simplicial

universe u

set_option autoImplicit false

namespace HigherToposTheory

noncomputable section

/-- The simplicial set of families of continuous maps parameterized by
realized standard simplices. -/
@[expose]
def cgParameterizedMappingSpace (X Y : CompactlyGeneratedWeakHausdorff.{u}) : SSet.{u} where
  obj n := X ⊗ cgGeometricRealization.obj (stdSimplex.obj n.unop) ⟶ Y
  map f := ↾fun p ↦ (X ◁ cgGeometricRealization.map (stdSimplex.map f.unop)) ≫ p
  map_id _ := by
    apply ConcreteCategory.hom_ext
    intro p
    simp
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro p
    change (X ◁ cgGeometricRealization.map (stdSimplex.map (g.unop ≫ f.unop))) ≫ p =
      (X ◁ cgGeometricRealization.map (stdSimplex.map g.unop)) ≫
        (X ◁ cgGeometricRealization.map (stdSimplex.map f.unop)) ≫ p
    simp only [Functor.map_comp, whiskerLeft_comp, Category.assoc]

/-- Precompose in the source space and postcompose in the target space. -/
@[expose]
def cgParameterizedMappingMap {X' X Y Y' : CompactlyGeneratedWeakHausdorff.{u}}
    (f : X' ⟶ X) (g : Y ⟶ Y') :
    cgParameterizedMappingSpace X Y ⟶ cgParameterizedMappingSpace X' Y' where
  app n := ↾fun p ↦ (f ▷ cgGeometricRealization.obj (stdSimplex.obj n.unop)) ≫ p ≫ g
  naturality {m n} θ := by
    apply ConcreteCategory.hom_ext
    intro p
    let a := cgGeometricRealization.map (stdSimplex.map θ.unop)
    change
      (f ▷ cgGeometricRealization.obj (stdSimplex.obj n.unop)) ≫ (X ◁ a) ≫ p ≫ g =
      (X' ◁ a) ≫ (f ▷ cgGeometricRealization.obj (stdSimplex.obj m.unop)) ≫ p ≫ g
    rw [← whisker_exchange_assoc]

/-- The degreewise adjunction sends a continuous family to the corresponding
simplex of the simplicial exponential. -/
@[expose]
def cgRealizedMappingSimplexEquiv (A : SSet.{u}) (Y : CompactlyGeneratedWeakHausdorff.{u})
    (n : SimplexCategoryᵒᵖ) :
    (cgParameterizedMappingSpace (cgGeometricRealization.obj A) Y).obj n ≃
      ((ihom A).obj (cgSingular.obj Y)).obj n :=
  (asIso (prodComparison cgGeometricRealization A (stdSimplex.obj n.unop))).homFromEquiv.symm.trans
    ((cgGeometricRealizationAdjunction.homEquiv _ _).trans
      (((ihom.adjunction A).homEquiv _ _).trans yonedaEquiv))

/-- The comparison on a given family consists of precomposition with the
realization product comparison, adjunction, then simplicial currying. -/
theorem cgRealizedMappingSimplexEquiv_apply (A : SSet.{u})
    (Y : CompactlyGeneratedWeakHausdorff.{u}) (n : SimplexCategoryᵒᵖ)
    (p : (cgParameterizedMappingSpace (cgGeometricRealization.obj A) Y).obj n) :
    cgRealizedMappingSimplexEquiv A Y n p =
      yonedaEquiv (MonoidalClosed.curry ((cgGeometricRealizationAdjunction.homEquiv _ _)
        (prodComparison cgGeometricRealization A (stdSimplex.obj n.unop) ≫ p))) := by
  rfl

/-- Varying the simplex parameter commutes with the realized mapping comparison. -/
theorem cgRealizedMappingSimplexEquiv_naturality (A : SSet.{u})
    (Y : CompactlyGeneratedWeakHausdorff.{u}) {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n)
    (p : (cgParameterizedMappingSpace (cgGeometricRealization.obj A) Y).obj m) :
    cgRealizedMappingSimplexEquiv A Y n
      ((cgParameterizedMappingSpace (cgGeometricRealization.obj A) Y).map θ p) =
      ((ihom A).obj (cgSingular.obj Y)).map θ (cgRealizedMappingSimplexEquiv A Y m p) := by
  rw [cgRealizedMappingSimplexEquiv_apply, cgRealizedMappingSimplexEquiv_apply]
  change _ = ((ihom A).obj (cgSingular.obj Y)).map θ.unop.op _
  rw [yonedaEquiv_naturality, ← curry_natural_left, ← Adjunction.homEquiv_naturality_left]
  congr 3
  change prodComparison cgGeometricRealization A (stdSimplex.obj n.unop) ≫
    (cgGeometricRealization.obj A ◁ cgGeometricRealization.map (stdSimplex.map θ.unop)) ≫ p =
    cgGeometricRealization.map (A ◁ stdSimplex.map θ.unop) ≫
      prodComparison cgGeometricRealization A (stdSimplex.obj m.unop) ≫ p
  exact (prodComparison_natural_whiskerLeft_assoc cgGeometricRealization
    (stdSimplex.map θ.unop) p).symm

/-- At a realized source the continuous families give the actual simplicial
exponential into the singular complex of the target. -/
def cgRealizedMappingSpaceIso (A : SSet.{u}) (Y : CompactlyGeneratedWeakHausdorff.{u}) :
    cgParameterizedMappingSpace (cgGeometricRealization.obj A) Y ≅
      (ihom A).obj (cgSingular.obj Y) :=
  NatIso.ofComponents (fun n ↦ (cgRealizedMappingSimplexEquiv A Y n).toIso) (by
    intro m n θ
    apply ConcreteCategory.hom_ext
    intro p
    exact cgRealizedMappingSimplexEquiv_naturality A Y θ p)

theorem cgRealizedMappingSpaceIso_hom_app (A : SSet.{u})
    (Y : CompactlyGeneratedWeakHausdorff.{u}) (n : SimplexCategoryᵒᵖ)
    (p : (cgParameterizedMappingSpace (cgGeometricRealization.obj A) Y).obj n) :
    (cgRealizedMappingSpaceIso A Y).hom.app n p = cgRealizedMappingSimplexEquiv A Y n p := by
  rfl

/-- The comparison transports precomposition by a realized source map and
postcomposition by a continuous target map. -/
theorem cgRealizedMappingSpaceIso_natural {A' A : SSet.{u}}
    {Y Y' : CompactlyGeneratedWeakHausdorff.{u}} (f : A' ⟶ A) (g : Y ⟶ Y') :
    cgParameterizedMappingMap (cgGeometricRealization.map f) g ≫ (cgRealizedMappingSpaceIso A' Y').hom =
      (cgRealizedMappingSpaceIso A Y).hom ≫ (pre f).app (cgSingular.obj Y) ≫
        (ihom A').map (cgSingular.map g) := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro p
  change cgRealizedMappingSimplexEquiv A' Y' n
    ((cgGeometricRealization.map f ▷ cgGeometricRealization.obj (stdSimplex.obj n.unop)) ≫ p ≫ g) =
    ((pre f).app (cgSingular.obj Y) ≫ (ihom A').map (cgSingular.map g)).app n
      (cgRealizedMappingSimplexEquiv A Y n p)
  rw [cgRealizedMappingSimplexEquiv_apply A' Y' n
    ((cgGeometricRealization.map f ▷ cgGeometricRealization.obj (stdSimplex.obj n.unop)) ≫ p ≫ g),
    cgRealizedMappingSimplexEquiv_apply A Y n p, ← yonedaEquiv_comp]
  apply congrArg (yonedaEquiv (X := (ihom A').obj (cgSingular.obj Y')) (n := n.unop))
  rw [curry_pre_app_assoc f, ← curry_natural_right,
    ← cgGeometricRealizationAdjunction.homEquiv_naturality_left,
    ← cgGeometricRealizationAdjunction.homEquiv_naturality_right]
  congr 2
  refine (prodComparison_natural_whiskerRight_assoc cgGeometricRealization f (p ≫ g)).symm.trans ?_
  exact congrArg (fun q : cgGeometricRealization.obj (A ⊗ stdSimplex.obj n.unop) ⟶ Y' ↦
    cgGeometricRealization.map (f ▷ stdSimplex.obj n.unop) ≫ q)
    (Category.assoc (prodComparison cgGeometricRealization A (stdSimplex.obj n.unop)) p g).symm

open HomotopicalAlgebra SSet.modelCategoryQuillen in
/-- The parameterized mapping space is Kan when its source is realized. -/
theorem cgRealizedMappingSpace_kanComplex (A : SSet.{u}) (Y : CompactlyGeneratedWeakHausdorff.{u}) :
    (cgParameterizedMappingSpace (cgGeometricRealization.obj A) Y).KanComplex := by
  let e := cgSingularIso.app Y
  have he : Fibration e.hom := (fibration_iff _).2 ((fibrations SSet.{u}).of_isIso _)
  let : (cgSingular.obj Y).KanComplex := @isFibrant_of_fibration _ _ _ _ _ _ _ e.hom he
    (singularSet_kanComplex (cgForgetToTop.obj Y))
  let i := cgRealizedMappingSpaceIso A Y
  have hi : Fibration i.hom := (fibration_iff _).2 ((fibrations SSet.{u}).of_isIso _)
  exact isFibrant_of_fibration i.hom

end

end HigherToposTheory
