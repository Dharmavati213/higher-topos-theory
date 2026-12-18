module

public import HigherToposTheory.Chapter2.SimplicialSliceBaseChange
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Mapping cylinders in simplicial slices

The mapping cylinder glues the zero end of the prism on the source to the
target. Its projection and both gluing legs are maps over the given base.
The cylinder commutes with pullback over the base. This gives the ambient
object in the simplexwise inverse construction of
[HTT Proposition 3.1.3.5, printed pp. 156–157](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=174).
-/

public section

open CategoryTheory Limits MonoidalCategory SSet
open CartesianMonoidalCategory (fst)
open scoped Simplicial

universe u

namespace HigherToposTheory.SimplicialSliceMappingCylinder

open SimplicialSliceBaseChange (pullbackTensorIso isPushout_pullback_map_of_mono)

noncomputable section

variable {S T : SSet.{u}} {X Y : Over S}

/-- The source prism, with structure map through the source projection. -/
abbrev prismOver (X : Over S) : Over S :=
  Over.mk (fst X.left (Δ[1] : SSet.{u}) ≫ X.hom)

/-- The zero endpoint of the prism as a slice morphism. -/
@[expose]
def zeroOver (X : Over S) : X ⟶ prismOver X :=
  Over.homMk SSet.ι₀ (by simp)

/-- The one endpoint of the prism as a slice morphism. -/
@[expose]
def oneOver (X : Over S) : X ⟶ prismOver X :=
  Over.homMk SSet.ι₁ (by simp)

/-- The simplicial mapping cylinder before equipping it with its structure map. -/
abbrev carrier (f : X ⟶ Y) : SSet.{u} := pushout (zeroOver X).left f.left

/-- The mapping cylinder, viewed in the simplicial slice. -/
abbrev obj (f : X ⟶ Y) : Over S :=
  Over.mk (show carrier f ⟶ S from pushout.desc (prismOver X).hom Y.hom
    ((Over.w (zeroOver X)).trans (Over.w f).symm))

/-- The prism leg of the mapping cylinder in the slice. -/
def prismIn (f : X ⟶ Y) : prismOver X ⟶ obj f :=
  Over.homMk (pushout.inl _ _) (pushout.inl_desc _ _ _)

/-- The target leg of the mapping cylinder in the slice. -/
def targetIn (f : X ⟶ Y) : Y ⟶ obj f :=
  Over.homMk (pushout.inr _ _) (pushout.inr_desc _ _ _)

/-- The actual time-zero pushout square of the mapping cylinder. -/
theorem isPushout_obj (f : X ⟶ Y) :
    IsPushout (zeroOver X).left f.left (prismIn f).left (targetIn f).left :=
  IsPushout.of_hasPushout _ _

/-- The time-one copy of the source in the mapping cylinder. -/
abbrev timeOne (f : X ⟶ Y) : X ⟶ obj f := oneOver X ≫ prismIn f

variable (g : T ⟶ S)

private theorem zero_pullbackTensorIso (X : Over S) :
    (zeroOver ((Over.pullback g).obj X)).left ≫ (pullbackTensorIso g X.hom Δ[1]).hom =
      ((Over.pullback g).map (zeroOver X)).left := by
  apply pullback.hom_ext <;> simp [pullbackTensorIso, zeroOver]

private theorem one_pullbackTensorIso (X : Over S) :
    (oneOver ((Over.pullback g).obj X)).left ≫ (pullbackTensorIso g X.hom Δ[1]).hom =
      ((Over.pullback g).map (oneOver X)).left := by
  apply pullback.hom_ext <;> simp [pullbackTensorIso, oneOver]

private theorem isPushout_baseChange (f : X ⟶ Y) :
    IsPushout (zeroOver ((Over.pullback g).obj X)).left ((Over.pullback g).map f).left
      ((pullbackTensorIso g X.hom Δ[1]).hom ≫ ((Over.pullback g).map (prismIn f)).left)
      ((Over.pullback g).map (targetIn f)).left := by
  let : Mono (zeroOver X).left := mono_of_mono_fac (SSet.ι₀_fst X.left)
  have h := isPushout_pullback_map_of_mono g (isPushout_obj f)
  exact h.of_iso' (.refl _) (pullbackTensorIso g X.hom Δ[1]) (.refl _) (.refl _)
    (zero_pullbackTensorIso g X).symm
    (by simp) (by simp) (by simp)

/-- The canonical isomorphism between the cylinder of the pulled-back map and the
underlying simplicial set of the pullback of the cylinder. -/
def baseChangeIso (f : X ⟶ Y) :
    carrier ((Over.pullback g).map f) ≅ ((Over.pullback g).obj (obj f)).left :=
  (isPushout_obj ((Over.pullback g).map f)).isoIsPushout _ _ (isPushout_baseChange g f)

@[reassoc]
theorem baseChangeIso_prismIn (f : X ⟶ Y) :
    (prismIn ((Over.pullback g).map f)).left ≫ (baseChangeIso g f).hom =
      (pullbackTensorIso g X.hom Δ[1]).hom ≫ ((Over.pullback g).map (prismIn f)).left :=
  IsPushout.inl_isoIsPushout_hom _ _ _ _

@[reassoc]
theorem baseChangeIso_targetIn (f : X ⟶ Y) :
    (targetIn ((Over.pullback g).map f)).left ≫ (baseChangeIso g f).hom =
      ((Over.pullback g).map (targetIn f)).left :=
  IsPushout.inr_isoIsPushout_hom _ _ _ _

@[reassoc]
theorem baseChangeIso_hom_projection (f : X ⟶ Y) :
    (baseChangeIso g f).hom ≫ ((Over.pullback g).obj (obj f)).hom =
      (obj ((Over.pullback g).map f)).hom := by
  apply (isPushout_obj ((Over.pullback g).map f)).hom_ext
  · rw [← Category.assoc, baseChangeIso_prismIn]
    simp [pullbackTensorIso]
    exact (Over.w (prismIn ((Over.pullback g).map f))).symm
  · rw [← Category.assoc, baseChangeIso_targetIn, Over.w, Over.w]

@[reassoc]
theorem baseChangeIso_timeOne (f : X ⟶ Y) :
    (timeOne ((Over.pullback g).map f)).left ≫ (baseChangeIso g f).hom =
      ((Over.pullback g).map (timeOne f)).left := by
  rw [timeOne, Over.comp_left, Category.assoc, baseChangeIso_prismIn, ← Category.assoc,
    one_pullbackTensorIso, timeOne, Functor.map_comp, Over.comp_left]

end

end HigherToposTheory.SimplicialSliceMappingCylinder
