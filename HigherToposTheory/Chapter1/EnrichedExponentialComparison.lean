/-
Released under the Apache License, Version 2.0.
The adapted evaluation argument is copyright (c) 2026 The lean-formalizations contributors.
The evaluation proofs for identities and composition generalize those in
LeanFormalizations/CompleteSegalSpaces/RowZeroEnrichedFunctor.lean
(lean-formalizations, revision add9228c0df77a23adcc9653d123929c556bdde1).
-/
module

public import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment
public import Mathlib.CategoryTheory.Monoidal.Closed.Functor

/-!
# The enriched comparison of a product-preserving functor

A functor between cartesian closed categories that preserves finite products
acts on the internal homs by the canonical exponential comparison. This gives
an enriched functor from the transported self-enrichment of the source to
the self-enrichment of the target.

The comparison supplies the enriched realization action needed for
[HTT Remark 1.2.16.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=70).
The evaluation argument is adapted under Apache-2.0 from the pinned
[zero-row comparison in LeanFormalizations](https://github.com/higher-category-formalization/lean-formalizations/blob/add9228c0df77a23adcc9653d123929c556bdde1/LeanFormalizations/CompleteSegalSpaces/RowZeroEnrichedFunctor.lean).
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open Functor.LaxMonoidal (ε μ)
open scoped MonoidalClosed

universe u₁ u₂ u₃ v

set_option autoImplicit false

namespace HigherToposTheory

noncomputable section

variable {C : Type u₁} [Category.{v} C] [CartesianMonoidalCategory C] [MonoidalClosed C]
  {D : Type u₂} [Category.{v} D] [CartesianMonoidalCategory D] [MonoidalClosed D]
  {E : Type u₃} [Category.{v} E] [CartesianMonoidalCategory E] [MonoidalClosed E]

/-- The canonical internal hom comparison of a cartesian monoidal functor. -/
@[expose]
def enrichedExpComparison (F : C ⥤ D) [F.Monoidal] (X Y : C) :
    F.obj ((ihom X).obj Y) ⟶ (ihom (F.obj X)).obj (F.obj Y) :=
  (expComparison F X).app Y

/-- Evaluating the comparison applies the functor to evaluation after
identifying the product in the target with the image of the product. -/
theorem uncurry_enrichedExpComparison (F : C ⥤ D) [F.Monoidal] (X Y : C) :
    uncurry (enrichedExpComparison F X Y) =
      μ F X ((ihom X).obj Y) ≫ F.map ((ihom.ev X).app Y) := by
  have h : (prodComparisonIso F X ((ihom X).obj Y)).inv =
      inv (prodComparison F X ((ihom X).obj Y)) :=
    (Iso.inv_eq_inv _ (asIso (prodComparison F X ((ihom X).obj Y)))).2
      (prodComparisonIso_hom F X ((ihom X).obj Y))
  rw [enrichedExpComparison, uncurry_expComparison, Functor.Monoidal.μ_of_cartesianMonoidalCategory, h]


theorem uncurry_map_enrichedExpComparison (F : C ⥤ D) [F.Monoidal] {X Y W : C}
    (a : W ⟶ (ihom X).obj Y) :
    uncurry (F.map a ≫ enrichedExpComparison F X Y) =
      μ F X W ≫ F.map (uncurry a) := by
  rw [uncurry_natural_left, uncurry_enrichedExpComparison,
    Functor.LaxMonoidal.μ_natural_right_assoc, ← F.map_comp, ← uncurry_eq]

/-- The comparison sends the point representing an ordinary morphism
to the point representing its image under the functor. -/
theorem enrichedExpComparison_curry' (F : C ⥤ D) [F.Monoidal] {X Y : C} (f : X ⟶ Y) :
    ε F ≫ F.map (curry' f) ≫ enrichedExpComparison F X Y = curry' (F.map f) := by
  apply uncurry'_injective
  rw [uncurry'_curry']
  change (ρ_ (F.obj X)).inv ≫ uncurry (_ ≫ _ ≫ enrichedExpComparison F X Y) = _
  rw [uncurry_natural_left, uncurry_map_enrichedExpComparison,
    Functor.LaxMonoidal.right_unitality_inv_assoc, ← F.map_comp]
  change F.map (uncurry' (curry' f)) = _
  rw [uncurry'_curry']

private theorem uncurry_tensorHom_closedComp {X Y Z P Q : D}
    (f : P ⟶ (ihom X).obj Y) (g : Q ⟶ (ihom Y).obj Z) :
    uncurry ((f ⊗ₘ g) ≫ MonoidalClosed.comp X Y Z) =
      (α_ X P Q).inv ≫ uncurry f ▷ Q ≫ uncurry g := by
  rw [uncurry_natural_left, comp_eq, uncurry_curry, compTranspose_eq,
    ← id_tensorHom, associator_inv_naturality_assoc, id_tensorHom, tensorHom_def_assoc,
    whisker_exchange_assoc, ← comp_whiskerRight_assoc, ← uncurry_eq]
  change (α_ X P Q).inv ≫ uncurry f ▷ Q ≫ Y ◁ g ≫ (ihom.ev Y).app Z = _
  rw [← uncurry_eq]

/-- The comparison respects enriched composition after change of base. -/
theorem enrichedExpComparison_comp (F : C ⥤ D) [F.Monoidal] (X Y Z : C) :
    (μ F ((ihom X).obj Y) ((ihom Y).obj Z) ≫
        F.map (MonoidalClosed.comp X Y Z)) ≫ enrichedExpComparison F X Z =
      (enrichedExpComparison F X Y ⊗ₘ enrichedExpComparison F Y Z) ≫
        MonoidalClosed.comp (F.obj X) (F.obj Y) (F.obj Z) := by
  apply uncurry_injective
  rw [Category.assoc, uncurry_natural_left, uncurry_map_enrichedExpComparison,
    uncurry_tensorHom_closedComp]
  conv_lhs =>
    rw [comp_eq, uncurry_curry, compTranspose_eq]
  simp only [Functor.map_comp]
  rw [Functor.LaxMonoidal.associativity_inv_assoc, ← Functor.LaxMonoidal.μ_natural_left_assoc,
    ← comp_whiskerRight_assoc, ← uncurry_enrichedExpComparison]
  let P := F.obj ((ihom X).obj Y)
  let Q := F.obj ((ihom Y).obj Z)
  change (α_ (F.obj X) P Q).inv ≫ uncurry (enrichedExpComparison F X Y) ▷ Q ≫
    μ F Y ((ihom Y).obj Z) ≫ F.map ((ihom.ev Y).app Z) = _
  rw [← uncurry_enrichedExpComparison]

/-- A cartesian monoidal functor acts on the self-enrichments via the
canonical internal hom comparison. -/
@[expose]
def enrichedFunctorOfExpComparison (F : C ⥤ D) [F.Monoidal] :
    EnrichedFunctor D (TransportEnrichment F C) D where
  obj X := F.obj X
  map X Y := enrichedExpComparison F X Y
  map_id X := by
    let x : C := X
    change (ε F ≫ F.map (MonoidalClosed.id x)) ≫ enrichedExpComparison F x x =
      MonoidalClosed.id (F.obj x)
    rw [Category.assoc, ← curry'_id x, enrichedExpComparison_curry', F.map_id, curry'_id]
  map_comp X Y Z := enrichedExpComparison_comp F (show C from X) (show C from Y) (show C from Z)

@[simp]
theorem enrichedExpComparison_id (X Y : C) :
    enrichedExpComparison (𝟭 C) X Y = 𝟙 ((ihom X).obj Y) := by
  apply uncurry_injective
  rw [uncurry_enrichedExpComparison]
  simp [uncurry_eq]

/-- The internal hom comparisons are compatible with composition of functors. -/
theorem enrichedExpComparison_functor_comp (F : C ⥤ D) [F.Monoidal]
    (G : D ⥤ E) [G.Monoidal] (X Y : C) :
    enrichedExpComparison (F ⋙ G) X Y =
      G.map (enrichedExpComparison F X Y) ≫ enrichedExpComparison G (F.obj X) (F.obj Y) := by
  apply uncurry_injective
  rw [uncurry_enrichedExpComparison, uncurry_map_enrichedExpComparison,
    uncurry_enrichedExpComparison, Functor.Monoidal.μ_comp, Functor.comp_map, G.map_comp,
    Category.assoc]

/-- For a natural transformation, the hom comparison is compatible with
postcomposition on the target and precomposition on the source. -/
theorem enrichedExpComparison_naturality {F G : C ⥤ D} [F.Monoidal] [G.Monoidal]
    (η : F ⟶ G) (X Y : C) :
    enrichedExpComparison F X Y ≫ (ihom (F.obj X)).map (η.app Y) =
      η.app ((ihom X).obj Y) ≫ enrichedExpComparison G X Y ≫ (pre (η.app X)).app (G.obj Y) := by
  apply uncurry_injective
  rw [uncurry_natural_right, uncurry_enrichedExpComparison, ← Category.assoc (η.app _),
    uncurry_pre_app, uncurry_natural_left, uncurry_enrichedExpComparison, Category.assoc,
    ← tensorHom_def_assoc, ← NatTrans.IsMonoidal.tensor_assoc, ← η.naturality]
  rfl


section Adjunction

variable {F : C ⥤ D} {G : D ⥤ C} [F.Monoidal] [G.Monoidal]

omit [MonoidalClosed C] [MonoidalClosed D] in
private theorem inv_tensorator_eq_prod (X Y : C) : inv (μ F X Y) = prodComparison F X Y := by
  apply IsIso.inv_eq_of_hom_inv_id
  rw [Functor.Monoidal.μ_of_cartesianMonoidalCategory, ← prodComparisonIso_hom F X Y]
  exact Iso.inv_hom_id _

omit [MonoidalClosed C] [MonoidalClosed D] in
private theorem adjoint_counit_tensor (adj : F ⊣ G) (P Q : D) :
    F.map (μ G P Q) ≫ adj.counit.app (P ⊗ Q) =
      prodComparison F (G.obj P) (G.obj Q) ≫ (adj.counit.app P ⊗ₘ adj.counit.app Q) := by
  rw [← inv_tensorator_eq_prod]
  apply (cancel_epi (μ F (G.obj P) (G.obj Q))).mp
  rw [IsIso.hom_inv_id_assoc, ← Functor.Monoidal.μ_comp_assoc, NatTrans.IsMonoidal.tensor]
  simp

private def adjointExpMate (adj : F ⊣ G) (A : C) (Y : D) :
    G.obj ((ihom (F.obj A)).obj Y) ⟶ (ihom A).obj (G.obj Y) :=
  enrichedExpComparison G (F.obj A) Y ≫ (pre (adj.unit.app A)).app (G.obj Y)

private def adjointHomEquiv (adj : F ⊣ G) (A T : C) (Y : D) :
    (T ⟶ G.obj ((ihom (F.obj A)).obj Y)) ≃ (T ⟶ (ihom A).obj (G.obj Y)) :=
  (adj.homEquiv T _).symm.trans <|
    ((ihom.adjunction (F.obj A)).homEquiv (F.obj T) Y).symm.trans <|
      (asIso (prodComparison F A T)).homFromEquiv.symm.trans <|
        (adj.homEquiv (A ⊗ T) Y).trans ((ihom.adjunction A).homEquiv T (G.obj Y))

private theorem adjointExpMate_eval (adj : F ⊣ G) (A T : C) (Y : D)
    (g : T ⟶ G.obj ((ihom (F.obj A)).obj Y)) :
    g ≫ adjointExpMate adj A Y = adjointHomEquiv adj A T Y g := by
  apply uncurry_injective
  apply (adj.homEquiv (A ⊗ T) Y).symm.injective
  rw [adjointExpMate, ← Category.assoc, uncurry_pre_app, uncurry_natural_left,
    uncurry_enrichedExpComparison, ← tensorHom_def_assoc]
  erw [show uncurry (adjointHomEquiv adj A T Y g) =
    adj.homEquiv (A ⊗ T) Y
      (prodComparison F A T ≫ uncurry ((adj.homEquiv T _).symm g)) by
        exact uncurry_curry _]
  rw [Equiv.symm_apply_apply, Adjunction.homEquiv_counit]
  simp only [Functor.map_comp, Category.assoc]
  rw [← Functor.comp_map]
  have hnat : (G ⋙ F).map ((ihom.ev (F.obj A)).app Y) ≫ adj.counit.app Y =
      adj.counit.app (F.obj A ⊗ (ihom (F.obj A)).obj Y) ≫ (ihom.ev (F.obj A)).app Y :=
    adj.counit.naturality ((ihom.ev (F.obj A)).app Y)
  rw [hnat, ← Category.assoc (F.map (μ G _ _)),
    adjoint_counit_tensor]
  simp only [Category.assoc]
  rw [prodComparison_natural_assoc, tensorHom_comp_tensorHom_assoc,
    adj.left_triangle_components, id_tensorHom, uncurry_eq]
  have hAdj : (adj.homEquiv T ((ihom (F.obj A)).obj Y)).symm g =
      F.map g ≫ adj.counit.app ((ihom (F.obj A)).obj Y) := adj.homEquiv_counit T _ g
  rw [hAdj]

/-- An adjunction between cartesian monoidal functors compares the right
adjoint of the internal hom out of a left-adjoint image with the internal
hom into the right adjoint. The comparison uses precomposition by the
actual unit. -/
theorem isIso_enrichedExpComparison_adjoint {F : C ⥤ D} {G : D ⥤ C} [F.Monoidal] [G.Monoidal]
    (adj : F ⊣ G) (A : C) (Y : D) :
    IsIso (enrichedExpComparison G (F.obj A) Y ≫ (pre (adj.unit.app A)).app (G.obj Y)) := by
  change IsIso (adjointExpMate adj A Y)
  apply isIso_of_yoneda_map_bijective
  intro T
  change Function.Bijective (fun g : T ⟶ G.obj ((ihom (F.obj A)).obj Y) ↦ g ≫ adjointExpMate adj A Y)
  have he : (fun g : T ⟶ G.obj ((ihom (F.obj A)).obj Y) ↦ g ≫ adjointExpMate adj A Y) =
      ⇑(adjointHomEquiv adj A T Y) := funext (adjointExpMate_eval adj A T Y)
  rw [he]
  exact (adjointHomEquiv adj A T Y).bijective


end Adjunction

end
end HigherToposTheory
