module

public import HigherToposTheory.Chapter1.AccessibleSurjectivitySubcategories
public import HigherToposTheory.Chapter1.SimplicialGeometricEquivalenceCriterion

import HigherToposTheory.Chapter1.GeometricKanLifting
import HigherToposTheory.Chapter1.SmallObjectPreservation
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import Mathlib.CategoryTheory.Presentable.Comma

/-!
# Accessible geometric weak equivalence tests

Apply the functorial Kan factorization using the ordinary horn inclusions.
Both endpoints of these generators are finitely presentable, so the functor
sending an arrow to its actual right factor preserves filtered colimits.
The original map is a geometric weak equivalence exactly when each
boundary lifting test for its right factor is surjective.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite ConcreteCategory SSet HomotopicalAlgebra
open LeanFormalizations.Quasicategories (isIso_toKanHomotopyCategory_map_of_anodyneExtensions)
open scoped Simplicial SSet.modelCategoryQuillen

universe u v w

namespace HigherToposTheory

noncomputable section

attribute [local instance] Cardinal.fact_isRegular_aleph0

private abbrev kanHorns := SSet.modelCategoryQuillen.J.{u}

private theorem kanHornSourcePresentable (a : kanHorns.{u}.toSet) :
    IsFinitelyPresentable.{u} a.val.left := by
  obtain ⟨⟨A, B, f⟩, hf⟩ := a
  change SSet.modelCategoryQuillen.J f at hf
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hf
  obtain ⟨n, ⟨i⟩⟩ := hf
  exact inferInstanceAs (IsFinitelyPresentable.{u} (Λ[n + 1, i] : SSet.{u}))

private theorem kanHornTargetPresentable (a : kanHorns.{u}.toSet) :
    IsFinitelyPresentable.{u} a.val.right := by
  obtain ⟨⟨A, B, f⟩, hf⟩ := a
  change SSet.modelCategoryQuillen.J f at hf
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hf
  obtain ⟨n, ⟨i⟩⟩ := hf
  exact inferInstanceAs (IsFinitelyPresentable.{u} (Δ[n + 1] : SSet.{u}))

private abbrev kanFactorization :=
  smallObjectFactorization kanHorns.{u} Cardinal.aleph0.{u} kanHornSourcePresentable

private def kanRightFactor : Arrow SSet.{u} ⥤ Arrow SSet.{u} where
  obj f := Arrow.mk (kanFactorization.p.app f)
  map m := Arrow.homMk (kanFactorization.Z.map m) m.right (kanFactorization.p.naturality m)
  map_id f := Arrow.hom_ext _ _ (kanFactorization.Z.map_id f) rfl
  map_comp f g := Arrow.hom_ext _ _ (kanFactorization.Z.map_comp f g) rfl

private instance : PreservesFilteredColimitsOfSize.{u, u} kanRightFactor.{u} where
  preserves_filtered_colimits J _ _ := by
    let : IsCardinalFiltered J Cardinal.aleph0.{u} :=
      (isCardinalFiltered_aleph0_iff J).2 inferInstance
    let : (smallObjectFactorizationFunctor kanHorns.{u} Cardinal.aleph0.{u}
        kanHornSourcePresentable).IsCardinalAccessible Cardinal.aleph0.{u} :=
      isCardinalAccessible_smallObjectFactorizationFunctor _ _ _ kanHornTargetPresentable
    let : PreservesColimitsOfShape J (smallObjectFactorizationFunctor kanHorns.{u}
        Cardinal.aleph0.{u} kanHornSourcePresentable) :=
      Functor.preservesColimitsOfShape_of_isCardinalAccessible _ Cardinal.aleph0.{u} J
    let : PreservesColimitsOfShape J kanFactorization.{u}.Z := by
      change PreservesColimitsOfShape J
        (smallObjectFactorizationFunctor kanHorns.{u} Cardinal.aleph0.{u}
          kanHornSourcePresentable ⋙ (evaluation _ _).obj (1 : Fin 3))
      infer_instance
    refine ⟨fun {_} ↦ ⟨fun {c} h ↦ ⟨Comma.fstSndJointlyReflectColimit ?_ ?_⟩⟩⟩
    · exact isColimitOfPreserves kanFactorization.Z h
    · change IsColimit (Arrow.rightFunc.mapCocone c)
      exact isColimitOfPreserves (Arrow.rightFunc : Arrow SSet.{u} ⥤ SSet.{u}) h

private theorem geometricWeakEquivalence_iff_kanRightFactor_rlp (f : Arrow SSet.{u}) :
    simplicialGeometricWeakEquivalences f.hom ↔
      (monomorphisms SSet.{u}).rlp (kanRightFactor.obj f).hom := by
  change _ ↔ (monomorphisms SSet.{u}).rlp (kanFactorization.p.app f)
  let : Fibration (kanFactorization.p.app f) :=
    (SSet.modelCategoryQuillen.fibration_iff _).2 (kanFactorization.hp f)
  have ha : anodyneExtensions (kanFactorization.i.app f) := by
    rw [anodyneExtensions_eq_llp_rlp]
    exact weakSaturation_le_llp_rlp kanHorns.{u} _ (kanFactorization.hi f)
  let := isIso_toKanHomotopyCategory_map_of_anodyneExtensions ha
  simp only [rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration,
    simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map]
  rw [← kanFactorization.fac_app (f := f), Functor.map_comp, isIso_comp_left_iff]

private abbrev boundarySquare (n : ℕ) : Arrow SSet.{u} := Arrow.mk (boundary.{u} n).ι

private abbrev boundaryLifts (n : ℕ) : Arrow SSet.{u} ⥤ Type u :=
  Arrow.leftFunc ⋙ coyoneda.obj (op (Δ[n] : SSet.{u}))

private abbrev boundarySquares (n : ℕ) : Arrow SSet.{u} ⥤ Type u :=
  coyoneda.obj (op (boundarySquare n))

private def boundaryLiftToSquare (n : ℕ) : boundaryLifts.{u} n ⟶ boundarySquares.{u} n where
  app f := ↾fun x ↦ Arrow.homMk ((boundary.{u} n).ι ≫ x) (x ≫ f.hom) (Category.assoc _ _ _)
  naturality _ _ m := by
    ext x
    apply Arrow.hom_ext
    · exact (Category.assoc _ _ _).symm
    · exact (Category.assoc _ _ _).trans
        ((congrArg (x ≫ ·) (Arrow.w m)).trans (Category.assoc _ _ _).symm)

private theorem boundaryLiftToSquare_surjective_iff (n : ℕ) (f : Arrow SSet.{u}) :
    Function.Surjective ((boundaryLiftToSquare n).app f) ↔
      HasLiftingProperty (boundary.{u} n).ι f.hom := by
  constructor
  · intro h
    constructor
    intro x y sq
    obtain ⟨l, hl⟩ := h (Arrow.homMk x y sq.w)
    exact CommSq.HasLift.mk' ⟨l, congrArg Arrow.Hom.left hl, congrArg Arrow.Hom.right hl⟩
  · intro h a
    let sq : CommSq a.left (boundary.{u} n).ι f.hom a.right := ⟨Arrow.w a⟩
    obtain ⟨l⟩ := (h.sq_hasLift sq).exists_lift
    exact ⟨l.l, Arrow.hom_ext _ _ l.fac_left l.fac_right⟩

private instance (n : ℕ) : IsFinitelyPresentable.{u} (boundarySquare.{u} n) := by
  exact Comma.isCardinalPresentable_mk (F₁ := 𝟭 SSet.{u}) (F₂ := 𝟭 SSet.{u})
    (X₁ := (∂Δ[n] : SSet.{u})) (X₂ := (Δ[n] : SSet.{u})) (boundary.{u} n).ι

private instance : PreservesFilteredColimitsOfSize.{u, u}
    (Arrow.leftFunc : Arrow SSet.{u} ⥤ SSet.{u}) where
  preserves_filtered_colimits _ _ _ := inferInstance

/-- Geometric weak equivalence of the arrows produced by a small family of
filtered-colimit-preserving functors defines an accessible full subcategory.
The tests are the actual boundary lifting maps for their Kan right factors. -/
theorem isAccessibleSubcategory_of_geometricWeakEquivalenceTests
    {C : Type v} [Category.{w} C] [IsCardinalAccessibleCategory C Cardinal.aleph0.{u}]
    {I : Type u} (T : I → C ⥤ Arrow SSet.{u})
    [∀ i, PreservesFilteredColimitsOfSize.{u, u} (T i)] :
    IsAccessibleSubcategory.{u}
      (fun X : C ↦ ∀ i, simplicialGeometricWeakEquivalences ((T i).obj X).hom) := by
  let F (j : I × ℕ) := T j.1 ⋙ kanRightFactor ⋙ boundaryLifts j.2
  let G (j : I × ℕ) := T j.1 ⋙ kanRightFactor ⋙ boundarySquares j.2
  let α (j : I × ℕ) : F j ⟶ G j :=
    Functor.whiskerLeft (T j.1 ⋙ kanRightFactor) (boundaryLiftToSquare j.2)
  let (j : I × ℕ) : PreservesFilteredColimitsOfSize.{u, u} (F j) := by
    let : PreservesFilteredColimitsOfSize.{u, u} (coyoneda.obj (op (Δ[j.2] : SSet.{u}))) :=
      (isFinitelyPresentable_iff_preservesFilteredColimitsOfSize (X := (Δ[j.2] : SSet.{u}))).1
        inferInstance
    dsimp only [F, boundaryLifts]
    infer_instance
  let (j : I × ℕ) : PreservesFilteredColimitsOfSize.{u, u} (G j) := by
    let : PreservesFilteredColimitsOfSize.{u, u} (boundarySquares j.2) :=
      (isFinitelyPresentable_iff_preservesFilteredColimitsOfSize (X := boundarySquare j.2)).1
        inferInstance
    dsimp only [G]
    infer_instance
  have heq : (fun X : C ↦ ∀ i, simplicialGeometricWeakEquivalences ((T i).obj X).hom) =
      (fun X : C ↦ ∀ j : I × ℕ, Function.Surjective ((α j).app X)) := by
    funext X
    apply propext
    have ht (i : I) : simplicialGeometricWeakEquivalences ((T i).obj X).hom ↔
        ∀ n : ℕ, HasLiftingProperty (boundary n).ι (kanRightFactor.obj ((T i).obj X)).hom := by
      rw [geometricWeakEquivalence_iff_kanRightFactor_rlp, SSet.rlp_monomorphisms]
      exact ⟨fun h n ↦ h _ ⟨n⟩, fun h _ _ _ ⟨n⟩ ↦ h n⟩
    exact ⟨fun h j ↦ (boundaryLiftToSquare_surjective_iff j.2 _).2 ((ht j.1).1 (h j.1) j.2),
      fun h i ↦ (ht i).2 (fun n ↦ (boundaryLiftToSquare_surjective_iff n _).1 (h (i, n)))⟩
  rw [heq]
  exact isAccessibleSubcategory_of_filteredColimitSurjectivity F G α

end

end HigherToposTheory
