module

public import HigherToposTheory.Chapter2.CoherentNerveRightMapping
import LeanFormalizations.Quasicategories.MarkedEnrichedFunctor
import LeanFormalizations.Quasicategories.SimplicialNerve.OrdinalThickening

/-!
# Edges of the coherent nerve

The low-dimensional simplex description after [HTT Example 1.1.5.8,
p. 23](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=41) identifies an edge of the
simplicial nerve with an enriched arrow. Here the interval is the actual ordinal
thickening, and the two endpoint equations use the Book vertex identification.
-/

public section

open CategoryTheory EnrichedCategory Opposite
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory

noncomputable section

/-- The first object of the thickened standard interval. -/
abbrev coherentIntervalSource : cosimplicialThickening.{u}.obj ⦋1⦌ :=
  SimplicialThickening.mk (ULift.up 0)

/-- The last object of the thickened standard interval. -/
abbrev coherentIntervalTarget : cosimplicialThickening.{u}.obj ⦋1⦌ :=
  SimplicialThickening.mk (ULift.up 1)

private theorem intervalPathSubsingleton : Subsingleton
    (SimplicialThickening.Path coherentIntervalSource.{u}.as coherentIntervalTarget.{u}.as) :=
  SimplicialThickening.Path.subsingleton_of_forall_not_lt fun ⟨i⟩ h₀ h₁ ↦ by
    exact (show ∀ i : Fin 2, 0 < i → ¬ i < 1 by decide) i h₀ h₁

private theorem intervalMarkedShape :
    EnrichedMarkedShape (A := cosimplicialThickening.{u}.obj ⦋1⦌)
      coherentIntervalSource coherentIntervalTarget where
  distinct h := by
    have := congrArg (fun i : cosimplicialThickening.{u}.obj ⦋1⦌ ↦ i.as.down) h
    contradiction
  cover z := by
    have hz := (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) z.as.down
    exact hz.imp
      (congrArg (fun i ↦ SimplicialThickening.mk (ULift.up.{u} i)))
      (congrArg (fun i ↦ SimplicialThickening.mk (ULift.up.{u} i)))
  endo z d := ⟨fun f g ↦ nerve.ext_of_isThin
    (C := SimplicialThickening.Path z.as z.as) (funext fun _ ↦ Subsingleton.elim _ _)⟩
  back d := ⟨fun f ↦ by
    have h := SimplicialThickening.Path.le
      (show SimplicialThickening.Path coherentIntervalTarget.{u}.as coherentIntervalSource.as
        from f.obj 0)
    change (1 : Fin 2) ≤ 0 at h
    exact (by decide : ¬ (1 : Fin 2) ≤ 0) h⟩

/-- The unit identifies with the forward Hom by the unique interval path. -/
def coherentIntervalPathIso : 𝟙_ SSet.{u} ≅
    (coherentIntervalSource ⟶[SSet.{u}] coherentIntervalTarget) where
  hom := SimplicialThickening.pathVertex (by decide)
  inv := { app := fun _ ↦ ↾fun _ ↦ PUnit.unit, naturality := fun _ _ _ ↦ rfl }
  hom_inv_id := by
    ext d : 2
    ext s
    exact Subsingleton.elim (α := PUnit) _ _
  inv_hom_id := by
    let := intervalPathSubsingleton.{u}
    exact SimplicialThickening.hom_ext_of_subsingleton _ _

/-- The forward map picks the unique path through the interval. -/
theorem coherentIntervalPathIso_hom : coherentIntervalPathIso.{u}.hom =
    SimplicialThickening.pathVertex (i := coherentIntervalSource) (j := coherentIntervalTarget)
      (by decide) := by
  unfold coherentIntervalPathIso
  rfl

variable {C D : SmallSimplicialCategory.{u}}

/-- An actual nerve edge with its source and target prescribed as enriched objects. -/
abbrev CoherentNerveEdge (x y : C) :=
  { f : (Δ[1] : SSet.{u}) ⟶ simplicialNerveFunctor.obj C //
    coherentNerveVertexEquiv C (SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ 1) ≫ f)) = x ∧
    coherentNerveVertexEquiv C (SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ 0) ≫ f)) = y }

/-- The zero endpoint of an actual nerve edge evaluates the ordinal functor at zero. -/
theorem coherentNerveEdge_source (f : (Δ[1] : SSet.{u}) ⟶ simplicialNerveFunctor.obj C) :
    coherentNerveVertexEquiv C
      (SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ 1) ≫ f)) =
      (SSet.yonedaEquiv f).obj coherentIntervalSource := by
  rw [← SSet.yonedaEquiv_naturality, coherentNerveVertexEquiv_eval]
  rfl

/-- The one endpoint of an actual nerve edge evaluates the ordinal functor at one. -/
theorem coherentNerveEdge_target (f : (Δ[1] : SSet.{u}) ⟶ simplicialNerveFunctor.obj C) :
    coherentNerveVertexEquiv C
      (SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ 0) ≫ f)) =
      (SSet.yonedaEquiv f).obj coherentIntervalTarget := by
  rw [← SSet.yonedaEquiv_naturality, coherentNerveVertexEquiv_eval]
  rfl

private def markedEdgeEquiv (x y : C) : CoherentNerveEdge x y ≃
    MarkedEnrichedFunctor (A := cosimplicialThickening.{u}.obj ⦋1⦌)
      coherentIntervalSource coherentIntervalTarget x y :=
  Equiv.subtypeEquiv SSet.yonedaEquiv fun f ↦ by
    rw [coherentNerveEdge_source, coherentNerveEdge_target]
    exact Iff.rfl

/-- Actual edges with the specified endpoints correspond to vertices of the enriched Hom. -/
def coherentNerveEdgeEquiv (x y : C) : CoherentNerveEdge x y ≃ (x ⟶[SSet.{u}] y) _⦋0⦌ :=
  (markedEdgeEquiv x y).trans <| ((intervalMarkedShape.{u}).functorEquiv x y).trans <|
    (coherentIntervalPathIso.homCongr (Iso.refl _)).symm.trans (SSet.unitHomEquiv _)

/-- The forward comparison evaluates the transported Hom map at the interval path. -/
theorem coherentNerveEdgeEquiv_apply {x y : C} (f : CoherentNerveEdge x y) :
    coherentNerveEdgeEquiv x y f = SSet.unitHomEquiv _ (coherentIntervalPathIso.hom ≫
      homMap (SSet.yonedaEquiv f.val)
        ((coherentNerveEdge_source f.val).symm.trans f.property.1)
        ((coherentNerveEdge_target f.val).symm.trans f.property.2)) := by
  simp only [coherentNerveEdgeEquiv, Equiv.trans_apply, EnrichedMarkedShape.functorEquiv_apply,
    Iso.homCongr_symm, Iso.homCongr_apply]
  rfl

/-- Postcomposition is the actual action of the coherent nerve on marked edges. -/
@[expose] def CoherentNerveEdge.map (F : C ⟶ D) {x y : C} (f : CoherentNerveEdge x y) :
    CoherentNerveEdge (F.obj x) (F.obj y) :=
  ⟨f.val ≫ simplicialNerveFunctor.map F, by
    rw [coherentNerveEdge_source, coherentNerveEdge_target, SSet.yonedaEquiv_comp]
    exact ⟨congrArg F.obj ((coherentNerveEdge_source f.val).symm.trans f.property.1),
      congrArg F.obj ((coherentNerveEdge_target f.val).symm.trans f.property.2)⟩⟩

/-- The image edge corresponds to the image of its enriched Hom vertex. -/
theorem coherentNerveEdgeEquiv_naturality (F : C ⟶ D) {x y : C} (f : CoherentNerveEdge x y) :
    coherentNerveEdgeEquiv (F.obj x) (F.obj y) (f.map F) =
      (F.map x y).app (op ⦋0⦌) (coherentNerveEdgeEquiv x y f) := by
  have h := homMap_comp (F := SSet.yonedaEquiv f.val) (G := F)
    (H := SSet.yonedaEquiv (f.map F).val) (by
      change _ = SSet.yonedaEquiv (f.val ≫ simplicialNerveFunctor.map F)
      rw [SSet.yonedaEquiv_comp]
      rfl)
    ((coherentNerveEdge_source f.val).symm.trans f.property.1)
    ((coherentNerveEdge_target f.val).symm.trans f.property.2) rfl rfl
    ((coherentNerveEdge_source (f.map F).val).symm.trans (f.map F).property.1)
    ((coherentNerveEdge_target (f.map F).val).symm.trans (f.map F).property.2)
  rw [coherentNerveEdgeEquiv_apply, coherentNerveEdgeEquiv_apply, ← h, ← Category.assoc]
  simp only [homMap, eqToHom_refl, Category.comp_id]
  rfl

end

end HigherToposTheory
