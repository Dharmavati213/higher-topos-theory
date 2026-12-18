import HigherToposTheory.Chapter3.CartesianIntervalMarkedEdge
import LeanFormalizations.Quasicategories.CoherentCylinder

open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite SSet
open CartesianMonoidalCategory (fst snd lift lift_fst)
open HigherToposTheory HigherToposTheory.MarkedSSet
open scoped Simplicial

namespace CartesianIntervalMarkedEdgeExamples

private abbrev I : SSet.{0} := Δ[1]
private abbrev E : SSet.{0} := I ⊗ coherentIso
private noncomputable abbrev projection : E ⟶ I := fst _ _
private abbrev forward : I ⟶ coherentIso.{0} := SSet.yonedaEquiv.symm coherentIso.hom.edge
private noncomputable abbrev cylinder : I ⊗ I ⟶ E := I ◁ forward

private theorem projection_cartesian :
    IsCartesianFibration projection ∧
      ∀ e : (Δ[1] : SSet.{0}) ⟶ E, IsCartesianEdge projection e := by
  apply (isRightFibration_iff_isCartesianFibration_and_isCartesianEdge projection).1
  intro n j hj
  exact coherentIso.rlp_cylinder_fst I _ (monomorphisms.infer_property _)

private theorem identity_cartesian : IsCartesianFibration (𝟙 I) :=
  isCartesianFibration_of_isIso _

private theorem marked_cylinder :
    IsMarkedTensorHom (natural (𝟙 I) identity_cartesian) (sharp.obj Δ[1])
      (natural projection projection_cartesian.1) cylinder :=
  (isMarkedTensorHom_natural_sharpInterval_iff identity_cartesian projection_cartesian.1 cylinder).2
    ⟨fun _ _ _ ↦ projection_cartesian.2 _, fun _ ↦ projection_cartesian.2 _⟩

-- The mixed diagonal is marked, and the transpose is the given cylinder
-- with the interval factor first.
example :
    (∃ e : I ⟶ (sharpMapOver (Over.mk (naturalHom (𝟙 I) identity_cartesian))
        (Over.mk (naturalHom projection projection_cartesian.1)) : SSet.{0}),
      (sharpMapOverEquiv I (Over.mk (naturalHom (𝟙 I) identity_cartesian))
        (Over.mk (naturalHom projection projection_cartesian.1)) e).1.hom =
        (β_ I I).inv ≫ cylinder) ∧
    IsCartesianEdge projection (lift (𝟙 I) (𝟙 I) ≫ cylinder) := by
  constructor
  · apply exists_sharpMapOverEdge_of_markedInterval identity_cartesian projection_cartesian.1
    · rw [CartesianMonoidalCategory.whiskerLeft_fst, Category.comp_id]
    · exact marked_cylinder
  · apply marked_cylinder (c := lift (𝟙 I) (𝟙 I)) ?_ trivial
    change IsCartesianEdge (𝟙 I) (lift (𝟙 I) (𝟙 I) ≫ fst I I)
    rw [lift_fst]
    exact isCartesianEdge_of_isIso _ _

-- Evaluating the two endpoint maps on a source vertex separates their
-- coherent-interval coordinates.
example : (SSet.ι₀ : I ⟶ I ⊗ I) ≫ cylinder ≠ SSet.ι₁ ≫ cylinder := by
  intro h
  have coords := congrArg (fun g : I ⟶ E ↦
    stdSimplex.δ (1 : Fin 2) ≫ g ≫ snd I coherentIso) h
  simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd] at coords
  change stdSimplex.δ (1 : Fin 2) ≫
      lift (𝟙 I) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ snd I I ≫ forward =
    stdSimplex.δ (1 : Fin 2) ≫
      lift (𝟙 I) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ snd I I ≫ forward at coords
  simp only [CartesianMonoidalCategory.lift_snd_assoc] at coords
  simp only [← Category.assoc, SSet.comp_const] at coords
  change SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ forward =
    SSet.const (stdSimplex.obj₀Equiv.symm 1) ≫ forward at coords
  rw [← stdSimplex.δ_one_eq_const, ← stdSimplex.δ_zero_eq_const,
    stdSimplex.δ_comp_yonedaEquiv_symm, coherentIso.hom.src_eq,
    stdSimplex.δ_comp_yonedaEquiv_symm, coherentIso.hom.tgt_eq] at coords
  exact Bool.false_ne_true (congrArg (fun v : coherentIso.{0} _⦋0⦌ ↦
    WalkingIso.equivBool (v.obj 0)) (SSet.yonedaEquiv.symm.injective coords))

end CartesianIntervalMarkedEdgeExamples
