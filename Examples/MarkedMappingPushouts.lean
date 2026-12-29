module

import HigherToposTheory.Chapter3.MarkedMappingPushouts

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet Simplicial

namespace HigherToposTheory.MarkedSSet

noncomputable section

private abbrev I : SSet.{0} := Δ[1]
private abbrev P : SSet.{0} := Δ[0]
private abbrev Q : SSet.{0} := Δ[2]
private abbrev endpoint : P ⟶ I := stdSimplex.δ 0
private abbrev source : P ⟶ I := stdSimplex.δ 1
private abbrev constantAtEndpoint : I ⟶ I := stdSimplex.σ (0 : Fin 1) ≫ endpoint

private abbrev A := MarkedSSetOver.mk (flat.obj P) endpoint
private abbrev B := MarkedSSetOver.mk (flat.obj I) (𝟙 I)
private abbrev C := MarkedSSetOver.mk (sharp.obj I) constantAtEndpoint
private abbrev Z := MarkedSSetOver.mk (sharp.obj Q) (stdSimplex.σ (1 : Fin 2))

private def i : A ⟶ B :=
  Over.homMk (flat.map endpoint) (hom_ext (Category.comp_id _))

private def j : A ⟶ C :=
  Over.homMk ((sharpHomEquiv _ _).symm source) (hom_ext (by
    change source ≫ constantAtEndpoint = endpoint
    have hs : source ≫ stdSimplex.σ (0 : Fin 1) = 𝟙 P :=
      CosimplicialObject.δ_comp_σ_succ' stdSimplex rfl
    rw [← Category.assoc, hs, Category.id_comp]))

private def b : B ⟶ Z :=
  Over.homMk ((sharpHomEquiv _ _).symm (stdSimplex.δ (2 : Fin 3))) (hom_ext
    (CosimplicialObject.δ_comp_σ_succ' stdSimplex rfl))

private def c : C ⟶ Z :=
  Over.homMk (sharp.map (stdSimplex.δ (0 : Fin 3))) (hom_ext
    (CosimplicialObject.δ_comp_σ_of_le stdSimplex (i := 0) (j := 0) (by decide)))

private theorem sameVertex : i ≫ b = j ≫ c := by
  apply Over.OverMorphism.ext
  apply hom_ext
  change stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
    stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3)
  exact CosimplicialObject.δ_comp_δ stdSimplex (i := 0) (j := 1) (by decide)

private abbrev D := pushout i j
private abbrev k : B ⟶ D := pushout.inl i j
private abbrev l : C ⟶ D := pushout.inr i j
private abbrev T := sharp.obj I

private def family {W : MarkedSSetOver I} (f : W ⟶ Z) : T ⟶ markedMapOver W Z :=
  (markedMapOverEquiv W Z T).symm ⟨fst _ _ ≫ f.left, by rw [Category.assoc, Over.w f]⟩

private theorem family_comp {W W' : MarkedSSetOver I} (g : W ⟶ W') (f : W' ⟶ Z) :
    family (g ≫ f) = family f ≫ markedMapOverPrecomp g Z := by
  apply (markedMapOverEquiv W Z T).injective
  apply Subtype.ext
  rw [markedMapOverEquiv_comp_precomp]
  simp only [family, Equiv.apply_symm_apply, Over.comp_left, whiskerRight_fst_assoc]

-- The two edges 01 and 12 in the target glue along vertex 1, with exact restrictions.
example : ∃! f : T ⟶ markedMapOver D Z,
    f ≫ markedMapOverPrecomp k Z = family b ∧
    f ≫ markedMapOverPrecomp l Z = family c := by
  have pb := isPullback_markedMapOverPrecomp_of_isPushout (IsPushout.of_hasPushout i j) Z
  have h : family b ≫ markedMapOverPrecomp i Z = family c ≫ markedMapOverPrecomp j Z := by
    rw [← family_comp, ← family_comp, sameVertex]
  refine ⟨pb.lift (family b) (family c) h, ⟨pb.lift_fst _ _ _, pb.lift_snd _ _ _⟩, ?_⟩
  intro f hf
  apply pb.hom_ext
  · rw [hf.1, pb.lift_fst]
  · rw [hf.2, pb.lift_snd]

private def sharpFamily {W : MarkedSSetOver I} (f : W ⟶ Z) : I ⟶ sharpMapOver W Z :=
  sharpHomEquivMarkedCore I (markedMapOver W Z) (family f)

private theorem sharpFamily_comp {W W' : MarkedSSetOver I} (g : W ⟶ W') (f : W' ⟶ Z) :
    sharpFamily (g ≫ f) = sharpFamily f ≫ sharpMapOverPrecomp g Z := by
  apply (cancel_mono (sharpMapOver W Z).ι).1
  rw [Category.assoc, sharpMapOverPrecomp_ι, ← Category.assoc]
  exact congrArg MarkedSSet.Hom.hom (family_comp g f)

-- The same two edge families glue in the sharp mapping spaces, with the
-- prescribed restrictions in the actual sharp maps.
example : ∃! f : I ⟶ sharpMapOver D Z,
    f ≫ sharpMapOverPrecomp k Z = sharpFamily b ∧
    f ≫ sharpMapOverPrecomp l Z = sharpFamily c := by
  have pb := isPullback_sharpMapOverPrecomp_of_isPushout (IsPushout.of_hasPushout i j) Z
  have h : sharpFamily b ≫ sharpMapOverPrecomp i Z = sharpFamily c ≫ sharpMapOverPrecomp j Z := by
    rw [← sharpFamily_comp, ← sharpFamily_comp, sameVertex]
  refine ⟨pb.lift (sharpFamily b) (sharpFamily c) h, ⟨pb.lift_fst _ _ _, pb.lift_snd _ _ _⟩, ?_⟩
  intro f hf
  apply pb.hom_ext
  · rw [hf.1, pb.lift_fst]
  · rw [hf.2, pb.lift_snd]

end

end HigherToposTheory.MarkedSSet
