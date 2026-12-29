module

public import HigherToposTheory.Chapter3.MarkedOppositeFamily
public import HigherToposTheory.Chapter3.MarkedStrongHomotopy

/-!
# Opposite of a flat marked mapping object

The flat mapping object over an opposite base is the opposite of the original
flat mapping object. This comparison is used in
[HTT Remark 3.1.4.6, printed pp. 162–163](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=180).
-/

public section

open CategoryTheory MonoidalCategory
open CartesianMonoidalCategory

universe u

namespace HigherToposTheory.MarkedSSet

variable {S : SSet.{u}}

/-- Taking marked opposites acts on the slice over the sharp base. -/
@[expose] def oppositeOver (S : SSet.{u}) : MarkedSSetOver S ⥤ MarkedSSetOver S.op where
  obj X := Over.mk (oppositeFunctor.map X.hom ≫ (sharpOppositeIso S).hom)
  map {X Y} f := Over.homMk (oppositeFunctor.map f.left) (by
    change oppositeFunctor.map f.left ≫ oppositeFunctor.map Y.hom ≫ (sharpOppositeIso S).hom =
      oppositeFunctor.map X.hom ≫ (sharpOppositeIso S).hom
    rw [← Functor.map_comp_assoc, Over.w])
  map_id X := Over.OverMorphism.ext (oppositeFunctor.map_id X.left)
  map_comp f g := Over.OverMorphism.ext (oppositeFunctor.map_comp f.left g.left)

private noncomputable def oppositeParameterIso (K : SSet.{u}) :
    oppositeFunctor.obj (flat.obj K.op) ≅ flat.obj K :=
  flatOppositeIso K.op ≪≫ flat.mapIso (SSet.opFunctorCompOpFunctorIso.app K)

private theorem oppositeParameterIso_naturality {L K : SSet.{u}} (a : L ⟶ K) :
    oppositeFunctor.map (flat.map (SSet.opFunctor.map a)) ≫ (oppositeParameterIso K).hom =
      (oppositeParameterIso L).hom ≫ flat.map a := by
  apply MarkedSSet.hom_ext
  change SSet.opFunctor.map (SSet.opFunctor.map a) ≫
      (𝟙 K.op.op ≫ SSet.opFunctorCompOpFunctorIso.hom.app K) =
    (𝟙 L.op.op ≫ SSet.opFunctorCompOpFunctorIso.hom.app L) ≫ a
  simpa only [Category.id_comp, Functor.comp_map, Functor.id_map] using
    SSet.opFunctorCompOpFunctorIso.hom.naturality a

private noncomputable def oppositeFamilyProductIso (K : SSet.{u}) (X : MarkedSSet.{u}) :
    oppositeFunctor.obj (flat.obj K.op ⊗ X) ≅ flat.obj K ⊗ oppositeFunctor.obj X :=
  letI : oppositeFunctor.{u}.IsEquivalence := oppositeEquivalence.isEquivalence_functor
  prodComparisonIso oppositeFunctor (flat.obj K.op) X ≪≫ tensorIso (oppositeParameterIso K) (Iso.refl _)

@[reassoc]
private theorem oppositeFamilyProductIso_hom_snd (K : SSet.{u}) (X : MarkedSSet.{u}) :
    (oppositeFamilyProductIso K X).hom ≫ snd _ _ =
      oppositeFunctor.map (snd (flat.obj K.op) X) := by
  rw [oppositeFamilyProductIso, Iso.trans_hom, Category.assoc, tensorIso_hom, tensorHom_snd,
    Iso.refl_hom, Category.comp_id, prodComparisonIso_hom, prodComparison_snd]

private theorem oppositeFamilyProductIso_naturality {L K : SSet.{u}} (a : L ⟶ K)
    {X Y : MarkedSSet.{u}} (f : X ⟶ Y) :
    oppositeFunctor.map (flat.map (SSet.opFunctor.map a) ⊗ₘ f) ≫ (oppositeFamilyProductIso K Y).hom =
      (oppositeFamilyProductIso L X).hom ≫ (flat.map a ⊗ₘ oppositeFunctor.map f) := by
  simp only [oppositeFamilyProductIso, Iso.trans_hom, tensorIso_hom, Iso.refl_hom, Category.assoc,
    prodComparisonIso_hom, prodComparison_natural_assoc, tensorHom_comp_tensorHom,
    Category.comp_id, Category.id_comp]
  erw [oppositeParameterIso_naturality a]

private noncomputable def oppositeFamilyEquiv (K : SSet.{u}) (X Y : MarkedSSetOver S) :
    {φ : flat.obj K.op ⊗ X.left ⟶ Y.left // φ ≫ Y.hom = snd _ _ ≫ X.hom} ≃
    {ψ : flat.obj K ⊗ ((oppositeOver S).obj X).left ⟶ ((oppositeOver S).obj Y).left //
      ψ ≫ ((oppositeOver S).obj Y).hom = snd _ _ ≫ ((oppositeOver S).obj X).hom} := by
  let E := oppositeEquivalence.fullyFaithfulFunctor.homEquiv.trans
    ((oppositeFamilyProductIso K X.left).homCongr (Iso.refl (oppositeFunctor.obj Y.left)))
  refine E.subtypeEquiv fun φ ↦ ?_
  change φ ≫ Y.hom = snd _ _ ≫ X.hom ↔
    ((oppositeFamilyProductIso K X.left).inv ≫ oppositeFunctor.map φ ≫ 𝟙 _) ≫
        (oppositeFunctor.map Y.hom ≫ (sharpOppositeIso S).hom) =
      snd _ _ ≫ oppositeFunctor.map X.hom ≫ (sharpOppositeIso S).hom
  rw [← cancel_epi (oppositeFamilyProductIso K X.left).hom]
  simp only [Category.assoc, Category.id_comp, Iso.hom_inv_id_assoc,
    oppositeFamilyProductIso_hom_snd_assoc, ← Functor.map_comp_assoc, cancel_mono]
  exact ⟨congrArg oppositeFunctor.map, oppositeEquivalence.fullyFaithfulFunctor.map_injective⟩

private noncomputable def oppositeFlatMapHomEquiv (K : SSet.{u}) (X Y : MarkedSSetOver S) :
    (K ⟶ (flatMapOver X Y : SSet.{u}).op) ≃
    (K ⟶ (flatMapOver ((oppositeOver S).obj X) ((oppositeOver S).obj Y) : SSet.{u})) :=
  (SSet.opEquivalence.toAdjunction.homEquiv K _).symm.trans
    ((flatMapOverEquiv K.op X Y).trans
      ((oppositeFamilyEquiv K X Y).trans
        (flatMapOverEquiv K ((oppositeOver S).obj X) ((oppositeOver S).obj Y)).symm))

private theorem oppositeFlatMapHomEquiv_transpose (K : SSet.{u}) (X Y : MarkedSSetOver S)
    (h : K ⟶ (flatMapOver X Y : SSet.{u}).op) :
    (flatMapOverEquiv K ((oppositeOver S).obj X) ((oppositeOver S).obj Y)
        (oppositeFlatMapHomEquiv K X Y h)).1 =
      (oppositeFamilyProductIso K X.left).inv ≫ oppositeFunctor.map
        (flatMapOverEquiv K.op X Y ((SSet.opEquivalence.toAdjunction.homEquiv K _).symm h)).1 := by
  let targetEquiv := flatMapOverEquiv K ((oppositeOver S).obj X) ((oppositeOver S).obj Y)
  let family := (flatMapOverEquiv K.op X Y)
    ((SSet.opEquivalence.toAdjunction.homEquiv K _).symm h)
  change (targetEquiv (targetEquiv.symm (oppositeFamilyEquiv K X Y family))).1 = _
  rw [Equiv.apply_symm_apply]
  change (oppositeFamilyProductIso K X.left).inv ≫ oppositeFunctor.map family.1 ≫
      𝟙 (oppositeFunctor.obj Y.left) = (oppositeFamilyProductIso K X.left).inv ≫ oppositeFunctor.map family.1
  rw [Category.comp_id]

private theorem oppositeFamilyProductIso_inv_naturality {L K : SSet.{u}} (a : L ⟶ K)
    {X Y : MarkedSSet.{u}} (f : X ⟶ Y) :
    (oppositeFamilyProductIso L X).inv ≫ oppositeFunctor.map (flat.map (SSet.opFunctor.map a) ⊗ₘ f) =
      (flat.map a ⊗ₘ oppositeFunctor.map f) ≫ (oppositeFamilyProductIso K Y).inv := by
  apply (cancel_mono (oppositeFamilyProductIso K Y).hom).1
  rw [Category.assoc, oppositeFamilyProductIso_naturality, Iso.inv_hom_id_assoc,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem oppositeFlatMapHomEquiv_naturality {L K : SSet.{u}} (a : L ⟶ K)
    (X Y : MarkedSSetOver S) (h : K ⟶ (flatMapOver X Y : SSet.{u}).op) :
    oppositeFlatMapHomEquiv L X Y (a ≫ h) = a ≫ oppositeFlatMapHomEquiv K X Y h := by
  apply (flatMapOverEquiv L ((oppositeOver S).obj X) ((oppositeOver S).obj Y)).injective
  apply Subtype.ext
  rw [oppositeFlatMapHomEquiv_transpose, flatMapOverEquiv_comp_parameter,
    oppositeFlatMapHomEquiv_transpose]
  have hAdj := SSet.opEquivalence.toAdjunction.homEquiv_naturality_left_symm a h
  erw [hAdj, flatMapOverEquiv_comp_parameter, Functor.map_comp, ← Category.assoc]
  have hInv := oppositeFamilyProductIso_inv_naturality a (𝟙 X.left)
  simp only [tensorHom_id] at hInv
  erw [hInv]
  rfl

/-- Taking opposites commutes with the flat mapping objects of marked slice objects. -/
noncomputable def flatMapOverOppositeIso (X Y : MarkedSSetOver S) :
    (flatMapOver X Y : SSet.{u}).op ≅
    (flatMapOver ((oppositeOver S).obj X) ((oppositeOver S).obj Y) : SSet.{u}) := by
  refine ⟨oppositeFlatMapHomEquiv _ X Y (𝟙 _), (oppositeFlatMapHomEquiv _ X Y).symm (𝟙 _), ?_, ?_⟩
  · apply (oppositeFlatMapHomEquiv _ X Y).injective
    rw [oppositeFlatMapHomEquiv_naturality, Equiv.apply_symm_apply, Category.comp_id]
  · have h := oppositeFlatMapHomEquiv_naturality
      ((oppositeFlatMapHomEquiv _ X Y).symm (𝟙 _)) X Y (𝟙 _)
    simpa only [Category.comp_id, Equiv.apply_symm_apply] using h.symm

private theorem oppositeFlatMapHomEquiv_eq_comp (K : SSet.{u}) (X Y : MarkedSSetOver S)
    (h : K ⟶ (flatMapOver X Y : SSet.{u}).op) :
    oppositeFlatMapHomEquiv K X Y h = h ≫ (flatMapOverOppositeIso X Y).hom := by
  change _ = h ≫ oppositeFlatMapHomEquiv _ X Y (𝟙 _)
  simpa only [Category.comp_id] using oppositeFlatMapHomEquiv_naturality h X Y (𝟙 _)

private theorem oppositeFlatMapHomEquiv_precomp {K : SSet.{u}} {X X' : MarkedSSetOver S}
    (f : X ⟶ X') (Y : MarkedSSetOver S) (h : K ⟶ (flatMapOver X' Y : SSet.{u}).op) :
    oppositeFlatMapHomEquiv K X Y (h ≫ SSet.opFunctor.map (flatMapOverPrecomp f Y)) =
      oppositeFlatMapHomEquiv K X' Y h ≫
        flatMapOverPrecomp ((oppositeOver S).map f) ((oppositeOver S).obj Y) := by
  apply (flatMapOverEquiv K ((oppositeOver S).obj X) ((oppositeOver S).obj Y)).injective
  apply Subtype.ext
  rw [oppositeFlatMapHomEquiv_transpose, flatMapOverEquiv_comp_precomp,
    oppositeFlatMapHomEquiv_transpose]
  have hAdj := SSet.opEquivalence.toAdjunction.homEquiv_naturality_right_symm h (flatMapOverPrecomp f Y)
  erw [hAdj, flatMapOverEquiv_comp_precomp, Functor.map_comp, ← Category.assoc]
  have hInv := oppositeFamilyProductIso_inv_naturality (𝟙 K) f.left
  erw [hInv, Category.assoc]

/-- The opposite comparison respects actual precomposition by a marked slice map. -/
theorem flatMapOverOppositeIso_precomp {X X' : MarkedSSetOver S} (f : X ⟶ X') (Y : MarkedSSetOver S) :
    SSet.opFunctor.map (flatMapOverPrecomp f Y) ≫ (flatMapOverOppositeIso X Y).hom =
      (flatMapOverOppositeIso X' Y).hom ≫
        flatMapOverPrecomp ((oppositeOver S).map f) ((oppositeOver S).obj Y) := by
  have h := oppositeFlatMapHomEquiv_precomp f Y (𝟙 _)
  rw [Category.id_comp, oppositeFlatMapHomEquiv_eq_comp] at h
  exact h

end HigherToposTheory.MarkedSSet
