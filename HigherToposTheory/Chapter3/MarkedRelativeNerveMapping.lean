module

import all HigherToposTheory.Chapter3.MarkedRelativeNerveTensor
import HigherToposTheory.Chapter3.MarkedOppositeMappingSpaces
import Mathlib.CategoryTheory.Adjunction.Evaluation

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeNerve

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {C : Type u} [SmallCategory C]

local notation "L" => markedLeftAdjointFunctor (C := C)
local notation "R" => markedRelativeNerveFunctor (C := C)

def markedValueAdjunction (c : C) :
    (L) ⋙ (evaluation C MarkedSSet.{u}).obj c ⊣
      evaluationRightAdjoint MarkedSSet.{u} c ⋙ (R) :=
  markedAdjunction.comp (evaluationAdjunctionLeft MarkedSSet.{u} c)

private abbrev cofreeRelativeNerve (c : C) (Z : MarkedSSet.{u}) : MarkedSSetOver (nerve C) :=
  (evaluationRightAdjoint MarkedSSet.{u} c ⋙ (R)).obj Z

private def sliceFamilyEquiv {S : SSet.{u}} (K : SSet.{u}) (X Y : MarkedSSetOver S) :
    (K ⟶ (flatMapOver X Y : SSet.{u})) ≃ (tensorOver (flat.obj K) X ⟶ Y) :=
  (flatMapOverEquiv K X Y).trans
    { toFun := fun a ↦ Over.homMk a.1 a.2
      invFun := fun a ↦ ⟨a.left, Over.w a⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ Over.OverMorphism.ext rfl }

private def pointFamilyEquiv (K : SSet.{u}) (X Z : MarkedSSet.{u}) :
    (K ⟶ (flatMapOver (overPointFunctor.obj X) (overPointFunctor.obj Z) : SSet.{u})) ≃
      (flat.obj K ⊗ X ⟶ Z) :=
  (flatMapOverEquiv K (overPointFunctor.obj X) (overPointFunctor.obj Z)).trans
    { toFun := Subtype.val
      invFun := fun a ↦ ⟨a, isTerminalSharpPoint.hom_ext _ _⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private theorem flatMapOverEquiv_comp_both {S : SSet.{u}} {K K' : SSet.{u}}
    (a : K ⟶ K') {X X' : MarkedSSetOver S} (f : X ⟶ X') (Y : MarkedSSetOver S)
    (h : K' ⟶ (flatMapOver X' Y : SSet.{u})) :
    (flatMapOverEquiv K X Y ((a ≫ h) ≫ flatMapOverPrecomp f Y)).1 =
      (flat.map a ⊗ₘ f.left) ≫ (flatMapOverEquiv K' X' Y h).1 := by
  rw [flatMapOverEquiv_comp_precomp, flatMapOverEquiv_comp_parameter, ← Category.assoc, tensorHom_def']

private theorem sliceFamilyEquiv_comp {S : SSet.{u}} {K K' : SSet.{u}} (a : K ⟶ K')
    {X X' : MarkedSSetOver S} (f : X ⟶ X') (Y : MarkedSSetOver S)
    (h : K' ⟶ (flatMapOver X' Y : SSet.{u})) :
    sliceFamilyEquiv K X Y ((a ≫ h) ≫ flatMapOverPrecomp f Y) =
      tensorOverMap (flat.map a) f ≫ sliceFamilyEquiv K' X' Y h :=
  Over.OverMorphism.ext (flatMapOverEquiv_comp_both a f Y h)

private theorem pointFamilyEquiv_comp {K K' : SSet.{u}} (a : K ⟶ K')
    {X X' : MarkedSSet.{u}} (f : X ⟶ X') (Z : MarkedSSet.{u})
    (h : K' ⟶ (flatMapOver (overPointFunctor.obj X') (overPointFunctor.obj Z) : SSet.{u})) :
    pointFamilyEquiv K X Z ((a ≫ h) ≫ flatMapOverPrecomp (overPointFunctor.map f) _) =
      (flat.map a ⊗ₘ f) ≫ pointFamilyEquiv K' X' Z h :=
  flatMapOverEquiv_comp_both a (overPointFunctor.map f) _ h

private def markedValueMappingHomEquiv (K : SSet.{u}) (X : MarkedSSetOver (nerve C))
    (c : C) (Z : MarkedSSet.{u}) :
    (K ⟶ (flatMapOver X (cofreeRelativeNerve c Z) : SSet.{u})) ≃
      (K ⟶ (flatMapOver (overPointFunctor.obj ((L).obj X |>.obj c))
        (overPointFunctor.obj Z) : SSet.{u})) :=
  (sliceFamilyEquiv K X (cofreeRelativeNerve c Z)).trans
    (((markedValueAdjunction c).homEquiv (tensorOver (flat.obj K) X) Z).symm.trans
      (((markedLeftAdjointTensorIso (flat.obj K) X c).homCongr (Iso.refl Z)).trans
        (pointFamilyEquiv K ((L).obj X |>.obj c) Z).symm))

private theorem markedValueMappingHomEquiv_transpose (K : SSet.{u})
    (X : MarkedSSetOver (nerve C)) (c : C) (Z : MarkedSSet.{u})
    (h : K ⟶ (flatMapOver X (cofreeRelativeNerve c Z) : SSet.{u})) :
    pointFamilyEquiv K ((L).obj X |>.obj c) Z (markedValueMappingHomEquiv K X c Z h) =
      (markedLeftAdjointTensorIso (flat.obj K) X c).inv ≫
        ((markedValueAdjunction c).homEquiv _ _).symm (sliceFamilyEquiv K X _ h) := by
  unfold markedValueMappingHomEquiv
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
  let f := ((markedValueAdjunction c).homEquiv _ _).symm
    (sliceFamilyEquiv K X (cofreeRelativeNerve c Z) h)
  change (markedLeftAdjointTensorIso (flat.obj K) X c).inv ≫ f ≫ 𝟙 Z =
    (markedLeftAdjointTensorIso (flat.obj K) X c).inv ≫ f
  rw [Category.comp_id]

private theorem markedValueMappingHomEquiv_comp {K K' : SSet.{u}} (a : K ⟶ K')
    {X X' : MarkedSSetOver (nerve C)} (f : X ⟶ X') (c : C) (Z : MarkedSSet.{u})
    (h : K' ⟶ (flatMapOver X' (cofreeRelativeNerve c Z) : SSet.{u})) :
    markedValueMappingHomEquiv K X c Z ((a ≫ h) ≫ flatMapOverPrecomp f _) =
      (a ≫ markedValueMappingHomEquiv K' X' c Z h) ≫
        flatMapOverPrecomp (overPointFunctor.map ((L).map f |>.app c)) _ := by
  apply (pointFamilyEquiv K ((L).obj X |>.obj c) Z).injective
  rw [markedValueMappingHomEquiv_transpose, pointFamilyEquiv_comp,
    markedValueMappingHomEquiv_transpose, sliceFamilyEquiv_comp]
  rw [(markedValueAdjunction c).homEquiv_naturality_left_symm, ← Category.assoc, ← Category.assoc]
  congr 1
  change (markedLeftAdjointTensorIso (flat.obj K) X c).inv ≫ ((L).map (tensorOverMap _ f)).app c =
    (flat.map a ⊗ₘ ((L).map f).app c) ≫ (markedLeftAdjointTensorIso (flat.obj K') X' c).inv
  apply (cancel_mono (markedLeftAdjointTensorIso (flat.obj K') X' c).hom).1
  rw [Category.assoc, markedLeftAdjointTensorIso_naturality, Iso.inv_hom_id_assoc,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem flatMapOverPrecomp_id {S : SSet.{u}} (X Y : MarkedSSetOver S) :
    flatMapOverPrecomp (𝟙 X) Y = 𝟙 (flatMapOver X Y : SSet.{u}) := by
  apply (flatMapOverEquiv _ X Y).injective
  apply Subtype.ext
  have h := flatMapOverEquiv_comp_precomp (𝟙 X) Y (𝟙 (flatMapOver X Y : SSet.{u}))
  rw [Category.id_comp] at h
  exact h.trans (by rw [Over.id_left, whiskerLeft_id, Category.id_comp])

private theorem markedValueMappingHomEquiv_parameter {K K' : SSet.{u}} (a : K ⟶ K')
    (X : MarkedSSetOver (nerve C)) (c : C) (Z : MarkedSSet.{u})
    (h : K' ⟶ (flatMapOver X (cofreeRelativeNerve c Z) : SSet.{u})) :
    markedValueMappingHomEquiv K X c Z (a ≫ h) =
      a ≫ markedValueMappingHomEquiv K' X c Z h := by
  have hn := markedValueMappingHomEquiv_comp a (𝟙 X) c Z h
  have hi : (L).map (𝟙 X) = 𝟙 ((L).obj X) := (L).map_id X
  rw [hi, NatTrans.id_app, overPointFunctor.map_id, flatMapOverPrecomp_id, flatMapOverPrecomp_id,
    Category.comp_id, Category.comp_id] at hn
  exact hn

/-- The cofree relative nerve represents the flat mapping object of the
original marked left-adjoint value. -/
def markedValueMappingIso (X : MarkedSSetOver (nerve C)) (c : C) (Z : MarkedSSet.{u}) :
    (flatMapOver X (cofreeRelativeNerve c Z) : SSet.{u}) ≅
      (flatMapOver (overPointFunctor.obj ((L).obj X |>.obj c)) (overPointFunctor.obj Z) : SSet.{u}) := by
  refine ⟨markedValueMappingHomEquiv _ X c Z (𝟙 _),
    (markedValueMappingHomEquiv _ X c Z).symm (𝟙 _), ?_, ?_⟩
  · apply (markedValueMappingHomEquiv _ X c Z).injective
    rw [markedValueMappingHomEquiv_parameter, Equiv.apply_symm_apply, Category.comp_id]
  · have h := markedValueMappingHomEquiv_parameter
      ((markedValueMappingHomEquiv _ X c Z).symm (𝟙 _)) X c Z (𝟙 _)
    simpa only [Category.comp_id, Equiv.apply_symm_apply] using h.symm

private theorem markedValueMappingHomEquiv_eq_comp (K : SSet.{u})
    (X : MarkedSSetOver (nerve C)) (c : C) (Z : MarkedSSet.{u})
    (h : K ⟶ (flatMapOver X (cofreeRelativeNerve c Z) : SSet.{u})) :
    markedValueMappingHomEquiv K X c Z h = h ≫ (markedValueMappingIso X c Z).hom := by
  change _ = h ≫ markedValueMappingHomEquiv _ X c Z (𝟙 _)
  simpa only [Category.comp_id] using markedValueMappingHomEquiv_parameter h X c Z (𝟙 _)

theorem markedValueMappingIso_precomp {X X' : MarkedSSetOver (nerve C)}
    (f : X ⟶ X') (c : C) (Z : MarkedSSet.{u}) :
    flatMapOverPrecomp f (cofreeRelativeNerve c Z) ≫ (markedValueMappingIso X c Z).hom =
      (markedValueMappingIso X' c Z).hom ≫
        flatMapOverPrecomp (overPointFunctor.map ((L).map f |>.app c)) _ := by
  have h := markedValueMappingHomEquiv_comp (𝟙 _) f c Z (𝟙 _)
  simp only [Category.id_comp] at h
  rw [markedValueMappingHomEquiv_eq_comp] at h
  exact h

end

end HigherToposTheory.RelativeNerve
