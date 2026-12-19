module

public import HigherToposTheory.Chapter3.CartesianFibrantNaturalMarking
import HigherToposTheory.Chapter3.MarkedMappingCoreCriterion
import HigherToposTheory.Chapter3.SharpRightAnodyne
import HigherToposTheory.Chapter2.RightFibrationPointwiseEquivalences

/-!
# Cartesian fibrant objects

[HTT Proposition 3.1.4.1, printed pp. 160–161](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=178).
For a cofibration that is a Cartesian equivalence, restriction into a
naturally marked Cartesian fibration is a right fibration and a homotopy
equivalence on sharp mapping spaces. Lifting a vertex gives a strict
extension in the marked slice.
-/

public section

open CategoryTheory Limits MonoidalCategory MorphismProperty SSet
open CartesianMonoidalCategory (fst rightUnitor_hom rightUnitor_inv_fst_assoc)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightFibrations)

universe u

namespace HigherToposTheory.MarkedSSet

variable {S : SSet.{u}}

/-- A map from the point to the sharp mapping space is a map of marked objects
over the base. The tensor unit removes the point parameter of the family. -/
private noncomputable def sharpMapOverPointEquiv (X Z : MarkedSSetOver S) :
    ((𝟙_ SSet.{u}) ⟶ (sharpMapOver X Z : SSet.{u})) ≃ (X ⟶ Z) :=
  (sharpHomEquivMarkedCore _ _).symm.trans ((markedMapOverEquiv X Z (𝟙_ MarkedSSet.{u})).trans
    { toFun a := Over.homMk ((ρ_ X.left).inv ≫ a.val) (by
        rw [Category.assoc, a.property, rightUnitor_inv_fst_assoc])
      invFun a := ⟨fst _ _ ≫ a.left, by rw [Category.assoc, Over.w a]⟩
      left_inv a := Subtype.ext (by
        change fst _ _ ≫ (ρ_ X.left).inv ≫ a.val = a.val
        simpa only [rightUnitor_hom] using (ρ_ X.left).hom_inv_id_assoc a.val)
      right_inv a := Over.OverMorphism.ext (by
        change (ρ_ X.left).inv ≫ fst _ _ ≫ a.left = a.left
        rw [rightUnitor_inv_fst_assoc]) })

private theorem sharpMapOverPointEquiv_precomp {A B : MarkedSSetOver S} (i : A ⟶ B)
    (Z : MarkedSSetOver S) (b : (𝟙_ SSet.{u}) ⟶ (sharpMapOver B Z : SSet.{u})) :
    sharpMapOverPointEquiv A Z (b ≫ sharpMapOverPrecomp i Z) =
      i ≫ sharpMapOverPointEquiv B Z b := by
  let B' := (sharpHomEquivMarkedCore (𝟙_ SSet.{u}) (markedMapOver B Z)).symm b
  have h : (sharpHomEquivMarkedCore (𝟙_ SSet.{u}) (markedMapOver A Z)).symm
      (b ≫ sharpMapOverPrecomp i Z) = B' ≫ markedMapOverPrecomp i Z := by
    apply hom_ext
    change (b ≫ sharpMapOverPrecomp i Z) ≫ (sharpMapOver A Z).ι =
      (b ≫ (sharpMapOver B Z).ι) ≫ flatMapOverPrecomp i Z
    rw [Category.assoc, sharpMapOverPrecomp_ι, Category.assoc]
  apply Over.OverMorphism.ext
  change (ρ_ A.left).inv ≫ (markedMapOverEquiv A Z _
      ((sharpHomEquivMarkedCore _ _).symm (b ≫ sharpMapOverPrecomp i Z))).val =
    i.left ≫ (ρ_ B.left).inv ≫ (markedMapOverEquiv B Z _ B').val
  rw [h, markedMapOverEquiv_comp_precomp, rightUnitor_inv_naturality_assoc]
  rfl

/-- A Cartesian fibration with its natural marking has the extension property
against every cofibration that is a Cartesian equivalence. -/
theorem isCartesianFibrant_natural {Z : SSet.{u}} (p : Z ⟶ S) (hp : IsCartesianFibration p) :
    IsCartesianFibrant (MarkedSSetOver.mk (natural p hp) p) := by
  intro A B i hi he a
  let E := MarkedSSetOver.mk (natural p hp) p
  have hE : markedAnodyne.rlp E.hom := rlp_markedAnodyne_naturalHom hp
  let q := sharpMapOverPrecomp i E
  have hq : q = markedCoreMap (markedMapOverPrecomp i E) := by
    apply (cancel_mono (sharpMapOver A E).ι).1
    exact (sharpMapOverPrecomp_ι i E).trans (markedCoreMap_ι _).symm
  have hRight : rightFibrations q := hq.symm ▸
    rightFibrations_markedCoreMap (rlp_markedAnodyne_markedMapOverPrecomp i hi hE)
  have hEquiv : HasSimplicialHomotopyInverse q :=
    (isCartesianEquivalence_iff_sharpMapOverPrecomp i).1 he p hp
  let _ : (sharpMapOver A E : SSet.{u}).KanComplex :=
    (isGreatest_kanSubcomplex_sharpMapOver A hE).1
  have hLifts := rlp_monomorphisms_of_rightFibrations_of_hasSimplicialHomotopyInverse q hRight hEquiv
  let v := (sharpMapOverPointEquiv A E).symm a
  let j := initial.to (𝟙_ SSet.{u})
  have sq : CommSq (initial.to (sharpMapOver B E : SSet.{u})) j q v :=
    ⟨initialIsInitial.hom_ext _ _⟩
  obtain ⟨b⟩ := (hLifts j (monomorphisms.infer_property _)).sq_hasLift sq |>.exists_lift
  refine ⟨sharpMapOverPointEquiv B E b.l, ?_⟩
  rw [← sharpMapOverPointEquiv_precomp, b.fac_right]
  exact (sharpMapOverPointEquiv A E).apply_symm_apply a

/-- The extension property is invariant under isomorphism over the base. -/
theorem IsCartesianFibrant.of_iso {X Y : MarkedSSetOver S} (hY : IsCartesianFibrant Y)
    (e : X ≅ Y) : IsCartesianFibrant X := by
  intro A B i hi he a
  obtain ⟨b, hb⟩ := hY i hi he (a ≫ e.hom)
  exact ⟨b ≫ e.inv, by rw [← Category.assoc, hb, Category.assoc, e.hom_inv_id, Category.comp_id]⟩

/-- HTT Proposition 3.1.4.1. The fibrant objects of the marked slice are
precisely the naturally marked Cartesian fibrations up to isomorphism in
that slice. -/
theorem isCartesianFibrant_iff_exists_iso_natural (X : MarkedSSetOver S) :
    IsCartesianFibrant X ↔ ∃ (Y : SSet.{u}) (p : Y ⟶ S) (hp : IsCartesianFibration p),
      Nonempty (X ≅ MarkedSSetOver.mk (natural p hp) p) := by
  constructor
  · intro h
    obtain ⟨hp, hMark⟩ := h.exists_eq_natural
    refine ⟨X.left.obj, X.hom.hom, hp, ⟨Over.isoMk (eqToIso hMark) ?_⟩⟩
    apply hom_ext
    have hUnderlying : (eqToHom hMark).hom = 𝟙 X.left.obj := by
      change forget.map (eqToHom hMark) = _
      rw [eqToHom_map]
      rfl
    change (eqToHom hMark).hom ≫ X.hom.hom = X.hom.hom
    exact (congrArg (· ≫ X.hom.hom) hUnderlying).trans (Category.id_comp _)
  · rintro ⟨Y, p, hp, ⟨e⟩⟩
    exact (isCartesianFibrant_natural p hp).of_iso e

end HigherToposTheory.MarkedSSet
