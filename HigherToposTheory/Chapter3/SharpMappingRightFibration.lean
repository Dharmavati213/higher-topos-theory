module

public import HigherToposTheory.Chapter3.MarkedMappingSpaces
public import LeanFormalizations.Quasicategories.TriangleSectionFamilies

/-!
# Maximally marked tests of a Cartesian fibration

In HTT Proposition 3.1.5.6, the sharp mapping space out of a maximally marked diagram
is the ordinary section space of the right subfibration of Corollary 2.4.2.5.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed SSet
open CartesianMonoidalCategory (fst)
open LeanFormalizations.Quasicategories (sectionSpace sectionSpaceHomEquiv sectionSpaceRestriction
  sectionSpaceHomEquiv_comp_parameter sectionSpaceHomEquiv_comp_restriction)
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSSet

variable {B X S : SSet.{u}} (g : B ⟶ S) {p : X ⟶ S} (hp : IsCartesianFibration p)

local notation "cartesianIncl[" p "]" => SSet.Subcomplex.ι (cartesianEdgeSubcomplex p)
local notation "sharpOver[" g "]" => MarkedSSetOver.mk (sharp.obj _) g
local notation "naturalOver[" p ", " hp "]" => MarkedSSetOver.mk (natural p hp) p
local notation "sharpSections[" g ", " p ", " hp "]" =>
  (sharpMapOver sharpOver[g] naturalOver[p, hp] : SSet)
local notation "rightSections[" g ", " p "]" => sectionSpace (cartesianIncl[p] ≫ p) g

private noncomputable def markedFamilyEquiv (K : SSet.{u}) :
    (K ⟶ sharpSections[g, p, hp]) ≃
      {φ : sharp.obj B ⊗ sharp.obj K ⟶ natural p hp //
        φ ≫ naturalOver[p, hp].hom = fst _ _ ≫ sharpOver[g].hom} :=
  (sharpHomEquivMarkedCore K _).symm.trans (markedMapOverEquiv sharpOver[g] naturalOver[p, hp] _)

private theorem markedFamilyEquiv_comp {K L : SSet.{u}} (k : L ⟶ K)
    (h : K ⟶ sharpSections[g, p, hp]) :
    (markedFamilyEquiv g hp L (k ≫ h)).val =
      (sharp.obj B ◁ sharp.map k) ≫ (markedFamilyEquiv g hp K h).val := by
  change
    (markedMapOverEquiv sharpOver[g] naturalOver[p, hp] _
      ((sharpHomEquivMarkedCore L _).symm (k ≫ h))).val = _
  have hk : (sharpHomEquivMarkedCore L _).symm (k ≫ h) =
      sharp.map k ≫ (sharpHomEquivMarkedCore K _).symm h :=
    hom_ext (Category.assoc _ _ _)
  rw [hk, markedMapOverEquiv_comp]
  rfl

private theorem range_le_cartesianEdgeSubcomplex_of_marked_family {K : SSet.{u}}
    (φ : sharp.obj B ⊗ sharp.obj K ⟶ natural p hp) :
    Subcomplex.range φ.hom ≤ cartesianEdgeSubcomplex p := by
  let f : B ⊗ K ⟶ X := φ.hom
  change Subcomplex.range f ≤ cartesianEdgeSubcomplex p
  rintro n _ ⟨k, rfl⟩ θ
  rw [← SSet.yonedaEquiv_symm_comp, ← Category.assoc]
  let e : (Δ[1] : SSet.{u}) ⟶ (sharp.obj B ⊗ sharp.obj K).obj := θ ≫ SSet.yonedaEquiv.symm k
  exact φ.map_mem ((mem_tensorObj_marked_iff (sharp.obj B) (sharp.obj K) e).2 ⟨trivial, trivial⟩)

private noncomputable def factorFamilyEquiv (K : SSet.{u}) :
    {φ : sharp.obj B ⊗ sharp.obj K ⟶ natural p hp //
      φ ≫ naturalOver[p, hp].hom = fst _ _ ≫ sharpOver[g].hom} ≃
    {h : B ⊗ K ⟶ cartesianEdgeSubcomplex p // h ≫ (cartesianIncl[p] ≫ p) = fst B K ≫ g} where
  toFun φ := by
    let f : B ⊗ K ⟶ X := φ.val.hom
    let h := Subcomplex.lift f (range_le_cartesianEdgeSubcomplex_of_marked_family hp φ.val)
    refine ⟨h, ?_⟩
    have hIncl : h ≫ cartesianIncl[p] = f := Subcomplex.lift_ι _ _
    rw [← Category.assoc, hIncl]
    exact congrArg Hom.hom φ.property
  invFun h := ⟨{
    hom := h.val ≫ cartesianIncl[p]
    map_mem := fun {e} _ ↦ by
      let e' : (Δ[1] : SSet.{u}) ⟶ B ⊗ K := e
      change IsCartesianEdge p (e' ≫ h.val ≫ cartesianIncl[p])
      rw [← Category.assoc]
      exact isCartesianEdge_comp_cartesianEdgeSubcomplex_ι (e' ≫ h.val) }, hom_ext <| by
        change (h.val ≫ cartesianIncl[p]) ≫ p = _
        rw [Category.assoc]
        exact h.property⟩
  left_inv φ := by
    apply Subtype.ext
    apply hom_ext
    exact Subcomplex.lift_ι _ (range_le_cartesianEdgeSubcomplex_of_marked_family hp φ.val)
  right_inv h := by
    apply Subtype.ext
    apply (cancel_mono (cartesianIncl[p])).1
    have hRange : Subcomplex.range (h.val ≫ cartesianIncl[p]) ≤ cartesianEdgeSubcomplex p := by
      apply (Subfunctor.range_comp_le _ _).trans
      rw [Subfunctor.range_ι]
    exact Subcomplex.lift_ι _ hRange

private noncomputable def rightSectionsHomEquiv (K : SSet.{u}) :
    (K ⟶ sharpSections[g, p, hp]) ≃ (K ⟶ rightSections[g, p]) :=
  (markedFamilyEquiv g hp K).trans ((factorFamilyEquiv g hp K).trans
    (sectionSpaceHomEquiv (cartesianIncl[p] ≫ p) g K).symm)

private theorem rightSectionsHomEquiv_family {K : SSet.{u}} (h : K ⟶ sharpSections[g, p, hp]) :
    (sectionSpaceHomEquiv (cartesianIncl[p] ≫ p) g K (rightSectionsHomEquiv g hp K h)).val ≫
      cartesianIncl[p] = (markedFamilyEquiv g hp K h).val.hom := by
  change Subtype.val ((sectionSpaceHomEquiv _ _ _) ((sectionSpaceHomEquiv _ _ _).symm _)) ≫
    cartesianIncl[p] = _
  rw [Equiv.apply_symm_apply]
  dsimp only [factorFamilyEquiv, Equiv.coe_fn_mk]
  exact Subcomplex.lift_ι _ _

private theorem rightSectionsHomEquiv_comp {K L : SSet.{u}} (k : L ⟶ K)
    (h : K ⟶ sharpSections[g, p, hp]) :
    rightSectionsHomEquiv g hp L (k ≫ h) = k ≫ rightSectionsHomEquiv g hp K h := by
  apply (sectionSpaceHomEquiv (cartesianIncl[p] ≫ p) g L).injective
  apply Subtype.ext
  apply (cancel_mono (cartesianIncl[p])).1
  rw [rightSectionsHomEquiv_family, markedFamilyEquiv_comp]
  change (B ◁ k) ≫ (markedFamilyEquiv g hp K h).val.hom = _
  rw [sectionSpaceHomEquiv_comp_parameter, Category.assoc, rightSectionsHomEquiv_family]
  rfl

/-- The sharp mapping space out of a maximally marked diagram is the section space of the
right subfibration on the Cartesian edges of the target. -/
noncomputable def sharpMapOverSharpIsoRightSections :
    sharpSections[g, p, hp] ≅ rightSections[g, p] where
  hom := rightSectionsHomEquiv g hp _ (𝟙 _)
  inv := (rightSectionsHomEquiv g hp _).symm (𝟙 _)
  hom_inv_id := by
    apply (rightSectionsHomEquiv g hp _).injective
    rw [rightSectionsHomEquiv_comp, Equiv.apply_symm_apply, Category.comp_id]
  inv_hom_id := by
    rw [← rightSectionsHomEquiv_comp, Category.comp_id, Equiv.apply_symm_apply]

/-- The comparison gives the same underlying parametrized family after inclusion into the
original total space. -/
theorem sharpMapOverSharpIsoRightSections_family {K : SSet.{u}} (h : K ⟶ sharpSections[g, p, hp]) :
    (sectionSpaceHomEquiv (cartesianIncl[p] ≫ p) g K
      (h ≫ (sharpMapOverSharpIsoRightSections g hp).hom)).val ≫ cartesianIncl[p] =
      (markedMapOverEquiv sharpOver[g] naturalOver[p, hp] _
        ((sharpHomEquivMarkedCore K _).symm h)).val.hom := by
  change (sectionSpaceHomEquiv _ g K (h ≫ rightSectionsHomEquiv g hp _ (𝟙 _))).val ≫
    cartesianIncl[p] = _
  rw [← rightSectionsHomEquiv_comp, Category.comp_id, rightSectionsHomEquiv_family]
  rfl

/-- Diagram restriction agrees under the comparison, viewed in the flat mapping
space by the actual inclusion of its sharp subcomplex. -/
theorem sectionSpaceRestriction_comp_sharpMapOverSharpIsoRightSections_inv
    {A : SSet.{u}} (i : A ⟶ B) :
    sectionSpaceRestriction i (cartesianIncl[p] ≫ p) g ≫
        (sharpMapOverSharpIsoRightSections (i ≫ g) hp).inv ≫
        (sharpMapOver sharpOver[i ≫ g] naturalOver[p, hp]).ι =
      (sharpMapOverSharpIsoRightSections g hp).inv ≫
        (sharpMapOver sharpOver[g] naturalOver[p, hp]).ι ≫
        flatMapOverPrecomp (Over.homMk (U := sharpOver[i ≫ g]) (V := sharpOver[g])
          (sharp.map i) (hom_ext rfl)) naturalOver[p, hp] := by
  let K := rightSections[g, p]
  let c := sectionSpaceRestriction i (cartesianIncl[p] ≫ p) g
  let a := (sharpMapOverSharpIsoRightSections (i ≫ g) hp).inv
  let b := (sharpMapOverSharpIsoRightSections g hp).inv
  let m : sharpOver[i ≫ g] ⟶ sharpOver[g] := Over.homMk (sharp.map i) (hom_ext rfl)
  let Y := naturalOver[p, hp]
  have hMarked :
      (sharpHomEquivMarkedCore K (markedMapOver sharpOver[i ≫ g] Y)).symm (c ≫ a) =
        (sharpHomEquivMarkedCore K (markedMapOver sharpOver[g] Y)).symm b ≫
          markedMapOverPrecomp m Y := by
    apply (markedMapOverEquiv sharpOver[i ≫ g] Y _).injective
    apply Subtype.ext
    rw [markedMapOverEquiv_comp_precomp]
    apply hom_ext
    change (markedFamilyEquiv (i ≫ g) hp K (c ≫ a)).val.hom =
      (i ▷ K) ≫ (markedFamilyEquiv g hp K b).val.hom
    have hLeft := sharpMapOverSharpIsoRightSections_family (i ≫ g) hp (c ≫ a)
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id] at hLeft
    have hRight := sharpMapOverSharpIsoRightSections_family g hp b
    rw [Iso.inv_hom_id] at hRight
    have hRestr := sectionSpaceHomEquiv_comp_restriction (cartesianIncl[p] ≫ p) g i (𝟙 K)
    rw [Category.id_comp] at hRestr
    change (sectionSpaceHomEquiv (cartesianIncl[p] ≫ p) (i ≫ g) K c).val ≫ cartesianIncl[p] =
      (markedFamilyEquiv (i ≫ g) hp K (c ≫ a)).val.hom at hLeft
    change (sectionSpaceHomEquiv (cartesianIncl[p] ≫ p) g K (𝟙 K)).val ≫ cartesianIncl[p] =
      (markedFamilyEquiv g hp K b).val.hom at hRight
    rw [← hLeft, ← hRight, hRestr, Category.assoc]
    rfl
  have h := congrArg Hom.hom hMarked
  change (c ≫ a) ≫ (sharpMapOver sharpOver[i ≫ g] Y).ι =
    (b ≫ (sharpMapOver sharpOver[g] Y).ι) ≫ flatMapOverPrecomp m Y at h
  simpa only [Category.assoc] using h

end HigherToposTheory.MarkedSSet
