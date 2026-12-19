module

public import HigherToposTheory.Chapter3.MarkedMappingCoreCriterion
public import HigherToposTheory.Chapter3.MarkedStrongHomotopy

import LeanFormalizations.Quasicategories.KanCategoricalEquivalences

/-!
# Sharp mapping objects over the point

A sharp family between a maximally marked source and a marked target over the
point is precisely a simplicial family into the marked core of the target.
This is the mapping-object comparison used in
[HTT Corollary 3.1.4.4, printed p. 162](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=180).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSSet

/-- The maximally marked simplicial set over the point. -/
abbrev sharpOverPoint (A : SSet.{u}) : MarkedSSetOver (Δ[0] : SSet.{u}) :=
  MarkedSSetOver.mk (sharp.obj A) (stdSimplex.isTerminalObj₀.from A)

/-- The maximally marked map over the point induced by a simplicial map. -/
@[expose] def sharpOverPointMap {A B : SSet.{u}} (f : A ⟶ B) : sharpOverPoint A ⟶ sharpOverPoint B :=
  Over.homMk (sharp.map f) (hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _))

private def sharpProductSwap (A K : SSet.{u}) : sharp.obj (A ⊗ K) ≅ sharp.obj K ⊗ sharp.obj A where
  hom := ⟨(β_ A K).hom, fun _ ↦ ⟨trivial, trivial⟩⟩
  inv := ⟨(β_ A K).inv, fun _ ↦ trivial⟩
  hom_inv_id := hom_ext (Iso.hom_inv_id _)
  inv_hom_id := hom_ext (Iso.inv_hom_id _)

private noncomputable def sharpPointHomEquiv (K A : SSet.{u})
    (Y : MarkedSSetOver (Δ[0] : SSet.{u})) :
    (K ⟶ (sharpMapOver (sharpOverPoint A) Y : SSet.{u})) ≃
      (K ⟶ (ihom A).obj (markedCore Y.left : SSet.{u})) :=
  (sharpMapOverEquiv K (sharpOverPoint A) Y).trans
    ((Equiv.subtypeUnivEquiv (fun _ ↦ hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _))).trans
      (((sharpProductSwap A K).symm.homCongr (Iso.refl Y.left)).trans
        ((sharpHomEquivMarkedCore (A ⊗ K) Y.left).trans
          ((ihom.adjunction A).homEquiv K _))))

private theorem sharpPointHomEquiv_uncurry {K A : SSet.{u}}
    (Y : MarkedSSetOver (Δ[0] : SSet.{u}))
    (g : K ⟶ (sharpMapOver (sharpOverPoint A) Y : SSet.{u})) :
    uncurry (sharpPointHomEquiv K A Y g) ≫ (markedCore Y.left).ι =
      (β_ A K).hom ≫ (sharpMapOverEquiv K (sharpOverPoint A) Y g).1.hom := by
  let φ := (sharpMapOverEquiv K (sharpOverPoint A) Y g).1
  let k := sharpHomEquivMarkedCore (A ⊗ K) Y.left ((sharpProductSwap A K).hom ≫ φ ≫ 𝟙 _)
  change uncurry (curry k) ≫ (markedCore Y.left).ι = _
  rw [uncurry_curry]
  change (β_ A K).hom ≫ φ.hom ≫ 𝟙 Y.left.obj = (β_ A K).hom ≫ φ.hom
  exact congrArg (fun k : K ⊗ A ⟶ Y.left.obj ↦ (β_ A K).hom ≫ k) (Category.comp_id φ.hom)

private theorem flatMapOverEquiv_hom_comp_sharpMapOver_ι {K : SSet.{u}}
    (X Y : MarkedSSetOver (Δ[0] : SSet.{u})) (g : K ⟶ (sharpMapOver X Y : SSet.{u})) :
    (flatMapOverEquiv K X Y (g ≫ (sharpMapOver X Y).ι)).1.hom =
      (sharpMapOverEquiv K X Y g).1.hom := by
  rw [flatMapOverEquiv_comp_sharpMapOver_ι, comp_hom, whiskerRight_hom]
  change (𝟙 K ▷ X.left.obj) ≫ _ = _
  rw [id_whiskerRight]
  exact Category.id_comp _

private theorem sharpPointHomEquiv_naturality {K L A : SSet.{u}} (a : L ⟶ K)
    (Y : MarkedSSetOver (Δ[0] : SSet.{u}))
    (g : K ⟶ (sharpMapOver (sharpOverPoint A) Y : SSet.{u})) :
    sharpPointHomEquiv L A Y (a ≫ g) = a ≫ sharpPointHomEquiv K A Y g := by
  apply uncurry_injective
  apply (cancel_mono (markedCore Y.left).ι).1
  rw [sharpPointHomEquiv_uncurry, uncurry_natural_left, Category.assoc,
    sharpPointHomEquiv_uncurry, ← flatMapOverEquiv_hom_comp_sharpMapOver_ι,
    ← flatMapOverEquiv_hom_comp_sharpMapOver_ι, Category.assoc, flatMapOverEquiv_comp_parameter,
    comp_hom, whiskerRight_hom]
  let eval : K ⊗ A ⟶ Y.left.obj :=
    (flatMapOverEquiv K (sharpOverPoint A) Y (g ≫ (sharpMapOver (sharpOverPoint A) Y).ι)).1.hom
  change (β_ A L).hom ≫ a ▷ A ≫ eval = A ◁ a ≫ (β_ A K).hom ≫ eval
  exact (BraidedCategory.braiding_naturality_right_assoc A a eval).symm

/-- The sharp mapping object from a maximally marked source over the point
is the ordinary exponential into the marked core of the target. -/
noncomputable def sharpMapOverPointIso (A : SSet.{u}) (Y : MarkedSSetOver (Δ[0] : SSet.{u})) :
    (sharpMapOver (sharpOverPoint A) Y : SSet.{u}) ≅
      (ihom A).obj (markedCore Y.left : SSet.{u}) := by
  refine ⟨sharpPointHomEquiv _ A Y (𝟙 _), (sharpPointHomEquiv _ A Y).symm (𝟙 _), ?_, ?_⟩
  · apply (sharpPointHomEquiv _ A Y).injective
    rw [sharpPointHomEquiv_naturality, Equiv.apply_symm_apply, Category.comp_id]
  · have h := sharpPointHomEquiv_naturality ((sharpPointHomEquiv _ A Y).symm (𝟙 _)) Y (𝟙 _)
    simpa only [Category.comp_id, Equiv.apply_symm_apply] using h.symm

private theorem sharpPointHomEquiv_eq_comp {K A : SSet.{u}}
    (Y : MarkedSSetOver (Δ[0] : SSet.{u})) (g : K ⟶ (sharpMapOver (sharpOverPoint A) Y : SSet.{u})) :
    sharpPointHomEquiv K A Y g = g ≫ (sharpMapOverPointIso A Y).hom := by
  change _ = g ≫ sharpPointHomEquiv _ A Y (𝟙 _)
  simpa only [Category.comp_id] using sharpPointHomEquiv_naturality g Y (𝟙 _)

private theorem sharpPointHomEquiv_precomp {K A B : SSet.{u}} (f : A ⟶ B)
    (Y : MarkedSSetOver (Δ[0] : SSet.{u})) (g : K ⟶ (sharpMapOver (sharpOverPoint B) Y : SSet.{u})) :
    sharpPointHomEquiv K A Y (g ≫ sharpMapOverPrecomp (sharpOverPointMap f) Y) =
      sharpPointHomEquiv K B Y g ≫ (pre f).app (markedCore Y.left : SSet.{u}) := by
  apply uncurry_injective
  apply (cancel_mono (markedCore Y.left).ι).1
  rw [sharpPointHomEquiv_uncurry, uncurry_pre_app, Category.assoc, sharpPointHomEquiv_uncurry,
    ← flatMapOverEquiv_hom_comp_sharpMapOver_ι, ← flatMapOverEquiv_hom_comp_sharpMapOver_ι]
  have square :
      (g ≫ sharpMapOverPrecomp (sharpOverPointMap f) Y) ≫ (sharpMapOver (sharpOverPoint A) Y).ι =
        (g ≫ (sharpMapOver (sharpOverPoint B) Y).ι) ≫ flatMapOverPrecomp (sharpOverPointMap f) Y := by
    rw [Category.assoc, sharpMapOverPrecomp_ι, ← Category.assoc]
  rw [square, flatMapOverEquiv_comp_precomp, comp_hom, whiskerLeft_hom]
  let eval : K ⊗ B ⟶ Y.left.obj :=
    (flatMapOverEquiv K (sharpOverPoint B) Y (g ≫ (sharpMapOver (sharpOverPoint B) Y).ι)).1.hom
  change (β_ A K).hom ≫ (K ◁ f) ≫ eval = (f ▷ K) ≫ (β_ B K).hom ≫ eval
  exact (BraidedCategory.braiding_naturality_left_assoc f K eval).symm

/-- The sharp mapping-object comparison intertwines the actual restriction maps. -/
theorem sharpMapOverPointIso_precomp {A B : SSet.{u}} (f : A ⟶ B)
    (Y : MarkedSSetOver (Δ[0] : SSet.{u})) :
    sharpMapOverPrecomp (sharpOverPointMap f) Y ≫ (sharpMapOverPointIso A Y).hom =
      (sharpMapOverPointIso B Y).hom ≫ (pre f).app (markedCore Y.left : SSet.{u}) := by
  have h := sharpPointHomEquiv_precomp f Y (𝟙 _)
  rw [Category.id_comp, sharpPointHomEquiv_eq_comp] at h
  exact h

/-- Restriction by a maximally marked anodyne extension over the point lifts
against every monomorphism when the target has Kan marked core. -/
theorem rlp_sharpMapOverPrecomp_sharpOverPointMap {A B : SSet.{u}} {i : A ⟶ B}
    (hi : anodyneExtensions i) (Y : MarkedSSetOver (Δ[0] : SSet.{u}))
    [(markedCore Y.left : SSet.{u}).KanComplex] :
    (monomorphisms SSet.{u}).rlp (sharpMapOverPrecomp (sharpOverPointMap i) Y) := by
  let comparison : Arrow.mk (sharpMapOverPrecomp (sharpOverPointMap i) Y) ≅
      Arrow.mk ((pre i).app (markedCore Y.left : SSet.{u})) :=
    Arrow.isoMk (sharpMapOverPointIso B Y) (sharpMapOverPointIso A Y)
      (sharpMapOverPointIso_precomp i Y).symm
  exact ((monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff comparison).2 (SSet.anodyneExtensions.rlp_pre hi)

/-- The maximal marking of an anodyne extension over the point is a
Cartesian equivalence. -/
theorem isCartesianEquivalence_sharpOverPointMap_of_anodyneExtensions {A B : SSet.{u}}
    {i : A ⟶ B} (hi : anodyneExtensions i) : IsCartesianEquivalence (sharpOverPointMap i) := by
  apply (isCartesianEquivalence_iff_sharpMapOverPrecomp _).2
  intro Q p hp
  let Y := MarkedSSetOver.mk (natural p hp) p
  let : InnerFibration p := hp.innerFibration
  let : (Δ[0] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 0
  let : Q.Quasicategory := quasicategory_of_innerFibration p
  have hCore : markedCore Y.left = equivalenceCore Q := markedCore_eq_equivalenceCore _ fun s ↦
    (isCartesianEdge_iff_isIso_homMk_of_isTerminal p stdSimplex.isTerminalObj₀ (Edge.mk' s)).trans
      (isIso_homMk_iff_nonempty_invStruct _)
  let : (markedCore Y.left : SSet.{u}).KanComplex := by
    rw [hCore]
    exact LeanFormalizations.Quasicategories.kanComplex_equivalenceCore Q
  exact LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
    (rlp_sharpMapOverPrecomp_sharpOverPointMap hi Y)

end HigherToposTheory.MarkedSSet
