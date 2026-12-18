module

public import HigherToposTheory.Chapter3.MarkedPrisms
public import LeanFormalizations.Quasicategories.CategoricalEquivalences

import LeanFormalizations.Quasicategories.CategoricalGluing

/-!
# Comparing the replacement prism with the mapping cylinder

The positive-dimensional inverse construction in
[HTT Proposition 3.1.3.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=175)
compares the prism formed by the side cylinder and the full time-one face with
the attaching subcomplex of the ambient mapping cylinder.
-/

public section

open CategoryTheory Limits MonoidalCategory SSet
open CartesianMonoidalCategory (fst snd lift)
open scoped Simplicial

universe u

namespace HigherToposTheory.SimplicialCylinderPrismComparison

private noncomputable def terminalFaceIsTerminal :
    IsTerminal (terminalEndpoint : SSet.{u}) :=
  IsTerminal.ofIso stdSimplex.isTerminalObj₀ (stdSimplex.faceSingletonIso (1 : Fin 2))

private noncomputable def terminalFactor (B : SSet.{u}) :
    B ≅ B ⊗ (terminalEndpoint : SSet.{u}) where
  hom := lift (𝟙 B) (terminalFaceIsTerminal.from B)
  inv := fst _ _
  hom_inv_id := CartesianMonoidalCategory.lift_fst _ _
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · exact terminalFaceIsTerminal.hom_ext _ _

private theorem terminalFactor_hom_time (B : SSet.{u}) :
    (terminalFactor B).hom ≫ (B ◁ terminalEndpoint.ι) = SSet.ι₁ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [terminalFactor]
  · rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd, SSet.ι₁_snd]
    let vertex : (Δ[0] : SSet.{u}) ⟶ (terminalEndpoint : SSet.{u}) :=
      (stdSimplex.faceSingletonIso (1 : Fin 2)).hom
    have hv : terminalFaceIsTerminal.from B = stdSimplex.isTerminalObj₀.from B ≫ vertex :=
      terminalFaceIsTerminal.hom_ext _ _
    have hδ : vertex ≫ terminalEndpoint.ι = stdSimplex.δ (0 : Fin 2) :=
      stdSimplex.faceSingletonIso_one_hom_comp_ι_eq_δ
    change terminalFaceIsTerminal.from B ≫ terminalEndpoint.ι =
      SSet.const (stdSimplex.obj₀Equiv.symm 1)
    rw [hv, Category.assoc, hδ, stdSimplex.δ_zero_eq_const, SSet.comp_const]

/-- The time-one map of a cylinder is its restriction along the terminal face,
identified with the parameter by the first projection. -/
theorem timeOne_eq_iff_terminalFace {B X : SSet.{u}} {H : B ⊗ Δ[1] ⟶ X} {t : B ⟶ X} :
    SSet.ι₁ ≫ H = t ↔ (B ◁ terminalEndpoint.ι) ≫ H = fst _ _ ≫ t := by
  constructor
  · intro h
    apply (cancel_epi (terminalFactor B).hom).1
    rw [← Category.assoc, terminalFactor_hom_time, h, ← Category.assoc]
    exact ((terminalFactor B).hom_inv_id_assoc t).symm
  · intro h
    rw [← terminalFactor_hom_time B, Category.assoc, h, ← Category.assoc]
    exact (terminalFactor B).hom_inv_id_assoc t

/-- The full time-one face in the actual union of that face and the side cylinder. -/
noncomputable def terminalIn {B : SSet.{u}} (A : B.Subcomplex) :
    B ⟶ (A.unionProd terminalEndpoint : SSet.{u}) :=
  (terminalFactor B).hom ≫ Subcomplex.unionProd.ι₁ A terminalEndpoint

@[reassoc (attr := simp)]
theorem terminalIn_ι {B : SSet.{u}} (A : B.Subcomplex) :
    terminalIn A ≫ (A.unionProd terminalEndpoint).ι = SSet.ι₁ := by
  rw [terminalIn, Category.assoc, Subcomplex.unionProd.ι₁_ι, terminalFactor_hom_time]

/-- The actual terminal prism is the pushout of the parameter inclusion and the
time-one endpoint on the boundary parameter. -/
theorem isPushout_terminalPrism {B : SSet.{u}} (A : B.Subcomplex) :
    IsPushout A.ι SSet.ι₁ (terminalIn A) (Subcomplex.unionProd.ι₂ A terminalEndpoint) := by
  refine (Subcomplex.unionProd.isPushout A terminalEndpoint).of_iso'
    (terminalFactor (A : SSet.{u})) (terminalFactor B) (.refl _) (.refl _) ?_ ?_ ?_ ?_
  · apply CartesianMonoidalCategory.hom_ext
    · simp [terminalFactor]
    · exact terminalFaceIsTerminal.hom_ext _ _
  · simpa only [Iso.refl_hom, Category.comp_id] using terminalFactor_hom_time (A : SSet.{u})
  · simp [terminalIn]
  · simp

/-- Compare the actual replacement prism with the attached boundary cylinder.
The two cylinder pushouts and the attaching pushout determine the maps. If the
two time-zero attaching maps are categorical equivalences, then the two
vertical maps of the comparison square are categorical equivalences. -/
theorem exists_categoricalEquivalence_terminalPrismComparison
    {X Y Y₀ Z Z₀' T : SSet.{u}} (A : X.Subcomplex)
    {f : X ⟶ Y} {f₀ : (A : SSet.{u}) ⟶ Y₀}
    {uPrism : X ⊗ Δ[1] ⟶ Z} {uBoundary : (A : SSet.{u}) ⊗ Δ[1] ⟶ Z₀'}
    {j : Y ⟶ Z} {j₀ : Y₀ ⟶ Z₀'}
    (cylinder : IsPushout SSet.ι₀ f uPrism j)
    (restrictedCylinder : IsPushout SSet.ι₀ f₀ uBoundary j₀)
    (boundaryMap : Z₀' ⟶ Z)
    (compatible : (A.ι ▷ (Δ[1] : SSet.{u})) ≫ uPrism = uBoundary ≫ boundaryMap)
    {t : X ⟶ T} {b : Z₀' ⟶ T} (attachment : IsPushout A.ι (SSet.ι₁ ≫ uBoundary) t b)
    (hf : categoricalEquivalences f) (hf₀ : categoricalEquivalences f₀) :
    ∃ (left : (A.unionProd terminalEndpoint : SSet.{u}) ⟶ T) (lower : T ⟶ Z),
      terminalIn A ≫ left = t ∧
      Subcomplex.unionProd.ι₂ A terminalEndpoint ≫ left = uBoundary ≫ b ∧
      t ≫ lower = SSet.ι₁ ≫ uPrism ∧ b ≫ lower = boundaryMap ∧
      CommSq (A.unionProd terminalEndpoint).ι left uPrism lower ∧
      categoricalEquivalences left ∧ categoricalEquivalences uPrism := by
  let side := Subcomplex.unionProd.ι₂ A terminalEndpoint
  have prismPushout := isPushout_terminalPrism A
  have hLeft : A.ι ≫ t = SSet.ι₁ ≫ uBoundary ≫ b := by
    rw [← Category.assoc, ← attachment.w]
  let left := prismPushout.desc t (uBoundary ≫ b) hLeft
  have hleftEnd : terminalIn A ≫ left = t := prismPushout.inl_desc _ _ _
  have hleftSide : side ≫ left = uBoundary ≫ b := prismPushout.inr_desc _ _ _
  have hLower : A.ι ≫ SSet.ι₁ ≫ uPrism = (SSet.ι₁ ≫ uBoundary) ≫ boundaryMap := by
    rw [← SSet.ι₁_comp_assoc, compatible, Category.assoc]
  let lower := attachment.desc (SSet.ι₁ ≫ uPrism) boundaryMap hLower
  have hlowerEnd : t ≫ lower = SSet.ι₁ ≫ uPrism := attachment.inl_desc _ _ _
  have hlowerSide : b ≫ lower = boundaryMap := attachment.inr_desc _ _ _
  have square : CommSq (A.unionProd terminalEndpoint).ι left uPrism lower := by
    constructor
    apply prismPushout.hom_ext
    · rw [terminalIn_ι_assoc, reassoc_of% hleftEnd, hlowerEnd]
    · change side ≫ _ = side ≫ _
      rw [reassoc_of% (Subcomplex.unionProd.ι₂_ι A terminalEndpoint),
        reassoc_of% hleftSide, hlowerSide, compatible]
  have outer : IsPushout (SSet.ι₁ ≫ uBoundary) A.ι b (terminalIn A ≫ left) := by
    rw [hleftEnd]
    exact attachment.flip
  have sidePushout : IsPushout uBoundary side b left :=
    outer.of_left hleftSide.symm prismPushout.flip
  let : Mono (A.ι ▷ (Δ[1] : SSet.{u})) := (tensorRight (Δ[1] : SSet.{u})).map_mono _
  let : Mono side := mono_of_mono_fac (Subcomplex.unionProd.ι₂_ι A terminalEndpoint)
  let : Mono (SSet.ι₀ : X ⟶ X ⊗ Δ[1]) := mono_of_mono_fac (SSet.ι₀_fst X)
  let : Mono (SSet.ι₀ : (A : SSet.{u}) ⟶ (A : SSet.{u}) ⊗ Δ[1]) :=
    mono_of_mono_fac (SSet.ι₀_fst (A : SSet.{u}))
  have hu₀ : categoricalEquivalences uBoundary :=
    categoricalEquivalences_of_isPushout_of_mono restrictedCylinder.flip hf₀
  exact ⟨left, lower, hleftEnd, hleftSide, hlowerEnd, hlowerSide, square,
    categoricalEquivalences_of_isPushout_of_mono sidePushout hu₀,
    categoricalEquivalences_of_isPushout_of_mono cylinder.flip hf⟩

end HigherToposTheory.SimplicialCylinderPrismComparison
