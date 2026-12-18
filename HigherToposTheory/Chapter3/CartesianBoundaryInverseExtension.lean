module

public import HigherToposTheory.Chapter3.CartesianReplacementPrism
public import HigherToposTheory.Chapter3.SliceCylinderCartesianEdges
public import HigherToposTheory.Chapter3.SimplicialCylinderPrismComparison

import HigherToposTheory.Chapter2.QuasicategoryExtensionTransfer
import HigherToposTheory.Chapter2.SimplicialCylinderAttachment
import HigherToposTheory.Chapter2.SimplicialSliceMappingCylinder
import LeanFormalizations.Quasicategories.SimplicialSubcomplexPullbacks
import LeanFormalizations.Quasicategories.StandardSimplexVertexRestriction

/-!
# Extending prescribed Cartesian inverse data from a boundary

The positive-dimensional extension step in
[HTT Proposition 3.1.3.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=174)
uses the actual boundary of a standard simplex, the slice mapping cylinder, and its
comparison with the relative prism. The endpoint homotopy and its inverse map have
literal restrictions to the prescribed boundary data.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory SSet
open CartesianMonoidalCategory (fst lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

open SimplicialSliceMappingCylinder

private theorem exists_boundaryCylinderPushout {X Y S : SSet.{u}} (D : S.Subcomplex)
    (q : Y ⟶ S) (f : X ⟶ Y) :
    let F : Over.mk (f ≫ q) ⟶ Over.mk q := Over.homMk f rfl
    let X₀ := D.preimage (f ≫ q)
    let Y₀ := D.preimage q
    let Z₀ := D.preimage (obj F).hom
    ∃ (u₀ : (X₀ : SSet.{u}) ⊗ Δ[1] ⟶ Z₀) (j₀ : (Y₀ : SSet.{u}) ⟶ Z₀),
      IsPushout SSet.ι₀ (Y₀.fromPreimage f) u₀ j₀ ∧
      u₀ ≫ Z₀.ι = (X₀.ι ▷ (Δ[1] : SSet.{u})) ≫ (prismIn F).left ∧
      j₀ ≫ Z₀.ι = Y₀.ι ≫ (targetIn F).left := by
  dsimp only
  let F : Over.mk (f ≫ q) ⟶ Over.mk q := Over.homMk f rfl
  let F₀ := (Over.pullback D.ι).map F
  let X₀ := D.preimage (f ≫ q)
  let Y₀ := D.preimage q
  let Z₀ := D.preimage (obj F).hom
  let eX := D.preimageIsoPullback (f ≫ q)
  let eY := D.preimageIsoPullback q
  let eP := (tensorRight (Δ[1] : SSet.{u})).mapIso eX
  let eZ : (Z₀ : SSet.{u}) ≅ carrier F₀ :=
    D.preimageIsoPullback (obj F).hom ≪≫ (baseChangeIso D.ι F).symm
  let u₀ := eP.hom ≫ (prismIn F₀).left ≫ eZ.inv
  let j₀ := eY.hom ≫ (targetIn F₀).left ≫ eZ.inv
  have hZ : eZ.inv ≫ Z₀.ι = (baseChangeIso D.ι F).hom ≫ pullback.fst _ D.ι := by
    simp only [eZ, Iso.trans_inv, Iso.symm_inv, Category.assoc]
    rw [← D.preimageIsoPullback_hom_fst (obj F).hom, Iso.inv_hom_id_assoc]
  have hP : eP.hom = eX.hom ▷ (Δ[1] : SSet.{u}) := rfl
  refine ⟨u₀, j₀, ?_, ?_, ?_⟩
  · apply (isPushout_obj F₀).of_iso' eX eP eY eZ
    · change eX.hom ≫ SSet.ι₀ = SSet.ι₀ ≫ eP.hom
      rw [hP, SSet.ι₀_comp]
    · exact (D.preimageIsoPullback_hom_naturality q f).symm
    · simp [u₀]
    · simp [j₀]
  · change (eP.hom ≫ (prismIn F₀).left ≫ eZ.inv) ≫ Z₀.ι =
      (X₀.ι ▷ (Δ[1] : SSet.{u})) ≫ (prismIn F).left
    have hPrism := baseChangeIso_prismIn D.ι F
    change (prismIn F₀).left ≫ (baseChangeIso D.ι F).hom = _ at hPrism
    simp only [Category.assoc, hZ, hP]
    rw [← Category.assoc (prismIn F₀).left, hPrism, Category.assoc]
    have hProj : ((Over.pullback D.ι).map (prismIn F)).left ≫ pullback.fst (obj F).hom D.ι =
        pullback.fst (prismOver (Over.mk (f ≫ q))).hom D.ι ≫ (prismIn F).left :=
      pullback.lift_fst _ _ _
    have hIso : (SimplicialSliceBaseChange.pullbackTensorIso D.ι (Over.mk (f ≫ q)).hom Δ[1]).hom ≫
        pullback.fst (prismOver (Over.mk (f ≫ q))).hom D.ι =
        pullback.fst (f ≫ q) D.ι ▷ (Δ[1] : SSet.{u}) := pullback.lift_fst _ _ _
    rw [hProj, ← Category.assoc (SimplicialSliceBaseChange.pullbackTensorIso D.ι (Over.mk (f ≫ q)).hom Δ[1]).hom,
      hIso, ← Category.assoc, ← MonoidalCategory.comp_whiskerRight]
    exact congrArg (fun k : (X₀ : SSet.{u}) ⟶ X ↦
      (k ▷ (Δ[1] : SSet.{u})) ≫ (prismIn F).left) (D.preimageIsoPullback_hom_fst (f ≫ q))
  · change (eY.hom ≫ (targetIn F₀).left ≫ eZ.inv) ≫ Z₀.ι = Y₀.ι ≫ (targetIn F).left
    have hTarget := baseChangeIso_targetIn D.ι F
    change (targetIn F₀).left ≫ (baseChangeIso D.ι F).hom = _ at hTarget
    simp only [Category.assoc, hZ]
    rw [← Category.assoc (targetIn F₀).left, hTarget]
    have hProj : ((Over.pullback D.ι).map (targetIn F)).left ≫ pullback.fst (obj F).hom D.ι =
        pullback.fst q D.ι ≫ (targetIn F).left := pullback.lift_fst _ _ _
    rw [hProj, ← Category.assoc]
    exact congrArg (· ≫ (targetIn F).left) (D.preimageIsoPullback_hom_fst q)

open SimplicialCylinderAttachment SimplicialCylinderPrismComparison

/-- The positive-dimensional geometric step of HTT Proposition 3.1.3.5.
An inverse map and a Cartesian homotopy over the boundary extend over the simplex
when the ambient and boundary comparison maps are categorical equivalences. -/
theorem exists_cartesianInverseExtension_of_boundary {X Y : SSet.{u}} {n : ℕ} (hn : 0 < n)
    (q : Y ⟶ (Δ[n] : SSet.{u})) (f : X ⟶ Y)
    (hp : IsCartesianFibration (f ≫ q)) (hf : categoricalEquivalences f)
    (hf₀ : categoricalEquivalences (((boundary n).preimage q).fromPreimage f))
    (r₀ : ((boundary n).preimage q : SSet.{u}) ⟶ X)
    (H₀ : (((boundary n).preimage (f ≫ q) : SSet.{u}) ⊗ Δ[1]) ⟶ X)
    (hr₀ : r₀ ≫ f ≫ q = ((boundary n).preimage q).ι ≫ q)
    (hH₀ : H₀ ≫ f ≫ q = fst _ _ ≫ ((boundary n).preimage (f ≫ q)).ι ≫ f ≫ q)
    (h₀ : SSet.ι₀ ≫ H₀ = ((boundary n).preimage q).fromPreimage f ≫ r₀)
    (h₁ : SSet.ι₁ ≫ H₀ = ((boundary n).preimage (f ≫ q)).ι)
    (hCart : ∀ x : ((boundary n).preimage (f ≫ q) : SSet.{u}) _⦋0⦌,
      IsCartesianEdge (f ≫ q) (lift (SSet.const x) (𝟙 _) ≫ H₀)) :
    ∃ (r : Y ⟶ X) (H : X ⊗ Δ[1] ⟶ X),
      r ≫ f ≫ q = q ∧ H ≫ f ≫ q = fst _ _ ≫ f ≫ q ∧
      SSet.ι₀ ≫ H = f ≫ r ∧ SSet.ι₁ ≫ H = 𝟙 X ∧
      ((boundary n).preimage q).ι ≫ r = r₀ ∧
      (((boundary n).preimage (f ≫ q)).ι ▷ (Δ[1] : SSet.{u})) ≫ H = H₀ ∧
      ∀ x : X _⦋0⦌, IsCartesianEdge (f ≫ q) (lift (SSet.const x) (𝟙 _) ≫ H) := by
  let p := f ≫ q
  let D := boundary n
  let X₀ := D.preimage p
  let Y₀ := D.preimage q
  let F : Over.mk p ⟶ Over.mk q := Over.homMk f rfl
  let Z := (obj F).left
  let z : Z ⟶ Δ[n] := (obj F).hom
  let Z₀ := D.preimage z
  let u := (prismIn F).left
  let j := (targetIn F).left
  let τ := (timeOne F).left
  have hPrismOver : u ≫ z = fst X Δ[1] ≫ p := Over.w (prismIn F)
  have hTargetOver : j ≫ z = q := Over.w (targetIn F)
  have hTimeOver : τ ≫ z = p := Over.w (timeOne F)
  have hCylinder : IsPushout SSet.ι₀ f u j := isPushout_obj F
  -- Glue the specified boundary homotopy to the boundary map on the cylinder.
  obtain ⟨u₀, j₀, hCylinder₀, hu₀, hj₀⟩ := exists_boundaryCylinderPushout D q f
  change u₀ ≫ Z₀.ι = (X₀.ι ▷ (Δ[1] : SSet.{u})) ≫ u at hu₀
  change j₀ ≫ Z₀.ι = Y₀.ι ≫ j at hj₀
  let rZ₀ := hCylinder₀.desc H₀ r₀ h₀
  have hPrism₀ : u₀ ≫ rZ₀ = H₀ := hCylinder₀.inl_desc _ _ _
  have hTarget₀ : j₀ ≫ rZ₀ = r₀ := hCylinder₀.inr_desc _ _ _
  have hZ₀Over : rZ₀ ≫ p = Z₀.ι ≫ z := by
    apply hCylinder₀.hom_ext
    · change (u₀ ≫ rZ₀) ≫ p = (u₀ ≫ Z₀.ι) ≫ z
      rw [hPrism₀, hu₀, Category.assoc, hPrismOver, CartesianMonoidalCategory.whiskerRight_fst_assoc]
      exact hH₀
    · change (j₀ ≫ rZ₀) ≫ p = (j₀ ≫ Z₀.ι) ≫ z
      rw [hTarget₀, hj₀, Category.assoc, hTargetOver]
      exact hr₀
  -- Adjoin the identity on the whole time-one face.
  let T := attachingSubcomplex z D τ
  let t := terminalFaceIn z D τ
  let b := boundaryIn z D τ
  have hPreimage : X₀ = D.preimage (τ ≫ z) := congrArg D.preimage hTimeOver.symm
  let e := Subcomplex.eqToIso hPreimage
  have he : e.hom ≫ (D.preimage (τ ≫ z)).ι = X₀.ι := Subcomplex.homOfLE_ι hPreimage.le
  have ht₀ : e.hom ≫ restrictedTerminalFace z D τ = SSet.ι₁ ≫ u₀ := by
    apply (cancel_mono Z₀.ι).1
    rw [Category.assoc, restrictedTerminalFace_ι, ← Category.assoc, he,
      Category.assoc, hu₀, SSet.ι₁_comp_assoc]
    rfl
  let : Mono τ := mono_terminalFace_of_isPushout hCylinder
  have hAttach : IsPushout X₀.ι (SSet.ι₁ ≫ u₀) t b :=
    (isPushout_attachingSubcomplex z D τ).flip.of_iso' e (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (he.trans (Category.comp_id _).symm) (ht₀.trans (Category.comp_id _).symm)
      (by simp [t]) (by simp [b])
  let g : (T : SSet.{u}) ⟶ X := hAttach.desc (𝟙 X) rZ₀ (by
    rw [Category.comp_id, Category.assoc, hPrism₀]
    exact h₁.symm)
  have ht : t ≫ g = 𝟙 X := hAttach.inl_desc _ _ _
  have hb : b ≫ g = rZ₀ := hAttach.inr_desc _ _ _
  obtain ⟨left, lower, hLeftEnd, hLeftSide, hLowerEnd, hLowerSide, sq, hLeftEquiv, hPrismEquiv⟩ :=
    exists_categoricalEquivalence_terminalPrismComparison X₀ hCylinder hCylinder₀ Z₀.ι
      hu₀.symm hAttach hf hf₀
  change t ≫ lower = τ at hLowerEnd
  have hLower : lower = T.ι := hAttach.hom_ext
    (hLowerEnd.trans (terminalFaceIn_ι z D τ).symm)
    (hLowerSide.trans (boundaryIn_ι z D τ).symm)
  let : Mono lower := by rw [hLower]; infer_instance
  -- Extend on the replacement prism and transfer that extension to the cylinder.
  have hTerm₀ : ((X₀ : SSet.{u}) ◁ terminalEndpoint.ι) ≫ H₀ = fst _ _ ≫ X₀.ι :=
    timeOne_eq_iff_terminalFace.1 h₁
  obtain ⟨K, _, hKSide, hKEnd, _⟩ := exists_cartesianHomotopy_of_terminalPrism hp
    X₀ p (𝟙 X) H₀ (Category.id_comp _) hH₀ (by simpa only [Category.comp_id] using hTerm₀) hCart
  have hKOne : SSet.ι₁ ≫ K = 𝟙 X := timeOne_eq_iff_terminalFace.2 hKEnd
  have hK : (X₀.unionProd terminalEndpoint).ι ≫ K = left ≫ g := by
    apply (isPushout_terminalPrism X₀).hom_ext
    · rw [terminalIn_ι_assoc, ← Category.assoc (terminalIn X₀), hLeftEnd, ht, hKOne]
    · rw [← Category.assoc, Subcomplex.unionProd.ι₂_ι, hKSide,
        ← Category.assoc, hLeftSide, Category.assoc, hb, hPrism₀]
  let : InnerFibration p := hp.innerFibration
  let : X.Quasicategory := quasicategory_of_innerFibration p
  obtain ⟨L, hL⟩ := (exists_extension_iff_of_categoricalEquivalences sq hLeftEquiv hPrismEquiv g).2 ⟨K, hK⟩
  have hRestrict : Z₀.ι ≫ L = rZ₀ := by rw [← hLowerSide, Category.assoc, hL, hb]
  -- The boundary contains every vertex of the base, which determines the map to it.
  have hOver : L ≫ p = z := by
    apply stdSimplex_hom_ext_of_boundary_pullback hn z
    apply (cancel_epi (D.preimageIsoPullback z).hom).1
    rw [Subcomplex.preimageIsoPullback_hom_fst_assoc, Subcomplex.preimageIsoPullback_hom_fst_assoc,
      ← Category.assoc, hRestrict]
    exact hZ₀Over
  let r := j ≫ L
  let H := u ≫ L
  have hSide : (X₀.ι ▷ (Δ[1] : SSet.{u})) ≫ H = H₀ := by
    rw [← Category.assoc, ← hu₀, Category.assoc, hRestrict, hPrism₀]
  refine ⟨r, H, ?_, ?_, ?_, ?_, ?_, hSide, ?_⟩
  · change (j ≫ L) ≫ p = q
    rw [Category.assoc, hOver, hTargetOver]
  · change (u ≫ L) ≫ p = fst _ _ ≫ p
    rw [Category.assoc, hOver, hPrismOver]
  · rw [← Category.assoc, hCylinder.w, Category.assoc]
  · rw [← Category.assoc]
    change τ ≫ L = 𝟙 X
    rw [← hLowerEnd, Category.assoc, hL, ht]
  · change Y₀.ι ≫ (j ≫ L) = r₀
    rw [← Category.assoc, ← hj₀, Category.assoc, hRestrict, hTarget₀]
  · have hCover (x : X _⦋0⦌) : ∃ (_ : Unit) (a : (X₀ : SSet.{u}) _⦋0⦌),
        X₀.ι.app (Opposite.op ⦋0⦌) a = x := by
      refine ⟨(), ⟨x, ?_⟩, rfl⟩
      change p.app (Opposite.op ⦋0⦌) x ∈ (boundary n).obj (Opposite.op ⦋0⦌)
      rw [SSet.boundary_obj_eq_univ 0 n hn]
      exact Set.mem_univ _
    apply (SimplicialSliceCylinder.forall_isCartesianEdge_vertical_iff_of_vertex_cover
      (fun _ : Unit ↦ X₀.ι) hCover p H (𝟙 _)).2
    intro _ a
    rw [hSide]
    exact hCart a

end

end HigherToposTheory
