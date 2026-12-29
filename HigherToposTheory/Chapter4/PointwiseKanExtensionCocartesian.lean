module

public import HigherToposTheory.Chapter4.PointwiseKanExtensionAdjunction
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import HigherToposTheory.Chapter5.CartesianIntervalCorrespondence
import HigherToposTheory.Chapter2.FirstOuterHornEquivalences
import HigherToposTheory.Chapter2.LeftFibrationEquivalences
import LeanFormalizations.Quasicategories.FirstOuterHornFilling
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration
import LeanFormalizations.Quasicategories.PrefixPointJoinHornIntersection
import LeanFormalizations.Quasicategories.SimplicialSubcomplexPullbacks

/-!
# CoCartesian lifting for the strict Kan extension section

For the correspondence of the restriction, a cross edge determined by the
strict section projects to a degenerate edge in the restricted section
space. The first outer horn can therefore be filled in that space. On its
final-color face the lifting problem is the boundary problem of HTT
Lemma 4.3.2.12, with first vertex in the image of the Kan extension section.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift snd)
open LeanFormalizations.Quasicategories
  (boundaryFirstVertex functionSpaceDiagramPoint preimage_face_delta sectionSpace sectionSpaceRestriction)
open scoped Simplicial

universe u

namespace HigherToposTheory.PointwiseKanExtension

noncomputable section

open CartesianIntervalCorrespondence (colored coloredMap coloredMap_ι diagramOver)

/-- The actual section space over a fixed diagram is a quasicategory. -/
theorem quasicategory_sectionSpace_of_innerFibration {B D E : SSet.{u}}
    (p : D ⟶ E) [InnerFibration p] (G : B ⟶ E) :
    (sectionSpace p G).Quasicategory :=
  SSet.quasicategory_of_innerFibration (pullback.snd ((ihom B).map p) (functionSpaceDiagramPoint G))

private theorem simplex_app_vertex {m n : ℕ} (b : (Δ[n] : SSet.{u}) ⟶ Δ[1])
    (x : (Δ[n] : SSet.{u}) _⦋m⦌) (i : Fin (m + 1)) :
    (b.app (op ⦋m⦌) x) i = (SSet.yonedaEquiv b) (x i) := by
  have h := stdSimplex.map_objEquiv_op_apply (SSet.yonedaEquiv b) x
  rw [Equiv.symm_apply_apply] at h
  rw [← h]
  rfl

private theorem crossColoredSimplex (n : ℕ) (b : (Δ[0 + n + 2] : SSet.{u}) ⟶ Δ[1])
    (h₀ : (SSet.yonedaEquiv b) 0 = 0) (h₁ : (SSet.yonedaEquiv b) 1 = 1) :
    colored (Over.mk b) = stdSimplex.face {(0 : Fin (0 + n + 3))}ᶜ := by
  ext ⟨⟨m⟩⟩ x
  let y : (Δ[0 + n + 2] : SSet.{u}) _⦋m⦌ := x
  change b.app (op ⦋m⦌) y ∈ (stdSimplex.face {(1 : Fin 2)}).obj (op ⦋m⦌) ↔
    y ∈ (stdSimplex.face {(0 : Fin (0 + n + 3))}ᶜ).obj (op ⦋m⦌)
  rw [stdSimplex.mem_face_iff, stdSimplex.mem_face_iff]
  simp only [Finset.mem_compl, Finset.mem_singleton]
  constructor
  · intro h i hzero
    have h' := h i
    rw [simplex_app_vertex, hzero, h₀] at h'
    exact (by decide : (0 : Fin 2) ≠ 1) h'
  · intro h i
    rw [simplex_app_vertex]
    have hi : (1 : Fin (0 + n + 3)) ≤ y i := by
      change 1 ≤ (y i).val
      exact Nat.one_le_iff_ne_zero.mpr fun hz ↦ h i (Fin.ext hz)
    have hm := stdSimplex.monotone_apply (SSet.yonedaEquiv b) hi
    change (SSet.yonedaEquiv b) 1 ≤ (SSet.yonedaEquiv b) (y i) at hm
    rw [h₁] at hm
    exact (Fin.le_last _).antisymm hm

/-- Over a cross edge at the start of a simplex, the actual final-color
subcomplex is the facet opposite its initial vertex. -/
def crossColoredFaceIso (n : ℕ) (b : (Δ[0 + n + 2] : SSet.{u}) ⟶ Δ[1])
    (h₀ : (SSet.yonedaEquiv b) 0 = 0) (h₁ : (SSet.yonedaEquiv b) 1 = 1) :
    (Δ[0 + n + 1] : SSet.{u}) ≅ (colored (Over.mk b) : SSet.{u}) :=
  stdSimplex.faceSingletonComplIso 0 ≪≫ Subcomplex.eqToIso (crossColoredSimplex n b h₀ h₁).symm

@[reassoc (attr := simp)]
theorem crossColoredFaceIso_hom_ι (n : ℕ) (b : (Δ[0 + n + 2] : SSet.{u}) ⟶ Δ[1])
    (h₀ : (SSet.yonedaEquiv b) 0 = 0) (h₁ : (SSet.yonedaEquiv b) 1 = 1) :
    (crossColoredFaceIso n b h₀ h₁).hom ≫ (colored (Over.mk b)).ι = stdSimplex.δ 0 := by
  rw [crossColoredFaceIso, Iso.trans_hom, Category.assoc, Subcomplex.eqToIso, Subcomplex.homOfLE_ι,
    stdSimplex.faceSingletonComplIso_hom_ι]

private theorem firstHorn_preimage_finalFacet (n : ℕ) :
    (horn (0 + n + 2) 0 : (Δ[0 + n + 2] : SSet.{u}).Subcomplex).preimage
      (stdSimplex.δ (0 : Fin (0 + n + 3))) = boundary (0 + n + 1) := by
  rw [horn_eq_iSup, Subcomplex.preimage_iSup, boundary_eq_iSup]
  let f (i : Fin (0 + n + 3)) := (stdSimplex.face.{u} {i}ᶜ).preimage (stdSimplex.δ (0 : Fin (0 + n + 3)))
  let F (i : Fin (0 + n + 2)) := stdSimplex.face.{u} {i}ᶜ
  change (⨆ i : ({0}ᶜ : Set (Fin (0 + n + 3))), f i.val) = ⨆ i, F i
  have h (i : Fin (0 + n + 2)) : f i.succ = F i := by
    simpa only [f, F, Fin.succAbove_zero] using preimage_face_delta.{u} (0 : Fin (0 + n + 3)) i
  apply le_antisymm
  · refine iSup_le fun ⟨i, hi⟩ ↦ ?_
    refine Fin.cases (motive := fun i ↦ i ≠ 0 → f i ≤ ⨆ j, F j)
      (fun hzero ↦ (hzero rfl).elim) (fun j _ ↦ h j ▸ le_iSup F j) i hi
  · exact iSup_le fun j ↦ (h j) ▸
      le_iSup (fun i : ({0}ᶜ : Set (Fin (0 + n + 3))) ↦ f i.val) ⟨j.succ, Fin.succ_ne_zero j⟩

def firstHornFinalBoundary (n : ℕ) :
    (∂Δ[0 + n + 1] : SSet.{u}) ⟶ (Λ[0 + n + 2, 0] : SSet.{u}) :=
  (Subcomplex.eqToIso (firstHorn_preimage_finalFacet.{u} n).symm).hom ≫
    (horn (0 + n + 2) 0).fromPreimage (stdSimplex.δ (0 : Fin (0 + n + 3)))

@[reassoc (attr := simp)]
private theorem firstHornFinalBoundary_ι (n : ℕ) :
    firstHornFinalBoundary.{u} n ≫ (horn (0 + n + 2) 0).ι =
      (boundary (0 + n + 1)).ι ≫ stdSimplex.δ (0 : Fin (0 + n + 3)) := by
  rw [firstHornFinalBoundary, Category.assoc, Subcomplex.fromPreimage_ι,
    Subcomplex.eqToIso, Subcomplex.homOfLE_ι_assoc]

private theorem firstHornFinalBoundary_isPullback (n : ℕ) :
    IsPullback (firstHornFinalBoundary.{u} n) (boundary (0 + n + 1)).ι (horn (0 + n + 2) 0).ι
      (stdSimplex.δ (0 : Fin (0 + n + 3))) := by
  refine ((horn (0 + n + 2) 0).isPullback_fromPreimage (stdSimplex.δ (0 : Fin (0 + n + 3)))).of_iso'
    (Subcomplex.eqToIso (firstHorn_preimage_finalFacet.{u} n).symm)
    (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp only [Iso.refl_hom, Category.comp_id, firstHornFinalBoundary]
  · simp only [Iso.refl_hom, Category.comp_id, Subcomplex.eqToIso, Subcomplex.homOfLE_ι]
  · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
  · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]

private theorem firstHornColored_isPullback (n : ℕ) (b : (Δ[0 + n + 2] : SSet.{u}) ⟶ Δ[1]) :
    IsPullback (colored (Over.mk ((horn (0 + n + 2) 0).ι ≫ b))).ι
      (coloredMap (diagramOver (horn (0 + n + 2) 0).ι b))
      (horn (0 + n + 2) 0).ι (colored (Over.mk b)).ι := by
  let A := colored (Over.mk b)
  let H := horn (0 + n + 2) (0 : Fin (0 + n + 3))
  have hmap : coloredMap (diagramOver H.ι b) = A.fromPreimage H.ι := by
    apply (cancel_mono A.ι).1
    rw [coloredMap_ι]
    change (A.preimage H.ι).ι ≫ H.ι = A.fromPreimage H.ι ≫ A.ι
    rw [Subcomplex.fromPreimage_ι]
  rw [hmap]
  exact (A.isPullback_fromPreimage H.ι).flip

private theorem crossColoredHorn_isPullback (n : ℕ) (b : (Δ[0 + n + 2] : SSet.{u}) ⟶ Δ[1])
    (h₀ : (SSet.yonedaEquiv b) 0 = 0) (h₁ : (SSet.yonedaEquiv b) 1 = 1) :
    IsPullback (colored (Over.mk ((horn (0 + n + 2) 0).ι ≫ b))).ι
      (coloredMap (diagramOver (horn (0 + n + 2) 0).ι b) ≫ (crossColoredFaceIso n b h₀ h₁).inv)
      (horn (0 + n + 2) 0).ι (stdSimplex.δ (0 : Fin (0 + n + 3))) := by
  refine (firstHornColored_isPullback n b).of_iso' (Iso.refl _) (Iso.refl _) (crossColoredFaceIso n b h₀ h₁)
    (Iso.refl _) ?_ ?_ ?_ ?_
  · simp
  · simp
  · simp
  · simp

/-- The final-color subcomplex of the first horn, in the cross case, is
the boundary of the actual final-color facet. -/
def crossColoredBoundaryIso (n : ℕ) (b : (Δ[0 + n + 2] : SSet.{u}) ⟶ Δ[1])
    (h₀ : (SSet.yonedaEquiv b) 0 = 0) (h₁ : (SSet.yonedaEquiv b) 1 = 1) :
    (∂Δ[0 + n + 1] : SSet.{u}) ≅
      (colored (Over.mk ((horn (0 + n + 2) 0).ι ≫ b)) : SSet.{u}) :=
  IsPullback.isoIsPullback _ _ (firstHornFinalBoundary_isPullback n) (crossColoredHorn_isPullback n b h₀ h₁)

@[reassoc]
theorem crossColoredBoundaryIso_hom_ι (n : ℕ) (b : (Δ[0 + n + 2] : SSet.{u}) ⟶ Δ[1])
    (h₀ : (SSet.yonedaEquiv b) 0 = 0) (h₁ : (SSet.yonedaEquiv b) 1 = 1) :
    (crossColoredBoundaryIso n b h₀ h₁).hom ≫ (colored (Over.mk ((horn (0 + n + 2) 0).ι ≫ b))).ι =
      firstHornFinalBoundary n :=
  IsPullback.isoIsPullback_hom_fst _ _ (firstHornFinalBoundary_isPullback n)
    (crossColoredHorn_isPullback n b h₀ h₁)

@[reassoc]
theorem crossColoredBoundaryIso_hom_coloredMap (n : ℕ) (b : (Δ[0 + n + 2] : SSet.{u}) ⟶ Δ[1])
    (h₀ : (SSet.yonedaEquiv b) 0 = 0) (h₁ : (SSet.yonedaEquiv b) 1 = 1) :
    (crossColoredBoundaryIso n b h₀ h₁).hom ≫ coloredMap (diagramOver (horn (0 + n + 2) 0).ι b) =
      (boundary (0 + n + 1)).ι ≫ (crossColoredFaceIso n b h₀ h₁).hom := by
  apply (cancel_mono (crossColoredFaceIso n b h₀ h₁).inv).1
  simpa only [crossColoredBoundaryIso, Category.assoc, Iso.hom_inv_id, Category.comp_id] using
    IsPullback.isoIsPullback_hom_snd _ _ (firstHornFinalBoundary_isPullback n)
      (crossColoredHorn_isPullback n b h₀ h₁)

private theorem firstHornFinalBoundary_first (n : ℕ) :
    boundaryFirstVertexMap.{u} (0 + n) ≫ firstHornFinalBoundary n =
      stdSimplex.δ (0 : Fin 2) ≫ LeanFormalizations.Quasicategories.firstOuterHornInitialEdge n := by
  apply (cancel_mono (horn (0 + n + 2) 0).ι).1
  rw [Category.assoc, firstHornFinalBoundary_ι, ← Category.assoc, boundaryFirstVertexMap_ι,
    Category.assoc, LeanFormalizations.Quasicategories.firstOuterHornInitialEdge_ι]
  change stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋0 + n + 1⦌ 0) ≫
      stdSimplex.map (SimplexCategory.δ (0 : Fin (0 + n + 3))) =
    stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫
      stdSimplex.map (SimplexCategory.mkOfLe (0 : Fin (0 + n + 3)) 1 (Fin.zero_le _))
  rw [← stdSimplex.map_comp, ← stdSimplex.map_comp]
  congr 1
  apply SimplexCategory.Hom.ext _ _
  apply OrderHom.ext
  funext k
  fin_cases k
  rfl

private def finalVertexOverId :
    (Δ[0] : SSet.{u}) ⟶ (colored (Over.mk (𝟙 (Δ[1] : SSet.{u}))) : SSet.{u}) :=
  (stdSimplex.faceSingletonIso (1 : Fin 2)).hom ≫
    (Subcomplex.eqToIso (Subcomplex.preimage_id CartesianIntervalCorrespondence.final).symm).hom

@[reassoc (attr := simp)]
private theorem finalVertexOverId_ι :
    finalVertexOverId.{u} ≫ (colored (Over.mk (𝟙 (Δ[1] : SSet.{u})))).ι =
      stdSimplex.δ (0 : Fin 2) := by
  rw [finalVertexOverId, Category.assoc]
  change (stdSimplex.faceSingletonIso.{u} (1 : Fin 2)).hom ≫
    ((stdSimplex.face {(1 : Fin 2)}) : (Δ[1] : SSet.{u}).Subcomplex).ι = _
  exact stdSimplex.faceSingletonIso_one_hom_comp_ι_eq_δ

private theorem firstHorn_base_color (n : ℕ) (b : (Δ[0 + n + 2] : SSet.{u}) ⟶ Δ[1])
    (hb : LeanFormalizations.Quasicategories.firstOuterHornInitialEdge n ≫
      (horn (0 + n + 2) 0).ι ≫ b = 𝟙 _) :
    (SSet.yonedaEquiv b) 0 = 0 ∧ (SSet.yonedaEquiv b) 1 = 1 := by
  rw [← Category.assoc, LeanFormalizations.Quasicategories.firstOuterHornInitialEdge_ι] at hb
  have hi (i : Fin 2) := congrArg (fun f : (Δ[1] : SSet.{u}) ⟶ Δ[1] ↦ (SSet.yonedaEquiv f) i) hb
  constructor
  · have h := hi 0
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_map, simplex_app_vertex] at h
    exact h
  · have h := hi 1
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_map, simplex_app_vertex] at h
    exact h

private theorem crossColoredBoundaryIso_first (n : ℕ) (b : (Δ[0 + n + 2] : SSet.{u}) ⟶ Δ[1])
    (h₀ : (SSet.yonedaEquiv b) 0 = 0) (h₁ : (SSet.yonedaEquiv b) 1 = 1)
    (edge : Over.mk (𝟙 (Δ[1] : SSet.{u})) ⟶ Over.mk ((horn (0 + n + 2) 0).ι ≫ b))
    (hedge : edge.left = LeanFormalizations.Quasicategories.firstOuterHornInitialEdge n) :
    boundaryFirstVertexMap.{u} (0 + n) ≫ (crossColoredBoundaryIso n b h₀ h₁).hom =
      finalVertexOverId.{u} ≫ coloredMap edge := by
  apply (cancel_mono (colored (Over.mk ((horn (0 + n + 2) 0).ι ≫ b))).ι).1
  rw [Category.assoc, crossColoredBoundaryIso_hom_ι, firstHornFinalBoundary_first,
    Category.assoc, coloredMap_ι, finalVertexOverId_ι_assoc, hedge]

/-- With a strict section, precomposing the right cylinder supplies a
candidate left cylinder with the required two literal endpoint diagrams. -/
private def leftCylinderOfRight {C D : SSet.{u}}
    (M : IntervalCorrespondence C D) (g : D ⟶ C)
    (G : M.Cylinder (g ≫ M.sourceInclusion) M.targetInclusion)
    (s : C ⟶ D) (hs : s ≫ g = 𝟙 C) : M.Cylinder M.sourceInclusion (s ≫ M.targetInclusion) := by
  have hface (i : Fin 2) : IntervalCorrespondence.intervalFace C i ≫ s ▷ (Δ[1] : SSet.{u}) =
      s ≫ IntervalCorrespondence.intervalFace D i := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [IntervalCorrespondence.intervalFace]
    · simp [IntervalCorrespondence.intervalFace, SSet.comp_const]
  refine ⟨s ▷ (Δ[1] : SSet.{u}) ≫ G.hom, ?_, ?_, ?_⟩
  · simp [Category.assoc, G.over]
  · rw [← Category.assoc, hface, Category.assoc, G.atSource, ← Category.assoc, hs, Category.id_comp]
  · rw [← Category.assoc, hface, Category.assoc, G.atTarget]

private theorem leftCylinderOfRight_edge {C D : SSet.{u}}
    (M : IntervalCorrespondence C D) (g : D ⟶ C)
    (G : M.Cylinder (g ≫ M.sourceInclusion) M.targetInclusion)
    (s : C ⟶ D) (hs : s ≫ g = 𝟙 C) (x : C _⦋0⦌) :
    IntervalCorrespondence.intervalEdge x ≫ (leftCylinderOfRight M g G s hs).hom =
      IntervalCorrespondence.intervalEdge (s.app (op ⦋0⦌) x) ≫ G.hom := by
  change IntervalCorrespondence.intervalEdge x ≫ s ▷ (Δ[1] : SSet.{u}) ≫ G.hom = _
  rw [← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp [IntervalCorrespondence.intervalEdge, SSet.const_comp]
  · simp [IntervalCorrespondence.intervalEdge]

/-- A strict section is left adjoint once the corresponding forward edges
in the Cartesian correspondence of its right functor are coCartesian.
The associated left and right cylinders use the same interval map. -/
theorem isQuasicategoryLeftAdjoint_of_strictSection_edges {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (M : IntervalCorrespondence C D) [IsIso M.source] (hCart : IsCartesianFibration M.projection)
    (g : D ⟶ C) (G : M.Cylinder (g ≫ M.sourceInclusion) M.targetInclusion)
    (hG : ∀ y : D _⦋0⦌, IsCartesianEdge M.projection (IntervalCorrespondence.intervalEdge y ≫ G.hom))
    (s : C ⟶ D) (hs : s ≫ g = 𝟙 C)
    (hF : ∀ x : C _⦋0⦌, IsCocartesianEdge M.projection
      (IntervalCorrespondence.intervalEdge (s.app (op ⦋0⦌) x) ≫ G.hom)) :
    IsQuasicategoryLeftAdjoint s g := by
  let : InnerFibration M.projection := hCart.innerFibration
  have hLeft : M.IsAssociatedLeft s :=
    ⟨leftCylinderOfRight M g G s hs, fun x ↦ by
      rw [leftCylinderOfRight_edge]
      exact hF x⟩
  exact ⟨{ toIntervalCorrespondence := M
           sourceQuasicategory := inferInstance
           targetQuasicategory := inferInstance
           cartesian := hCart
           cocartesian := M.isCocartesianFibration_of_associatedLeft hLeft }, hLeft, ⟨G, hG⟩⟩

/-- A first outer horn with constant initial edge fills in a quasicategory.
This applies to the restricted section-space diagram of a cross-edge horn. -/
theorem exists_firstOuterHornExtension_of_const_initialEdge {C : SSet.{u}} [C.Quasicategory]
    (n : ℕ) (b : (Λ[0 + n + 2, 0] : SSet.{u}) ⟶ C) (x : C _⦋0⦌)
    (hx : firstOuterHornInitialEdge n ≫ b = SSet.const x) :
    ∃ F : (Δ[0 + n + 2] : SSet.{u}) ⟶ C, (horn (0 + n + 2) 0).ι ≫ F = b := by
  let e : (Δ[1] : SSet.{u}) ⟶ C := SSet.const x
  apply (isIso_homMk_iff_fillsFirstOuterHorns e).1 _ n b hx
  apply (isIso_homMk_iff_nonempty_invStruct _).2
  refine ⟨(Edge.InvStruct.invStructId x).ofEq ?_⟩
  rw [Edge.mk'_edge]
  change (Edge.id x).edge = SSet.yonedaEquiv (SSet.const x : (Δ[1] : SSet.{u}) ⟶ C)
  rw [← SSet.comp_const (stdSimplex.σ (0 : Fin 1)),
    stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
  rfl

/-- A boundary square for restriction fills when the boundary's actual first
vertex is a value of the section whose image is the pointwise extensions. -/
theorem hasLift_sectionSpaceRestriction_of_firstVertex_section
    {B D E : SSet.{u}} [B.Quasicategory] [D.Quasicategory] [E.Quasicategory]
    (P : ObjectProperty B.HomotopyCategory) (p : D ⟶ E) (G : B ⟶ E)
    (hp : SSet.categoricalFibrations p)
    (s : sectionSpace p ((fullSubcategory B P).ι ≫ G) ⟶ sectionSpace p G)
    (hImage : (SSet.mapHomotopyCategory s).essImage = pointwiseExtensionObjects P p G)
    (n : ℕ) {a : (∂Δ[n + 1] : SSet.{u}) ⟶ sectionSpace p G}
    {b : (Δ[n + 1] : SSet.{u}) ⟶ sectionSpace p ((fullSubcategory B P).ι ≫ G)}
    (sq : CommSq a (SSet.boundary (n + 1)).ι
      (sectionSpaceRestriction (fullSubcategory B P).ι p G) b)
    (x : (sectionSpace p ((fullSubcategory B P).ι ≫ G)) _⦋0⦌)
    (hx : a.app (op ⦋0⦌) (boundaryFirstVertex n) = s.app (op ⦋0⦌) x) : sq.HasLift := by
  have hObj : pointwiseExtensionObjects P p G (SSet.HomotopyCategory.mk (s.app (op ⦋0⦌) x)) := by
    rw [← hImage]
    exact (SSet.mapHomotopyCategory s).obj_mem_essImage (SSet.HomotopyCategory.mk x)
  have hPointwise := (mem_pointwiseExtensions_vertex P p G _).1
    ((mem_fullSubcategory_obj_zero (pointwiseExtensionObjects P p G) _).2 hObj)
  have hFamily := strictSectionVertexEquiv_parameter p G a (boundaryFirstVertex n)
  rw [← boundaryFamilyFirstVertex_eq, hx] at hFamily
  apply hasLift_sectionSpaceRestriction P n p G hp sq
  rw [← hFamily]
  exact hPointwise

open CartesianIntervalCorrespondence
  (Probe coloredMap_ι_assoc crossEdgeOver crossEdgeOver_base crossEdgeOver_label probeEquiv probeEquiv_ext
    probeEquiv_precomp_base probeEquiv_precomp_label totalOver)

set_option backward.isDefEq.respectTransparency false in
/-- In the actual interval correspondence of restriction, the cross edge
from a restricted diagram to its specified pointwise extension is
coCartesian. The final-color horn problem is the positive boundary lifting
problem for the original strict section spaces. -/
theorem isCocartesianEdge_pointwiseSection_crossEdge
    {B D E : SSet.{u}} [B.Quasicategory] [D.Quasicategory] [E.Quasicategory]
    (P : ObjectProperty B.HomotopyCategory) (p : D ⟶ E) (G : B ⟶ E)
    (hp : SSet.categoricalFibrations p)
    (s : sectionSpace p ((fullSubcategory B P).ι ≫ G) ⟶ sectionSpace p G)
    (hs : s ≫ sectionSpaceRestriction (fullSubcategory B P).ι p G = 𝟙 _)
    (hImage : (SSet.mapHomotopyCategory s).essImage = pointwiseExtensionObjects P p G)
    (x : (sectionSpace p ((fullSubcategory B P).ι ≫ G)) _⦋0⦌) :
    let r := sectionSpaceRestriction (fullSubcategory B P).ι p G
    IsCocartesianEdge (totalOver r).hom (crossEdgeOver r (s.app (op ⦋0⦌) x)).left := by
  let r := sectionSpaceRestriction (fullSubcategory B P).ι p G
  let W := sectionSpace p ((fullSubcategory B P).ι ≫ G)
  let y := s.app (op ⦋0⦌) x
  let z := crossEdgeOver r y
  let : InnerFibration p := ((SSet.categoricalFibrations_iff_innerFibration_and_liftsEquivalenceEdges p).1 hp).1
  let : W.Quasicategory := quasicategory_sectionSpace_of_innerFibration p _
  have hxy : r.app (op ⦋0⦌) y = x := by
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hs (op ⦋0⦌)) x
  refine (isCocartesianEdge_iff_hasLift_firstOuterHorn (totalOver r).hom z.left).2 ?_
  intro n d b sq he
  let H := horn (0 + n + 2) (0 : Fin (0 + n + 3))
  let j := LeanFormalizations.Quasicategories.firstOuterHornInitialEdge.{u} n
  let u := (Over.homMk d sq.w : Over.mk (H.ι ≫ b) ⟶ totalOver r)
  have hb : j ≫ H.ι ≫ b = 𝟙 _ := by
    rw [← sq.w, ← Category.assoc, he]
    exact Over.w z
  let edge := (Over.homMk j hb : Over.mk (𝟙 (Δ[1] : SSet.{u})) ⟶ Over.mk (H.ι ≫ b))
  have hEdgeOver : edge ≫ u = z := Over.OverMorphism.ext he
  let pr := probeEquiv r _ u
  have hBaseOnEdge : j ≫ pr.base = SSet.const x := by
    calc
      j ≫ pr.base = (probeEquiv r _ (edge ≫ u)).base := (probeEquiv_precomp_base r edge u).symm
      _ = SSet.const x := by rw [hEdgeOver, crossEdgeOver_base, hxy]
  have hj : firstOuterHornInitialEdge.{u} n = j := by
    apply (cancel_mono H.ι).1
    exact (firstOuterHornInitialEdge_ι n).trans
      (LeanFormalizations.Quasicategories.firstOuterHornInitialEdge_ι n).symm
  obtain ⟨U, hU⟩ := exists_firstOuterHornExtension_of_const_initialEdge n pr.base x (hj.symm ▸ hBaseOnEdge)
  obtain ⟨h₀, h₁⟩ := firstHorn_base_color n b hb
  let eFace := crossColoredFaceIso n b h₀ h₁
  let eBoundary := crossColoredBoundaryIso n b h₀ h₁
  let i := (boundary (0 + n + 1)).ι
  let A := colored (Over.mk b)
  let k := coloredMap (diagramOver H.ι b)
  let a := eBoundary.hom ≫ pr.label
  let c := eFace.hom ≫ A.ι ≫ U
  have hk : eBoundary.hom ≫ k = i ≫ eFace.hom := crossColoredBoundaryIso_hom_coloredMap n b h₀ h₁
  have hShape : CommSq a i r c := ⟨by
    calc
      a ≫ r = eBoundary.hom ≫ (colored (Over.mk (H.ι ≫ b))).ι ≫ pr.base := by
        change (eBoundary.hom ≫ pr.label) ≫ r = _
        rw [Category.assoc, ← pr.comm]
      _ = eBoundary.hom ≫ k ≫ A.ι ≫ U := by
        rw [coloredMap_ι_assoc (diagramOver H.ι b)]
        change eBoundary.hom ≫ (colored (Over.mk (H.ι ≫ b))).ι ≫ pr.base =
          eBoundary.hom ≫ (colored (Over.mk (H.ι ≫ b))).ι ≫ H.ι ≫ U
        rw [hU]
      _ = i ≫ c := by rw [← Category.assoc, hk, Category.assoc]⟩
  have hFirstMap : boundaryFirstVertexMap.{u} (0 + n) ≫ a = SSet.const y := by
    have hv := crossColoredBoundaryIso_first n b h₀ h₁ edge rfl
    calc
      boundaryFirstVertexMap (0 + n) ≫ a = finalVertexOverId ≫ coloredMap edge ≫ pr.label := by
        rw [← Category.assoc, hv, Category.assoc]
      _ = finalVertexOverId ≫ (probeEquiv r _ (edge ≫ u)).label := by
        rw [probeEquiv_precomp_label]
      _ = SSet.const y := by
        rw [hEdgeOver, crossEdgeOver_label, finalVertexOverId_ι_assoc, SSet.comp_const]
  have hFirst : a.app (op ⦋0⦌) (boundaryFirstVertex (0 + n)) = y := by
    have heq := congrArg SSet.yonedaEquiv hFirstMap
    simpa only [boundaryFirstVertexMap, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const,
      Equiv.apply_symm_apply] using heq
  obtain ⟨L⟩ := (hasLift_sectionSpaceRestriction_of_firstVertex_section P p G hp s hImage
    (0 + n) hShape x hFirst).exists_lift
  let F : Probe r (Over.mk b) := {
    base := U
    label := eFace.inv ≫ L.l
    comm := by
      change A.ι ≫ U = (eFace.inv ≫ L.l) ≫ r
      rw [Category.assoc, L.fac_right]
      change A.ι ≫ U = eFace.inv ≫ eFace.hom ≫ A.ι ≫ U
      rw [Iso.inv_hom_id_assoc] }
  let liftOver := (probeEquiv r (Over.mk b)).symm F
  have hF : probeEquiv r (Over.mk b) liftOver = F := (probeEquiv r (Over.mk b)).apply_symm_apply F
  have hext : diagramOver H.ι b ≫ liftOver = u := by
    apply probeEquiv_ext r
    · rw [probeEquiv_precomp_base, hF]
      exact hU
    · rw [probeEquiv_precomp_label, hF]
      apply (cancel_epi eBoundary.hom).1
      change eBoundary.hom ≫ k ≫ eFace.inv ≫ L.l = a
      rw [← Category.assoc, hk, Category.assoc, Iso.hom_inv_id_assoc, L.fac_left]
  exact ⟨⟨⟨liftOver.left, congrArg Over.Hom.left hext, Over.w liftOver⟩⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Proposition 4.3.2.17.** The strict pointwise Kan extension section
is left adjoint to the original fixed-base restriction. Both associated
functors come from the same Cartesian and coCartesian interval
correspondence with its actual endpoint fibers. -/
theorem pointwiseKanExtensionSection_isLeftAdjoint
    {B D E : SSet.{u}} [B.Quasicategory] [D.Quasicategory] [E.Quasicategory]
    (P : ObjectProperty B.HomotopyCategory) (p : D ⟶ E) (G : B ⟶ E)
    (hp : SSet.categoricalFibrations p)
    (s : sectionSpace p ((fullSubcategory B P).ι ≫ G) ⟶ sectionSpace p G)
    (hs : s ≫ sectionSpaceRestriction (fullSubcategory B P).ι p G = 𝟙 _)
    (hImage : (SSet.mapHomotopyCategory s).essImage = pointwiseExtensionObjects P p G) :
    IsQuasicategoryLeftAdjoint s (sectionSpaceRestriction (fullSubcategory B P).ι p G) := by
  let r := sectionSpaceRestriction (fullSubcategory B P).ι p G
  let : InnerFibration p := ((SSet.categoricalFibrations_iff_innerFibration_and_liftsEquivalenceEdges p).1 hp).1
  let : (sectionSpace p G).Quasicategory := quasicategory_sectionSpace_of_innerFibration p G
  let : (sectionSpace p ((fullSubcategory B P).ι ≫ G)).Quasicategory :=
    quasicategory_sectionSpace_of_innerFibration p _
  let M := CartesianIntervalCorrespondence.correspondence r
  let R := CartesianIntervalCorrespondence.associatedRightCylinder r
  exact isQuasicategoryLeftAdjoint_of_strictSection_edges M
    (CartesianIntervalCorrespondence.isCartesianFibration_correspondence r) r R
    (CartesianIntervalCorrespondence.associatedRightCylinder_edge_isCartesian r) s hs
    (fun x => by
      rw [CartesianIntervalCorrespondence.associatedRightCylinder_edge]
      exact isCocartesianEdge_pointwiseSection_crossEdge P p G hp s hs hImage x)

/-- When every restricted diagram admits a pointwise extension, the actual
fixed-base restriction has a strict left adjoint section. -/
theorem exists_pointwiseKanExtensionSection_leftAdjoint
    {B D E : SSet.{u}} [B.Quasicategory] [D.Quasicategory] [E.Quasicategory]
    (P : ObjectProperty B.HomotopyCategory) (p : D ⟶ E) (G : B ⟶ E)
    (hp : SSet.categoricalFibrations p) (h : HasPointwiseExtensions P p G) :
    ∃ s : sectionSpace p ((fullSubcategory B P).ι ≫ G) ⟶ sectionSpace p G,
      IsQuasicategoryLeftAdjoint s (sectionSpaceRestriction (fullSubcategory B P).ι p G) ∧
        s ≫ sectionSpaceRestriction (fullSubcategory B P).ι p G = 𝟙 _ ∧
        (SSet.mapHomotopyCategory s).essImage = pointwiseExtensionObjects P p G := by
  obtain ⟨s, hs, hImage⟩ := exists_pointwiseKanExtensionSection P p G hp h
  exact ⟨s, pointwiseKanExtensionSection_isLeftAdjoint P p G hp s hs hImage, hs, hImage⟩

end

end HigherToposTheory.PointwiseKanExtension
