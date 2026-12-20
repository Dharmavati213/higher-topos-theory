module

public import HigherToposTheory.Chapter5.LastHornCoherentPathImage
public import HigherToposTheory.Chapter5.LastHornCubeExtension
public import HigherToposTheory.Chapter2.TopologicalNerveCounit
public import HigherToposTheory.Chapter5.FilteredBoundaryHorns
public import HigherToposTheory.Chapter5.TopologicalNerveSmallLastHorns
public import HigherToposTheory.Chapter5.FilteredTopologicalCategories
public import HigherToposTheory.Chapter5.RealizedCoherentBoundary
public import LeanFormalizations.Quasicategories.FilteredBoundaryCones
import HigherToposTheory.Chapter1.CubeBoundaryExtension
import HigherToposTheory.Chapter1.RealizedOpenCells
import HigherToposTheory.Chapter1.TopologicalNerveQuasicategory
import all HigherToposTheory.Chapter2.NCategoryTruncation
import all HigherToposTheory.Chapter1.CoherentBoundaryPaths
import all HigherToposTheory.Chapter1.CubicalBoundaryLifting
import all HigherToposTheory.Chapter1.RealizedBooleanCube
import all HigherToposTheory.Chapter5.LastHornPathCategory
import all HigherToposTheory.Chapter5.LastHornCoherentPathImage

/-!
# Endpoint coordinates of the realized last horn

The restricted path hom from the first to the last vertex maps into the
earlier-coordinate boundary cylinder and the lower penultimate face of the
ambient cube. This is the face correction in
[Hub #2379](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/2379)
to the proof of HTT Proposition 5.3.1.15, printed p. 385.
-/

public section

open CategoryTheory EnrichedCategory Opposite SSet
open scoped Simplicial Topology MonoidalCategory

universe u v

namespace HigherToposTheory.LastHornPathCategory

open CoherentBoundary
open RealizedBooleanCube (boundaryCylinderWithLowerFace boundaryCylinderWithLowerFaceHomeo)

noncomputable section

private theorem interiorVertex_lt_penultimate_iff (m : ℕ) (i : Fin (m + 1)) :
    interiorVertex (ULift.up.{u} i) < penultimate m ↔ i.val < m := by
  change i.val + 1 < m + 1 ↔ i.val < m
  omega

private theorem interiorVertex_last (m : ℕ) :
    interiorVertex (ULift.up.{u} (Fin.last m)) = penultimate m := by
  apply ULift.ext
  apply Fin.ext
  rfl

private theorem mem_boundaryCylinder (m : ℕ) {q : SimplexCategoryᵒᵖ}
    (s : (simplicialCube.{u} (m + 1)).obj q) :
    s ∈ (RealizedBooleanCube.boundaryCylinder m).obj q ↔
      ∃ i : Fin m, ULift.up i.castSucc ∉ (s.obj (Fin.last _)) ∨
        ULift.up i.castSucc ∈ (s.obj 0) := by
  simp only [RealizedBooleanCube.boundaryCylinder, RealizedBooleanCube.selectedFaces,
    Subfunctor.iSup_obj, Set.mem_iUnion, RealizedBooleanCube.earlierFaces, Set.mem_range]
  constructor
  · rintro ⟨_, ⟨⟨i, b⟩, rfl⟩, h⟩
    cases b
    · exact ⟨i, Or.inl h⟩
    · exact ⟨i, Or.inr h⟩
  · rintro ⟨i, h | h⟩
    · exact ⟨_, ⟨(i, false), rfl⟩, h⟩
    · exact ⟨_, ⟨(i, true), rfl⟩, h⟩

private theorem extremeHom_preimage (m : ℕ) :
    pathHom (⊥ : Vertex.{u} m) ⊤ =
      (boundaryCylinderWithLowerFace m).preimage (endpointCubeIso.{u} (m + 1)).hom := by
  ext q x
  rw [mem_pathHom_extreme_iff, SSet.Subcomplex.preimage_obj]
  change _ ↔ (endpointCubeIso (m + 1)).hom.app q x ∈ (boundaryCylinderWithLowerFace m).obj q
  rw [RealizedBooleanCube.boundaryCylinderWithLowerFace, Subfunctor.max_obj, Set.mem_union,
    mem_boundaryCylinder]
  have hi (i : Fin m) :
      (ULift.up i.castSucc ∉ (((endpointCubeIso (m + 1)).hom.app q x).obj (Fin.last _)) ∨
        ULift.up i.castSucc ∈ (((endpointCubeIso (m + 1)).hom.app q x).obj 0)) ↔
      (interiorVertex (ULift.up i.castSucc) ∉ (x.obj (Fin.last _)).I ∨
        interiorVertex (ULift.up i.castSucc) ∈ (x.obj 0).I) :=
    or_congr (not_congr (endpointCubeIso_app_mem x _ _)) (endpointCubeIso_app_mem x _ _)
  have hp : penultimate m ∉ (x.obj (Fin.last _)).I ↔
      (endpointCubeIso (m + 1)).hom.app q x ∈ (simplicialCubeLowerFace (Fin.last m)).obj q := by
    rw [← interiorVertex_last]
    exact (not_congr (endpointCubeIso_app_mem x _ _)).symm
  refine or_congr ?_ hp
  constructor
  · rintro ⟨k, hk, hk', h⟩
    obtain ⟨i, rfl⟩ := exists_interiorVertex hk (hk'.trans (penultimate_lt_top.{u} m))
    have hlt := (interiorVertex_lt_penultimate_iff.{u} m i.down).mp hk'
    let j : Fin m := ⟨i.down.val, hlt⟩
    have hji : ULift.up j.castSucc = i := ULift.ext (Fin.ext rfl)
    exact ⟨j, (hi j).mpr (hji.symm ▸ h)⟩
  · rintro ⟨i, h⟩
    exact ⟨_, (interiorVertex_bounds (ULift.up i.castSucc)).1,
      (interiorVertex_lt_penultimate_iff.{u} m i.castSucc).mpr i.isLt, (hi i).mp h⟩

/-- The endpoint hom in the restricted path category is the actual
simplicial boundary cylinder with the lower face added. -/
def endpointIso (m : ℕ) :
    ((⟨⊥⟩ : PathModel.{u} m) ⟶[SSet.{u}] ⟨⊤⟩) ≅
      (boundaryCylinderWithLowerFace m : SSet.{u}) :=
  Subcomplex.eqToIso (extremeHom_preimage m) ≪≫
    subcomplexPreimageIso (endpointCubeIso (m + 1)) _

/-- The endpoint chart uses the same ambient coordinate map as the ordinal simplex. -/
theorem endpointIso_ι (m : ℕ) :
    (endpointIso.{u} m).hom ≫ (boundaryCylinderWithLowerFace m).ι =
      (inclusion m).map ⟨⊥⟩ ⟨⊤⟩ ≫ (endpointCubeIso (m + 1)).hom := by
  simp only [endpointIso, Iso.trans_hom, Category.assoc, subcomplexPreimageIso,
    subcomplexComparison_ι]
  rfl

/-- The realized endpoint hom has the corrected topological coordinate chart. -/
def endpointHomeo (m : ℕ) :
    |((⟨⊥⟩ : PathModel.{u} m) ⟶[SSet.{u}] ⟨⊤⟩)| ≃ₜ
      LastHornCubeExtension.cylinderWithLowerFace m :=
  (TopCat.homeoOfIso (toTop.mapIso (endpointIso m))).trans
    (boundaryCylinderWithLowerFaceHomeo m)

open LastHornCoherentPathLifts

/-- Every simplex in a restricted path hom has a lift to the actual
coherent last horn. -/
theorem toPathModel_map_epi (m : ℕ) (a b : coherentRealization.obj (Λ[m + 2, Fin.last (m + 2)] : SSet.{u})) :
    Epi ((toPathModel m).map a b) := by
  suffices ∀ q, Epi (((toPathModel m).map a b).app q) from NatTrans.epi_of_epi_app _
  intro q
  apply (epi_iff_surjective _).mpr
  intro y
  have h := range_toThickening_map m a b
  rw [← toPathModel_comp m] at h
  let A := pathHom ((toPathModel m).obj a).label ((toPathModel m).obj b).label
  change Subcomplex.range ((toPathModel m).map a b ≫ A.ι) = A at h
  have hy : y.val ∈ (Subcomplex.range ((toPathModel m).map a b ≫ A.ι)).obj q := by
    rw [h]
    exact y.prop
  obtain ⟨x, hx⟩ := hy
  exact ⟨x, Subtype.ext hx⟩

/-- The actual first-to-last horn hom maps onto the corrected simplicial
union, through the mounted restricted path model. -/
def actualEndpointMap (m : ℕ) (a b : coherentRealization.obj (Λ[m + 2, Fin.last (m + 2)] : SSet.{u}))
    (ha : ((toPathModel m).obj a).label = ⊥) (hb : ((toPathModel m).obj b).label = ⊤) :
    (a ⟶[SSet.{u}] b) ⟶ (boundaryCylinderWithLowerFace m : SSet.{u}) :=
  (toPathModel m).map a b ≫
    eqToHom (congrArg₂ (fun x y : Vertex.{u} m => (PathModel.mk x ⟶[SSet.{u}] PathModel.mk y)) ha hb) ≫
    (endpointIso m).hom

set_option backward.isDefEq.respectTransparency false in
theorem actualEndpointMap_epi (m : ℕ) (a b : coherentRealization.obj (Λ[m + 2, Fin.last (m + 2)] : SSet.{u})) (ha hb) :
    Epi (actualEndpointMap m a b ha hb) := by
  let : Epi ((toPathModel m).map a b) := toPathModel_map_epi m a b
  unfold actualEndpointMap
  infer_instance

private theorem endpointTransport (m : ℕ) (x y : Vertex.{u} m)
    (hx : x = ⊥) (hy : y = ⊤) :
    eqToHom (congrArg₂ (fun x y : Vertex.{u} m =>
      (PathModel.mk x ⟶[SSet.{u}] PathModel.mk y)) hx hy) ≫
      (inclusion m).map ⟨⊥⟩ ⟨⊤⟩ =
      (inclusion m).map ⟨x⟩ ⟨y⟩ ≫ eqToHom (congrArg₂ ambientHom hx hy) := by
  subst x
  subst y
  change 𝟙 _ ≫ (inclusion m).map ⟨⊥⟩ ⟨⊤⟩ = (inclusion m).map ⟨⊥⟩ ⟨⊤⟩ ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]

theorem toPathModel_obj_label (m : ℕ)
    (a : coherentRealization.obj (Λ[m + 2, Fin.last (m + 2)] : SSet.{u})) :
    ((toPathModel m).obj a).label = ((toThickening m).obj a).as :=
  congrArg (fun F : _ ⟶ cosimplicialThickening.obj ⦋m + 2⦌ => (F.obj a).as)
    (toPathModel_comp m)

set_option backward.isDefEq.respectTransparency false in
/-- The actual endpoint map followed by inclusion of the selected faces
is the original coherent horn map in the ambient cube coordinates. -/
theorem actualEndpointMap_ι (m : ℕ)
    (a b : coherentRealization.obj (Λ[m + 2, Fin.last (m + 2)] : SSet.{u}))
    (ha : ((toPathModel m).obj a).label = ⊥) (hb : ((toPathModel m).obj b).label = ⊤) :
    actualEndpointMap m a b ha hb ≫ (boundaryCylinderWithLowerFace m).ι =
      (toThickening m).map a b ≫
        eqToHom (congrArg₂ ambientHom ((toPathModel_obj_label m a).symm.trans ha)
          ((toPathModel_obj_label m b).symm.trans hb)) ≫ (endpointCubeIso (m + 1)).hom := by
  unfold actualEndpointMap
  simp only [Category.assoc, endpointIso_ι]
  have he := endpointTransport m _ _ ha hb
  rw [← Category.assoc (eqToHom _) ((inclusion m).map _ _) (endpointCubeIso _).hom, he]
  simp only [Category.assoc]
  let F := toPathModel m ≫ inclusion m
  let H := toThickening m
  have hFH : F = H := toPathModel_comp m
  let e : (F.obj a ⟶[SSet.{u}] F.obj b) = (H.obj a ⟶[SSet.{u}] H.obj b) :=
    congrArg (fun G : _ ⟶ cosimplicialThickening.obj ⦋m + 2⦌ =>
      G.obj a ⟶[SSet.{u}] G.obj b) hFH
  have he' : F.map a b ≫ eqToHom e = H.map a b := map_eq_of_functor_eq hFH a b
  let e' := congrArg₂ ambientHom ((toPathModel_obj_label m a).symm.trans ha)
    ((toPathModel_obj_label m b).symm.trans hb)
  change F.map a b ≫ eqToHom (congrArg₂ ambientHom ha hb) ≫ (endpointCubeIso _).hom =
    H.map a b ≫ eqToHom e' ≫ (endpointCubeIso _).hom
  rw [← he', Category.assoc, ← Category.assoc (eqToHom e), eqToHom_trans]

/-- On realization, every point of the corrected coordinate region is
represented by a point in the actual coherent horn hom. -/
theorem actualEndpointMap_realized_surjective (m : ℕ) (a b : coherentRealization.obj (Λ[m + 2, Fin.last (m + 2)] : SSet.{u}))
    (ha hb) : Function.Surjective (toTop.map (actualEndpointMap m a b ha hb)) := by
  let f := actualEndpointMap m a b ha hb
  let : Epi f := actualEndpointMap_epi m a b ha hb
  intro y
  obtain ⟨d, s, w, rfl⟩ := exists_realizationPoint y
  obtain ⟨t, rfl⟩ := (epi_iff_surjective (f.app (op ⦋d⦌))).mp inferInstance s
  exact ⟨realizationPoint t w, realizationPoint_naturality f t w⟩

open LeanFormalizations.Quasicategories (boundaryToLastHorn boundaryToLastHorn_comp_ι)

private abbrev prefixOrdinal (m : ℕ) :=
  cosimplicialThickening.{u}.map (SimplexCategory.δ (Fin.last (m + 2)))

private theorem prefixOrdinal_label (m : ℕ)
    (a : cosimplicialThickening.{u}.obj ⦋m + 1⦌) :
    ((prefixOrdinal m).obj a).as.down = a.as.down.castSucc := by
  change (Fin.last (m + 2)).succAbove a.as.down = _
  exact Fin.succAbove_last_apply _

private theorem mem_prefixEndpoint {m : ℕ} {x y : Vertex.{u} m} {q : SimplexCategoryᵒᵖ}
    (s : (ambientHom x y).obj q) (h : x = ⊥ ∧ y = penultimate m)
    (hs : ∃ k, (⊥ : Vertex.{u} m) < k ∧ k < penultimate m ∧
        (k ∉ (s.obj (Fin.last _)).I ∨ k ∈ (s.obj 0).I)) : s ∈ (pathHom x y).obj q := by
  obtain ⟨rfl, rfl⟩ := h
  exact (mem_pathHom_penultimate_iff m s).mpr hs

set_option backward.isDefEq.respectTransparency false in
private theorem prefixOrdinal_mem (m : ℕ) (a b : pathModel.{u} m) :
    Subcomplex.range ((pathInclusion m ≫ prefixOrdinal m).map a b) ≤
      pathHom ((prefixOrdinal m).obj ⟨a.as⟩).as ((prefixOrdinal m).obj ⟨b.as⟩).as := by
  rintro q _ ⟨s, rfl⟩
  let F := prefixOrdinal.{u} m
  let x := (F.obj ⟨a.as⟩).as
  let y := (F.obj ⟨b.as⟩).as
  have hy : y ≠ ⊤ := by
    intro h
    have hh := congrArg ULift.down h
    change ((prefixOrdinal m).obj ⟨b.as⟩).as.down = Fin.last (m + 2) at hh
    rw [prefixOrdinal_label] at hh
    exact (Fin.castSucc_lt_last b.as.down).ne hh
  by_cases h : x = ⊥ ∧ y = penultimate m
  · have ha : a.as = ⊥ := by
      apply ULift.ext
      apply Fin.castSucc_injective (m + 2)
      exact (prefixOrdinal_label m ⟨a.as⟩).symm.trans (congrArg ULift.down h.1)
    have hb : b.as = ⊤ := by
      apply ULift.ext
      apply Fin.castSucc_injective (m + 2)
      exact (prefixOrdinal_label m ⟨b.as⟩).symm.trans (congrArg ULift.down h.2)
    have ha' : a = ⟨⊥⟩ := congrArg (fun v => TauCeti.HornThickening.mk v) ha
    have hb' : b = ⟨⊤⟩ := congrArg (fun v => TauCeti.HornThickening.mk v) hb
    subst a
    subst b
    change (F.map ⟨⊥⟩ ⟨⊤⟩).app q s.val ∈ (pathHom x y).obj q
    -- Fixed and omitted earlier vertices remain fixed and omitted under the prefix inclusion.
    let t : ((SimplicialThickening.mk (⊥ : Vertices.{u} m)) ⟶[SSet.{u}] .mk ⊤).obj q := s.val
    have hs : t ∈ (TauCeti.hornHom (⊥ : Vertices.{u} m) ⊥ ⊤).obj q := s.prop
    rw [TauCeti.hornHom_bot_top, TauCeti.mem_hornPaths_iff] at hs
    let ι : Vertices.{u} m → Vertex.{u} m := (SimplexCategory.δ (Fin.last (m + 2))).toOrderHom.uliftMap
    have hi (v : Vertices.{u} m) : (ι v).down = v.down.castSucc := prefixOrdinal_label m ⟨v⟩
    have hinj : Function.Injective ι := fun v w e =>
      ULift.ext (Fin.castSucc_injective _ ((hi v).symm.trans ((congrArg ULift.down e).trans (hi w))))
    have hbounds (k : Vertices.{u} m) (hl : ⊥ < k) (hu : k < ⊤) :
        (⊥ : Vertex.{u} m) < ι k ∧ ι k < penultimate m := by
      change 0 < (ι k).down.val ∧ (ι k).down.val < m + 1
      rw [hi]
      exact ⟨hl, hu⟩
    apply mem_prefixEndpoint _ h
    rcases hs with ⟨k, hl, hu, _, hk⟩ | ⟨k, hl, hu, hk⟩
    · exact ⟨ι k, (hbounds k hl hu).1, (hbounds k hl hu).2,
        Or.inl (fun ⟨t, ht, htk⟩ => hk (hinj htk ▸ ht))⟩
    · exact ⟨ι k, (hbounds k hl hu).1, (hbounds k hl hu).2, Or.inr ⟨k, hk, rfl⟩⟩
  · rw [pathHom_eq_top h (fun he => hy he.2)]
    trivial

set_option backward.isDefEq.respectTransparency false in
/-- The boundary path category embeds in the old vertices of the last-horn
path category by the last ordinal coface. -/
def includeBoundary (m : ℕ) :
    pathModel.{u} m ⟶ EnrichedCat.of SSet.{u} (PathModel.{u} m) where
  obj a := ⟨((prefixOrdinal m).obj ⟨a.as⟩).as⟩
  map a b := Subcomplex.lift _ (prefixOrdinal_mem m a b)
  map_id a := by
    let F := pathInclusion.{u} m ≫ prefixOrdinal m
    change _ = Subcomplex.lift _ (range_id_le_pathHom (F.obj a).as)
    apply (cancel_mono (pathHom (F.obj a).as (F.obj a).as).ι).mp
    simp only [Category.assoc, Subcomplex.lift_ι]
    exact F.map_id a
  map_comp a b c := by
    let F := pathInclusion.{u} m ≫ prefixOrdinal m
    let A := pathHom (F.obj a).as (F.obj b).as
    let B := pathHom (F.obj b).as (F.obj c).as
    let D := pathHom (F.obj a).as (F.obj c).as
    let f : (a ⟶[SSet.{u}] b) ⟶ A := Subcomplex.lift _ (prefixOrdinal_mem m a b)
    let g : (b ⟶[SSet.{u}] c) ⟶ B := Subcomplex.lift _ (prefixOrdinal_mem m b c)
    let h : (a ⟶[SSet.{u}] c) ⟶ D := Subcomplex.lift _ (prefixOrdinal_mem m a c)
    let e := eComp SSet.{u} (F.obj a) (F.obj b) (F.obj c)
    let k : (A.toSSet ⊗ B.toSSet) ⟶ D :=
      Subcomplex.lift _ (range_comp_le_pathHom (F.obj a).as (F.obj b).as (F.obj c).as)
    apply (cancel_mono D.ι).mp
    change (eComp SSet.{u} a b c ≫ h) ≫ D.ι = ((f ⊗ₘ g) ≫ k) ≫ D.ι
    have hf : f ≫ A.ι = F.map a b := Subcomplex.lift_ι _ _
    have hg : g ≫ B.ι = F.map b c := Subcomplex.lift_ι _ _
    have hh : h ≫ D.ι = F.map a c := Subcomplex.lift_ι _ _
    have hk : k ≫ D.ι = (A.ι ⊗ₘ B.ι) ≫ e := Subcomplex.lift_ι _ _
    rw [Category.assoc, Category.assoc, hh, hk, ← Category.assoc,
      MonoidalCategory.tensorHom_comp_tensorHom, hf, hg]
    exact F.map_comp a b c

set_option backward.isDefEq.respectTransparency false in
private theorem includeBoundary_comp (m : ℕ) :
    includeBoundary.{u} m ≫ inclusion m = pathInclusion m ≫ prefixOrdinal m := by
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun a b => ?_
  rw [eqToHom_refl, Category.comp_id]
  exact Subcomplex.lift_ι _ (prefixOrdinal_mem m a b)

set_option backward.isDefEq.respectTransparency false in
/-- Restriction of the horn path comparison along the actual base boundary
is the prefix inclusion of the boundary path category. -/
theorem boundaryToLastHorn_toPathModel (m : ℕ) :
    coherentRealization.map (boundaryToLastHorn.{u} (m + 1)) ≫ toPathModel m =
      fromCoherentBoundary m ≫ includeBoundary m := by
  apply (cancel_mono (C := SmallSimplicialCategory.{u}) (inclusion m)).mp
  rw [Category.assoc, toPathModel_comp, Category.assoc, includeBoundary_comp,
    ← Category.assoc, fromCoherentBoundary_comp]
  unfold toThickening
  rw [← coherentRealization.map_comp_assoc, boundaryToLastHorn_comp_ι,
    coherentRealization.map_comp, Category.assoc, Category.assoc]
  exact congrArg (fun f => coherentRealization.map (boundary (m + 1)).ι ≫ f)
    (coherentRealizationStdSimplexIso.hom.naturality (SimplexCategory.δ (Fin.last (m + 2))))

end

end HigherToposTheory.LastHornPathCategory

namespace HigherToposTheory.TopologicalCategory

open RealizedCoherentBoundary
open LeanFormalizations.Quasicategories (boundaryToLastHorn)
open LastHornCubeExtension
open RealizedBooleanCube (boundaryCylinderWithLowerFace)

noncomputable section

/-- The actual endpoint Hom map of a topological coherent boundary, in
cube boundary coordinates. -/
def coherentBoundaryEndpointMap {C : TopologicalCategory.{u, v}} (d : ℕ)
    (F : EnrichedFunctor CompactlyGeneratedWeakHausdorff.{u}
      (topologicalCoherentRealization.obj (∂Δ[d + 1] : SSet.{u})) C) :
    C(Cube.boundary (Fin d), homSpace (F.obj (boundaryVertex d 0))
      (F.obj (boundaryVertex d (Fin.last (d + 1))))) :=
  (cgForgetToTop.map (F.map (boundaryVertex d 0) (boundaryVertex d (Fin.last (d + 1))))).hom.comp
    (ContinuousMap.ofClass (boundaryHomeo d).symm)

/-- The sphere clause supplies the endpoint map for the converse of HTT
Proposition 5.3.1.15. For a boundary of a simplex of dimension `n+2`, its
endpoint hom is the boundary of the `(n+1)`-cube, so the sphere is `Sⁿ`.
The resulting continuous map covers the earlier-coordinate boundary cylinder
and the face where the penultimate vertex has coordinate zero. -/
theorem IsFiltered.exists_lastHornEndpointExtension {C : TopologicalCategory.{u, v}}
    (h : C.IsFiltered) (n : ℕ)
    (F : EnrichedFunctor CompactlyGeneratedWeakHausdorff.{u}
      (topologicalCoherentRealization.obj (∂Δ[n + 2] : SSet.{u})) C) :
    let x := F.obj (boundaryVertex (n + 1) 0)
    let y := F.obj (boundaryVertex (n + 1) (Fin.last (n + 2)))
    ∃ (z : C) (p : homSpace y z)
      (G : C(|(boundaryCylinderWithLowerFace.{u} (n + 1) : SSet.{u})|, homSpace x z)),
      G.comp (realizedCylinderInclusion (n + 1)) =
        realizedBoundaryMap (n + 1) ((postcomposeHomSpace x p).comp
          (coherentBoundaryEndpointMap (n + 1) F)) := by
  let x := F.obj (boundaryVertex (n + 1) 0)
  let y := F.obj (boundaryVertex (n + 1) (Fin.last (n + 2)))
  let b := coherentBoundaryEndpointMap (n + 1) F
  let e := ContinuousMap.ofClass (CubeBoundarySphere.cubeBoundaryToSphere n).symm
  obtain ⟨z, p, p₀, hp⟩ := h.2 x y n (b.comp e)
  refine ⟨z, p, (exists_realized_extension_iff _).2 ?_⟩
  exact (CubeBoundarySphere.homotopic_const_iff_exists_cube_extension n
    ((postcomposeHomSpace x p).comp b)).mp ⟨p₀, hp⟩

set_option backward.isDefEq.respectTransparency false in
/-- For the converse of HTT Proposition 5.3.1.15, it suffices to extend
topological functors from the realized boundary path category to the realized
last-horn path category in dimensions at least two. The two smaller horns use
the common-target clause. -/
theorem IsFiltered.topologicalNerve_of_extend_boundaryPathModel
    {C : TopologicalCategory.{u, u}} (h : C.IsFiltered)
    (extend : ∀ (m : ℕ)
      (F : cgRealizationEnrichmentFunctor.obj (CoherentBoundary.pathModel.{u} (m + 1)) ⟶ C),
      ∃ G : cgRealizationEnrichmentFunctor.obj
          (EnrichedCat.of SSet.{u} (LastHornPathCategory.PathModel.{u} (m + 1))) ⟶ C,
        cgRealizationEnrichmentFunctor.map (LastHornPathCategory.includeBoundary (m + 1)) ≫ G = F) :
    HigherToposTheory.IsFiltered (topologicalNerve C) := by
  let := topologicalNerve_quasicategory C
  apply isFiltered_of_extend_boundaryToLastHorn
  intro n f
  cases n with
  | zero => exact extend_boundaryToLastHorn_zero h.nonempty f
  | succ n =>
    cases n with
    | zero =>
      refine extend_boundaryToLastHorn_one (fun x y => ?_) f
      obtain ⟨z, hz⟩ := h.1 2 (Fin.cases x (fun _ => y))
      exact ⟨z, hz 0, hz 1⟩
    | succ n =>
      let m := n + 1
      let R := coherentRealization.{u}
      let T := cgRealizationEnrichmentFunctor.{u}
      let adj := topologicalCoherentRealizationAdjunction.{u}
      let e := T.mapIso (coherentBoundaryModelIso.{u} m)
      let F := (adj.homEquiv _ C).symm f
      obtain ⟨G, hG⟩ := extend n (e.inv ≫ F)
      let E := T.map (LastHornCoherentPathLifts.toPathModel m) ≫ G
      refine ⟨(adj.homEquiv _ C) E, ?_⟩
      rw [← adj.homEquiv_naturality_left]
      have hr : topologicalCoherentRealization.map (boundaryToLastHorn (m + 1)) ≫ E = F := by
        change T.map (R.map (boundaryToLastHorn (m + 1))) ≫ (T.map _ ≫ G) = F
        rw [← T.map_comp_assoc, LastHornPathCategory.boundaryToLastHorn_toPathModel,
          T.map_comp, Category.assoc, hG]
        exact e.hom_inv_id_assoc _
      exact (congrArg (adj.homEquiv _ C) hr).trans (Equiv.apply_symm_apply _ _)

end

end HigherToposTheory.TopologicalCategory
