module

public import HigherToposTheory.Chapter1.CoherentBoundaryPaths
public import HigherToposTheory.Chapter1.RealizedBooleanCube
public import HigherToposTheory.Chapter1.CoherentBoundaryImage
import all HigherToposTheory.Chapter2.NCategoryTruncation

/-!
# Realized coherent boundary hom spaces

The converse proof of
[HTT Proposition 5.3.1.15, April 9, 2017, printed p. 385](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=403)
uses the hom from the first to the last object of the coherent realization
of a simplex boundary. The map on that hom from the actual boundary
inclusion realizes to the inclusion of the boundary of the topological cube.
-/

public section

open CategoryTheory EnrichedCategory SSet
open scoped Simplicial Topology unitInterval

universe u

namespace HigherToposTheory.RealizedCoherentBoundary

open CoherentBoundary

noncomputable section

/-- The actual object of the coherent boundary realization with the given ordinal label. -/
def boundaryVertex (m : ℕ) (j : Fin (m + 2)) :
    coherentRealization.obj (∂Δ[m + 1] : SSet.{u}) :=
  (coherentBoundaryModelIso m).inv.obj ⟨ULift.up j⟩

/-- The coherent realization of the actual simplex boundary inclusion. -/
abbrev inclusion (m : ℕ) :
    coherentRealization.obj (∂Δ[m + 1] : SSet.{u}) ⟶ coherentRealization.obj (Δ[m + 1] : SSet.{u}) :=
  coherentRealization.map (boundary (m + 1)).ι

private theorem pathModel_inclusion (m : ℕ) :
    (coherentBoundaryModelIso.{u} m).inv ≫ coherentBoundaryToThickening m = pathInclusion m := by
  have h : (coherentBoundaryModelIso.{u} m).hom ≫ pathInclusion m =
      coherentBoundaryToThickening m := fromCoherentBoundary_comp m
  rw [← h, Iso.inv_hom_id_assoc]

/-- The actual boundary inclusion followed by the standard simplex model retains the ordinal label. -/
theorem boundaryVertex_label (m : ℕ) (j : Fin (m + 2)) :
    (coherentBoundaryToThickening m).obj (boundaryVertex.{u} m j) = ⟨ULift.up j⟩ :=
  congrArg (fun F : pathModel.{u} m ⟶ cosimplicialThickening.obj ⦋m + 1⦌ ↦
    F.obj ⟨ULift.up j⟩) (pathModel_inclusion m)

/-- The actual endpoint hom of the coherent boundary is the simplicial cube boundary. -/
def boundaryHomIso (m : ℕ) :
    (boundaryVertex.{u} m 0 ⟶[SSet.{u}] boundaryVertex m (Fin.last (m + 1))) ≅
      (simplicialCubeBoundary m : SSet.{u}) :=
  let e := (coherentBoundaryModelIso.{u} m).symm
  letI := EndpointChain.homMap_isIso e ⟨⊥⟩ ⟨⊤⟩
  (asIso (e.hom.map ⟨⊥⟩ ⟨⊤⟩)).symm ≪≫ endpointBoundaryIso m

private theorem simplexLabelEq (m : ℕ) :
    ((coherentBoundaryToThickening m).obj (boundaryVertex.{u} m 0) ⟶[SSet.{u}]
      (coherentBoundaryToThickening m).obj (boundaryVertex m (Fin.last (m + 1)))) =
    (SimplicialThickening.mk (⊥ : Vertices.{u} m) ⟶[SSet.{u}] SimplicialThickening.mk ⊤) :=
  congrArg₂ (fun a b : cosimplicialThickening.obj ⦋m + 1⦌ ↦ a ⟶[SSet.{u}] b)
    (boundaryVertex_label m 0) (boundaryVertex_label m (Fin.last (m + 1)))

/-- The actual hom between the images of the boundary endpoints in the simplex is the full cube. -/
def simplexHomIso (m : ℕ) :
    ((inclusion m).obj (boundaryVertex.{u} m 0) ⟶[SSet.{u}]
      (inclusion m).obj (boundaryVertex m (Fin.last (m + 1)))) ≅ simplicialCube.{u} m :=
  let e := coherentRealizationStdSimplexIso.{u}.app ⦋m + 1⦌
  let a := (inclusion m).obj (boundaryVertex.{u} m 0)
  let b := (inclusion m).obj (boundaryVertex.{u} m (Fin.last (m + 1)))
  letI := EndpointChain.homMap_isIso e a b
  asIso (e.hom.map a b) ≪≫ eqToIso (simplexLabelEq m) ≪≫ endpointCubeIso m

private theorem map_eq_of_eq {A B : SmallSimplicialCategory.{u}} {F G : A ⟶ B}
    (h : F = G) (a b : A) :
    F.map a b ≫ eqToHom (congrArg₂ (fun x y : B ↦ x ⟶[SSet.{u}] y)
      (congrArg (fun f : A ⟶ B ↦ f.obj a) h) (congrArg (fun f : A ⟶ B ↦ f.obj b) h)) =
      G.map a b := by
  subst G
  simp

set_option backward.isDefEq.respectTransparency false in
/-- The simplicial hom isomorphisms carry the actual boundary hom map to the cubical boundary inclusion. -/
theorem boundaryHomIso_ι (m : ℕ) :
    (boundaryHomIso.{u} m).hom ≫ (simplicialCubeBoundary m).ι =
      (inclusion m).map (boundaryVertex m 0) (boundaryVertex m (Fin.last (m + 1))) ≫
        (simplexHomIso m).hom := by
  let e := (coherentBoundaryModelIso.{u} m).symm
  let bMap := e.hom.map ⟨⊥⟩ ⟨⊤⟩
  let : IsIso bMap := EndpointChain.homMap_isIso e ⟨⊥⟩ ⟨⊤⟩
  apply (cancel_epi bMap).mp
  have left : bMap ≫ (boundaryHomIso.{u} m).hom ≫ (simplicialCubeBoundary m).ι =
      (endpointBoundaryIso.{u} m).hom ≫ (simplicialCubeBoundary m).ι := by
    let eMap := asIso bMap
    let f := (endpointBoundaryIso.{u} m).hom
    let j := (simplicialCubeBoundary.{u} m).ι
    change eMap.hom ≫ (eMap.inv ≫ f) ≫ j = f ≫ j
    exact (congrArg (eMap.hom ≫ ·) (Category.assoc eMap.inv f j)).trans
      (eMap.hom_inv_id_assoc (f ≫ j))
  have h := map_eq_of_eq (pathModel_inclusion.{u} m) ⟨⊥⟩ ⟨⊤⟩
  change (bMap ≫ ((inclusion m).map (boundaryVertex m 0) (boundaryVertex m (Fin.last (m + 1))) ≫
    (coherentRealizationStdSimplexIso.app ⦋m + 1⦌).hom.map _ _)) ≫
      eqToHom (simplexLabelEq m) = (pathInclusion m).map ⟨⊥⟩ ⟨⊤⟩ at h
  have right : (pathInclusion m).map ⟨⊥⟩ ⟨⊤⟩ ≫ (endpointCubeIso m).hom =
      bMap ≫ (inclusion m).map (boundaryVertex m 0) (boundaryVertex m (Fin.last (m + 1))) ≫
        (simplexHomIso m).hom := by
    simpa only [simplexHomIso, Iso.trans_hom, eqToIso.hom, asIso_hom, Category.assoc] using
      congrArg (· ≫ (endpointCubeIso.{u} m).hom) h.symm
  exact left.trans ((endpointBoundaryIso_ι.{u} m).trans right)

/-- The realized endpoint hom of the actual coherent boundary is the topological cube boundary. -/
def boundaryHomeo (m : ℕ) :
    |(boundaryVertex.{u} m 0 ⟶[SSet.{u}] boundaryVertex m (Fin.last (m + 1)))| ≃ₜ
      Cube.boundary (Fin m) :=
  (TopCat.homeoOfIso (toTop.mapIso (boundaryHomIso m))).trans (RealizedBooleanCube.boundaryHomeo m)

/-- The realized target endpoint hom of the actual coherent simplex is the topological cube. -/
def simplexHomeo (m : ℕ) :
    |((inclusion m).obj (boundaryVertex.{u} m 0) ⟶[SSet.{u}]
      (inclusion m).obj (boundaryVertex m (Fin.last (m + 1))))| ≃ₜ (I^(Fin m)) :=
  (TopCat.homeoOfIso (toTop.mapIso (simplexHomIso m))).trans (RealizedBooleanCube.homeo m)

/-- The realized hom map is exactly the actual inclusion of the topological cube boundary. -/
theorem boundaryHomeo_val (m : ℕ)
    (x : |(boundaryVertex.{u} m 0 ⟶[SSet.{u}] boundaryVertex m (Fin.last (m + 1)))|) :
    (boundaryHomeo m x).val =
      simplexHomeo m (toTop.map
        ((inclusion m).map (boundaryVertex m 0) (boundaryVertex m (Fin.last (m + 1)))) x) := by
  change (RealizedBooleanCube.boundaryHomeo m (toTop.map (boundaryHomIso m).hom x)).val =
    RealizedBooleanCube.homeo m (toTop.map (simplexHomIso m).hom (toTop.map _ x))
  rw [RealizedBooleanCube.boundaryHomeo_apply, ← toTop.map_comp_apply, boundaryHomIso_ι,
    toTop.map_comp_apply]

end

end HigherToposTheory.RealizedCoherentBoundary
