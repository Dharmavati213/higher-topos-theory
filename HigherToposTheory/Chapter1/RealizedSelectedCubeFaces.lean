module

public import HigherToposTheory.Chapter1.RealizedBooleanCube
import all HigherToposTheory.Chapter1.RealizedBooleanCube

/-!
# Realizing unions of coordinate faces of Boolean cubes

The realization of a simplicial union of signed faces is the restriction of
the cube homeomorphism to the corresponding union of coordinate faces.
The earlier-coordinate boundary cylinder and its union with the lower last
face give the endpoint geometry used in HTT Proposition 5.3.1.15 (April 2017,
printed p. 385), with the lower face specified in Hub #2379.
-/

public section

open CategoryTheory SSet Simplicial
open scoped unitInterval Topology

universe u

namespace HigherToposTheory.RealizedBooleanCube

noncomputable section

variable {d : ℕ}

/-- The simplicial union of the selected faces. The sign is `false` for a
lower face and `true` for an upper face. -/
@[expose]
def selectedFaces (s : Set (Fin d × Bool)) : (simplicialCube.{u} d).Subcomplex :=
  ⨆ p ∈ s, face p.1 p.2

/-- The union of the selected coordinate faces of the topological cube. -/
@[expose]
def coordinateFaces (s : Set (Fin d × Bool)) : Set (Fin d → I) :=
  {x | ∃ p ∈ s, x p.1 = RealizedPrism.endpoint p.2}

/-- The actual realization of the union has exactly the selected coordinate
faces as its image under the cube comparison. -/
theorem range_selectedFaces (s : Set (Fin d × Bool)) :
    Set.range (toTop.map (selectedFaces.{u} s).ι) = (homeo d) ⁻¹' coordinateFaces s := by
  ext z
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨m, x, w, rfl⟩ := exists_realizationPoint y
    have hx : x.val ∈ (⨆ p ∈ s, face.{u} p.1 p.2).obj _ := x.prop
    simp only [Subfunctor.iSup_obj, Set.mem_iUnion] at hx
    obtain ⟨p, hp, hx⟩ := hx
    have hr : toTop.map (selectedFaces s).ι (realizationPoint x w) ∈
        Set.range (toTop.map (face p.1 p.2).ι) := by
      refine ⟨realizationPoint ⟨x.val, hx⟩ w, ?_⟩
      rw [realizationPoint_naturality, realizationPoint_naturality]
      rfl
    rw [range_face] at hr
    exact ⟨p, hp, hr⟩
  · rintro ⟨p, hp, hz⟩
    have hr : z ∈ Set.range (toTop.map (face.{u} p.1 p.2).ι) := by
      rw [range_face]
      exact hz
    obtain ⟨y, rfl⟩ := hr
    have hface : face.{u} p.1 p.2 ≤ selectedFaces s :=
      le_iSup_of_le p (le_iSup (fun _ : p ∈ s ↦ face p.1 p.2) hp)
    refine ⟨toTop.map (Subcomplex.homOfLE hface) y, ?_⟩
    rw [← toTop.map_comp_apply, Subcomplex.homOfLE_ι]

private def homeoOfRange (A : (simplicialCube.{u} d).Subcomplex) (T : Set (Fin d → I))
    (hA : Set.range (toTop.map A.ι) = (homeo d) ⁻¹' T) :
    |(A : SSet.{u})| ≃ₜ T := by
  let f (y : |(A : SSet.{u})|) : T :=
    ⟨homeo d (toTop.map A.ι y), by
      change toTop.map A.ι y ∈ (homeo d) ⁻¹' T
      rw [← hA]
      exact Set.mem_range_self y⟩
  have hf : Function.Bijective f := by
    refine ⟨fun x y h ↦ injective_realization A.ι ((homeo d).injective (congrArg Subtype.val h)), ?_⟩
    intro t
    have ht : (homeo d).symm t.val ∈ Set.range (toTop.map A.ι) := by
      rw [hA, Set.mem_preimage, Homeomorph.apply_symm_apply]
      exact t.prop
    obtain ⟨y, hy⟩ := ht
    exact ⟨y, Subtype.ext ((congrArg (homeo d) hy).trans ((homeo d).apply_symm_apply _))⟩
  letI := compactSpace_realization (A : SSet.{u})
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf)
    (((homeo d).continuous.comp (toTop.map A.ι).hom.continuous).subtype_mk _)

/-- The cube comparison restricted to the realization of the actual union. -/
def selectedFacesHomeo (s : Set (Fin d × Bool)) :
    |(selectedFaces.{u} s : SSet)| ≃ₜ coordinateFaces s :=
  homeoOfRange _ _ (range_selectedFaces s)

theorem selectedFacesHomeo_apply (s : Set (Fin d × Bool))
    (y : |(selectedFaces.{u} s : SSet)|) :
    (selectedFacesHomeo s y).val = homeo d (toTop.map (selectedFaces s).ι y) := by rfl

/-- Both signs in every coordinate preceding the last coordinate. -/
@[expose]
def earlierFaces (d : ℕ) : Set (Fin (d + 1) × Bool) :=
  Set.range (fun p : Fin d × Bool ↦ (p.1.castSucc, p.2))

/-- The union of the lower and upper faces in each earlier coordinate. -/
@[expose]
def boundaryCylinder (d : ℕ) : (simplicialCube.{u} (d + 1)).Subcomplex :=
  selectedFaces (earlierFaces d)

/-- The earlier-coordinate boundary cylinder with the lower last face added. -/
@[expose]
def boundaryCylinderWithLowerFace (d : ℕ) :
    (simplicialCube.{u} (d + 1)).Subcomplex :=
  boundaryCylinder d ⊔ simplicialCubeLowerFace (Fin.last d)

theorem boundaryCylinder_le_boundaryCylinderWithLowerFace (d : ℕ) :
    boundaryCylinder.{u} d ≤ boundaryCylinderWithLowerFace d := by
  exact le_sup_left

private theorem coordinateFaces_earlierFaces (d : ℕ) :
    coordinateFaces (earlierFaces d) =
      (Set.ofPred fun x : Fin (d + 1) → I ↦ Fin.init x ∈ Cube.boundary (Fin d)) := by
  ext x
  constructor
  · rintro ⟨p, ⟨⟨i, b⟩, rfl⟩, hx⟩
    refine ⟨i, ?_⟩
    cases b
    · exact Or.inl hx
    · exact Or.inr hx
  · rintro ⟨i, h | h⟩
    · exact ⟨(i.castSucc, false), ⟨(i, false), rfl⟩, h⟩
    · exact ⟨(i.castSucc, true), ⟨(i, true), rfl⟩, h⟩

/-- The range of the realized earlier-coordinate boundary cylinder. -/
theorem range_boundaryCylinder (d : ℕ) :
    Set.range (toTop.map (boundaryCylinder.{u} d).ι) =
      (homeo (d + 1)) ⁻¹' (Set.ofPred fun x : Fin (d + 1) → I ↦
        Fin.init x ∈ Cube.boundary (Fin d)) := by
  rw [boundaryCylinder, range_selectedFaces, coordinateFaces_earlierFaces]

private theorem selectedFaces_earlierFaces_union (d : ℕ) :
    selectedFaces.{u} (earlierFaces d ∪ {(Fin.last d, false)}) =
      boundaryCylinderWithLowerFace d := by
  simp only [boundaryCylinderWithLowerFace, boundaryCylinder, selectedFaces, iSup_union,
    iSup_singleton]
  rfl

private theorem coordinateFaces_earlierFaces_union (d : ℕ) :
    coordinateFaces (earlierFaces d ∪ {(Fin.last d, false)}) =
      (Set.ofPred fun x : Fin (d + 1) → I ↦
        Fin.init x ∈ Cube.boundary (Fin d) ∨ x (Fin.last d) = 0) := by
  ext x
  change (∃ p ∈ earlierFaces d ∪ {(Fin.last d, false)}, x p.1 = RealizedPrism.endpoint p.2) ↔ _
  simp only [Set.mem_union, Set.mem_singleton_iff, or_and_right, exists_or, exists_eq_left]
  change (x ∈ coordinateFaces (earlierFaces d) ∨ x (Fin.last d) = 0) ↔ _
  rw [coordinateFaces_earlierFaces]
  rfl

/-- The range of the realized cylinder with the last-coordinate-zero face. -/
theorem range_boundaryCylinderWithLowerFace (d : ℕ) :
    Set.range (toTop.map (boundaryCylinderWithLowerFace.{u} d).ι) =
      (homeo (d + 1)) ⁻¹' (Set.ofPred fun x : Fin (d + 1) → I ↦
        Fin.init x ∈ Cube.boundary (Fin d) ∨ x (Fin.last d) = 0) := by
  rw [← selectedFaces_earlierFaces_union, range_selectedFaces, coordinateFaces_earlierFaces_union]

/-- The realized earlier-coordinate boundary cylinder in cube coordinates. -/
def boundaryCylinderHomeo (d : ℕ) :
    |(boundaryCylinder.{u} d : SSet)| ≃ₜ
      ↥(Set.ofPred fun x : Fin (d + 1) → I ↦ Fin.init x ∈ Cube.boundary (Fin d)) :=
  homeoOfRange _ _ (range_boundaryCylinder d)

theorem boundaryCylinderHomeo_apply (d : ℕ)
    (y : |(boundaryCylinder.{u} d : SSet)|) :
    (boundaryCylinderHomeo d y).val = homeo (d + 1) (toTop.map (boundaryCylinder d).ι y) := by rfl

/-- The realized cylinder with the added lower face in cube coordinates. -/
def boundaryCylinderWithLowerFaceHomeo (d : ℕ) :
    |(boundaryCylinderWithLowerFace.{u} d : SSet)| ≃ₜ
      ↥(Set.ofPred fun x : Fin (d + 1) → I ↦
        Fin.init x ∈ Cube.boundary (Fin d) ∨ x (Fin.last d) = 0) :=
  homeoOfRange _ _ (range_boundaryCylinderWithLowerFace d)

theorem boundaryCylinderWithLowerFaceHomeo_apply (d : ℕ)
    (y : |(boundaryCylinderWithLowerFace.{u} d : SSet)|) :
    (boundaryCylinderWithLowerFaceHomeo d y).val =
      homeo (d + 1) (toTop.map (boundaryCylinderWithLowerFace d).ι y) := by rfl

/-- The inclusion of the cylinder into the enlarged union keeps the same
cube coordinates. -/
theorem boundaryCylinderWithLowerFaceHomeo_on_cylinder (d : ℕ)
    (y : |(boundaryCylinder.{u} d : SSet)|) :
    (boundaryCylinderWithLowerFaceHomeo d
      (toTop.map (Subcomplex.homOfLE (boundaryCylinder_le_boundaryCylinderWithLowerFace d)) y)).val =
        (boundaryCylinderHomeo d y).val := by
  rw [boundaryCylinderWithLowerFaceHomeo_apply, boundaryCylinderHomeo_apply,
    ← toTop.map_comp_apply, Subcomplex.homOfLE_ι]

end

end HigherToposTheory.RealizedBooleanCube
