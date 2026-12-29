module

public import HigherToposTheory.Chapter2.NerveSimplices
public import HigherToposTheory.Chapter2.LeftFibrationEquivalences
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import LeanFormalizations.Quasicategories.CoherentIsomorphismExtensions

/-!
# The finite equivalence detector

The proof of [HTT Proposition 3.1.3.7(1)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=176)
(April 9, 2017, printed pp. 158–159) uses a quotient of the standard
tetrahedron. Two of its triangular faces are degeneracies of the same
edge. Maps out of this quotient specify exactly those tetrahedra. Its
distinguished edge has both inverse triangles in the quotient, and every
equivalence in a quasicategory extends along that edge.
-/

public section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.FiniteEquivalenceDetector

/-- The edge on the first two vertices of the standard tetrahedron. -/
abbrev initialEdge : (Δ[1] : SSet.{u}) ⟶ Δ[3] :=
  stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (3 : Fin 4)

private noncomputable abbrev faces : ((Δ[2] : SSet.{u}) ⨿ Δ[2]) ⟶ Δ[3] :=
  coprod.desc (stdSimplex.δ (1 : Fin 4)) (stdSimplex.δ (2 : Fin 4))

private noncomputable abbrev collapsedFaces : ((Δ[2] : SSet.{u}) ⨿ Δ[2]) ⟶ Δ[3] :=
  coprod.desc (stdSimplex.σ (0 : Fin 2) ≫ initialEdge) (stdSimplex.σ (1 : Fin 2) ≫ initialEdge)

/-- The finite quotient of the tetrahedron identifying each middle face
with the corresponding degeneracy of its first edge. -/
noncomputable def shape : SSet.{u} :=
  coequalizer faces.{u} collapsedFaces.{u}

/-- The map from the tetrahedron to its finite quotient. -/
noncomputable def quotient : (Δ[3] : SSet.{u}) ⟶ shape.{u} :=
  coequalizer.π faces.{u} collapsedFaces.{u}

instance : Epi quotient.{u} := by
  change Epi (coequalizer.π faces.{u} collapsedFaces.{u})
  infer_instance

instance : shape.{u}.Finite := SSet.finite_of_epi quotient

/-- The image of the first edge in the quotient. -/
noncomputable def edge : (Δ[1] : SSet.{u}) ⟶ shape.{u} :=
  initialEdge ≫ quotient

@[reassoc]
theorem faceOne_quotient :
    stdSimplex.δ (1 : Fin 4) ≫ quotient.{u} = stdSimplex.σ (0 : Fin 2) ≫ edge.{u} := by
  change stdSimplex.δ (1 : Fin 4) ≫ coequalizer.π faces.{u} collapsedFaces =
    stdSimplex.σ (0 : Fin 2) ≫ initialEdge ≫ coequalizer.π faces.{u} collapsedFaces
  have h := congrArg (coprod.inl ≫ ·) (coequalizer.condition faces.{u} collapsedFaces)
  simpa only [← Category.assoc, faces, collapsedFaces, coprod.inl_desc] using h

@[reassoc]
theorem faceTwo_quotient :
    stdSimplex.δ (2 : Fin 4) ≫ quotient.{u} = stdSimplex.σ (1 : Fin 2) ≫ edge.{u} := by
  change stdSimplex.δ (2 : Fin 4) ≫ coequalizer.π faces.{u} collapsedFaces =
    stdSimplex.σ (1 : Fin 2) ≫ initialEdge ≫ coequalizer.π faces.{u} collapsedFaces
  have h := congrArg (coprod.inr ≫ ·) (coequalizer.condition faces.{u} collapsedFaces)
  simpa only [← Category.assoc, faces, collapsedFaces, coprod.inr_desc] using h

/-- The universal property of the quotient, in terms of maps from the standard
tetrahedron satisfying the two degeneracy equations. -/
noncomputable def homEquiv (X : SSet.{u}) : (shape ⟶ X) ≃
    {σ : (Δ[3] : SSet.{u}) ⟶ X //
      stdSimplex.δ (1 : Fin 4) ≫ σ = stdSimplex.σ (0 : Fin 2) ≫ initialEdge ≫ σ ∧
      stdSimplex.δ (2 : Fin 4) ≫ σ = stdSimplex.σ (1 : Fin 2) ≫ initialEdge ≫ σ} where
  toFun g := ⟨quotient ≫ g, by
    constructor
    · simpa only [edge, Category.assoc] using faceOne_quotient_assoc g
    · simpa only [edge, Category.assoc] using faceTwo_quotient_assoc g⟩
  invFun σ := coequalizer.desc σ.1 (by
    apply coprod.hom_ext
    · rw [← Category.assoc, ← Category.assoc, coprod.inl_desc, coprod.inl_desc, Category.assoc]
      exact σ.2.1
    · rw [← Category.assoc, ← Category.assoc, coprod.inr_desc, coprod.inr_desc, Category.assoc]
      exact σ.2.2)
  left_inv g := by
    apply coequalizer.hom_ext
    exact coequalizer.π_desc _ _
  right_inv σ := Subtype.ext (coequalizer.π_desc _ _)

open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories

private abbrev middleEdge : (Δ[1] : SSet.{u}) ⟶ Δ[3] :=
  stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (3 : Fin 4)

private abbrev terminalEdge : (Δ[1] : SSet.{u}) ⟶ Δ[3] :=
  stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4)

private theorem middleEdge_face123 :
    stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) = middleEdge.{u} := by
  change stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫ stdSimplex.map (SimplexCategory.δ (0 : Fin 4)) = stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫ stdSimplex.map (SimplexCategory.δ (3 : Fin 4))
  simpa only [← Functor.map_comp] using
    (congrArg stdSimplex.map (by decide : SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4) =
      SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4)))

private theorem longEdge_face012 :
    stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.δ (3 : Fin 4) =
      stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (1 : Fin 4) := by
  change stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) ≫ stdSimplex.map (SimplexCategory.δ (3 : Fin 4)) = stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫ stdSimplex.map (SimplexCategory.δ (1 : Fin 4))
  simpa only [← Functor.map_comp] using
    (congrArg stdSimplex.map (by decide : SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4) =
      SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (1 : Fin 4)))

private theorem longEdge_face123 :
    stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) =
      stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (2 : Fin 4) := by
  change stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) ≫ stdSimplex.map (SimplexCategory.δ (0 : Fin 4)) = stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫ stdSimplex.map (SimplexCategory.δ (2 : Fin 4))
  simpa only [← Functor.map_comp] using
    (congrArg stdSimplex.map (by decide : SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4) =
      SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.δ (2 : Fin 4)))

private theorem terminalEdge_face023 :
    terminalEdge.{u} = stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (1 : Fin 4) := by
  change stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫ stdSimplex.map (SimplexCategory.δ (0 : Fin 4)) = stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫ stdSimplex.map (SimplexCategory.δ (1 : Fin 4))
  simpa only [← Functor.map_comp] using
    (congrArg stdSimplex.map (by decide : SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4) =
      SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.δ (1 : Fin 4)))

private theorem middleEdge_source :
    stdSimplex.δ (1 : Fin 2) ≫ middleEdge.{u} = stdSimplex.δ (0 : Fin 2) ≫ initialEdge := by
  change stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫ stdSimplex.map (SimplexCategory.δ (3 : Fin 4)) =
      stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫ stdSimplex.map (SimplexCategory.δ (3 : Fin 4))
  simpa only [← Functor.map_comp] using
    (congrArg stdSimplex.map (by decide : SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4) =
      SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4)))

private theorem middleEdge_target :
    stdSimplex.δ (0 : Fin 2) ≫ middleEdge.{u} =
      stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (1 : Fin 4) := by
  change stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫ stdSimplex.map (SimplexCategory.δ (3 : Fin 4)) =
      stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫ stdSimplex.map (SimplexCategory.δ (1 : Fin 4))
  simpa only [← Functor.map_comp] using
    (congrArg stdSimplex.map (by decide : SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4) =
      SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (1 : Fin 4)))

private theorem faceTwo_repeatSource :
    stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) =
      stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2) := by
  change stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫ stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) = stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) ≫ stdSimplex.map (SimplexCategory.δ (1 : Fin 2))
  simpa only [← Functor.map_comp] using
    (congrArg stdSimplex.map (by decide : SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) =
      SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (1 : Fin 2)))

private theorem faceZero_repeatTarget :
    stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
      stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (0 : Fin 2) := by
  change stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫ stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) = stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) ≫ stdSimplex.map (SimplexCategory.δ (0 : Fin 2))
  simpa only [← Functor.map_comp] using
    (congrArg stdSimplex.map (by decide : SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) =
      SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (0 : Fin 2)))

private theorem sourceFace_repeatSource :
    stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.σ (0 : Fin 1) = 𝟙 (Δ[0] : SSet.{u}) := by
  rw [← stdSimplex.map_id]
  change stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫
    stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) = stdSimplex.map (𝟙 ⦋0⦌)
  rw [← Functor.map_comp]
  rfl

private theorem finalFace_repeatSource :
    stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) := by
  rw [← stdSimplex.map_id]
  change stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫
    stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) = stdSimplex.map (𝟙 ⦋1⦌)
  rw [← Functor.map_comp]
  rfl

private def invStruct_of_tetrahedron {X : SSet.{u}} (t : (Δ[3] : SSet.{u}) ⟶ X)
    (h₁ : stdSimplex.δ (1 : Fin 4) ≫ t = stdSimplex.σ (0 : Fin 2) ≫ initialEdge ≫ t)
    (h₂ : stdSimplex.δ (2 : Fin 4) ≫ t = stdSimplex.σ (1 : Fin 2) ≫ initialEdge ≫ t) :
    (Edge.mk' (SSet.yonedaEquiv (initialEdge ≫ t))).InvStruct := by
  let f := initialEdge ≫ t
  let e := SSet.yonedaEquiv f
  have hSource : stdSimplex.δ (1 : Fin 2) ≫ middleEdge ≫ t = stdSimplex.δ (0 : Fin 2) ≫ f := by
    rw [← Category.assoc, middleEdge_source, Category.assoc]
  have hTarget : stdSimplex.δ (0 : Fin 2) ≫ middleEdge ≫ t = stdSimplex.δ (1 : Fin 2) ≫ f := by
    rw [← Category.assoc, middleEdge_target, Category.assoc, Category.assoc, h₁]
    rw [← Category.assoc (stdSimplex.δ (2 : Fin 3)), faceTwo_repeatSource, Category.assoc]
    rw [← Category.assoc, sourceFace_repeatSource, Category.id_comp]
  let g : Edge (X.δ 0 e) (X.δ 1 e) := Edge.mk (SSet.yonedaEquiv (middleEdge ≫ t))
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, hSource, stdSimplex.yonedaEquiv_δ_comp])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, hTarget, stdSimplex.yonedaEquiv_δ_comp])
  refine ⟨g, Edge.CompStruct.mk (SSet.yonedaEquiv (stdSimplex.δ (3 : Fin 4) ≫ t)) ?_ ?_ ?_,
    Edge.CompStruct.mk (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 4) ≫ t)) ?_ ?_ ?_⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
    rfl
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
    rfl
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, longEdge_face012, Category.assoc, h₁,
      ← Category.assoc, faceTwo_repeatSource, Category.assoc, stdSimplex.yonedaEquiv_σ_comp,
      stdSimplex.yonedaEquiv_δ_comp]
    rfl
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, middleEdge_face123]
    rfl
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, ← terminalEdge, terminalEdge_face023,
      Category.assoc, h₁, ← Category.assoc]
    rw [finalFace_repeatSource, Category.id_comp]
    rfl
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, longEdge_face123, Category.assoc, h₂,
      ← Category.assoc, faceZero_repeatTarget, Category.assoc, stdSimplex.yonedaEquiv_σ_comp,
      stdSimplex.yonedaEquiv_δ_comp]
    rfl

/-- The distinguished edge already has both inverse triangles in the quotient. -/
noncomputable def edgeInvStruct : (Edge.mk' (SSet.yonedaEquiv edge.{u})).InvStruct :=
  invStruct_of_tetrahedron quotient faceOne_quotient faceTwo_quotient

private abbrev walkingTetrahedron : (Δ[3] : SSet.{u}) ⟶ coherentIso.{u} :=
  NerveSimplices.tetrahedron WalkingIso.iso.hom WalkingIso.iso.inv WalkingIso.iso.hom

private theorem walkingTetrahedron_initialEdge :
    initialEdge ≫ walkingTetrahedron.{u} = SSet.yonedaEquiv.symm coherentIso.hom.edge := by
  rw [initialEdge, Category.assoc, NerveSimplices.tetrahedron_face012, NerveSimplices.triangle_face01]
  rfl

private theorem walkingTetrahedron_faceOne :
    stdSimplex.δ (1 : Fin 4) ≫ walkingTetrahedron.{u} =
      stdSimplex.σ (0 : Fin 2) ≫ initialEdge ≫ walkingTetrahedron := by
  rw [NerveSimplices.tetrahedron_face023, Iso.hom_inv_id, walkingTetrahedron_initialEdge,
    stdSimplex.σ_comp_yonedaEquiv_symm]
  apply congrArg SSet.yonedaEquiv.symm
  refine ComposableArrows.ext₂ ?_ ?_ ?_ ?_ ?_ <;> rfl

private theorem walkingTetrahedron_faceTwo :
    stdSimplex.δ (2 : Fin 4) ≫ walkingTetrahedron.{u} =
      stdSimplex.σ (1 : Fin 2) ≫ initialEdge ≫ walkingTetrahedron := by
  rw [NerveSimplices.tetrahedron_face013, Iso.inv_hom_id, walkingTetrahedron_initialEdge,
    stdSimplex.σ_comp_yonedaEquiv_symm]
  apply congrArg SSet.yonedaEquiv.symm
  refine ComposableArrows.ext₂ ?_ ?_ ?_ ?_ ?_ <;> rfl

/-- The quotient maps to the walking isomorphism by the alternating tetrahedron. -/
noncomputable def toCoherentIso : shape.{u} ⟶ coherentIso.{u} :=
  (homEquiv coherentIso).symm
    ⟨walkingTetrahedron, walkingTetrahedron_faceOne, walkingTetrahedron_faceTwo⟩

@[reassoc]
theorem edge_toCoherentIso :
    edge.{u} ≫ toCoherentIso = SSet.yonedaEquiv.symm coherentIso.hom.edge := by
  have h : quotient ≫ toCoherentIso = walkingTetrahedron.{u} := by
    exact congrArg Subtype.val ((homEquiv coherentIso).apply_symm_apply
      ⟨walkingTetrahedron, walkingTetrahedron_faceOne, walkingTetrahedron_faceTwo⟩)
  rw [edge, Category.assoc, h, walkingTetrahedron_initialEdge]

/-- An edge of a quasicategory is an equivalence exactly when it extends
over the finite quotient, with its original edge prescribed. -/
theorem isIso_homMk_iff_extends {X : SSet.{u}} [X.Quasicategory]
    (f : (Δ[1] : SSet.{u}) ⟶ X) :
    IsIso (homMk (Edge.mk' (SSet.yonedaEquiv f))) ↔
      ∃ g : shape.{u} ⟶ X, edge ≫ g = f := by
  rw [isIso_homMk_iff_nonempty_invStruct]
  constructor
  · intro h
    obtain ⟨g, hg⟩ := (nonempty_invStruct_iff_exists_coherentIso_extension f).1 h
    exact ⟨toCoherentIso ≫ g, edge_toCoherentIso_assoc g |>.trans hg⟩
  · rintro ⟨g, hg⟩
    refine ⟨(edgeInvStruct.map g).ofEq ?_⟩
    rw [Edge.map_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_comp, hg, Edge.mk'_edge]

end HigherToposTheory.FiniteEquivalenceDetector
