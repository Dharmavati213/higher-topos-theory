module

import HigherToposTheory.Chapter4.NecklaceMaps

/-!
Import checks for maps between necklaces.
The cube model in unit E2 of Hub #1871 needs the result that necklace maps hit all joints.
See `Examples/ThreeBeadJoints.lean` for witnesses.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open scoped Simplicial

universe u

namespace NecklaceMapsImportTests
noncomputable section

/-! ### Joints and beads -/

example (L : List ℕ) : IsNecklaceJoint L 0 ∧ IsNecklaceJoint L L.sum :=
  ⟨isNecklaceJoint_zero L, isNecklaceJoint_sum L⟩

-- The exposed definitions unfold outside the module.
example (L : List ℕ) (i j : ℕ) :
    InNecklaceBead L i j ↔ ∀ p, IsNecklaceJoint L p → ¬ (i < p ∧ p < j) :=
  Iff.rfl

/-! ### Simplices and vertices -/

example (L : List ℕ) (i : Fin (L.sum + 1)) :
    (necklaceVertex.{u} L i).1 = stdSimplex.obj₀Equiv.symm i :=
  rfl

example (L : List ℕ) : necklaceVertex.{u} L 0 = necklaceSubcomplexSrc L :=
  rfl

/-! ### Maps from necklaces to simplices -/

example (L : List ℕ) (N : ℕ) (g : (necklaceSubcomplex.{u} L : SSet.{u}) ⟶ Δ[N]) {d : ℕ}
    (x : (necklaceSubcomplex.{u} L : SSet.{u}) _⦋d⦌) (k : Fin (d + 1)) :
    g.app _ x k = necklaceVertexHom g (x.1 k) :=
  app_apply_eq_necklaceVertexFun g x k

example (L : List ℕ) (N : ℕ) (φ : Fin (L.sum + 1) →o Fin (N + 1)) :
    necklaceVertexHom ((necklaceSubcomplex.{u} L).ι ≫ stdSimplex.map (SimplexCategory.mkHom φ)) =
      φ :=
  rfl

/-! ### The classification -/

example (T T' : NecklaceShape.{u}) :
    (necklaceShape T ⟶ necklaceShape T') ≃ NecklaceVertexMap T T' :=
  necklaceShapeHomEquiv T T'

example {T T' : NecklaceShape.{u}} (φ : NecklaceVertexMap T T') :
    NecklaceVertexMap.ofHom (NecklaceVertexMap.toHom φ) = φ :=
  rfl

example {T T' : NecklaceShape.{u}} (f : necklaceShape T ⟶ necklaceShape T')
    (i : Fin (T.dim + 1)) :
    f.hom.app _ (necklaceVertex T.beads i) =
      necklaceVertex T'.beads (NecklaceVertexMap.ofHom f i) :=
  NecklaceVertexMap.hom_app_necklaceVertex f i

example {T T' : NecklaceShape.{u}} (f : necklaceShape T ⟶ necklaceShape T') :
    f.hom.app _ (necklaceSubcomplexSrc T.beads) = necklaceSubcomplexSrc T'.beads ∧
      f.hom.app _ (necklaceSubcomplexTgt T.beads) = necklaceSubcomplexTgt T'.beads :=
  ⟨NecklaceVertexMap.hom_app_necklaceSubcomplexSrc f,
    NecklaceVertexMap.hom_app_necklaceSubcomplexTgt f⟩

/-! ### Functoriality -/

example (T : NecklaceShape.{u}) :
    NecklaceVertexMap.ofHom (𝟙 (necklaceShape T)) = NecklaceVertexMap.id T :=
  rfl

example : InducedCategory DoublyPointedSSet.{u} necklaceShape ⥤ SimplexCategory :=
  necklaceVertexFunctor

example : necklaceVertexFunctor.{u}.Faithful :=
  inferInstance

example : necklaceFunctor.{u} ⟶ necklaceVertexFunctor ⋙ stdSimplex :=
  necklaceInclusionNatTrans

example (T : NecklaceShape.{u}) (h : 0 < T.dim) (i : Fin (T.dim + 1)) :
    NecklaceVertexMap.ofHom (necklaceToBead T h) i = i :=
  rfl

end

end NecklaceMapsImportTests

example : List Lean.Name := [
  ``HigherToposTheory.isNecklaceJoint_cons,
  ``HigherToposTheory.IsNecklaceJoint.le_sum,
  ``HigherToposTheory.inNecklaceBead_cons_iff,
  ``HigherToposTheory.InNecklaceBead.eq_or_eq_of_isNecklaceJoint,
  ``HigherToposTheory.mem_necklaceSubcomplex_iff,
  ``HigherToposTheory.ι_comp_stdSimplex_map_necklaceVertexHom,
  ``HigherToposTheory.NecklaceVertexMap.toHom_ofHom,
  ``HigherToposTheory.NecklaceVertexMap.exists_isNecklaceJoint_ofHom_eq,
  ``HigherToposTheory.NecklaceVertexMap.mono_hom_of_injective_ofHom,
  ``HigherToposTheory.NecklaceVertexMap.ofHom_comp,
  ``HigherToposTheory.necklaceToBead_hom_ι]
