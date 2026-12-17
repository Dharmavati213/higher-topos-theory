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

example (n : ℕ) (L : List ℕ) (p : ℕ) :
    IsNecklaceJoint (n :: L) p ↔ p = 0 ∨ (n ≤ p ∧ IsNecklaceJoint L (p - n)) :=
  isNecklaceJoint_cons n L p

example (L : List ℕ) : IsNecklaceJoint L 0 ∧ IsNecklaceJoint L L.sum :=
  ⟨isNecklaceJoint_zero L, isNecklaceJoint_sum L⟩

example (L : List ℕ) (p : ℕ) (h : IsNecklaceJoint L p) : p ≤ L.sum :=
  h.le_sum

-- The exposed definitions unfold outside the module.
example (L : List ℕ) (i j : ℕ) :
    InNecklaceBead L i j ↔ ∀ p, IsNecklaceJoint L p → ¬ (i < p ∧ p < j) :=
  Iff.rfl

example (n : ℕ) (L : List ℕ) (i j : ℕ) :
    InNecklaceBead (n :: L) i j ↔ j ≤ n ∨ (n ≤ i ∧ InNecklaceBead L (i - n) (j - n)) :=
  inNecklaceBead_cons_iff n L i j

example (L : List ℕ) {i j p : ℕ} (h : InNecklaceBead L i j) (hp : IsNecklaceJoint L p)
    (hi : i ≤ p) (hj : p ≤ j) : p = i ∨ p = j :=
  h.eq_or_eq_of_isNecklaceJoint hp hi hj

/-! ### Simplices and vertices -/

example (L : List ℕ) {d : ℕ} (x : (Δ[L.sum] : SSet.{u}) _⦋d⦌) :
    x ∈ (necklaceSubcomplex.{u} L).obj (op ⦋d⦌) ↔ InNecklaceBead L (x 0) (x (Fin.last d)) :=
  mem_necklaceSubcomplex_iff L x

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

example (L : List ℕ) (N : ℕ) (g : (necklaceSubcomplex.{u} L : SSet.{u}) ⟶ Δ[N]) :
    (necklaceSubcomplex L).ι ≫ stdSimplex.map (SimplexCategory.mkHom (necklaceVertexHom g)) = g :=
  ι_comp_stdSimplex_map_necklaceVertexHom g

example (L : List ℕ) (N : ℕ) (φ : Fin (L.sum + 1) →o Fin (N + 1)) :
    necklaceVertexHom ((necklaceSubcomplex.{u} L).ι ≫ stdSimplex.map (SimplexCategory.mkHom φ)) =
      φ :=
  rfl

/-! ### The classification -/

example (T T' : NecklaceShape.{u}) :
    (necklaceShape T ⟶ necklaceShape T') ≃ NecklaceVertexMap T T' :=
  necklaceShapeHomEquiv T T'

example {T T' : NecklaceShape.{u}} (f : necklaceShape T ⟶ necklaceShape T') :
    NecklaceVertexMap.toHom (NecklaceVertexMap.ofHom f) = f :=
  NecklaceVertexMap.toHom_ofHom f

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

-- Joints are hit.
example {T T' : NecklaceShape.{u}} (f : necklaceShape T ⟶ necklaceShape T')
    {p' : Fin (T'.dim + 1)} (hp' : IsNecklaceJoint T'.beads p') :
    ∃ p : Fin (T.dim + 1), IsNecklaceJoint T.beads p ∧ NecklaceVertexMap.ofHom f p = p' :=
  NecklaceVertexMap.exists_isNecklaceJoint_ofHom_eq f hp'

-- Injective vertex maps give monomorphisms.
example {T T' : NecklaceShape.{u}} (f : necklaceShape T ⟶ necklaceShape T')
    (hf : Function.Injective (NecklaceVertexMap.ofHom f)) : Mono f.hom :=
  NecklaceVertexMap.mono_hom_of_injective_ofHom f hf

/-! ### Functoriality -/

example {T T' T'' : NecklaceShape.{u}} (f : necklaceShape T ⟶ necklaceShape T')
    (g : necklaceShape T' ⟶ necklaceShape T'') :
    NecklaceVertexMap.ofHom (f ≫ g) =
      (NecklaceVertexMap.ofHom g).comp (NecklaceVertexMap.ofHom f) :=
  NecklaceVertexMap.ofHom_comp f g

example (T : NecklaceShape.{u}) :
    NecklaceVertexMap.ofHom (𝟙 (necklaceShape T)) = NecklaceVertexMap.id T :=
  rfl

example : InducedCategory DoublyPointedSSet.{u} necklaceShape ⥤ SimplexCategory :=
  necklaceVertexFunctor

example : necklaceVertexFunctor.{u}.Faithful :=
  inferInstance

example : necklaceFunctor.{u} ⟶ necklaceVertexFunctor ⋙ stdSimplex :=
  necklaceInclusionNatTrans

example (T : NecklaceShape.{u}) (h : 0 < T.dim) :
    (necklaceToBead T h).hom ≫ (necklaceInclusion (NecklaceShape.bead T.dim h)).hom =
      (necklaceInclusion T).hom :=
  necklaceToBead_hom_ι T h

example (T : NecklaceShape.{u}) (h : 0 < T.dim) (i : Fin (T.dim + 1)) :
    NecklaceVertexMap.ofHom (necklaceToBead T h) i = i :=
  rfl

end

end NecklaceMapsImportTests
