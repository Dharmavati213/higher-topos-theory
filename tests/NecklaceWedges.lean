import HigherToposTheory

/-!
Root-import regressions for necklace wedges and the wedge functor on the categories of necklaces
(hub issue #1903, unit C of tracker #1871). Run with
`lake env lean -DwarningAsError=true tests/NecklaceWedges.lean` after building the Book.

* `Δ[1] ∨ Δ[1]` is the concatenation of two one-bead shapes, and it is the pushout of two edges.
* The wedge of the edges `0 → 1` and `1 → 2` of `Δ[2]` is the inclusion of `Δ[1] ∨ Δ[1]` into
  `Δ[2]`.
* The empty necklace is a unit for the wedge, on shapes, on maps and for the wedge functor.
* Three necklaces wedge associatively, and the unitors and the associator satisfy the triangle
  and pentagon identities.
-/

open CategoryTheory Limits SSet Opposite
open HigherToposTheory HigherToposTheory.NecklaceShape
open SimplexCategory (subinterval)
open scoped Simplicial

universe u

namespace NecklaceWedgesTests
noncomputable section

/-! ### Concatenation -/

/-- The edge `Δ[1]` as a one-bead shape. -/
abbrev I₁ : NecklaceShape.{u} :=
  .bead 1 one_pos

-- `Δ[1] ∨ Δ[1]` has the beads `1, 1` and lies in `Δ[2]`.
example : (I₁.{u}.append I₁).beads = [1, 1] :=
  rfl

example : (I₁.{u}.append I₁).dim = 2 :=
  rfl

example : I₁.{u}.append I₁ = .cons 1 one_pos I₁ :=
  rfl

-- Dimensions add, the empty shape is a unit and concatenation is associative.
example (T T' : NecklaceShape.{u}) : (T.append T').dim = T.dim + T'.dim :=
  dim_append T T'

example (T : NecklaceShape.{u}) : nil.append T = T :=
  rfl

example (T : NecklaceShape.{u}) : T.append nil = T :=
  append_nil T

example (T₁ T₂ T₃ : NecklaceShape.{u}) :
    (T₁.append T₂).append T₃ = T₁.append (T₂.append T₃) :=
  append_assoc T₁ T₂ T₃

-- `Δ[1] ∨ Δ[1]` is the pushout of two edges along the joint.
example : IsPushout (SSet.const (necklaceShape I₁.{u}).tgt : (Δ[0] : SSet.{u}) ⟶ _)
    (SSet.const (necklaceShape I₁.{u}).src) (wedgeInl I₁ I₁) (wedgeInr I₁ I₁) :=
  isPushout_wedge I₁ I₁

-- The parts of the wedge meet in the joint.
example : (wedgeInl I₁.{u} I₁).app (op ⦋0⦌) (necklaceShape I₁).tgt =
    (wedgeInr I₁ I₁).app (op ⦋0⦌) (necklaceShape I₁).src :=
  wedgeInl_app_tgt I₁ I₁

-- The list-level statement holds for any bead dimensions, zeros included.
example : IsPushout (SSet.const (necklaceSubcomplexTgt [2, 0]) : (Δ[0] : SSet.{u}) ⟶ _)
    (SSet.const (necklaceSubcomplexSrc [0, 3])) (necklaceAppendInl [2, 0] [0, 3])
    (necklaceAppendInr [2, 0] [0, 3]) :=
  isPushout_necklaceSubcomplex_append [2, 0] [0, 3]

/-! ### The wedge of two edges of `Δ[2]` -/

/-- The vertex `i` of `Δ[2]`. -/
abbrev v (i : Fin 3) : (Δ[2] : SSet.{u}) _⦋0⦌ :=
  stdSimplex.obj₀Equiv.symm i

/-- The edge `[k, k + 1]` of `Δ[2]`, as a doubly pointed map from the one-bead necklace. -/
def edge (k : Fin 2) : necklaceShape I₁.{u} ⟶ ⟨Δ[2], v k.castSucc, v k.succ⟩ :=
  necklaceInclusion I₁ ≫ DoublyPointedSSet.homMk (stdSimplex.map (subinterval k 1 (by omega)))
    (by fin_cases k <;> rfl) (by fin_cases k <;> rfl)

/-- The wedge of the edges `0 → 1` and `1 → 2` of `Δ[2]`. -/
abbrev edgeWedge : necklaceShape (I₁.{u}.append I₁) ⟶ ⟨Δ[2], v 0, v 2⟩ :=
  wedgeDesc (edge 0) (edge 1)

-- It restricts to the two edges.
example : wedgeInl I₁ I₁ ≫ edgeWedge.{u}.hom = (edge 0).hom :=
  wedgeInl_wedgeDesc_hom _ _

example : wedgeInr I₁ I₁ ≫ edgeWedge.{u}.hom = (edge 1).hom :=
  wedgeInr_wedgeDesc_hom _ _

-- It is the inclusion of the necklace `Δ[1] ∨ Δ[1]` into `Δ[2]`.
example : edgeWedge.{u}.hom = (necklaceInclusion (I₁.append I₁)).hom :=
  congrArg DoublyPointedSSet.Hom.hom (eq_wedgeDesc (φ := necklaceInclusion (I₁.append I₁))
    (f := edge 0) (g := edge 1) rfl rfl).symm

-- Wedging maps of necklaces is functorial and compatible with the wedge.
example (u u' : necklaceShape I₁.{u} ⟶ necklaceShape I₁) :
    wedgeMap u u' ≫ edgeWedge = wedgeDesc (u ≫ edge 0) (u' ≫ edge 1) :=
  wedgeMap_wedgeDesc _ _ _ _

example : wedgeMap (𝟙 (necklaceShape I₁.{u})) (𝟙 (necklaceShape I₁)) = 𝟙 _ :=
  wedgeMap_id _ _

/-! ### Units -/

-- The left unitor of the wedge is inverse to the inclusion of the second part.
example (T : NecklaceShape.{u}) : (nilWedgeIso T).inv.hom = wedgeInr nil T :=
  nilWedgeIso_inv_hom T

example (T : NecklaceShape.{u}) : (wedgeNilIso T).inv.hom = wedgeInl T nil :=
  wedgeNilIso_inv_hom T

-- Wedging the first edge with the empty necklace at either end gives the first edge back.
example : (nilWedgeIso I₁.{u}).hom ≫ edge 0 = wedgeDesc (nilPoint _ (v 0)) (edge 0) :=
  nilWedgeIso_hom_comp _

example : (wedgeNilIso I₁.{u}).hom ≫ edge 0 = wedgeDesc (edge 0) (nilPoint _ (v 1)) :=
  wedgeNilIso_hom_comp _

/-- The edge `0 → 1` as an object of `Nec(Δ[2], 0, 1)`. -/
abbrev edgeNec : ShapedOver necklaceShape ⟨(Δ[2] : SSet.{u}), v 0, v 1⟩ :=
  ShapedOver.mk I₁ (edge 0)

-- The wedge functor on the two edges.
example : ((necklaceWedgeFunctor _ (v 0) (v 1) (v 2)).obj
    (edgeNec.{u}, ShapedOver.mk I₁ (edge 1))).arrow = edgeWedge :=
  rfl

-- The unitors of the wedge functor at the edge.
example : ((necklaceWedgeLeftUnitor _ (v 0) (v 1)).hom.app edgeNec.{u}).hom.left =
    (nilWedgeIso I₁).hom :=
  necklaceWedgeLeftUnitor_hom_app_hom_left _

example : ((necklaceWedgeRightUnitor _ (v 0) (v 1)).hom.app edgeNec.{u}).hom.left =
    (wedgeNilIso I₁).hom :=
  necklaceWedgeRightUnitor_hom_app_hom_left _

example : (Prod.sectR (necklaceWedgeUnit _ (v 0)) _ ⋙
    necklaceWedgeFunctor _ (v 0) (v 0) (v 1)).obj edgeNec.{u} ≅ edgeNec :=
  (necklaceWedgeLeftUnitor _ (v 0) (v 1)).app edgeNec

/-! ### Associativity -/

-- Wedging three necklaces associatively.
example {K : SSet.{u}} {a b c d : K _⦋0⦌} {T₁ T₂ T₃ : NecklaceShape.{u}}
    (f : necklaceShape T₁ ⟶ ⟨K, a, b⟩) (g : necklaceShape T₂ ⟶ ⟨K, b, c⟩)
    (h : necklaceShape T₃ ⟶ ⟨K, c, d⟩) :
    (wedgeAssocIso T₁ T₂ T₃).hom ≫ wedgeDesc f (wedgeDesc g h) = wedgeDesc (wedgeDesc f g) h :=
  wedgeAssocIso_hom_comp_wedgeDesc f g h

example (K : SSet.{u}) (a b c d : K _⦋0⦌) :
    (necklaceWedgeFunctor K a b c).prod (𝟭 _) ⋙ necklaceWedgeFunctor K a c d ≅
      prod.associator _ _ _ ⋙ (𝟭 _).prod (necklaceWedgeFunctor K b c d) ⋙
        necklaceWedgeFunctor K a b d :=
  necklaceWedgeAssociator K a b c d

-- The triangle and pentagon identities for the edge.
example : (wedgeAssocIso I₁.{u} nil I₁).hom ≫ wedgeMap (𝟙 _) (nilWedgeIso I₁).hom =
    wedgeMap (wedgeNilIso I₁).hom (𝟙 _) :=
  wedgeAssocIso_triangle I₁ I₁

example : wedgeMap (wedgeAssocIso I₁.{u} I₁ I₁).hom (𝟙 _) ≫
      (wedgeAssocIso I₁ (I₁.append I₁) I₁).hom ≫ wedgeMap (𝟙 _) (wedgeAssocIso I₁ I₁ I₁).hom =
    (wedgeAssocIso (I₁.append I₁) I₁ I₁).hom ≫ (wedgeAssocIso I₁ I₁ (I₁.append I₁)).hom :=
  wedgeAssocIso_pentagon I₁ I₁ I₁ I₁

/-! ### Naturality in the simplicial set -/

-- The identity of `Δ[2]` commutes with the wedge functor, up to identities of shapes.
example : ((necklaceWedgeFunctorMapIso (𝟙 (Δ[2] : SSet.{u})) (a := v 0) (b := v 1) (c := v 2)
    rfl rfl rfl).hom.app (edgeNec, ShapedOver.mk I₁ (edge 1))).hom.left = 𝟙 _ :=
  necklaceWedgeFunctorMapIso_hom_app_hom_left _ _ _ _ _

end

end NecklaceWedgesTests
