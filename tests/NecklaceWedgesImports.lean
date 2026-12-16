module
import HigherToposTheory.Chapter4.NecklaceWedges

/-!
Narrow-import witnesses for necklace wedges. Run with
`lake env lean -DwarningAsError=true tests/NecklaceWedgesImports.lean` after building the Book.

The module alone supplies the concatenation of necklace shapes, the pushout square of a wedge,
the wedge of doubly pointed maps and of maps of necklaces, the unitors and the associator, and
the wedge functor on the categories of necklaces in a simplicial set. This file is itself a
module, so it sees only what the module exports. The examples are the uses planned downstream:
composition in the necklace description of the coherent mapping spaces (Dugger–Spivak (4.2) and
Proposition 4.3, units D1 and D2 of tracker #1871).
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory HigherToposTheory.NecklaceShape
open SimplexCategory (subinterval)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace NecklaceWedgesImportTests
noncomputable section

/-! ### Concatenation -/

-- The exposed definitions unfold outside the module.
example (T T' : NecklaceShape.{u}) : (T.append T').beads = T.beads ++ T'.beads :=
  rfl

example (T : NecklaceShape.{u}) : nil.append T = T :=
  rfl

example (T T' : NecklaceShape.{u}) : wedgeInl T T' = necklaceAppendInl T.beads T'.beads :=
  rfl

example (T T' : NecklaceShape.{u}) : wedgeInr T T' = necklaceAppendInr T.beads T'.beads :=
  rfl

example (T T' : NecklaceShape.{u}) : (T.append T').dim = T.dim + T'.dim :=
  dim_append T T'

example (T : NecklaceShape.{u}) : T.append nil = T :=
  append_nil T

example (T₁ T₂ T₃ : NecklaceShape.{u}) :
    (T₁.append T₂).append T₃ = T₁.append (T₂.append T₃) :=
  append_assoc T₁ T₂ T₃

/-! ### The necklace of a concatenation -/

example (L L' : List ℕ) :
    necklaceSubcomplex.{u} (L ++ L') =
      (necklaceSubcomplex L).image (stdSimplex.map (subinterval 0 L.sum (by simp))) ⊔
        (necklaceSubcomplex L').image (stdSimplex.map (subinterval L.sum L'.sum (by simp))) :=
  necklaceSubcomplex_append L L'

example (L L' : List ℕ) :
    necklaceAppendInl.{u} L L' ≫ (necklaceSubcomplex (L ++ L')).ι =
      (necklaceSubcomplex L).ι ≫ stdSimplex.map (subinterval 0 L.sum (by simp)) :=
  necklaceAppendInl_ι L L'

example (L L' : List ℕ) :
    IsPushout (SSet.const (necklaceSubcomplexTgt L) : (Δ[0] : SSet.{u}) ⟶ _)
      (SSet.const (necklaceSubcomplexSrc L')) (necklaceAppendInl L L')
      (necklaceAppendInr L L') :=
  isPushout_necklaceSubcomplex_append L L'

/-! ### The wedge inclusions -/

example (T T' : NecklaceShape.{u}) :
    IsPushout (SSet.const (necklaceShape T).tgt : (Δ[0] : SSet.{u}) ⟶ (necklaceShape T).toSSet)
      (SSet.const (necklaceShape T').src) (wedgeInl T T') (wedgeInr T T') :=
  isPushout_wedge T T'

example (T T' : NecklaceShape.{u}) :
    (wedgeInl T T').app (op ⦋0⦌) (necklaceShape T).src = (necklaceShape (T.append T')).src :=
  wedgeInl_app_src T T'

example (T T' : NecklaceShape.{u}) :
    (wedgeInr T T').app (op ⦋0⦌) (necklaceShape T').tgt = (necklaceShape (T.append T')).tgt :=
  wedgeInr_app_tgt T T'

example (T T' : NecklaceShape.{u}) :
    (wedgeInl T T').app (op ⦋0⦌) (necklaceShape T).tgt =
      (wedgeInr T T').app (op ⦋0⦌) (necklaceShape T').src :=
  wedgeInl_app_tgt T T'

example (T : NecklaceShape.{u}) : IsIso (wedgeInr nil T) :=
  inferInstance

example (T : NecklaceShape.{u}) : IsIso (wedgeInl T nil) :=
  inferInstance

/-! ### The wedge of maps -/

section Maps

variable {K : SSet.{u}} {a b c : K _⦋0⦌} {T T' : NecklaceShape.{u}}

example (f : necklaceShape T ⟶ ⟨K, a, b⟩) (g : necklaceShape T' ⟶ ⟨K, b, c⟩) :
    necklaceShape (T.append T') ⟶ ⟨K, a, c⟩ :=
  wedgeDesc f g

example (f : necklaceShape T ⟶ ⟨K, a, b⟩) (g : necklaceShape T' ⟶ ⟨K, b, c⟩) :
    (wedgeDesc f g).hom = wedgeDescHom f.hom g.hom (f.map_tgt.trans g.map_src.symm) :=
  rfl

example (f : necklaceShape T ⟶ ⟨K, a, b⟩) (g : necklaceShape T' ⟶ ⟨K, b, c⟩) :
    wedgeInl T T' ≫ (wedgeDesc f g).hom = f.hom := by
  simp

example (f : necklaceShape T ⟶ ⟨K, a, b⟩) (g : necklaceShape T' ⟶ ⟨K, b, c⟩) :
    wedgeInr T T' ≫ (wedgeDesc f g).hom = g.hom :=
  wedgeInr_wedgeDesc_hom f g

example (f : necklaceShape T ⟶ ⟨K, a, b⟩) (g : necklaceShape T' ⟶ ⟨K, b, c⟩)
    {X : SSet.{u}} (k : K ⟶ X) :
    wedgeInr T T' ≫ (wedgeDesc f g).hom ≫ k = g.hom ≫ k := by
  simp

example {X : DoublyPointedSSet.{u}} (φ ψ : necklaceShape (T.append T') ⟶ X)
    (h₁ : wedgeInl T T' ≫ φ.hom = wedgeInl T T' ≫ ψ.hom)
    (h₂ : wedgeInr T T' ≫ φ.hom = wedgeInr T T' ≫ ψ.hom) : φ = ψ :=
  wedge_ext h₁ h₂

example {K' : SSet.{u}} (φ : K ⟶ K') (f : necklaceShape T ⟶ ⟨K, a, b⟩)
    (g : necklaceShape T' ⟶ ⟨K, b, c⟩) :
    wedgeDesc f g ≫ DoublyPointedSSet.homMk (Y := ⟨K', φ.app _ a, φ.app _ c⟩) φ rfl rfl =
      wedgeDesc (f ≫ DoublyPointedSSet.homMk (Y := ⟨K', φ.app _ a, φ.app _ b⟩) φ rfl rfl)
        (g ≫ DoublyPointedSSet.homMk (Y := ⟨K', φ.app _ b, φ.app _ c⟩) φ rfl rfl) :=
  wedgeDesc_comp_homMk φ f g

-- Maps of necklaces wedge functorially and compatibly with the wedge of maps.
example {T₁ T₂ T₃ T₁' T₂' T₃' : NecklaceShape.{u}} (u : necklaceShape T₁ ⟶ necklaceShape T₂)
    (u' : necklaceShape T₂ ⟶ necklaceShape T₃) (v : necklaceShape T₁' ⟶ necklaceShape T₂')
    (v' : necklaceShape T₂' ⟶ necklaceShape T₃') :
    wedgeMap (u ≫ u') (v ≫ v') = wedgeMap u v ≫ wedgeMap u' v' :=
  wedgeMap_comp u u' v v'

example {T₁ T₂ T₁' T₂' : NecklaceShape.{u}} (u : necklaceShape T₁ ⟶ necklaceShape T₂)
    (v : necklaceShape T₁' ⟶ necklaceShape T₂') (f : necklaceShape T₂ ⟶ ⟨K, a, b⟩)
    (g : necklaceShape T₂' ⟶ ⟨K, b, c⟩) :
    wedgeMap u v ≫ wedgeDesc f g = wedgeDesc (u ≫ f) (v ≫ g) := by
  simp

end Maps

/-! ### Units, associativity and the wedge functor -/

example (K : SSet.{u}) (a : K _⦋0⦌) : (nilPoint K a).hom = SSet.const a :=
  rfl

example (K : SSet.{u}) (a b c : K _⦋0⦌) :
    ShapedOver necklaceShape ⟨K, a, b⟩ × ShapedOver necklaceShape ⟨K, b, c⟩ ⥤
      ShapedOver necklaceShape ⟨K, a, c⟩ :=
  necklaceWedgeFunctor K a b c

example (K : SSet.{u}) (a b c : K _⦋0⦌)
    (x : ShapedOver necklaceShape ⟨K, a, b⟩ × ShapedOver necklaceShape ⟨K, b, c⟩) :
    ((necklaceWedgeFunctor K a b c).obj x).shape = x.1.shape.append x.2.shape :=
  rfl

example (K : SSet.{u}) (a b : K _⦋0⦌) :
    Prod.sectR (necklaceWedgeUnit K a) _ ⋙ necklaceWedgeFunctor K a a b ≅ 𝟭 _ :=
  necklaceWedgeLeftUnitor K a b

example (K : SSet.{u}) (a b : K _⦋0⦌) :
    Prod.sectL _ (necklaceWedgeUnit K b) ⋙ necklaceWedgeFunctor K a b b ≅ 𝟭 _ :=
  necklaceWedgeRightUnitor K a b

example (K : SSet.{u}) (a b c d : K _⦋0⦌) :
    (necklaceWedgeFunctor K a b c).prod (𝟭 _) ⋙ necklaceWedgeFunctor K a c d ≅
      prod.associator _ _ _ ⋙ (𝟭 _).prod (necklaceWedgeFunctor K b c d) ⋙
        necklaceWedgeFunctor K a b d :=
  necklaceWedgeAssociator K a b c d

example {T₁ T₂ T₃ T₁' T₂' T₃' : NecklaceShape.{u}}
    (u : necklaceShape T₁ ⟶ necklaceShape T₁') (v : necklaceShape T₂ ⟶ necklaceShape T₂')
    (w : necklaceShape T₃ ⟶ necklaceShape T₃') :
    wedgeMap (wedgeMap u v) w ≫ (wedgeAssocIso T₁' T₂' T₃').hom =
      (wedgeAssocIso T₁ T₂ T₃).hom ≫ wedgeMap u (wedgeMap v w) :=
  wedgeMap_wedgeAssocIso_hom u v w

-- The unitors are inverse to the inclusions of `T` into `nil ∨ T` and `T ∨ nil`.
example (T : NecklaceShape.{u}) : wedgeInr nil T ≫ (nilWedgeIso T).hom.hom = 𝟙 _ := by
  simp

example (T : NecklaceShape.{u}) : wedgeInl T nil ≫ (wedgeNilIso T).hom.hom = 𝟙 _ := by
  simp

-- The inverse of the associator on the three parts.
example (T₁ T₂ T₃ : NecklaceShape.{u}) :
    wedgeInl T₁ _ ≫ (wedgeAssocIso T₁ T₂ T₃).inv.hom =
      wedgeInl T₁ T₂ ≫ wedgeInl (T₁.append T₂) T₃ := by
  simp

example (T₁ T₂ T₃ : NecklaceShape.{u}) :
    wedgeInl T₂ T₃ ≫ wedgeInr T₁ _ ≫ (wedgeAssocIso T₁ T₂ T₃).inv.hom =
      wedgeInr T₁ T₂ ≫ wedgeInl (T₁.append T₂) T₃ :=
  wedgeInl_wedgeInr_wedgeAssocIso_inv T₁ T₂ T₃

example (T₁ T₂ T₃ : NecklaceShape.{u}) :
    wedgeInr T₂ T₃ ≫ wedgeInr T₁ _ ≫ (wedgeAssocIso T₁ T₂ T₃).inv.hom =
      wedgeInr (T₁.append T₂) T₃ :=
  wedgeInr_wedgeInr_wedgeAssocIso_inv T₁ T₂ T₃

-- The triangle and pentagon identities of shapes.
example (T₁ T₂ : NecklaceShape.{u}) :
    (wedgeAssocIso T₁ nil T₂).hom ≫ wedgeMap (𝟙 (necklaceShape T₁)) (nilWedgeIso T₂).hom =
      wedgeMap (wedgeNilIso T₁).hom (𝟙 (necklaceShape T₂)) :=
  wedgeAssocIso_triangle T₁ T₂

example (T₁ T₂ T₃ T₄ : NecklaceShape.{u}) :
    wedgeMap (wedgeAssocIso T₁ T₂ T₃).hom (𝟙 (necklaceShape T₄)) ≫
        (wedgeAssocIso T₁ (T₂.append T₃) T₄).hom ≫
          wedgeMap (𝟙 (necklaceShape T₁)) (wedgeAssocIso T₂ T₃ T₄).hom =
      (wedgeAssocIso (T₁.append T₂) T₃ T₄).hom ≫ (wedgeAssocIso T₁ T₂ (T₃.append T₄)).hom :=
  wedgeAssocIso_pentagon T₁ T₂ T₃ T₄

-- They give the triangle and pentagon identities of the wedge functor, componentwise.
example (K : SSet.{u}) (a b c : K _⦋0⦌) (x : ShapedOver necklaceShape ⟨K, a, b⟩)
    (y : ShapedOver necklaceShape ⟨K, b, c⟩) :
    (necklaceWedgeAssociator K a b b c).hom.app ((x, necklaceWedgeUnit K b), y) ≫
        (necklaceWedgeFunctor K a b c).map (𝟙 x ×ₘ (necklaceWedgeLeftUnitor K b c).hom.app y) =
      (necklaceWedgeFunctor K a b c).map ((necklaceWedgeRightUnitor K a b).hom.app x ×ₘ 𝟙 y) := by
  refine ShapedOver.hom_ext ?_
  simp only [ShapedOver.comp_hom_left, necklaceWedgeAssociator_hom_app_hom_left,
    necklaceWedgeFunctor_map_hom_left, necklaceWedgeLeftUnitor_hom_app_hom_left,
    necklaceWedgeRightUnitor_hom_app_hom_left, ShapedOver.id_hom_left, Prod.mkHom]
  exact wedgeAssocIso_triangle x.shape y.shape

example (K : SSet.{u}) (a b c d e : K _⦋0⦌) (w : ShapedOver necklaceShape ⟨K, a, b⟩)
    (x : ShapedOver necklaceShape ⟨K, b, c⟩) (y : ShapedOver necklaceShape ⟨K, c, d⟩)
    (z : ShapedOver necklaceShape ⟨K, d, e⟩) :
    (necklaceWedgeFunctor K a d e).map
        ((necklaceWedgeAssociator K a b c d).hom.app ((w, x), y) ×ₘ 𝟙 z) ≫
      (necklaceWedgeAssociator K a b d e).hom.app
          ((w, (necklaceWedgeFunctor K b c d).obj (x, y)), z) ≫
        (necklaceWedgeFunctor K a b e).map
          (𝟙 w ×ₘ (necklaceWedgeAssociator K b c d e).hom.app ((x, y), z)) =
    (necklaceWedgeAssociator K a c d e).hom.app
        (((necklaceWedgeFunctor K a b c).obj (w, x), y), z) ≫
      (necklaceWedgeAssociator K a b c e).hom.app
        ((w, x), (necklaceWedgeFunctor K c d e).obj (y, z)) := by
  refine ShapedOver.hom_ext ?_
  simp only [ShapedOver.comp_hom_left, necklaceWedgeAssociator_hom_app_hom_left,
    necklaceWedgeFunctor_map_hom_left, ShapedOver.id_hom_left, Prod.mkHom]
  exact wedgeAssocIso_pentagon w.shape x.shape y.shape z.shape

-- The inverses of the unitors and the associator of the wedge functor.
example (K : SSet.{u}) (a b : K _⦋0⦌) (y : ShapedOver necklaceShape ⟨K, a, b⟩) :
    ((necklaceWedgeLeftUnitor K a b).inv.app y).hom.left = (nilWedgeIso y.shape).inv :=
  necklaceWedgeLeftUnitor_inv_app_hom_left y

example (K : SSet.{u}) (a b : K _⦋0⦌) (x : ShapedOver necklaceShape ⟨K, a, b⟩) :
    ((necklaceWedgeRightUnitor K a b).inv.app x).hom.left = (wedgeNilIso x.shape).inv :=
  necklaceWedgeRightUnitor_inv_app_hom_left x

example (K : SSet.{u}) (a b c d : K _⦋0⦌)
    (x : (ShapedOver necklaceShape ⟨K, a, b⟩ × ShapedOver necklaceShape ⟨K, b, c⟩) ×
      ShapedOver necklaceShape ⟨K, c, d⟩) :
    ((necklaceWedgeAssociator K a b c d).inv.app x).hom.left =
      (wedgeAssocIso x.1.1.shape x.1.2.shape x.2.shape).inv :=
  necklaceWedgeAssociator_inv_app_hom_left x

-- The wedge functor is natural in `K`, with identities of shapes as components.
example {K K' : SSet.{u}} (φ : K ⟶ K') {a b c : K _⦋0⦌} {a' b' c' : K' _⦋0⦌}
    (ha : φ.app _ a = a') (hb : φ.app _ b = b') (hc : φ.app _ c = c') :
    (ShapedOver.map necklaceShape (DoublyPointedSSet.homMk φ ha hb)).prod
          (ShapedOver.map necklaceShape (DoublyPointedSSet.homMk φ hb hc)) ⋙
        necklaceWedgeFunctor K' a' b' c' ≅
      necklaceWedgeFunctor K a b c ⋙
        ShapedOver.map necklaceShape (DoublyPointedSSet.homMk φ ha hc) :=
  necklaceWedgeFunctorMapIso φ ha hb hc

example {K K' : SSet.{u}} (φ : K ⟶ K') {a b c : K _⦋0⦌} {a' b' c' : K' _⦋0⦌}
    (ha : φ.app _ a = a') (hb : φ.app _ b = b') (hc : φ.app _ c = c')
    (x : ShapedOver necklaceShape ⟨K, a, b⟩ × ShapedOver necklaceShape ⟨K, b, c⟩) :
    ((necklaceWedgeFunctorMapIso φ ha hb hc).hom.app x).hom.left = 𝟙 _ := by
  simp

end

end NecklaceWedgesImportTests
