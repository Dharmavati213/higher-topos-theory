module
import HigherToposTheory.Chapter4.NecklaceWedges

/-!
Narrow-import witnesses for necklace wedges. Run with
`lake env lean -DwarningAsError=true tests/NecklaceWedgesImports.lean` after building the Book.

The module alone supplies the concatenation of necklace shapes, the pushout square of a wedge,
the wedge of doubly pointed maps and of maps of necklaces, the unitors and the associator, and
the wedge functor on the categories of necklaces in a simplicial set. This file is itself a
module, so it sees only what the module exports. The examples are the uses planned downstream:
composition in the necklace description of the coherent mapping spaces (Dugger–Spivak
Corollary 4.4, units D1 and D2 of tracker #1871).
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory HigherToposTheory.NecklaceShape
open SimplexCategory (subinterval)
open scoped Simplicial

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

-- As in the module, `simp` on composites with maps of doubly pointed necklaces needs the objects
-- `(necklaceShape T).toSSet` to stay as they are.
attribute [-simp] necklaceShape_toSSet necklaceShape_src necklaceShape_tgt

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

end

end NecklaceWedgesImportTests
