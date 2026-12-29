module

public import HigherToposTheory.Chapter3.MarkedStrongHomotopy

/-!
# Strong homotopies under exterior product

The product step in
[HTT Proposition 3.1.4.2, printed p. 161](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=179)
uses the same strong homotopy parameter after taking the product with a
fixed marked object over a second simplicial base.
-/

@[expose] public section

open CategoryTheory MonoidalCategory SSet
open CartesianMonoidalCategory
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSSet

variable {S T K : SSet.{u}} {X Y : MarkedSSetOver S}

/-- Product of marked slice objects with a fixed second factor, over the
product of the two simplicial bases. -/
noncomputable def exteriorProduct (Z : MarkedSSetOver T) :
    MarkedSSetOver S ⥤ MarkedSSetOver (S ⊗ T) where
  obj X := MarkedSSetOver.mk (X.left ⊗ Z.left) (X.hom.hom ⊗ₘ Z.hom.hom)
  map {X Y} f := Over.homMk (f.left ▷ Z.left) (by
    apply MarkedSSet.hom_ext
    change (f.left ▷ Z.left).hom ≫ (Y.hom.hom ⊗ₘ Z.hom.hom) = X.hom.hom ⊗ₘ Z.hom.hom
    rw [whiskerRight_hom]
    exact (whiskerRight_comp_tensorHom f.left.hom Y.hom.hom Z.hom.hom).trans
      (congrArg (fun k : X.left.obj ⟶ S ↦ k ⊗ₘ Z.hom.hom) (congrArg Hom.hom (Over.w f))))
  map_id X := by
    apply Over.OverMorphism.ext
    change (𝟙 X.left) ▷ Z.left = 𝟙 (X.left ⊗ Z.left)
    exact id_whiskerRight _ _
  map_comp {X Y W} f g := by
    apply Over.OverMorphism.ext
    change (f.left ≫ g.left) ▷ Z.left = (f.left ▷ Z.left) ≫ (g.left ▷ Z.left)
    exact comp_whiskerRight _ _ _

private noncomputable def exteriorFamily (Z : MarkedSSetOver T)
    (H : flat.obj K ⊗ X.left ⟶ Y.left) :
    flat.obj K ⊗ ((exteriorProduct Z).obj X).left ⟶ ((exteriorProduct Z).obj Y).left :=
  lift ((flat.obj K ◁ fst X.left Z.left) ≫ H)
    (snd (flat.obj K) (X.left ⊗ Z.left) ≫ snd X.left Z.left)

private theorem exteriorFamily_over (Z : MarkedSSetOver T)
    (H : flat.obj K ⊗ X.left ⟶ Y.left) (hH : H ≫ Y.hom = snd _ _ ≫ X.hom) :
    exteriorFamily Z H ≫ ((exteriorProduct Z).obj Y).hom =
      snd _ _ ≫ ((exteriorProduct Z).obj X).hom := by
  apply MarkedSSet.hom_ext
  change (exteriorFamily Z H).hom ≫ (Y.hom.hom ⊗ₘ Z.hom.hom) =
    (snd (flat.obj K) (X.left ⊗ Z.left)).hom ≫ (X.hom.hom ⊗ₘ Z.hom.hom)
  let evaluate : K ⊗ X.left.obj ⟶ Y.left.obj := H.hom
  have hBase : evaluate ≫ Y.hom.hom = snd K X.left.obj ≫ X.hom.hom := congrArg Hom.hom hH
  simp only [exteriorFamily, lift_hom, comp_hom, snd_hom]
  change lift ((K ◁ fst X.left.obj Z.left.obj) ≫ evaluate)
      (snd K (X.left.obj ⊗ Z.left.obj) ≫ snd X.left.obj Z.left.obj) ≫
    (Y.hom.hom ⊗ₘ Z.hom.hom) =
      snd K (X.left.obj ⊗ Z.left.obj) ≫ (X.hom.hom ⊗ₘ Z.hom.hom)
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, tensorHom_fst, lift_fst_assoc]
    rw [hBase, whiskerLeft_snd_assoc]
  · simp only [Category.assoc, tensorHom_snd, lift_snd_assoc]

private theorem exteriorFamily_comp_parameter (Z : MarkedSSetOver T)
    {L : SSet.{u}} (a : L ⟶ K) (H : flat.obj K ⊗ X.left ⟶ Y.left) :
    (flat.map a ▷ ((exteriorProduct Z).obj X).left) ≫ exteriorFamily Z H =
      exteriorFamily Z ((flat.map a ▷ X.left) ≫ H) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [exteriorFamily, exteriorProduct, Category.assoc, lift_fst]
    rw [← whisker_exchange_assoc]
  · simp only [exteriorFamily, lift_snd]
    exact whiskerRight_snd_assoc (flat.map a) (X.left ⊗ Z.left) (snd X.left Z.left)

private theorem exteriorFamily_vertex (Z : MarkedSSetOver T) (f : X ⟶ Y) :
    exteriorFamily Z (snd (flat.obj (Δ[0] : SSet.{u})) X.left ≫ f.left) =
      snd _ _ ≫ ((exteriorProduct Z).map f).left := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [exteriorFamily, exteriorProduct, Category.assoc]
  · simp [exteriorFamily, exteriorProduct, Category.assoc]

/-- The exterior product of a strong homotopy with a fixed marked slice object
is a strong homotopy of the actual product maps. -/
theorem stronglyHomotopic_exteriorProduct (Z : MarkedSSetOver T) {f g : X ⟶ Y}
    (h : StronglyHomotopic f g) :
    StronglyHomotopic ((exteriorProduct Z).map f) ((exteriorProduct Z).map g) := by
  obtain ⟨a, h₀, h₁⟩ := (stronglyHomotopic_iff_coherentIso f g).1 h
  let F := exteriorProduct (S := S) Z
  let H := flatMapOverEquiv coherentIso X Y a
  let E := flatMapOverEquiv coherentIso (F.obj X) (F.obj Y)
  let b := E.symm ⟨exteriorFamily Z H.val, exteriorFamily_over Z H.val H.property⟩
  have hb : (E b).val = exteriorFamily Z H.val := by
    unfold b
    rw [Equiv.apply_symm_apply]
  have endpoint (j : coherentIso.{u} _⦋0⦌) (k : X ⟶ Y)
      (hj : SSet.const j ≫ a = flatMapOverVertexEquiv X Y k) :
      SSet.const j ≫ b = flatMapOverVertexEquiv (F.obj X) (F.obj Y) (F.map k) := by
    apply (flatMapOverEquiv (Δ[0] : SSet.{u}) (F.obj X) (F.obj Y)).injective
    apply Subtype.ext
    rw [flatMapOverEquiv_comp_parameter, flatMapOverEquiv_vertex]
    change (flat.map (SSet.const j) ▷ (F.obj X).left) ≫ (E b).val = _
    rw [hb, exteriorFamily_comp_parameter]
    have hAt := flatMapOverEquiv_comp_parameter X Y (SSet.const j : (Δ[0] : SSet.{u}) ⟶ _) a
    rw [hj, flatMapOverEquiv_vertex] at hAt
    change snd _ _ ≫ k.left = (flat.map (SSet.const j) ▷ X.left) ≫ H.val at hAt
    rw [← hAt, exteriorFamily_vertex]
  exact (stronglyHomotopic_iff_coherentIso _ _).2
    ⟨b, endpoint coherentIso.x₀ f h₀, endpoint coherentIso.x₁ g h₁⟩

end HigherToposTheory.MarkedSSet
