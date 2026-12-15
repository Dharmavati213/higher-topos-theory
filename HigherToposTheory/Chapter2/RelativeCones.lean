/-
The map of relative left cones and its lemmas adapt the relative right cone map
in LeanFormalizations/Quasicategories/StraighteningTriangle.lean at
8ee304188d38b22d3972836a7a7f75c9c4a04c41. The relative cones, their legs and
apex follow `relativeRightCone`, `base`, `cone` and `apex` in
LeanFormalizations/Quasicategories/StraighteningFactor.lean at
8ee304188d38b22d3972836a7a7f75c9c4a04c41.
Copyright (c) 2026 The lean-formalizations contributors.
Used under Apache-2.0, see LICENSES/lean-formalizations-Apache-2.0.txt.
-/
module

public import HigherToposTheory.Chapter1.SimplicialCones
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import all LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms
import Mathlib.CategoryTheory.Limits.Types.Pushouts

/-!
# Left and right cones of a map

[HTT Definition 2.1.4.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=86)
(April 9, 2017, printed p. 68) attaches the left cone of the source of
`f : X ⟶ S` to `S` along `f`. The left cone is `C◁(f) = X◁ ⊔_X S`. The right
cone `C▷(f) = X▷ ⊔_X S` is formed in the same way. Both are actual pushouts of
the Book cone inclusions `X ⟶ Δ[0] ⋆ X` and `X ⟶ X ⋆ Δ[0]`. The right cone is
the cone used for straightening in
`HigherToposTheory.Chapter2.CoherentFirstFiberComparison`.

* Remark 2.1.4.3. The base inclusion `S ⟶ C◁(f)` is a monomorphism, and the
  cone point is the unique vertex of `C◁(f)` outside its image.
* Example 2.1.4.4. Both cones of `𝟙 S` are the cones of `S`.

The vertex argument reuses, through `import all`, the private projection of a
join onto `Δ[1]` and the block induction of
`LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory`.

A map `X ⟶ Y` over `S` induces a map of left cones fixing `S` and the cone point.
This gives a functor from simplicial sets over `S` to simplicial sets, which
the covariant classes of Definition 2.1.4.5 test.
-/

@[expose] public section

open CategoryTheory Limits MorphismProperty Opposite
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

variable {X Y Z S : SSet.{u}}

/-- The left cone `C◁(f) = X◁ ⊔_X S` of a map `f : X ⟶ S` (HTT Definition 2.1.4.2). -/
abbrev simplicialRelativeLeftCone (f : X ⟶ S) : SSet.{u} :=
  pushout (simplicialJoinInr (Δ[0] : SSet.{u}) X) f

/-- The right cone `C▷(f) = X▷ ⊔_X S` of a map `f : X ⟶ S` (HTT Definition 2.1.4.2). -/
abbrev simplicialRelativeRightCone (p : X ⟶ S) : SSet.{u} :=
  pushout (simplicialJoinInl X (Δ[0] : SSet.{u})) p

/-- The inclusion of the base `S` into the left cone `C◁(f)`. -/
abbrev simplicialRelativeLeftConeBase (f : X ⟶ S) : S ⟶ simplicialRelativeLeftCone f :=
  pushout.inr _ _

/-- The map to `C◁(f)` from the left cone `X◁` of the source. -/
abbrev simplicialRelativeLeftConeLeg (f : X ⟶ S) :
    simplicialJoin (Δ[0] : SSet.{u}) X ⟶ simplicialRelativeLeftCone f :=
  pushout.inl _ _

/-- The cone point of `C◁(f)` (HTT Remark 2.1.4.3). -/
abbrev simplicialRelativeLeftConeApex (f : X ⟶ S) : (simplicialRelativeLeftCone f) _⦋0⦌ :=
  SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) X ≫ simplicialRelativeLeftConeLeg f)

section Vertices

open LeanFormalizations.Quasicategories (color endpoint endpoints_ne inl_color inr_color
  mono_inr pre_endpoint sameColor_induction)

/-- The shared projection of a join to `Δ[1]`, typed by the Book join. -/
private abbrev joinColor (X : SSet.{u}) : simplicialJoin (Δ[0] : SSet.{u}) X ⟶ Δ[1] :=
  color (Δ[0] : SSet.{u}) X

private theorem inl_joinColor (X : SSet.{u}) :
    simplicialJoinInl (Δ[0] : SSet.{u}) X ≫ joinColor X = endpoint (Δ[0] : SSet.{u}) 0 :=
  inl_color _ _

private theorem inr_joinColor (X : SSet.{u}) :
    simplicialJoinInr (Δ[0] : SSet.{u}) X ≫ joinColor X = endpoint X 1 :=
  inr_color _ _

/-- The two blocks of `C◁(f)` mapped to the two vertices of `Δ[1]`. -/
private def leftConeColor (f : X ⟶ S) : simplicialRelativeLeftCone f ⟶ Δ[1] :=
  pushout.desc (joinColor X) (endpoint S 1) ((inr_joinColor X).trans (pre_endpoint f 1).symm)

/-- A vertex of a join comes from one of the two factors. -/
private theorem simplicialJoin_vertex_cases (σ : (Δ[0] : SSet.{u}) ⟶ simplicialJoin Y Z) :
    (∃ y : (Δ[0] : SSet.{u}) ⟶ Y, σ = y ≫ simplicialJoinInl Y Z) ∨
      ∃ z : (Δ[0] : SSet.{u}) ⟶ Z, σ = z ≫ simplicialJoinInr Y Z :=
  sameColor_induction
    (fun k σ _ ↦ k = 0 → (∃ y : Δ[k] ⟶ Y, σ = y ≫ simplicialJoinInl Y Z) ∨
      ∃ z : Δ[k] ⟶ Z, σ = z ≫ simplicialJoinInr Y Z)
    (fun _ y _ _ ↦ Or.inl ⟨y, rfl⟩) (fun _ z _ _ ↦ Or.inr ⟨z, rfl⟩)
    (fun _ _ _ _ _ _ h ↦ absurd h (Nat.succ_ne_zero _)) σ σ rfl rfl

/-- The base inclusion `S ⟶ C◁(f)` is a monomorphism (HTT Remark 2.1.4.3). -/
instance mono_simplicialRelativeLeftConeBase (f : X ⟶ S) :
    Mono (simplicialRelativeLeftConeBase f) :=
  have : Mono (simplicialJoinInr (Δ[0] : SSet.{u}) X) := mono_inr _ _
  (monomorphisms SSet.{u}).of_isPushout (IsPushout.of_hasPushout _ _).flip this

/-- The cone point of `C◁(f)` is not a vertex of `S`. -/
theorem simplicialRelativeLeftConeApex_notMem_range (f : X ⟶ S) :
    simplicialRelativeLeftConeApex f ∉
      Set.range ((simplicialRelativeLeftConeBase f).app (op ⦋0⦌)) := by
  rintro ⟨s, hs⟩
  have h : SSet.yonedaEquiv.symm s ≫ simplicialRelativeLeftConeBase f =
      simplicialJoinInl (Δ[0] : SSet.{u}) X ≫ simplicialRelativeLeftConeLeg f := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact hs
  have hc := congrArg (· ≫ leftConeColor f) h
  simp only [Category.assoc, leftConeColor, pushout.inr_desc, pushout.inl_desc] at hc
  rw [inl_joinColor, pre_endpoint] at hc
  exact endpoints_ne 0 hc.symm

/-- Every vertex of `C◁(f)` outside `S` is the cone point. -/
theorem eq_simplicialRelativeLeftConeApex_of_notMem_range (f : X ⟶ S)
    {v : (simplicialRelativeLeftCone f) _⦋0⦌}
    (hv : v ∉ Set.range ((simplicialRelativeLeftConeBase f).app (op ⦋0⦌))) :
    v = simplicialRelativeLeftConeApex f := by
  have po := (IsPushout.of_hasPushout (simplicialJoinInr (Δ[0] : SSet.{u}) X) f).map
    ((evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋0⦌))
  rcases Types.eq_or_eq_of_isPushout po v with ⟨w, hw⟩ | ⟨s, hs⟩
  · change (simplicialRelativeLeftConeLeg f).app (op ⦋0⦌) w = v at hw
    subst hw
    rcases simplicialJoin_vertex_cases (SSet.yonedaEquiv.symm w) with ⟨y, hy⟩ | ⟨x, hx⟩
    · have hy' : y = 𝟙 _ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [hy', Category.id_comp] at hy
      rw [simplicialRelativeLeftConeApex, SSet.yonedaEquiv_comp, ← hy,
        Equiv.apply_symm_apply]
    · refine absurd ⟨f.app (op ⦋0⦌) (SSet.yonedaEquiv x), ?_⟩ hv
      have hw : w = SSet.yonedaEquiv (x ≫ simplicialJoinInr (Δ[0] : SSet.{u}) X) := by
        rw [← hx, Equiv.apply_symm_apply]
      rw [hw, ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp,
        Category.assoc, Category.assoc, pushout.condition]
  · exact absurd ⟨s, hs⟩ hv

/-- The cone point is the unique vertex of `C◁(f)` outside `S` (HTT Remark 2.1.4.3). -/
theorem existsUnique_notMem_range_simplicialRelativeLeftConeBase (f : X ⟶ S) :
    ∃! v : (simplicialRelativeLeftCone f) _⦋0⦌,
      v ∉ Set.range ((simplicialRelativeLeftConeBase f).app (op ⦋0⦌)) :=
  ⟨simplicialRelativeLeftConeApex f, simplicialRelativeLeftConeApex_notMem_range f,
    fun _ hv ↦ eq_simplicialRelativeLeftConeApex_of_notMem_range f hv⟩

end Vertices

/-- The left cone of the identity is the left cone of `S` (HTT Example 2.1.4.4). -/
def simplicialRelativeLeftConeIdIso (S : SSet.{u}) :
    simplicialRelativeLeftCone (𝟙 S) ≅ simplicialLeftCone S :=
  (IsPushout.id_vert (simplicialJoinInr (Δ[0] : SSet.{u}) S)).isoPushout.symm

/-- The right cone of the identity is the right cone of `S` (HTT Example 2.1.4.4). -/
def simplicialRelativeRightConeIdIso (S : SSet.{u}) :
    simplicialRelativeRightCone (𝟙 S) ≅ simplicialRightCone S :=
  (IsPushout.id_vert (simplicialJoinInl S (Δ[0] : SSet.{u}))).isoPushout.symm

/-- The identification of `C◁(𝟙 S)` with `S◁` is the identity on the cone of `S`. -/
@[reassoc (attr := simp)]
theorem simplicialRelativeLeftConeLeg_idIso_hom (S : SSet.{u}) :
    simplicialRelativeLeftConeLeg (𝟙 S) ≫ (simplicialRelativeLeftConeIdIso S).hom = 𝟙 _ :=
  IsPushout.inl_isoPushout_inv _

/-- The identification of `C◁(𝟙 S)` with `S◁` sends the base to the diagram of `S◁`. -/
@[reassoc (attr := simp)]
theorem simplicialRelativeLeftConeBase_idIso_hom (S : SSet.{u}) :
    simplicialRelativeLeftConeBase (𝟙 S) ≫ (simplicialRelativeLeftConeIdIso S).hom =
      simplicialLeftConeDiagram.app S :=
  IsPushout.inr_isoPushout_inv _

/-- The identification of `C◁(𝟙 S)` with `S◁` sends the cone point to the cone vertex. -/
theorem simplicialRelativeLeftConeIdIso_apex (S : SSet.{u}) :
    (simplicialRelativeLeftConeIdIso S).hom.app (op ⦋0⦌) (simplicialRelativeLeftConeApex (𝟙 S)) =
      simplicialLeftConeVertex S := by
  rw [simplicialRelativeLeftConeApex, ← SSet.yonedaEquiv_comp, Category.assoc,
    simplicialRelativeLeftConeLeg_idIso_hom]
  exact congrArg SSet.yonedaEquiv (Category.comp_id _)

/-- The identification of `C▷(𝟙 S)` with `S▷` is the identity on the cone of `S`. -/
@[reassoc (attr := simp)]
theorem simplicialRelativeRightConeLeg_idIso_hom (S : SSet.{u}) :
    pushout.inl (simplicialJoinInl S (Δ[0] : SSet.{u})) (𝟙 S) ≫
      (simplicialRelativeRightConeIdIso S).hom = 𝟙 _ :=
  IsPushout.inl_isoPushout_inv _

/-- The identification of `C▷(𝟙 S)` with `S▷` sends the base to the diagram of `S▷`. -/
@[reassoc (attr := simp)]
theorem simplicialRelativeRightConeBase_idIso_hom (S : SSet.{u}) :
    pushout.inr (simplicialJoinInl S (Δ[0] : SSet.{u})) (𝟙 S) ≫
      (simplicialRelativeRightConeIdIso S).hom = simplicialRightConeDiagram.app S :=
  IsPushout.inr_isoPushout_inv _

section Functoriality

variable {f : X ⟶ S} {g : Y ⟶ S} {h : Z ⟶ S}

/-- The map of left cones induced by a map over `S`. It fixes `S` and the cone point. -/
def simplicialRelativeLeftConeMap (i : X ⟶ Y) (hi : i ≫ g = f) :
    simplicialRelativeLeftCone f ⟶ simplicialRelativeLeftCone g :=
  pushout.desc
    (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ i) ≫ simplicialRelativeLeftConeLeg g)
    (simplicialRelativeLeftConeBase g) (by
      rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc, pushout.condition,
        ← Category.assoc, hi])

@[reassoc (attr := simp)]
theorem simplicialRelativeLeftConeLeg_map (i : X ⟶ Y) (hi : i ≫ g = f) :
    simplicialRelativeLeftConeLeg f ≫ simplicialRelativeLeftConeMap i hi =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ i) ≫ simplicialRelativeLeftConeLeg g :=
  pushout.inl_desc _ _ _

@[reassoc (attr := simp)]
theorem simplicialRelativeLeftConeBase_map (i : X ⟶ Y) (hi : i ≫ g = f) :
    simplicialRelativeLeftConeBase f ≫ simplicialRelativeLeftConeMap i hi =
      simplicialRelativeLeftConeBase g :=
  pushout.inr_desc _ _ _

/-- The induced map of left cones sends the cone point to the cone point. -/
theorem simplicialRelativeLeftConeMap_apex (i : X ⟶ Y) (hi : i ≫ g = f) :
    (simplicialRelativeLeftConeMap i hi).app (op ⦋0⦌) (simplicialRelativeLeftConeApex f) =
      simplicialRelativeLeftConeApex g := by
  rw [simplicialRelativeLeftConeApex, ← SSet.yonedaEquiv_comp, Category.assoc,
    simplicialRelativeLeftConeLeg_map, ← Category.assoc, simplicialJoinInl_naturality,
    Category.id_comp]

theorem simplicialRelativeLeftConeMap_id (f : X ⟶ S) :
    simplicialRelativeLeftConeMap (𝟙 X) (Category.id_comp f) = 𝟙 _ := by
  apply pushout.hom_ext
  · rw [simplicialRelativeLeftConeLeg_map, Category.comp_id]
    exact (congrArg (· ≫ _) (simplicialJoinBifunctor.map_id _)).trans (Category.id_comp _)
  · rw [simplicialRelativeLeftConeBase_map, Category.comp_id]

theorem simplicialRelativeLeftConeMap_comp (i : X ⟶ Y) (hi : i ≫ g = f) (j : Y ⟶ Z)
    (hj : j ≫ h = g) :
    simplicialRelativeLeftConeMap i hi ≫ simplicialRelativeLeftConeMap j hj =
      simplicialRelativeLeftConeMap (i ≫ j) (by rw [Category.assoc, hj, hi]) := by
  apply pushout.hom_ext
  · rw [simplicialRelativeLeftConeLeg_map_assoc, simplicialRelativeLeftConeLeg_map,
      simplicialRelativeLeftConeLeg_map, ← Category.assoc, ← simplicialJoinBifunctor.map_comp,
      prod_comp, Category.id_comp]
  · rw [simplicialRelativeLeftConeBase_map_assoc, simplicialRelativeLeftConeBase_map,
      simplicialRelativeLeftConeBase_map]

end Functoriality

/-- Left cones of simplicial sets over `S`, functorial in maps over `S`. -/
@[simps obj]
def simplicialRelativeLeftConeFunctor (S : SSet.{u}) : Over S ⥤ SSet.{u} where
  obj X := simplicialRelativeLeftCone X.hom
  map g := simplicialRelativeLeftConeMap g.left (Over.w g)
  map_id X := simplicialRelativeLeftConeMap_id X.hom
  map_comp g g' := (simplicialRelativeLeftConeMap_comp _ (Over.w g) _ (Over.w g')).symm

theorem simplicialRelativeLeftConeFunctor_map {X Y : Over S} (g : X ⟶ Y) :
    (simplicialRelativeLeftConeFunctor S).map g = simplicialRelativeLeftConeMap g.left (Over.w g) :=
  rfl

end

end HigherToposTheory
