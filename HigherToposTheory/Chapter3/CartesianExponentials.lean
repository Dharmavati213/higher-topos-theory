module

public import HigherToposTheory.Chapter3.MarkedAnodyneOvercategories
public import HigherToposTheory.Chapter3.MarkedPushoutProducts
public import LeanFormalizations.Quasicategories.PointwiseIsomorphisms
public import Mathlib.CategoryTheory.LiftingProperties.Adjunction

/-!
# Exponentials of Cartesian fibrations

HTT Proposition 3.1.2.1 (April 9, 2017, printed pp. 151–153,
[PDF pp. 169–171](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=169)). For a Cartesian
fibration `p : X ⟶ S` and a simplicial set `K`, the map `pᴷ : Xᴷ ⟶ Sᴷ` is a Cartesian fibration
(`isCartesianFibration_ihom_map`). An edge of `Xᴷ` is `pᴷ`-Cartesian exactly when its value at
each vertex of `K` is `p`-Cartesian (`isCartesianEdge_ihom_map_iff`). Here `Xᴷ` is Mathlib's
internal hom `(ihom K).obj X`, the functor simplicial set `functorSimplicialSet K X` of Notation
1.2.7.2, and `evalAtVertex k X : Xᴷ ⟶ X` evaluates at the vertex `k`. It is the shared evaluation
map `LeanFormalizations.Quasicategories.PointwiseIsomorphisms.evaluation`. For a quasicategory `X`
and `S = Δ⁰`, the Cartesian edges over the point are the isomorphisms
(`isCartesianEdge_iff_isIso_homMk_of_isTerminal`), and part (2) becomes the shared
`isIso_homMk_iff` of that module: an edge of `Xᴷ` is an isomorphism exactly when its values at all
vertices of `K` are.

## The argument

We follow the source.

* By Proposition 3.1.1.6, `X♮ ⟶ S♯` lifts against every marked anodyne map
  (`rlp_markedAnodyne_naturalHom`).
* For any marked simplicial set `Z`, the product `Z × f` of a marked anodyne map `f` is marked
  anodyne (Proposition 3.1.2.3, `markedAnodyne_whiskerLeft`). By the adjunction between `Z × -`
  and `(-)^Z`, the map `q^Z` lifts against every marked anodyne map when `q` does
  (`rlp_markedAnodyne_ihom_map`).
* For `Z = K♭`, every simplex of `Yᴷ` defines a marked map `K♭ × (Δⁿ)♭ ⟶ Y`
  (`ihomSubcomplex_flat_eq_top`), and an edge is marked in `Y^{K♭}` exactly when its value at every
  vertex of `K` is marked in `Y` (`isMarkedTensorHom_flat_sharp_iff`). So `Y^{K♭}` is isomorphic to
  `flatExp K Y`, the simplicial set `Yᴷ` with these edges marked (`ihomFlatIso`). In particular
  `(S♯)^{K♭}` is `(Sᴷ)♯` (`flatExpSharpIso`), and `(X♮)^{K♭}` is `Xᴷ` with the edges that are
  `p`-Cartesian at every vertex marked.
* Remark 3.1.1.10 applied to `flatExp K X♮ ⟶ (Sᴷ)♯` gives both parts of the proposition. It also
  shows `flatExp K X♮ = (Xᴷ)♮` for the Cartesian fibration `pᴷ` (`flatExp_natural`), so
  `(X♮)^{K♭} ≅ (Xᴷ)♮` via `ihomFlatIso` (`ihomFlatNaturalIso`).
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  MorphismProperty
open scoped Simplicial

universe u

namespace HigherToposTheory

/-! ### Evaluation at a vertex -/

/-- Evaluation `Xᴷ ⟶ X` at a vertex `k` of `K`: the shared evaluation map
`LeanFormalizations.Quasicategories.PointwiseIsomorphisms.evaluation`. -/
noncomputable def evalAtVertex {K : SSet.{u}} (k : K _⦋0⦌) (X : SSet.{u}) :
    (ihom K).obj X ⟶ X :=
  LeanFormalizations.Quasicategories.PointwiseIsomorphisms.evaluation K X k

/-- Evaluating a family `Z ⟶ Xᴷ` at `k` restricts its transpose `K × Z ⟶ X` to `{k} × Z`. -/
theorem comp_evalAtVertex {K X Z : SSet.{u}} (k : K _⦋0⦌) (e : Z ⟶ (ihom K).obj X) :
    e ≫ evalAtVertex k X = lift (SSet.const k) (𝟙 Z) ≫ uncurry e := by
  have h : e ≫ lift (SSet.const k) (𝟙 _) = lift (SSet.const k) (𝟙 Z) ≫ K ◁ e := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
  rw [uncurry_eq, evalAtVertex,
    LeanFormalizations.Quasicategories.PointwiseIsomorphisms.evaluation, ← Category.assoc, h,
    Category.assoc]

/-- Evaluation at a vertex is natural in the target. -/
theorem ihom_map_comp_evalAtVertex {K X S : SSet.{u}} (k : K _⦋0⦌) (p : X ⟶ S) :
    (ihom K).map p ≫ evalAtVertex k S = evalAtVertex k X ≫ p := by
  rw [comp_evalAtVertex, ← Category.id_comp ((ihom K).map p), uncurry_natural_right,
    uncurry_id_eq_ev, evalAtVertex,
    LeanFormalizations.Quasicategories.PointwiseIsomorphisms.evaluation, Category.assoc]

namespace MarkedSSet

/-! ### Exponentials of maps lifting against marked anodyne maps -/

/-- The underlying map of `q^Z` is the map `(ihom Z.obj).map q.hom` of internal homs of the
underlying simplicial sets, restricted to the simplicial subsets of marked maps. -/
theorem ihom_map_hom_ι (Z : MarkedSSet.{u}) {Y Y' : MarkedSSet.{u}} (q : Y ⟶ Y') :
    ((ihom Z).map q).hom ≫ (ihomSubcomplex Z Y').ι =
      (ihomSubcomplex Z Y).ι ≫ (ihom Z.obj).map q.hom := by
  change (curryHom (uncurryHom (𝟙 (ihomObj Z Y)) ≫ q)).hom ≫ _ = _
  rw [curryHom_hom_ι]
  change curry (tensorHomUnderlying (uncurryHom (𝟙 (ihomObj Z Y))) ≫ q.hom) = _
  rw [tensorHomUnderlying_uncurryHom, curry_natural_right, id_hom, Category.id_comp,
    curry_uncurry]

/-- If `q` lifts against every marked anodyne map, so does `q^Z` for every marked simplicial set
`Z`: a lifting problem of `f` against `q^Z` is one of `Z × f` against `q`, and `Z × f` is marked
anodyne (Proposition 3.1.2.3). -/
theorem rlp_markedAnodyne_ihom_map (Z : MarkedSSet.{u}) {Y Y' : MarkedSSet.{u}} {q : Y ⟶ Y'}
    (hq : markedAnodyne.rlp q) : markedAnodyne.rlp ((ihom Z).map q) := fun _ _ f hf ↦
  ((ihom.adjunction Z).hasLiftingProperty_iff f q).1 (hq _ (markedAnodyne_whiskerLeft hf Z))

/-! ### Exponentials by a minimally marked simplicial set -/

/-- Every simplex of `Yᴷ` lies in `Y^{K♭}`: a marked edge of `K♭ × (Δⁿ)♭` is degenerate. -/
theorem ihomSubcomplex_flat_eq_top (K : SSet.{u}) (Y : MarkedSSet.{u}) :
    ihomSubcomplex (flat.obj K) Y = ⊤ := by
  ext n x
  refine iff_of_true (fun c h₁ h₂ ↦ flat_tensor_comp_mem _ (c := c) ⟨h₁, h₂⟩) trivial

/-- A map `K × Δ¹ ⟶ Y` preserves the markings of `K♭ × (Δ¹)♯` exactly when its restriction to
`{k} × Δ¹` is marked for every vertex `k` of `K`. -/
theorem isMarkedTensorHom_flat_sharp_iff (K : SSet.{u}) (Y : MarkedSSet.{u})
    (f : K ⊗ Δ[1] ⟶ Y.obj) :
    IsMarkedTensorHom (flat.obj K) (sharp.obj Δ[1]) Y f ↔
      ∀ k : K _⦋0⦌, lift (SSet.const k) (𝟙 _) ≫ f ∈ Y.marked := by
  constructor
  · intro hf k
    exact hf (by rw [lift_fst]; exact ⟨k, rfl⟩) trivial
  · rintro hf c ⟨k, hk⟩ -
    have hc : c = (c ≫ snd _ _) ≫ lift (SSet.const k) (𝟙 _) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, SSet.comp_const, hk]
      · rw [Category.assoc, lift_snd, Category.comp_id]
    rw [hc, Category.assoc]
    exact stdSimplex_one_comp_mem (hf k) _

/-- The simplicial set `Yᴷ`, with an edge marked when its value at every vertex of `K` is marked
in `Y`. It is the internal hom `Y^{K♭}` (`ihomFlatIso`). -/
abbrev flatExp (K : SSet.{u}) (Y : MarkedSSet.{u}) : MarkedSSet.{u} where
  obj := (ihom K).obj Y.obj
  marked := {e | ∀ k : K _⦋0⦌, e ≫ evalAtVertex k Y.obj ∈ Y.marked}
  const_mem x k := by
    rw [SSet.const_comp]
    exact Y.const_mem _

theorem mem_flatExp_marked_iff (K : SSet.{u}) (Y : MarkedSSet.{u})
    (e : (Δ[1] : SSet.{u}) ⟶ (ihom K).obj Y.obj) :
    e ∈ (flatExp K Y).marked ↔ ∀ k : K _⦋0⦌, e ≫ evalAtVertex k Y.obj ∈ Y.marked :=
  Iff.rfl

/-- The inverse of the inclusion of `Y^{K♭}` into `Yᴷ`, which is an isomorphism of simplicial sets
(`ihomSubcomplex_flat_eq_top`). -/
noncomputable def ihomFlatInv (K : SSet.{u}) (Y : MarkedSSet.{u}) :
    (ihom K).obj Y.obj ⟶ (ihomSubcomplex (flat.obj K) Y : SSet.{u}) :=
  SSet.Subcomplex.lift (𝟙 _) (by rw [ihomSubcomplex_flat_eq_top]; exact le_top)

@[reassoc (attr := simp)]
theorem ihomFlatInv_ι (K : SSet.{u}) (Y : MarkedSSet.{u}) :
    ihomFlatInv K Y ≫ (ihomSubcomplex (flat.obj K) Y).ι = 𝟙 _ :=
  SSet.Subcomplex.lift_ι _ _

@[reassoc (attr := simp)]
theorem ι_ihomFlatInv (K : SSet.{u}) (Y : MarkedSSet.{u}) :
    (ihomSubcomplex (flat.obj K) Y).ι ≫ ihomFlatInv K Y = 𝟙 _ := by
  rw [← cancel_mono (ihomSubcomplex (flat.obj K) Y).ι, Category.assoc, ihomFlatInv_ι,
    Category.comp_id, Category.id_comp]

/-- The internal hom `Y^{K♭}` is `flatExp K Y`: its underlying simplicial set is all of `Yᴷ`, and
an edge is marked when it is marked at every vertex of `K`. -/
noncomputable def ihomFlatIso (K : SSet.{u}) (Y : MarkedSSet.{u}) :
    ihomObj (flat.obj K) Y ≅ flatExp K Y where
  hom :=
    { hom := (ihomSubcomplex (flat.obj K) Y).ι
      map_mem {e} he k := by
        change (e ≫ (ihomSubcomplex (flat.obj K) Y).ι) ≫ evalAtVertex k Y.obj ∈ Y.marked
        rw [comp_evalAtVertex]
        exact (isMarkedTensorHom_flat_sharp_iff K Y _).1 he k }
  inv :=
    { hom := ihomFlatInv K Y
      map_mem {e} he := by
        rw [mem_ihomObj_marked_iff, isMarkedTensorHom_flat_sharp_iff]
        intro k
        rw [Category.assoc, ihomFlatInv_ι, Category.comp_id, ← comp_evalAtVertex]
        exact he k }
  hom_inv_id := hom_ext (ι_ihomFlatInv K Y)
  inv_hom_id := hom_ext (ihomFlatInv_ι K Y)

theorem ihomFlatIso_hom_hom (K : SSet.{u}) (Y : MarkedSSet.{u}) :
    (ihomFlatIso K Y).hom.hom = (ihomSubcomplex (flat.obj K) Y).ι :=
  rfl

/-- The map `flatExp K Y ⟶ flatExp K Y'` induced by `q : Y ⟶ Y'`, with underlying map
`(ihom K).map q.hom`. -/
@[simps]
noncomputable def flatExpMap (K : SSet.{u}) {Y Y' : MarkedSSet.{u}} (q : Y ⟶ Y') :
    flatExp K Y ⟶ flatExp K Y' where
  hom := (ihom K).map q.hom
  map_mem {e} he k := by
    rw [Category.assoc, ihom_map_comp_evalAtVertex, ← Category.assoc]
    exact q.map_mem (he k)

/-- Under `ihomFlatIso`, the map `q^{K♭}` is `flatExpMap K q`. -/
noncomputable def ihomFlatArrowIso (K : SSet.{u}) {Y Y' : MarkedSSet.{u}} (q : Y ⟶ Y') :
    Arrow.mk ((ihom (flat.obj K)).map q) ≅ Arrow.mk (flatExpMap K q) :=
  Arrow.isoMk (ihomFlatIso K Y) (ihomFlatIso K Y') (hom_ext (ihom_map_hom_ι (flat.obj K) q).symm)

/-- If `q` lifts against every marked anodyne map, so does `flatExpMap K q`. -/
theorem rlp_markedAnodyne_flatExpMap (K : SSet.{u}) {Y Y' : MarkedSSet.{u}} {q : Y ⟶ Y'}
    (hq : markedAnodyne.rlp q) : markedAnodyne.rlp (flatExpMap K q) :=
  (markedAnodyne.rlp.arrow_mk_iso_iff (ihomFlatArrowIso K q)).1
    (rlp_markedAnodyne_ihom_map (flat.obj K) hq)

/-- Every edge of `flatExp K S♯` is marked, so it is `(Sᴷ)♯`. -/
noncomputable def flatExpSharpIso (K S : SSet.{u}) :
    flatExp K (sharp.obj S) ≅ sharp.obj ((ihom K).obj S) where
  hom := ⟨𝟙 _, fun _ ↦ trivial⟩
  inv := ⟨𝟙 _, fun _ _ ↦ trivial⟩

/-! ### Proposition 3.1.2.1 -/

/-- For a Cartesian fibration `p : X ⟶ S`, the map `pᴷ : flatExp K X♮ ⟶ (Sᴷ)♯` lifts against every
marked anodyne map. Here `flatExp K X♮` is `Xᴷ` with the edges that are `p`-Cartesian at every
vertex of `K` marked. -/
theorem rlp_markedAnodyne_flatExp_natural {X S : SSet.{u}} {p : X ⟶ S}
    (hp : IsCartesianFibration p) (K : SSet.{u}) :
    markedAnodyne.rlp
      ((sharpHomEquiv (flatExp K (natural p hp)) ((ihom K).obj S)).symm ((ihom K).map p)) :=
  (markedAnodyne.rlp.arrow_mk_iso_iff (Arrow.isoMk (f := Arrow.mk (flatExpMap K (naturalHom p hp)))
    (Iso.refl (flatExp K (natural p hp))) (flatExpSharpIso K S) (hom_ext rfl))).1
    (rlp_markedAnodyne_flatExpMap K (rlp_markedAnodyne_naturalHom hp))

end MarkedSSet

/-- HTT Proposition 3.1.2.1 (1): for a Cartesian fibration `p : X ⟶ S` and any simplicial set
`K`, the map `pᴷ : Xᴷ ⟶ Sᴷ` is a Cartesian fibration. -/
theorem isCartesianFibration_ihom_map {X S : SSet.{u}} {p : X ⟶ S} (hp : IsCartesianFibration p)
    (K : SSet.{u}) : IsCartesianFibration ((ihom K).map p) :=
  ((MarkedSSet.rlp_markedAnodyne_toSharp_iff _ _).1
    (MarkedSSet.rlp_markedAnodyne_flatExp_natural hp K)).1

/-- HTT Proposition 3.1.2.1 (2): for a Cartesian fibration `p : X ⟶ S`, an edge of `Xᴷ` is
`pᴷ`-Cartesian if and only if its value at every vertex of `K` is `p`-Cartesian. -/
theorem isCartesianEdge_ihom_map_iff {X S : SSet.{u}} {p : X ⟶ S} (hp : IsCartesianFibration p)
    (K : SSet.{u}) (e : (Δ[1] : SSet.{u}) ⟶ (ihom K).obj X) :
    IsCartesianEdge ((ihom K).map p) e ↔ ∀ k : K _⦋0⦌, IsCartesianEdge p (e ≫ evalAtVertex k X) :=
  (((MarkedSSet.rlp_markedAnodyne_toSharp_iff _ _).1
    (MarkedSSet.rlp_markedAnodyne_flatExp_natural hp K)).2 e).symm

/-- HTT Proposition 3.1.2.1 in the notation of Definition 3.1.1.8: `(X♮)^{K♭}`, described by
`flatExp`, is `(Xᴷ)♮` for the Cartesian fibration `pᴷ`. -/
theorem MarkedSSet.flatExp_natural {X S : SSet.{u}} {p : X ⟶ S} (hp : IsCartesianFibration p)
    (K : SSet.{u}) :
    MarkedSSet.flatExp K (MarkedSSet.natural p hp) =
      MarkedSSet.natural ((ihom K).map p) (isCartesianFibration_ihom_map hp K) := by
  obtain ⟨_, h⟩ := (MarkedSSet.rlp_markedAnodyne_toSharp_iff_eq_natural _ _).1
    (MarkedSSet.rlp_markedAnodyne_flatExp_natural hp K)
  exact h

/-- `(X♮)^{K♭} ≅ (Xᴷ)♮` for a Cartesian fibration `p : X ⟶ S`: the internal hom is isomorphic to
`flatExp K X♮` (`ihomFlatIso`), which is `(Xᴷ)♮` (`flatExp_natural`). -/
noncomputable def MarkedSSet.ihomFlatNaturalIso {X S : SSet.{u}} {p : X ⟶ S}
    (hp : IsCartesianFibration p) (K : SSet.{u}) :
    (ihom (MarkedSSet.flat.obj K)).obj (MarkedSSet.natural p hp) ≅
      MarkedSSet.natural ((ihom K).map p) (isCartesianFibration_ihom_map hp K) :=
  MarkedSSet.ihomFlatIso K _ ≪≫ eqToIso (MarkedSSet.flatExp_natural hp K)

end HigherToposTheory
