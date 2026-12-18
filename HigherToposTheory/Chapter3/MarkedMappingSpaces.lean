/-
The definition of `markedCore` follows the definition of `SSet.equivalenceCore` in
LeanFormalizations/Quasicategories/EquivalenceCore.lean at 8ee304188d38b22d3972836a7a7f75c9c4a04c41.
Copyright (c) 2026 The lean-formalizations contributors.
Used under Apache-2.0, see LICENSES/lean-formalizations-Apache-2.0.txt.
-/
module

public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter2.CartesianFibrations
public import HigherToposTheory.Chapter2.LeftFibrationEquivalences
public import HigherToposTheory.Chapter2.SimplicialFactorizations
public import LeanFormalizations.Quasicategories.EquivalenceCoreUniversalProperty
public import LeanFormalizations.Quasicategories.CategoricalEquivalences

/-!
# Marked mapping spaces over a base

HTT §3.1.3, the paragraphs before Remark 3.1.3.1, Remark 3.1.3.1 and the first assertion of
Remark 3.1.3.4 (April 9, 2017, printed pp. 154–155,
[PDF pp. 172–173](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=172)).

## Mapping spaces

For marked simplicial sets `X` and `Y`, `MarkedSSet.flatMap X Y` is `Map♭(X, Y)`, the underlying
simplicial set of the internal hom `Y^X` of `Set⁺_Δ` (`ihomObj`, `MarkedSSet.monoidalClosed`).
For any marked simplicial set `Z`, `markedCore Z` is the simplicial subset of the simplices all of
whose edges are marked, and `MarkedSSet.sharpMap X Y` is `Map♯(X, Y)`, the marked core of `Y^X`.
Maps `K ⟶ Map♭(X, Y)` are maps `K♭ × X ⟶ Y` (`flatMapEquiv`), and maps `K ⟶ Map♯(X, Y)` are
maps `K♯ × X ⟶ Y` (`sharpMapEquiv`), because maps `K♯ ⟶ Z` are maps `K ⟶ markedCore Z`
(`sharpHomEquivMarkedCore`).

For `X` and `Y` over `S`, an `n`-simplex of `Map♭(X, Y)` lies in `flatMapOver X Y`, written
`Map♭_S(X, Y)`, when its transpose `X × Δⁿ ⟶ Y` lies over the projection `X × Δⁿ ⟶ X ⟶ S`.
We mark an edge of `Map♭_S(X, Y)` when it is marked in `Y^X`; this is `markedMapOver X Y`.
Maps `Z ⟶ markedMapOver X Y` are the maps `X × Z ⟶ Y` over `S` (`markedMapOverEquiv`).
`sharpMapOver X Y`, written `Map♯_S(X, Y)`, is the marked core of `markedMapOver X Y`, which is the
part of `Map♯(X, Y)` lying in `Map♭_S(X, Y)` (`sharpMapOver_eq_preimage`). Maps from `K` are maps
from `K♭ × X`, respectively `K♯ × X`, over `S` (`flatMapOverEquiv`, `sharpMapOverEquiv`).

## Remark 3.1.3.1

Let `Y ⟶ S♯` lift against every marked anodyne map, for example `Y♮ ⟶ S♯` for a Cartesian
fibration (Proposition 3.1.1.6). A lifting problem of a marked anodyne map `i` against
`markedMapOver X Y ⟶ (Δ⁰)♯` is one of `X × i` against `Y ⟶ S♯`, and `X × i` is marked anodyne
(Proposition 3.1.2.3). So `markedMapOver X Y ⟶ (Δ⁰)♯` lifts against marked anodyne maps
(`rlp_markedAnodyne_markedMapOver`). By Remark 3.1.1.10, `Map♭_S(X, Y) ⟶ Δ⁰` is a Cartesian
fibration, so `Map♭_S(X, Y)` is an ∞-category (`quasicategory_flatMapOver`), and its marked edges
are its Cartesian edges over the point. These are its equivalences (Remark 2.4.1.4 (∗), in the form
`isCartesianEdge_iff_isIso_homMk_of_isTerminal`). Both `Map♯_S(X, Y)` and the shared equivalence
core consist of the simplices all of whose edges have this property, so they agree
(`sharpMapOver_eq_equivalenceCore`). The equivalence core of an ∞-category is its largest Kan
subcomplex (`SSet.isGreatest_kanSubcomplex_equivalenceCore`), which gives
`isGreatest_kanSubcomplex_sharpMapOver`.

## Remark 3.1.3.4

Precomposition with a map `f : X ⟶ X'` over `S` is `markedMapOverPrecomp f Y`. Its underlying map
`Map♭_S(X', Y) ⟶ Map♭_S(X, Y)` is `flatMapOverPrecomp f Y`. If `f` is marked anodyne and `g` is a
cofibration, a lifting problem of `g` against `markedMapOverPrecomp f Y` is one of the
pushout-product of `f` and `g` against `Y ⟶ S♯`. That pushout-product is marked anodyne
(Proposition 3.1.2.3), which gives `hasLiftingProperty_markedMapOverPrecomp`. Taking for `g` the
maps `(∂Δⁿ)♭ ⊆ (Δⁿ)♭` shows that `flatMapOverPrecomp f Y` is a trivial Kan fibration
(`trivialKanFibrations_flatMapOverPrecomp`). The map also passes the shared
categorical-equivalence test `SSet.categoricalEquivalences`
(`categoricalEquivalences_flatMapOverPrecomp`). The remark's conclusion, that `f` is a Cartesian
equivalence, is `MarkedSSet.isCartesianEquivalence_of_markedAnodyne` in
`HigherToposTheory.Chapter4.CategoricalEquivalenceApplications`. Cartesian equivalences are
defined through condition (1) of Proposition 3.1.3.3 in
`HigherToposTheory.Chapter3.CartesianEquivalences`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  MorphismProperty Opposite
open scoped Simplicial

universe u

namespace HigherToposTheory

namespace MarkedSSet

/-! ### Simplices whose edges are marked -/

/-- The simplicial subset of the simplices of `Z` all of whose edges are marked. -/
def markedCore (Z : MarkedSSet.{u}) : Z.obj.Subcomplex where
  obj n := {σ | ∀ θ : ⦋1⦌ ⟶ n.unop, SSet.yonedaEquiv.symm (Z.obj.map θ.op σ) ∈ Z.marked}
  map f _ hσ θ := by
    have h := hσ (θ ≫ f.unop)
    rwa [op_comp, Quiver.Hom.op_unop, Functor.map_comp_apply] at h

theorem mem_markedCore_iff (Z : MarkedSSet.{u}) {n : SimplexCategoryᵒᵖ} (σ : Z.obj.obj n) :
    σ ∈ (markedCore Z).obj n ↔
      ∀ θ : ⦋1⦌ ⟶ n.unop, SSet.yonedaEquiv.symm (Z.obj.map θ.op σ) ∈ Z.marked :=
  Iff.rfl

/-- An edge lies in the marked core exactly when it is marked. -/
theorem edge_mem_markedCore_iff (Z : MarkedSSet.{u}) (s : Z.obj _⦋1⦌) :
    s ∈ (markedCore Z).obj (op ⦋1⦌) ↔ SSet.yonedaEquiv.symm s ∈ Z.marked := by
  refine ⟨fun h ↦ ?_, fun h θ ↦ ?_⟩
  · simpa using h (𝟙 _)
  · rw [← SSet.yonedaEquiv_symm_naturality_left]
    exact stdSimplex_one_comp_mem h _

/-- The marked core is determined by the marked edges: it is the equivalence core when the marked
edges are the edges with an inverse. -/
theorem markedCore_eq_equivalenceCore (Z : MarkedSSet.{u})
    (h : ∀ s : Z.obj _⦋1⦌,
      SSet.yonedaEquiv.symm s ∈ Z.marked ↔ Nonempty (SSet.Edge.mk' s).InvStruct) :
    markedCore Z = SSet.equivalenceCore Z.obj := by
  ext n σ
  exact forall_congr' fun θ ↦ h _

/-- A map `K♯ ⟶ Z` lands in the marked core of `Z`. -/
theorem range_le_markedCore {K : SSet.{u}} {Z : MarkedSSet.{u}} (g : sharp.obj K ⟶ Z) :
    SSet.Subcomplex.range g.hom ≤ markedCore Z := by
  rintro n _ ⟨k, rfl⟩ θ
  rw [← NatTrans.naturality_apply, ← SSet.yonedaEquiv_symm_comp]
  exact g.map_mem trivial

/-- Maps `K♯ ⟶ Z` are maps from `K` to the marked core of `Z`. -/
noncomputable def sharpHomEquivMarkedCore (K : SSet.{u}) (Z : MarkedSSet.{u}) :
    (sharp.obj K ⟶ Z) ≃ (K ⟶ (markedCore Z : SSet.{u})) where
  toFun g := SSet.Subcomplex.lift g.hom (range_le_markedCore g)
  invFun f :=
    { hom := f ≫ (markedCore Z).ι
      map_mem {e} _ := by
        rw [← SSet.yonedaEquiv.symm_apply_apply e, SSet.yonedaEquiv_symm_comp]
        exact (edge_mem_markedCore_iff Z _).1 (f.app _ (SSet.yonedaEquiv e)).2 }
  left_inv _ := rfl
  right_inv f := by
    rw [← cancel_mono (markedCore Z).ι]
    rfl

/-! ### The mapping spaces `Map♭(X, Y)` and `Map♯(X, Y)` -/

/-- HTT §3.1.3: `Map♭(X, Y)`, the underlying simplicial set of the internal hom `Y^X`. -/
protected abbrev flatMap (X Y : MarkedSSet.{u}) : SSet.{u} :=
  (ihomObj X Y).obj

/-- `Map♭(X, Y)` is the underlying simplicial set of `(ihom X).obj Y`. -/
theorem flatMap_eq (X Y : MarkedSSet.{u}) : MarkedSSet.flatMap X Y = ((ihom X).obj Y).obj :=
  rfl

/-- HTT §3.1.3: `Map♯(X, Y) ⊆ Map♭(X, Y)`, the simplices all of whose edges are marked in
`Y^X`. -/
protected abbrev sharpMap (X Y : MarkedSSet.{u}) : (MarkedSSet.flatMap X Y).Subcomplex :=
  markedCore (ihomObj X Y)

/-- HTT §3.1.3: maps `K ⟶ Map♭(X, Y)` are maps `K♭ × X ⟶ Y`. -/
noncomputable def flatMapEquiv (K : SSet.{u}) (X Y : MarkedSSet.{u}) :
    (K ⟶ MarkedSSet.flatMap X Y) ≃ (flat.obj K ⊗ X ⟶ Y) :=
  (flatHomEquiv K (ihomObj X Y)).symm.trans
    ((ihomEquiv (flat.obj K)).symm.trans ((β_ X (flat.obj K)).homCongr (Iso.refl Y)))

/-- HTT §3.1.3: maps `K ⟶ Map♯(X, Y)` are maps `K♯ × X ⟶ Y`. -/
noncomputable def sharpMapEquiv (K : SSet.{u}) (X Y : MarkedSSet.{u}) :
    (K ⟶ (MarkedSSet.sharpMap X Y : SSet.{u})) ≃ (sharp.obj K ⊗ X ⟶ Y) :=
  (sharpHomEquivMarkedCore K (ihomObj X Y)).symm.trans
    ((ihomEquiv (sharp.obj K)).symm.trans ((β_ X (sharp.obj K)).homCongr (Iso.refl Y)))

theorem flatMapEquiv_symm_ι (K : SSet.{u}) (X Y : MarkedSSet.{u}) (φ : flat.obj K ⊗ X ⟶ Y) :
    (flatMapEquiv K X Y).symm φ ≫ (ihomSubcomplex X Y).ι =
      curry ((β_ X.obj K).hom ≫ φ.hom) :=
  rfl

/-! ### Transposes of maps into the internal hom -/

variable {X Y : MarkedSSet.{u}}

/-- The transpose of a composite `Z' ⟶ Z ⟶ Y^X` is the transpose of `Z ⟶ Y^X` restricted
along `X × Z' ⟶ X × Z`. -/
theorem uncurryHom_comp {Z Z' : MarkedSSet.{u}} (h : Z' ⟶ Z) (ψ : Z ⟶ ihomObj X Y) :
    uncurryHom (h ≫ ψ) = X ◁ h ≫ uncurryHom ψ := by
  apply hom_ext
  change uncurry ((h.hom ≫ ψ.hom) ≫ _) = (X ◁ h).hom ≫ uncurry (ψ.hom ≫ _)
  rw [whiskerLeft_hom, Category.assoc, uncurry_natural_left]
  rfl

/-- Two maps out of `A ⊗ K` agree when they agree on `A ⊗ Δⁿ` for every simplex `Δⁿ ⟶ K`. -/
private theorem tensor_hom_ext_of_simplices {A K T : SSet.{u}} {F G : A ⊗ K ⟶ T}
    (h : ∀ (n : SimplexCategory) (k : K.obj (op n)),
      A ◁ SSet.yonedaEquiv.symm k ≫ F = A ◁ SSet.yonedaEquiv.symm k ≫ G) : F = G := by
  apply curry_injective
  ext ⟨n⟩ k
  have hk := congrArg SSet.yonedaEquiv
    (show SSet.yonedaEquiv.symm k ≫ curry F = SSet.yonedaEquiv.symm k ≫ curry G by
      rw [← curry_natural_left, ← curry_natural_left, h])
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at hk
  exact hk

end MarkedSSet

/-! ### Mapping spaces over `S` -/

namespace MarkedSSet

variable {S : SSet.{u}}

/-- HTT §3.1.3: `Map♭_S(X, Y) ⊆ Map♭(X, Y)` for `X` and `Y` over `S`. An `n`-simplex lies in it
when its transpose `X × Δⁿ ⟶ Y` lies over the projection `X × Δⁿ ⟶ X ⟶ S`. -/
def flatMapOver (X Y : MarkedSSetOver S) : (MarkedSSet.flatMap X.left Y.left).Subcomplex where
  obj n := {σ | uncurry (SSet.yonedaEquiv.symm σ ≫ (ihomSubcomplex X.left Y.left).ι) ≫
    Y.hom.hom = fst _ _ ≫ X.hom.hom}
  map {n m} f σ hσ := by
    have hσ' : uncurry (SSet.yonedaEquiv.symm σ ≫ (ihomSubcomplex X.left Y.left).ι) ≫
      Y.hom.hom = fst _ _ ≫ X.hom.hom := hσ
    change uncurry (SSet.yonedaEquiv.symm ((MarkedSSet.flatMap X.left Y.left).map f σ) ≫ _) ≫
      _ = _
    rw [show f = f.unop.op from rfl, ← SSet.yonedaEquiv_symm_naturality_left, Category.assoc,
      uncurry_natural_left, Category.assoc, hσ', whiskerLeft_fst_assoc]

theorem mem_flatMapOver_iff (X Y : MarkedSSetOver S) {n : SimplexCategoryᵒᵖ}
    (σ : (MarkedSSet.flatMap X.left Y.left).obj n) :
    σ ∈ (flatMapOver X Y).obj n ↔
      uncurry (SSet.yonedaEquiv.symm σ ≫ (ihomSubcomplex X.left Y.left).ι) ≫ Y.hom.hom =
        fst _ _ ≫ X.hom.hom :=
  Iff.rfl

/-- A map `K ⟶ Map♭(X, Y)` lands in `Map♭_S(X, Y)` exactly when its transpose `X × K ⟶ Y` lies
over the projection `X × K ⟶ X ⟶ S`. -/
theorem range_le_flatMapOver_iff {X Y : MarkedSSetOver S} {K : SSet.{u}}
    (g : K ⟶ MarkedSSet.flatMap X.left Y.left) :
    SSet.Subcomplex.range g ≤ flatMapOver X Y ↔
      uncurry (g ≫ (ihomSubcomplex X.left Y.left).ι) ≫ Y.hom.hom = fst _ _ ≫ X.hom.hom := by
  constructor
  · intro h
    refine tensor_hom_ext_of_simplices fun n k ↦ ?_
    have hk : g.app _ k ∈ (flatMapOver X Y).obj _ := h _ ⟨k, rfl⟩
    rw [mem_flatMapOver_iff, ← SSet.yonedaEquiv_symm_comp, Category.assoc] at hk
    rw [← Category.assoc, ← uncurry_natural_left, hk, whiskerLeft_fst_assoc]
  · rintro h n _ ⟨k, rfl⟩
    rw [mem_flatMapOver_iff, ← SSet.yonedaEquiv_symm_comp, Category.assoc, uncurry_natural_left,
      Category.assoc, h, whiskerLeft_fst_assoc]

/-- `Map♭_S(X, Y)`, with an edge marked when it is marked in the internal hom `Y^X`. -/
abbrev markedMapOver (X Y : MarkedSSetOver S) : MarkedSSet.{u} :=
  (ihomObj X.left Y.left).comap (flatMapOver X Y).ι

/-- HTT §3.1.3: `Map♯_S(X, Y)`, the simplices of `Map♭_S(X, Y)` all of whose edges are marked in
`Y^X`. -/
abbrev sharpMapOver (X Y : MarkedSSetOver S) : (flatMapOver X Y : SSet.{u}).Subcomplex :=
  markedCore (markedMapOver X Y)

/-- `Map♯_S(X, Y)` is the part of `Map♯(X, Y)` that lies in `Map♭_S(X, Y)`. -/
theorem sharpMapOver_eq_preimage (X Y : MarkedSSetOver S) :
    sharpMapOver X Y = (MarkedSSet.sharpMap X.left Y.left).preimage (flatMapOver X Y).ι := by
  ext n σ
  refine forall_congr' fun θ ↦ ?_
  change SSet.yonedaEquiv.symm ((flatMapOver X Y : SSet.{u}).map θ.op σ) ≫
    (flatMapOver X Y).ι ∈ (ihomObj X.left Y.left).marked ↔ _
  rw [SSet.yonedaEquiv_symm_comp]
  rfl

/-- Maps `Z ⟶ Map♭_S(X, Y)`, marked by `Y^X`, are maps `X × Z ⟶ Y` over `S`. -/
noncomputable def markedMapOverEquiv (X Y : MarkedSSetOver S) (Z : MarkedSSet.{u}) :
    (Z ⟶ markedMapOver X Y) ≃ {φ : X.left ⊗ Z ⟶ Y.left // φ ≫ Y.hom = fst _ _ ≫ X.hom} where
  toFun g := ⟨uncurryHom (g ≫ comapHom _ _), hom_ext <|
    (range_le_flatMapOver_iff (g.hom ≫ (flatMapOver X Y).ι)).1 (by
      rintro n _ ⟨k, rfl⟩
      exact (g.hom.app _ k).2)⟩
  invFun φ :=
    { hom := SSet.Subcomplex.lift (curryHom φ.1).hom ((range_le_flatMapOver_iff _).2
        (by rw [curryHom_hom_ι, uncurry_curry]; exact congrArg Hom.hom φ.2))
      map_mem := (curryHom φ.1).map_mem }
  left_inv g := by
    apply hom_ext
    rw [← cancel_mono (flatMapOver X Y).ι]
    change (curryHom (uncurryHom (g ≫ comapHom _ _))).hom = _
    rw [show curryHom (uncurryHom (g ≫ comapHom _ _)) = g ≫ comapHom _ _ from
      (ihomEquiv Z).apply_symm_apply _]
    rfl
  right_inv φ := by
    apply Subtype.ext
    change uncurryHom (⟨_ ≫ _, _⟩ : Z ⟶ ihomObj X.left Y.left) = φ.1
    exact (ihomEquiv Z).symm_apply_apply φ.1

theorem markedMapOverEquiv_apply_coe (X Y : MarkedSSetOver S) {Z : MarkedSSet.{u}}
    (g : Z ⟶ markedMapOver X Y) :
    (markedMapOverEquiv X Y Z g).1 = uncurryHom (g ≫ comapHom _ _) :=
  rfl

/-- `markedMapOverEquiv` is natural in `Z`. -/
theorem markedMapOverEquiv_comp (X Y : MarkedSSetOver S) {Z Z' : MarkedSSet.{u}} (h : Z' ⟶ Z)
    (g : Z ⟶ markedMapOver X Y) :
    (markedMapOverEquiv X Y Z' (h ≫ g)).1 = X.left ◁ h ≫ (markedMapOverEquiv X Y Z g).1 := by
  rw [markedMapOverEquiv_apply_coe, markedMapOverEquiv_apply_coe, Category.assoc, uncurryHom_comp]

/-- Moving the factor `X` of a product over `S` to the other side. -/
noncomputable def overBraidingEquiv (X Y : MarkedSSetOver S) (Z : MarkedSSet.{u}) :
    {φ : X.left ⊗ Z ⟶ Y.left // φ ≫ Y.hom = fst _ _ ≫ X.hom} ≃
      {φ : Z ⊗ X.left ⟶ Y.left // φ ≫ Y.hom = snd _ _ ≫ X.hom} :=
  ((β_ X.left Z).homCongr (Iso.refl Y.left)).subtypeEquiv fun φ ↦ by
    simp only [Iso.homCongr_apply, Iso.refl_hom, Category.comp_id, Category.assoc]
    constructor
    · intro h
      rw [h, braiding_inv_fst_assoc]
    · intro h
      rw [← cancel_epi (β_ X.left Z).inv, h, braiding_inv_fst_assoc]

/-- HTT §3.1.3: maps `K ⟶ Map♭_S(X, Y)` are maps `K♭ × X ⟶ Y` over `S`. -/
noncomputable def flatMapOverEquiv (K : SSet.{u}) (X Y : MarkedSSetOver S) :
    (K ⟶ (flatMapOver X Y : SSet.{u})) ≃
      {φ : flat.obj K ⊗ X.left ⟶ Y.left // φ ≫ Y.hom = snd _ _ ≫ X.hom} :=
  (flatHomEquiv K (markedMapOver X Y)).symm.trans
    ((markedMapOverEquiv X Y _).trans (overBraidingEquiv X Y _))

/-- The transpose of a map `K ⟶ Map♭_S(X, Y)` is the transpose of its composite with the
inclusion into `Map♭(X, Y)`: `Map♭_S(X, Y)` classifies the maps `K♭ × X ⟶ Y` over `S`. -/
theorem flatMapOverEquiv_apply_coe (K : SSet.{u}) (X Y : MarkedSSetOver S)
    (g : K ⟶ (flatMapOver X Y : SSet.{u})) :
    (flatMapOverEquiv K X Y g).1 = flatMapEquiv K X.left Y.left (g ≫ (flatMapOver X Y).ι) :=
  rfl

/-- HTT §3.1.3: maps `K ⟶ Map♯_S(X, Y)` are maps `K♯ × X ⟶ Y` over `S`. -/
noncomputable def sharpMapOverEquiv (K : SSet.{u}) (X Y : MarkedSSetOver S) :
    (K ⟶ (sharpMapOver X Y : SSet.{u})) ≃
      {φ : sharp.obj K ⊗ X.left ⟶ Y.left // φ ≫ Y.hom = snd _ _ ≫ X.hom} :=
  (sharpHomEquivMarkedCore K (markedMapOver X Y)).symm.trans
    ((markedMapOverEquiv X Y _).trans (overBraidingEquiv X Y _))

/-- The transpose of a map `K ⟶ Map♯_S(X, Y)`, viewed in `Map♭_S(X, Y)`, is the restriction of
its transpose `K♯ × X ⟶ Y` to `K♭ × X`. -/
theorem flatMapOverEquiv_comp_sharpMapOver_ι (K : SSet.{u}) (X Y : MarkedSSetOver S)
    (g : K ⟶ (sharpMapOver X Y : SSet.{u})) :
    (flatMapOverEquiv K X Y (g ≫ (sharpMapOver X Y).ι)).1 =
      flatToSharp.app K ▷ X.left ≫ (sharpMapOverEquiv K X Y g).1 := by
  have h : (flatHomEquiv K (markedMapOver X Y)).symm (g ≫ (sharpMapOver X Y).ι) =
      flatToSharp.app K ≫ (sharpHomEquivMarkedCore K _).symm g :=
    hom_ext (Category.id_comp _).symm
  change (β_ X.left (flat.obj K)).inv ≫
      (markedMapOverEquiv X Y _ ((flatHomEquiv K _).symm (g ≫ _))).1 ≫ 𝟙 _ =
    flatToSharp.app K ▷ X.left ≫ (β_ X.left (sharp.obj K)).inv ≫
      (markedMapOverEquiv X Y _ ((sharpHomEquivMarkedCore K _).symm g)).1 ≫ 𝟙 _
  rw [h, markedMapOverEquiv_comp, BraidedCategory.braiding_inv_naturality_left_assoc,
    Category.assoc]

/-- Over a terminal simplicial set, every map is compatible with the projections:
`Map♭_S(X, Y)` is all of `Map♭(X, Y)`. -/
theorem flatMapOver_eq_top_of_isTerminal (hS : IsTerminal S) (X Y : MarkedSSetOver S) :
    flatMapOver X Y = ⊤ := by
  ext n σ
  exact iff_of_true (hS.hom_ext _ _) trivial

/-! ### Remark 3.1.3.1 -/

/-- If `Y ⟶ S♯` lifts against every marked anodyne map, so does `Map♭_S(X, Y) ⟶ (Δ⁰)♯`, with the
marking of `Y^X`: a lifting problem of a marked anodyne map `i` against it is one of `X × i`
against `Y ⟶ S♯`, and `X × i` is marked anodyne (Proposition 3.1.2.3). -/
theorem rlp_markedAnodyne_markedMapOver (X : MarkedSSetOver S) {Y : MarkedSSetOver S}
    (hY : markedAnodyne.rlp Y.hom) :
    markedAnodyne.rlp ((sharpHomEquiv (markedMapOver X Y) Δ[0]).symm
      (SSet.stdSimplex.isTerminalObj₀.from _)) := by
  intro A B i hi
  refine ⟨fun {t b} _ ↦ ?_⟩
  let φ := markedMapOverEquiv X Y A t
  have sq : CommSq φ.1 (X.left ◁ i) Y.hom (fst _ _ ≫ X.hom) :=
    ⟨by rw [φ.2, whiskerLeft_fst_assoc]⟩
  have := hY _ (markedAnodyne_whiskerLeft hi X.left)
  refine ⟨⟨⟨(markedMapOverEquiv X Y B).symm ⟨sq.lift, sq.fac_right⟩, ?_, ?_⟩⟩⟩
  · apply (markedMapOverEquiv X Y A).injective
    apply Subtype.ext
    rw [markedMapOverEquiv_comp, Equiv.apply_symm_apply]
    exact sq.fac_left
  · exact hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- By Remark 3.1.1.10, `Map♭_S(X, Y) ⟶ Δ⁰` is a Cartesian fibration whose Cartesian edges are the
edges marked in `Y^X`. -/
theorem isCartesianFibration_flatMapOver (X : MarkedSSetOver S) {Y : MarkedSSetOver S}
    (hY : markedAnodyne.rlp Y.hom) :
    IsCartesianFibration (SSet.stdSimplex.isTerminalObj₀.from (flatMapOver X Y : SSet.{u})) ∧
      ∀ e, e ∈ (markedMapOver X Y).marked ↔
        IsCartesianEdge (SSet.stdSimplex.isTerminalObj₀.from (flatMapOver X Y : SSet.{u})) e :=
  (rlp_markedAnodyne_toSharp_iff _ _).1 (rlp_markedAnodyne_markedMapOver X hY)

/-- `Map♭_S(X, Y)` is an ∞-category when `Y ⟶ S♯` lifts against every marked anodyne map. -/
theorem quasicategory_flatMapOver (X : MarkedSSetOver S) {Y : MarkedSSetOver S}
    (hY : markedAnodyne.rlp Y.hom) : (flatMapOver X Y : SSet.{u}).Quasicategory :=
  (SSet.quasicategory_iff_of_isTerminal _ SSet.stdSimplex.isTerminalObj₀).2
    (isCartesianFibration_flatMapOver X hY).1.innerFibration

/-- An edge of `Map♭_S(X, Y)` is marked in `Y^X` exactly when it is an equivalence, i.e. has an
inverse up to homotopy. -/
theorem mem_markedMapOver_marked_iff (X : MarkedSSetOver S) {Y : MarkedSSetOver S}
    (hY : markedAnodyne.rlp Y.hom) (s : (flatMapOver X Y : SSet.{u}) _⦋1⦌) :
    SSet.yonedaEquiv.symm s ∈ (markedMapOver X Y).marked ↔
      Nonempty (SSet.Edge.mk' s).InvStruct := by
  have := quasicategory_flatMapOver X hY
  rw [(isCartesianFibration_flatMapOver X hY).2]
  exact (isCartesianEdge_iff_isIso_homMk_of_isTerminal _ SSet.stdSimplex.isTerminalObj₀
    (SSet.Edge.mk' s)).trans (isIso_homMk_iff_nonempty_invStruct _)

/-- `Map♯_S(X, Y)` is the equivalence core of the ∞-category `Map♭_S(X, Y)`. -/
theorem sharpMapOver_eq_equivalenceCore (X : MarkedSSetOver S) {Y : MarkedSSetOver S}
    (hY : markedAnodyne.rlp Y.hom) :
    sharpMapOver X Y = SSet.equivalenceCore (flatMapOver X Y : SSet.{u}) :=
  markedCore_eq_equivalenceCore _ (mem_markedMapOver_marked_iff X hY)

/-- Among the simplicial subsets of `Map♭_S(X, Y)` that are Kan complexes, `Map♯_S(X, Y)` is the
greatest. -/
theorem isGreatest_kanSubcomplex_sharpMapOver (X : MarkedSSetOver S) {Y : MarkedSSetOver S}
    (hY : markedAnodyne.rlp Y.hom) :
    IsGreatest {A | SSet.KanComplex (SSet.Subcomplex.toSSet A)} (sharpMapOver X Y) := by
  have := quasicategory_flatMapOver X hY
  rw [sharpMapOver_eq_equivalenceCore X hY]
  exact SSet.isGreatest_kanSubcomplex_equivalenceCore _

/-- HTT Remark 3.1.3.1, first assertion: for a Cartesian fibration `p : Y ⟶ S`, `Map♭_S(X, Y♮)`
is an ∞-category. -/
theorem quasicategory_flatMapOver_natural (X : MarkedSSetOver S) {Y : SSet.{u}} {p : Y ⟶ S}
    (hp : IsCartesianFibration p) :
    (flatMapOver X (MarkedSSetOver.mk (natural p hp) p) : SSet.{u}).Quasicategory :=
  quasicategory_flatMapOver X (rlp_markedAnodyne_naturalHom hp)

/-- HTT Remark 3.1.3.1, second assertion: for a Cartesian fibration `p : Y ⟶ S`, `Map♯_S(X, Y♮)`
is the greatest simplicial subset of `Map♭_S(X, Y♮)` that is a Kan complex. -/
theorem isGreatest_kanSubcomplex_sharpMapOver_natural (X : MarkedSSetOver S) {Y : SSet.{u}}
    {p : Y ⟶ S} (hp : IsCartesianFibration p) :
    IsGreatest {A | SSet.KanComplex (SSet.Subcomplex.toSSet A)}
      (sharpMapOver X (MarkedSSetOver.mk (natural p hp) p)) :=
  isGreatest_kanSubcomplex_sharpMapOver X (rlp_markedAnodyne_naturalHom hp)

/-- HTT Remark 3.1.3.1 in terms of the shared equivalence core: `Map♯_S(X, Y♮)` is the equivalence
core of `Map♭_S(X, Y♮)`. -/
theorem sharpMapOver_natural_eq_equivalenceCore (X : MarkedSSetOver S) {Y : SSet.{u}}
    {p : Y ⟶ S} (hp : IsCartesianFibration p) :
    sharpMapOver X (MarkedSSetOver.mk (natural p hp) p) =
      SSet.equivalenceCore (flatMapOver X (MarkedSSetOver.mk (natural p hp) p) : SSet.{u}) :=
  sharpMapOver_eq_equivalenceCore X (rlp_markedAnodyne_naturalHom hp)

/-! ### Remark 3.1.3.4 -/

/-- Precomposition with `f : X ⟶ X'` over `S`, as a map `Map♭_S(X', Y) ⟶ Map♭_S(X, Y)` of
marked simplicial sets. -/
noncomputable def markedMapOverPrecomp {X X' : MarkedSSetOver S} (f : X ⟶ X')
    (Y : MarkedSSetOver S) : markedMapOver X' Y ⟶ markedMapOver X Y :=
  (markedMapOverEquiv X Y _).symm ⟨f.left ▷ _ ≫ (markedMapOverEquiv X' Y _ (𝟙 _)).1, by
    rw [Category.assoc, (markedMapOverEquiv X' Y _ (𝟙 _)).2, whiskerRight_fst_assoc, Over.w f]⟩

/-- The transpose of `g ≫ markedMapOverPrecomp f Y` is the transpose of `g` restricted along
`f × Z`. -/
theorem markedMapOverEquiv_comp_precomp {X X' : MarkedSSetOver S} (f : X ⟶ X')
    (Y : MarkedSSetOver S) {Z : MarkedSSet.{u}} (g : Z ⟶ markedMapOver X' Y) :
    (markedMapOverEquiv X Y Z (g ≫ markedMapOverPrecomp f Y)).1 =
      f.left ▷ Z ≫ (markedMapOverEquiv X' Y Z g).1 := by
  rw [markedMapOverEquiv_comp, markedMapOverPrecomp, Equiv.apply_symm_apply]
  dsimp only
  rw [whisker_exchange_assoc, ← markedMapOverEquiv_comp, Category.comp_id]

/-- HTT §3.1.3: the map `Map♭_S(X', Y) ⟶ Map♭_S(X, Y)` given by precomposition with
`f : X ⟶ X'` over `S`. -/
noncomputable abbrev flatMapOverPrecomp {X X' : MarkedSSetOver S} (f : X ⟶ X')
    (Y : MarkedSSetOver S) : (flatMapOver X' Y : SSet.{u}) ⟶ (flatMapOver X Y : SSet.{u}) :=
  (markedMapOverPrecomp f Y).hom

/-- In terms of maps `K♭ × X' ⟶ Y` over `S`, `flatMapOverPrecomp f Y` is precomposition with
`K♭ × f`. -/
theorem flatMapOverEquiv_comp_precomp {X X' : MarkedSSetOver S} (f : X ⟶ X')
    (Y : MarkedSSetOver S) {K : SSet.{u}} (g : K ⟶ (flatMapOver X' Y : SSet.{u})) :
    (flatMapOverEquiv K X Y (g ≫ flatMapOverPrecomp f Y)).1 =
      flat.obj K ◁ f.left ≫ (flatMapOverEquiv K X' Y g).1 := by
  change (β_ X.left (flat.obj K)).inv ≫
      (markedMapOverEquiv X Y _ ((flatHomEquiv K _).symm g ≫ markedMapOverPrecomp f Y)).1 ≫ 𝟙 _ =
    flat.obj K ◁ f.left ≫ (β_ X'.left (flat.obj K)).inv ≫
      (markedMapOverEquiv X' Y _ ((flatHomEquiv K _).symm g)).1 ≫ 𝟙 _
  rw [markedMapOverEquiv_comp_precomp, Category.assoc,
    ← BraidedCategory.braiding_inv_naturality_right_assoc]

private theorem hasLiftingProperty_markedMapOverPrecomp_of_pushoutProduct
    {X X' : MarkedSSetOver S} (f : X ⟶ X') {Y : MarkedSSetOver S}
    (hY : markedAnodyne.rlp Y.hom) {A B : MarkedSSet.{u}} (g : A ⟶ B)
    (hfg : markedAnodyne (Arrow.mk f.left □ Arrow.mk g).hom) :
    HasLiftingProperty g (markedMapOverPrecomp f Y) := by
  refine ⟨fun {t b} sq ↦ ?_⟩
  let P := Functor.PushoutObjObj.ofHasPushout (curriedTensor MarkedSSet.{u}) f.left g
  let α := markedMapOverEquiv X' Y A t
  let β := markedMapOverEquiv X Y B b
  have hw : f.left ▷ A ≫ α.1 = X.left ◁ g ≫ β.1 := by
    rw [← markedMapOverEquiv_comp_precomp, sq.w, markedMapOverEquiv_comp]
  have sq' : CommSq (P.isPushout.desc α.1 β.1 hw) P.ι Y.hom (fst _ _ ≫ X'.hom) := by
    refine ⟨P.isPushout.hom_ext ?_ ?_⟩
    · rw [P.isPushout.inl_desc_assoc, α.2, P.inl_ι_assoc]
      exact (whiskerLeft_fst_assoc _ _ _).symm
    · rw [P.isPushout.inr_desc_assoc, β.2, P.inr_ι_assoc]
      change _ = f.left ▷ B ≫ _
      rw [whiskerRight_fst_assoc, Over.w f]
  have := hY _ ((markedAnodyne_pushoutProduct_iff P).1 hfg)
  refine ⟨⟨⟨(markedMapOverEquiv X' Y B).symm ⟨sq'.lift, sq'.fac_right⟩, ?_, ?_⟩⟩⟩
  · apply (markedMapOverEquiv X' Y A).injective
    apply Subtype.ext
    rw [markedMapOverEquiv_comp, Equiv.apply_symm_apply]
    dsimp only
    rw [show X'.left ◁ g = P.inl ≫ P.ι from P.inl_ι.symm, Category.assoc, sq'.fac_left,
      P.isPushout.inl_desc]
  · apply (markedMapOverEquiv X Y B).injective
    apply Subtype.ext
    rw [markedMapOverEquiv_comp_precomp, Equiv.apply_symm_apply]
    dsimp only
    rw [show f.left ▷ B = P.inr ≫ P.ι from P.inr_ι.symm, Category.assoc, sq'.fac_left,
      P.isPushout.inr_desc]

/-- If `f : X ⟶ X'` over `S` is marked anodyne and `Y ⟶ S♯` lifts against every marked anodyne
map, then precomposition with `f` lifts against every cofibration `g`: a lifting problem of `g`
against it is one of the pushout-product of `f` and `g` against `Y ⟶ S♯`, and that pushout-product
is marked anodyne (Proposition 3.1.2.3). -/
theorem hasLiftingProperty_markedMapOverPrecomp {X X' : MarkedSSetOver S} (f : X ⟶ X')
    (hf : markedAnodyne f.left) {Y : MarkedSSetOver S} (hY : markedAnodyne.rlp Y.hom)
    {A B : MarkedSSet.{u}} (g : A ⟶ B) (hg : cofibrations g) :
    HasLiftingProperty g (markedMapOverPrecomp f Y) :=
  hasLiftingProperty_markedMapOverPrecomp_of_pushoutProduct f hY g
    (markedAnodyne_pushoutProduct hf hg)

/-- If `f` is a cofibration over `S` and the marked target lifts against every marked anodyne
map over `S♯`, then precomposition with `f` lifts against every marked anodyne map.
This is the marked lifting comparison used in
[HTT Lemma 3.1.3.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=175)
(April 9, 2017, printed p. 157). -/
theorem rlp_markedAnodyne_markedMapOverPrecomp {X X' : MarkedSSetOver S} (f : X ⟶ X')
    (hf : cofibrations f.left) {Y : MarkedSSetOver S} (hY : markedAnodyne.rlp Y.hom) :
    markedAnodyne.rlp (markedMapOverPrecomp f Y) :=
  fun _ _ g hg ↦ hasLiftingProperty_markedMapOverPrecomp_of_pushoutProduct f hY g
    (markedAnodyne_pushoutProduct_comm.2 (markedAnodyne_pushoutProduct hg hf))

/-- If `f : X ⟶ X'` over `S` is marked anodyne and `Y ⟶ S♯` lifts against every marked anodyne
map, then `Map♭_S(X', Y) ⟶ Map♭_S(X, Y)` is a trivial Kan fibration. -/
theorem trivialKanFibrations_flatMapOverPrecomp {X X' : MarkedSSetOver S} (f : X ⟶ X')
    (hf : markedAnodyne f.left) {Y : MarkedSSetOver S} (hY : markedAnodyne.rlp Y.hom) :
    trivialKanFibrations (flatMapOverPrecomp f Y) := by
  rw [trivialKanFibrations_iff]
  intro n
  rw [← hasLiftingProperty_flat_map_iff]
  refine hasLiftingProperty_markedMapOverPrecomp f hf hY _ ?_
  rw [cofibrations_iff]
  exact inferInstanceAs (Mono (SSet.boundary n).ι)

/-- HTT Remark 3.1.3.4, first assertion: if `f : X ⟶ X'` over `S` is marked anodyne, then
`Map♭_S(X', Z♮) ⟶ Map♭_S(X, Z♮)` is a trivial Kan fibration for every Cartesian fibration
`p : Z ⟶ S`. -/
theorem trivialKanFibrations_flatMapOverPrecomp_natural {X X' : MarkedSSetOver S} (f : X ⟶ X')
    (hf : markedAnodyne f.left) {Z : SSet.{u}} {p : Z ⟶ S} (hp : IsCartesianFibration p) :
    trivialKanFibrations (flatMapOverPrecomp f (MarkedSSetOver.mk (natural p hp) p)) :=
  trivialKanFibrations_flatMapOverPrecomp f hf (rlp_markedAnodyne_naturalHom hp)

/-- The map `Map♭_S(X', Z♮) ⟶ Map♭_S(X, Z♮)` of Remark 3.1.3.4 passes the shared
categorical-equivalence test, since it lifts against every monomorphism. The remark's conclusion,
for the categorical equivalences of Definition 1.1.5.14, is
`MarkedSSet.isCartesianEquivalence_of_markedAnodyne`. -/
theorem categoricalEquivalences_flatMapOverPrecomp {X X' : MarkedSSetOver S} (f : X ⟶ X')
    (hf : markedAnodyne f.left) {Z : SSet.{u}} {p : Z ⟶ S} (hp : IsCartesianFibration p) :
    SSet.categoricalEquivalences (flatMapOverPrecomp f (MarkedSSetOver.mk (natural p hp) p)) :=
  SSet.categoricalEquivalence_of_rlp_monomorphisms (by
    rw [SSet.rlp_monomorphisms]
    exact trivialKanFibrations_flatMapOverPrecomp_natural f hf hp)

end MarkedSSet

end HigherToposTheory
