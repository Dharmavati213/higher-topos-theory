module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter2.OvercategoryRightFibration
public import HigherToposTheory.Chapter2.OvercategoryFiberPushouts
public import HigherToposTheory.Chapter2.NerveCartesianFibrations
public import HigherToposTheory.Chapter2.CartesianFibrations
public import HigherToposTheory.Chapter2.SimplicialFactorizations
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import LeanFormalizations.InfinityCosmos.QuasicategoryHomotopyCategories
public import Mathlib.CategoryTheory.Sites.Grothendieck
public import Mathlib.CategoryTheory.Sites.Sieves.Functoriality
import HigherToposTheory.Chapter2.CartesianEdges
import HigherToposTheory.Chapter2.LocallyCartesianCriterion
import LeanFormalizations.Quasicategories.LeftAnodyneOvercategoryRestriction
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Sieves, Grothendieck topologies, and covering-sieve fibrations on ∞-categories

Formalization of HTT §6.2.2 (`6.2.2.1`, `6.2.2.2`, `6.2.2.3`, `6.2.2.8`; April 9, 2017,
[PDF pp. 595–598](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=595),
printed pp. 577–580):

- **Definition 6.2.2.1**: `InfinitySieve C` (precomposition-closed full subcategories of `C`),
  functorial pullback `InfinitySieve.comap`, order isomorphism along categorical equivalences
  `InfinitySieve.comapEquivOfCategoricalEquivalence`, characteristic-map bijection
  `InfinitySieve.charMapEquiv : InfinitySieve C ≃ (C ⟶ Δ[1])`, sieves `ObjectSieve c` on a
  vertex `c : C _⦋0⦌`, unique pullback `ObjectSieve.pullback f` along an edge `f : Δ[1] ⟶ C`
  via `C_{/f}`, and `InfinityGrothendieckTopology C`.
- **Example 6.2.2.2**: `trivialInfinityGrothendieckTopology C`, in which only the maximal sieve
  `⊤` on each vertex is covering.
- **Remark 6.2.2.3**: The canonical comparison functor
  `overHomotopyFunctor c : (simplicialOvercategory (SSet.const c)).HomotopyCategory ⥤ Over (SSet.HomotopyCategory.mk c)`
  is surjective on objects and full for every quasicategory `C`, inducing an order isomorphism
  `sieveEquivObjectSieve c : Sieve (SSet.HomotopyCategory.mk c) ≃o ObjectSieve c` commuting with
  pullbacks along edges, hence a bijection
  `infinityGrothendieckTopologyEquivHomotopy C : InfinityGrothendieckTopology C ≃ CategoryTheory.GrothendieckTopology C.HomotopyCategory`
  and specialization
  `infinityGrothendieckTopologyNerveEquiv A : InfinityGrothendieckTopology (nerve A) ≃ CategoryTheory.GrothendieckTopology A`
  for ordinary small categories `A`.
- **Notation 6.2.2.8**: For an ordinary small category `C` with `J : GrothendieckTopology C`, the
  covering-sieve category `CovCat J`, its Grothendieck fibration `CovCat.forget J : CovCat J ⥤ C`,
  Cartesian nerve `CovCat.isCartesianFibration_nerveMap_forget`, and for an ∞-category `C` with
  `J : InfinityGrothendieckTopology C`, the fiber product
  `covInfinityCat J := pullback (nerveAdjunction.unit.app C) (nerveMap (CovCat.forget _))`
  (`C ×_{N(hC)} N(Cov(hC))`), its quasicategory property `quasicategory_covInfinityCat`, its
  Cartesian fibration `isCartesianFibration_covForget`, and the identification of its strict fibers
  `covInfinityCatFiberIso` with the nerves of the posets of covering sieves.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
  (exists_edge_of_homotopyCategory_hom
   rlp_monomorphisms_leftJoinExtensionsRestrict_of_leftAnodyne)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison
  (compStruct_of_homMk_comp_eq)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private theorem homotopyCategory_objEquiv_symm {C : SSet.{u}} (v : C _⦋0⦌) :
    SSet.HomotopyCategory.objEquiv.symm v = SSet.HomotopyCategory.mk v :=
  SSet.HomotopyCategory.objEquiv.injective (by simp)

/-- Endpoint vertex of an edge `f : Δ[1] ⟶ C`: `0` is source, `1` is target. -/
abbrev edgeVertex {C : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C) (i : Fin 2) : C _⦋0⦌ :=
  f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)

private theorem δ_yonedaEquiv {C : SSet.{u}} {n : ℕ} (f : (Δ[n + 1] : SSet.{u}) ⟶ C)
    (i : Fin (n + 2)) :
    C.δ i (SSet.yonedaEquiv f) = SSet.yonedaEquiv (stdSimplex.δ i ≫ f) := by
  rw [SSet.yonedaEquiv_comp]
  have hNat := ConcreteCategory.congr_hom (f.naturality (SimplexCategory.δ i).op)
    (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌))
  exact hNat.symm

theorem edge_δ_one {C : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C) :
    C.δ 1 (SSet.yonedaEquiv f) = edgeVertex f 0 := by
  rw [δ_yonedaEquiv, SSet.yonedaEquiv_comp]
  congr 1
  apply SSet.stdSimplex.objEquiv.injective
  ext i; fin_cases i; rfl

theorem edge_δ_zero {C : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C) :
    C.δ 0 (SSet.yonedaEquiv f) = edgeVertex f 1 := by
  rw [δ_yonedaEquiv, SSet.yonedaEquiv_comp]
  congr 1
  apply SSet.stdSimplex.objEquiv.injective
  ext i; fin_cases i; rfl

/-- The `Edge` in `C` classified by a 1-simplex `f : Δ[1] ⟶ C`. -/
@[expose]
def edgeOfMap {C : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C) :
    C.Edge (edgeVertex f 0) (edgeVertex f 1) :=
  SSet.Edge.mk (SSet.yonedaEquiv f) (edge_δ_one f) (edge_δ_zero f)

/-! ### Section 1: Sieves on an ∞-category (HTT Definition 6.2.2.1, part 1) -/

/-- **HTT Definition 6.2.2.1 (part 1).** A sieve on an ∞-category (or arbitrary simplicial set) `C`
is a full subcategory `C⁽⁰⁾ ⊆ C` (specified by an `ObjectProperty C.HomotopyCategory`) closed under
precomposition: whenever there is a morphism `x ⟶ y` in `hC` and `y ∈ C⁽⁰⁾`, we also have
`x ∈ C⁽⁰⁾`. -/
structure InfinitySieve (C : SSet.{u}) where
  /-- The predicate on objects of the homotopy category defining the full subcategory. -/
  obj : ObjectProperty C.HomotopyCategory
  /-- Downward closure under morphisms in the homotopy category. -/
  closed : ∀ ⦃x y : C.HomotopyCategory⦄, (x ⟶ y) → obj y → obj x

namespace InfinitySieve

@[ext]
theorem ext {C : SSet.{u}} {S T : InfinitySieve C} (h : ∀ x, S.obj x ↔ T.obj x) : S = T := by
  cases S; cases T; congr; funext x; exact propext (h x)

/-- The full subcomplex `C⁽⁰⁾ ⊆ C` associated to a sieve on `C`. -/
@[expose]
def subcomplex {C : SSet.{u}} (S : InfinitySieve C) : C.Subcomplex :=
  fullSubcategory C S.obj

theorem mem_subcomplex_obj_zero {C : SSet.{u}} (S : InfinitySieve C) (x : C _⦋0⦌) :
    x ∈ S.subcomplex.obj (op ⦋0⦌) ↔ S.obj (SSet.HomotopyCategory.mk x) :=
  mem_fullSubcategory_obj_zero S.obj x

theorem subcomplex_injective {C : SSet.{u}} :
    Function.Injective (subcomplex (C := C)) := by
  intro S T h
  ext x
  obtain ⟨v, rfl⟩ := SSet.HomotopyCategory.objEquiv.symm.surjective x
  rw [homotopyCategory_objEquiv_symm]
  have hv := congrArg (fun A : C.Subcomplex ↦ v ∈ A.obj (op ⦋0⦌)) h
  simpa only [subcomplex, mem_fullSubcategory_obj_zero] using iff_of_eq hv

/-- Downward closure in `hC` is equivalent to downward closure along all 1-simplices `Δ[1] ⟶ C`. -/
theorem closed_iff_edges {C : SSet.{u}} (P : ObjectProperty C.HomotopyCategory) :
    (∀ ⦃x y : C.HomotopyCategory⦄, (x ⟶ y) → P y → P x) ↔
      ∀ (f : (Δ[1] : SSet.{u}) ⟶ C),
        P (SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) →
        P (SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) := by
  constructor
  · intro h f h1
    exact h (SSet.HomotopyCategory.homMk (edgeOfMap f)) h1
  · intro h x y a hy
    induction a using SSet.HomotopyCategory.hom_rec with
    | homMk e =>
      rename_i x₀ y₀
      let f : (Δ[1] : SSet.{u}) ⟶ C := SSet.yonedaEquiv.symm e.edge
      have hf0 : edgeVertex f 0 = x₀ := by
        rw [← edge_δ_one f, Equiv.apply_symm_apply]; exact e.src_eq
      have hf1 : edgeVertex f 1 = y₀ := by
        rw [← edge_δ_zero f, Equiv.apply_symm_apply]; exact e.tgt_eq
      have h1 : P (SSet.HomotopyCategory.mk (edgeVertex f 1)) := by rw [hf1]; exact hy
      have h0 : P (SSet.HomotopyCategory.mk (edgeVertex f 0)) := h f h1
      rwa [hf0] at h0
    | comp _ _ ha hb => exact ha (hb hy)

instance (C : SSet.{u}) : PartialOrder (InfinitySieve C) where
  le S T := ∀ x, S.obj x → T.obj x
  le_refl _ _ h := h
  le_trans _ _ _ h₁ h₂ x hx := h₂ x (h₁ x hx)
  le_antisymm _ _ h₁ h₂ := ext fun x ↦ ⟨h₁ x, h₂ x⟩

instance (C : SSet.{u}) : OrderTop (InfinitySieve C) where
  top := ⟨⊤, fun _ _ _ _ ↦ trivial⟩
  le_top _ _ _ := trivial

instance (C : SSet.{u}) : OrderBot (InfinitySieve C) where
  bot := ⟨⊥, fun _ _ _ h ↦ h.elim⟩
  bot_le _ _ h := h.elim

@[simp]
theorem top_obj {C : SSet.{u}} (x : C.HomotopyCategory) : (⊤ : InfinitySieve C).obj x :=
  trivial

@[simp]
theorem bot_obj {C : SSet.{u}} (x : C.HomotopyCategory) : ¬ (⊥ : InfinitySieve C).obj x :=
  id

/-- Pullback `f⁻¹ D⁽⁰⁾` of a sieve along a simplicial map `f : C ⟶ D`. -/
@[expose]
def comap {C D : SSet.{u}} (f : C ⟶ D) (S : InfinitySieve D) : InfinitySieve C where
  obj x := S.obj ((SSet.mapHomotopyCategory f).obj x)
  closed _ _ a hy := S.closed ((SSet.mapHomotopyCategory f).map a) hy

@[simp]
theorem comap_obj {C D : SSet.{u}} (f : C ⟶ D) (S : InfinitySieve D) (x : C.HomotopyCategory) :
    (S.comap f).obj x ↔ S.obj ((SSet.mapHomotopyCategory f).obj x) :=
  Iff.rfl

theorem comap_mono {C D : SSet.{u}} (f : C ⟶ D) {S T : InfinitySieve D} (h : S ≤ T) :
    S.comap f ≤ T.comap f :=
  fun _ hx ↦ h _ hx

@[simp]
theorem comap_id {C : SSet.{u}} (S : InfinitySieve C) : S.comap (𝟙 C) = S := by
  ext x
  obtain ⟨v, rfl⟩ := SSet.HomotopyCategory.objEquiv.symm.surjective x
  rw [homotopyCategory_objEquiv_symm]
  rfl

@[simp]
theorem comap_comp {C D E : SSet.{u}} (f : C ⟶ D) (g : D ⟶ E) (S : InfinitySieve E) :
    S.comap (f ≫ g) = (S.comap g).comap f := by
  ext x
  obtain ⟨v, rfl⟩ := SSet.HomotopyCategory.objEquiv.symm.surjective x
  rw [homotopyCategory_objEquiv_symm]
  rfl

@[simp]
theorem comap_top {C D : SSet.{u}} (f : C ⟶ D) : (⊤ : InfinitySieve D).comap f = ⊤ := by
  ext _; exact ⟨fun _ ↦ trivial, fun _ ↦ trivial⟩

/-- The subcomplex of `S.comap f` is literally the preimage `S.subcomplex.preimage f`
(`D⁽⁰⁾ ×_D C` in HTT Definition 6.2.2.1). -/
theorem subcomplex_comap {C D : SSet.{u}} (f : C ⟶ D) (S : InfinitySieve D) :
    (S.comap f).subcomplex = S.subcomplex.preimage f := by
  ext d x
  simp only [subcomplex, mem_fullSubcategory_obj, SSet.Subcomplex.preimage_obj, Set.mem_preimage,
    comap_obj]
  constructor
  · intro hx v
    rw [← NatTrans.naturality_apply]
    exact hx v
  · intro hx v
    have hv := hx v
    rw [← NatTrans.naturality_apply] at hv
    exact hv

/-- Any full and essentially surjective functor `F : A ⥤ B` induces an order isomorphism between
downward-closed object properties on `B` and downward-closed object properties on `A`. -/
@[expose]
def downwardClosedEquivOfFullEssSurj {A B : Type u} [Category.{u} A] [Category.{u} B]
    (F : A ⥤ B) [F.Full] [F.EssSurj] :
    { P : ObjectProperty B // ∀ ⦃x y : B⦄, (x ⟶ y) → P y → P x } ≃o
      { Q : ObjectProperty A // ∀ ⦃x y : A⦄, (x ⟶ y) → Q y → Q x } where
  toFun P := ⟨fun a ↦ P.1 (F.obj a), fun _ _ g hy ↦ P.2 (F.map g) hy⟩
  invFun Q := ⟨fun b ↦ Q.1 (F.objPreimage b), fun x y g hy ↦ by
    have hMap : F.obj (F.objPreimage x) ⟶ F.obj (F.objPreimage y) :=
      (F.objObjPreimageIso x).hom ≫ g ≫ (F.objObjPreimageIso y).inv
    exact Q.2 (F.preimage hMap) hy⟩
  left_inv P := by
    apply Subtype.ext; funext b; apply propext
    exact ⟨fun h ↦ P.2 (F.objObjPreimageIso b).inv h, fun h ↦ P.2 (F.objObjPreimageIso b).hom h⟩
  right_inv Q := by
    apply Subtype.ext; funext a; apply propext
    constructor
    · intro h
      have hMap : F.obj a ⟶ F.obj (F.objPreimage (F.obj a)) := (F.objObjPreimageIso (F.obj a)).inv
      exact Q.2 (F.preimage hMap) h
    · intro h
      have hMap : F.obj (F.objPreimage (F.obj a)) ⟶ F.obj a := (F.objObjPreimageIso (F.obj a)).hom
      exact Q.2 (F.preimage hMap) h
  map_rel_iff' {P₁ P₂} := by
    constructor
    · intro h b hb
      have hb' : P₁.1 (F.obj (F.objPreimage b)) := P₁.2 (F.objObjPreimageIso b).hom hb
      exact P₂.2 (F.objObjPreimageIso b).inv (h (F.objPreimage b) hb')
    · intro h a ha
      exact h (F.obj a) ha

/-- **HTT Definition 6.2.2.1 (invariance under equivalence).** If `f : C ⟶ D` is a categorical
equivalence of ∞-categories, then pullback along `f` induces an order isomorphism
`InfinitySieve D ≃o InfinitySieve C`. -/
@[expose]
def comapEquivOfCategoricalEquivalence {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {f : C ⟶ D} (hf : SSet.categoricalEquivalences f) :
    InfinitySieve D ≃o InfinitySieve C := by
  letI : (SSet.mapHomotopyCategory f).IsEquivalence :=
    isEquivalence_hoFunctor_map_of_categoricalEquivalences hf
  let e := downwardClosedEquivOfFullEssSurj (SSet.mapHomotopyCategory f)
  exact
    { toFun := comap f
      invFun := fun S ↦
        let P := e.symm ⟨S.obj, S.closed⟩
        ⟨P.1, P.2⟩
      left_inv := fun S ↦ by
        have h := congrArg Subtype.val (e.left_inv ⟨S.obj, S.closed⟩)
        ext x
        exact iff_of_eq (congrFun h x)
      right_inv := fun S ↦ by
        have h := congrArg Subtype.val (e.right_inv ⟨S.obj, S.closed⟩)
        ext x
        exact iff_of_eq (congrFun h x)
      map_rel_iff' := fun {S T} ↦ e.map_rel_iff (a := ⟨S.obj, S.closed⟩) (b := ⟨T.obj, T.closed⟩) }

@[simp]
theorem comapEquivOfCategoricalEquivalence_apply {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] {f : C ⟶ D}
    (hf : SSet.categoricalEquivalences f) (S : InfinitySieve D) :
    comapEquivOfCategoricalEquivalence hf S = S.comap f :=
  rfl

/-- Classical `0`/`1` indicator bit (`0` for `True`, `1` for `False`) used by `charMap`. -/
@[expose]
def charBit (P : Prop) : Fin 2 := by
  classical exact if P then 0 else 1

private theorem charBit_of_pos {P : Prop} (h : P) : charBit P = 0 := by
  classical simp [charBit, h]

private theorem charBit_of_neg {P : Prop} (h : ¬ P) : charBit P = 1 := by
  classical simp [charBit, h]

private theorem charBit_eq_zero_iff (P : Prop) : charBit P = 0 ↔ P := by
  by_cases h : P
  · rw [charBit_of_pos h]; simp [h]
  · rw [charBit_of_neg h]; simp [h]

/-- Characteristic map `C ⟶ Δ[1]` of a sieve `S : InfinitySieve C` (HTT p. 596–597), sending
vertices in `S` to `0` and vertices outside `S` to `1`. -/
@[expose]
def charMap {C : SSet.{u}} (S : InfinitySieve C) : C ⟶ (Δ[1] : SSet.{u}) where
  app d := TypeCat.ofHom fun x ↦
    SSet.stdSimplex.objEquiv.symm
      (SimplexCategory.Hom.mk
        ⟨fun i ↦ charBit (S.obj (SSet.HomotopyCategory.mk
            (C.map (SimplexCategory.const ⦋0⦌ d.unop i).op x))),
         fun i j hij ↦ by
          by_cases hj : S.obj (SSet.HomotopyCategory.mk
            (C.map (SimplexCategory.const ⦋0⦌ d.unop j).op x))
          · let hMon : ⦋1⦌ ⟶ d.unop :=
              SimplexCategory.Hom.mk ⟨fun k ↦ if k = 0 then i else j, fun a b hab ↦ by
                fin_cases a <;> fin_cases b
                · exact le_rfl
                · exact hij
                · exact absurd hab (by decide)
                · exact le_rfl⟩
            let e : C.Edge
                (C.map (SimplexCategory.const ⦋0⦌ d.unop i).op x)
                (C.map (SimplexCategory.const ⦋0⦌ d.unop j).op x) :=
              SSet.Edge.mk (C.map hMon.op x)
                (by
                  change C.map (SimplexCategory.δ (1 : Fin 2)).op (C.map hMon.op x) = _
                  rw [← Functor.map_comp_apply, ← op_comp]
                  have hEq : SimplexCategory.δ (1 : Fin 2) ≫ hMon =
                      SimplexCategory.const ⦋0⦌ d.unop i := by
                    ext k; fin_cases k
                    have h0 : (SimplexCategory.δ (1 : Fin 2)).toOrderHom 0 = 0 := by decide
                    change (if (SimplexCategory.δ (1 : Fin 2)).toOrderHom 0 = 0 then i else j).val = i.val
                    rw [h0]; rfl
                  rw [hEq])
                (by
                  change C.map (SimplexCategory.δ (0 : Fin 2)).op (C.map hMon.op x) = _
                  rw [← Functor.map_comp_apply, ← op_comp]
                  have hEq : SimplexCategory.δ (0 : Fin 2) ≫ hMon =
                      SimplexCategory.const ⦋0⦌ d.unop j := by
                    ext k; fin_cases k
                    have h1 : (SimplexCategory.δ (0 : Fin 2)).toOrderHom 0 = 1 := by decide
                    change (if (SimplexCategory.δ (0 : Fin 2)).toOrderHom 0 = 0 then i else j).val = j.val
                    rw [h1]; rfl
                  rw [hEq])
            have hi : S.obj (SSet.HomotopyCategory.mk
                (C.map (SimplexCategory.const ⦋0⦌ d.unop i).op x)) :=
              S.closed (SSet.HomotopyCategory.homMk e) hj
            dsimp only
            rw [charBit_of_pos hi, charBit_of_pos hj]
          · dsimp only
            rw [charBit_of_neg hj]
            exact Fin.le_last _⟩)
  naturality d₁ d₂ g := by
    ext x
    apply SSet.stdSimplex.objEquiv.injective
    ext i
    have hOp : g ≫ (SimplexCategory.const ⦋0⦌ d₂.unop i).op =
        (SimplexCategory.const ⦋0⦌ d₁.unop (g.unop.toOrderHom i)).op :=
      Quiver.Hom.unop_inj (by ext k; fin_cases k; rfl)
    have hEq : C.map (SimplexCategory.const ⦋0⦌ d₂.unop i).op (C.map g x) =
        C.map (SimplexCategory.const ⦋0⦌ d₁.unop (g.unop.toOrderHom i)).op x := by
      rw [← Functor.map_comp_apply, hOp]
    change (charBit (S.obj (SSet.HomotopyCategory.mk
        (C.map (SimplexCategory.const ⦋0⦌ d₂.unop i).op (C.map g x)))) : ℕ) =
      (charBit (S.obj (SSet.HomotopyCategory.mk
        (C.map (SimplexCategory.const ⦋0⦌ d₁.unop (g.unop.toOrderHom i)).op x))) : ℕ)
    rw [hEq]

/-- The sieve classified by a map `χ : C ⟶ Δ[1]`, namely the preimage of `{0}`. -/
@[expose]
def ofCharMap {C : SSet.{u}} (χ : C ⟶ (Δ[1] : SSet.{u})) : InfinitySieve C where
  obj x := stdSimplex.obj₀Equiv (χ.app (op ⦋0⦌) (SSet.HomotopyCategory.objEquiv x)) = 0
  closed := by
    refine (closed_iff_edges _).2 fun f h1 ↦ ?_
    have hOrd : (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv (f ≫ χ))).toOrderHom 0 ≤
        (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv (f ≫ χ))).toOrderHom 1 :=
      (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv (f ≫ χ))).toOrderHom.monotone (by decide)
    have hVal (i : Fin 2) :
        (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv (f ≫ χ))).toOrderHom i =
          stdSimplex.obj₀Equiv (χ.app (op ⦋0⦌) (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i))) := by
      have hNat := ConcreteCategory.congr_hom
        ((f ≫ χ).naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
      simp only [CategoryTheory.types_comp_apply] at hNat
      have h0 : (Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = stdSimplex.obj₀Equiv.symm i := by
        apply SSet.stdSimplex.objEquiv.injective
        ext k; fin_cases k; rfl
      rw [h0] at hNat
      have hRes := congrArg stdSimplex.obj₀Equiv hNat
      exact hRes.symm
    rw [hVal 0, hVal 1] at hOrd
    have h1' : stdSimplex.obj₀Equiv
        (χ.app (op ⦋0⦌) (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) = 0 := h1
    rw [h1'] at hOrd
    exact Fin.le_zero_iff.mp hOrd

/-- **HTT p. 596–597 (sieves as maps to `Δ[1]`).** There is a canonical bijection between sieves on
`C` and morphisms `C ⟶ Δ[1]`, sending `S` to the unique map whose preimage of `{0}` is `S`. -/
@[expose]
def charMapEquiv (C : SSet.{u}) : InfinitySieve C ≃ (C ⟶ (Δ[1] : SSet.{u})) where
  toFun := charMap
  invFun := ofCharMap
  left_inv S := by
    ext x
    obtain ⟨v, hv⟩ := SSet.HomotopyCategory.objEquiv.symm.surjective x
    rw [homotopyCategory_objEquiv_symm] at hv; subst hv
    have hId : C.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op v = v := by
      have : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by ext i; fin_cases i; rfl
      rw [this, op_id, CategoryTheory.Functor.map_id]; rfl
    change charBit (S.obj (SSet.HomotopyCategory.mk
        (C.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op v))) = 0 ↔
      S.obj (SSet.HomotopyCategory.mk v)
    rw [hId, charBit_eq_zero_iff]
  right_inv χ := by
    apply NatTrans.ext; funext d; ext x
    apply SSet.stdSimplex.objEquiv.injective
    ext i
    have hNat := ConcreteCategory.congr_hom
      (χ.naturality (SimplexCategory.const ⦋0⦌ d.unop i).op) x
    simp only [CategoryTheory.types_comp_apply] at hNat
    have hEq : stdSimplex.obj₀Equiv
        (χ.app (op ⦋0⦌) (C.map (SimplexCategory.const ⦋0⦌ d.unop i).op x)) =
        (SSet.stdSimplex.objEquiv (χ.app d x)).toOrderHom i := by
      rw [hNat]; rfl
    change (charBit (stdSimplex.obj₀Equiv
        (χ.app (op ⦋0⦌) (C.map (SimplexCategory.const ⦋0⦌ d.unop i).op x)) = 0) : ℕ) =
      ((SSet.stdSimplex.objEquiv (χ.app d x)).toOrderHom i : ℕ)
    rw [hEq]
    match (SSet.stdSimplex.objEquiv (χ.app d x)).toOrderHom i with
    | ⟨0, _⟩ => simp [charBit_of_pos]
    | ⟨1, _⟩ => simp [charBit_of_neg]

end InfinitySieve

/-! ### Section 2: Sieves on an object, pullback along edges, and ∞-Grothendieck topologies
(HTT Definition 6.2.2.1, part 2, & Example 6.2.2.2) -/

theorem edgeVertex_δ_one {C : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C) :
    stdSimplex.δ (1 : Fin 2) ≫ f = SSet.const (edgeVertex f 0) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  congr 1
  apply SSet.stdSimplex.objEquiv.injective
  ext i; fin_cases i; rfl

theorem edgeVertex_δ_zero {C : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C) :
    stdSimplex.δ (0 : Fin 2) ≫ f = SSet.const (edgeVertex f 1) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  congr 1
  apply SSet.stdSimplex.objEquiv.injective
  ext i; fin_cases i; rfl

/-- **HTT Definition 6.2.2.1 (sieve on an object).** A sieve on a vertex `c : C _⦋0⦌` is a sieve on
the overcategory `C_{/c} = simplicialOvercategory (SSet.const c)`. -/
abbrev ObjectSieve {C : SSet.{u}} (c : C _⦋0⦌) : Type u :=
  InfinitySieve (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C))

/-- The restriction map `C_{/f} ⟶ C_{/f(0)}` onto the source overcategory. -/
@[expose]
def overEdgeToSource {C : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C) :
    simplicialOvercategory f ⟶
      simplicialOvercategory (SSet.const (edgeVertex f 0) : (Δ[0] : SSet.{u}) ⟶ C) :=
  simplicialOvercategoryRestrict (stdSimplex.δ (1 : Fin 2)) (edgeVertex_δ_one f)

/-- The restriction map `C_{/f} ⟶ C_{/f(1)}` onto the target overcategory. -/
@[expose]
def overEdgeToTarget {C : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C) :
    simplicialOvercategory f ⟶
      simplicialOvercategory (SSet.const (edgeVertex f 1) : (Δ[0] : SSet.{u}) ⟶ C) :=
  simplicialOvercategoryRestrict (stdSimplex.δ (0 : Fin 2)) (edgeVertex_δ_zero f)

/-- In a quasicategory `C`, `overEdgeToSource f : C_{/f} ⟶ C_{/f(0)}` is a trivial Kan fibration
(since `δ 1 : Δ[0] ⟶ Δ[1]` is left anodyne). -/
theorem trivialKanFibrations_overEdgeToSource {C : SSet.{u}} [C.Quasicategory]
    (f : (Δ[1] : SSet.{u}) ⟶ C) :
    trivialKanFibrations (overEdgeToSource f) := by
  have hL := LeanFormalizations.Quasicategories.leftAnodyneExtensions_initialEndpoint.{u}
  have h := rlp_monomorphisms_leftJoinExtensionsRestrict_of_leftAnodyne
    (stdSimplex.δ (1 : Fin 2)) hL f
  rw [← trivialKanFibrations_eq_rlp_monomorphisms] at h
  have hR : trivialKanFibrations
      (simplicialOvercategoryRestrict (p := f) (r := stdSimplex.δ (1 : Fin 2) ≫ f)
        (stdSimplex.δ (1 : Fin 2)) rfl) :=
    (trivialKanFibrations.arrow_mk_iso_iff
      (Arrow.isoMk (simplicialOvercategoryIsoShared f)
        (simplicialOvercategoryIsoShared (stdSimplex.δ (1 : Fin 2) ≫ f))
        (simplicialOvercategoryRestrict_isoShared (stdSimplex.δ (1 : Fin 2)) f).symm)).2 h
  have aux : ∀ (r : (Δ[0] : SSet.{u}) ⟶ C) (hr : stdSimplex.δ (1 : Fin 2) ≫ f = r),
      trivialKanFibrations (simplicialOvercategoryRestrict (p := f) (r := r)
        (stdSimplex.δ (1 : Fin 2)) hr) := by
    rintro _ rfl; exact hR
  exact aux (SSet.const (edgeVertex f 0)) (edgeVertex_δ_one f)

/-- In a quasicategory `C`, `overEdgeToSource f : C_{/f} ⟶ C_{/f(0)}` is a categorical equivalence. -/
theorem categoricalEquivalences_overEdgeToSource {C : SSet.{u}} [C.Quasicategory]
    (f : (Δ[1] : SSet.{u}) ⟶ C) :
    SSet.categoricalEquivalences (overEdgeToSource f) := by
  have h := trivialKanFibrations_overEdgeToSource f
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at h
  exact SSet.categoricalEquivalence_of_rlp_monomorphisms h

/-- **HTT Definition 6.2.2.1 (pullback of an object sieve along an edge).** Given an edge
`f : Δ[1] ⟶ C` from `d = f(0)` to `c = f(1)` and a sieve `S` on `c`, `ObjectSieve.pullback f S` is
the unique sieve on `d` whose pullback to `C_{/f}` agrees with the pullback of `S` to `C_{/f}`. -/
@[expose]
def ObjectSieve.pullback {C : SSet.{u}} [C.Quasicategory] (f : (Δ[1] : SSet.{u}) ⟶ C)
    (S : ObjectSieve (edgeVertex f 1)) : ObjectSieve (edgeVertex f 0) :=
  letI : (simplicialOvercategory f).Quasicategory := quasicategory_simplicialOvercategory f
  letI : (simplicialOvercategory (SSet.const (edgeVertex f 0) : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  (InfinitySieve.comapEquivOfCategoricalEquivalence (categoricalEquivalences_overEdgeToSource f)).symm
    (S.comap (overEdgeToTarget f))

/-- Defining equation of `ObjectSieve.pullback f S` (HTT Definition 6.2.2.1). -/
theorem ObjectSieve.pullback_spec {C : SSet.{u}} [C.Quasicategory] (f : (Δ[1] : SSet.{u}) ⟶ C)
    (S : ObjectSieve (edgeVertex f 1)) :
    (ObjectSieve.pullback f S).comap (overEdgeToSource f) = S.comap (overEdgeToTarget f) := by
  let : (simplicialOvercategory f).Quasicategory := quasicategory_simplicialOvercategory f
  let : (simplicialOvercategory (SSet.const (edgeVertex f 0) : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  exact (InfinitySieve.comapEquivOfCategoricalEquivalence
    (categoricalEquivalences_overEdgeToSource f)).apply_symm_apply _

/-- Uniqueness of `ObjectSieve.pullback f S` (HTT Definition 6.2.2.1). -/
theorem ObjectSieve.pullback_unique {C : SSet.{u}} [C.Quasicategory] (f : (Δ[1] : SSet.{u}) ⟶ C)
    (S : ObjectSieve (edgeVertex f 1)) (T : ObjectSieve (edgeVertex f 0))
    (hT : T.comap (overEdgeToSource f) = S.comap (overEdgeToTarget f)) :
    T = ObjectSieve.pullback f S := by
  let : (simplicialOvercategory f).Quasicategory := quasicategory_simplicialOvercategory f
  let : (simplicialOvercategory (SSet.const (edgeVertex f 0) : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  exact (InfinitySieve.comapEquivOfCategoricalEquivalence
    (categoricalEquivalences_overEdgeToSource f)).injective
    (hT.trans (ObjectSieve.pullback_spec f S).symm)

@[simp]
theorem ObjectSieve.pullback_top {C : SSet.{u}} [C.Quasicategory] (f : (Δ[1] : SSet.{u}) ⟶ C) :
    ObjectSieve.pullback f ⊤ = ⊤ :=
  (ObjectSieve.pullback_unique f ⊤ ⊤ (by simp)).symm

/-- The edge `Δ[1] ⟶ C` classified by a vertex `v` of `C_{/c}`. -/
@[expose]
def overVertexEdge {C : SSet.{u}} (c : C _⦋0⦌)
    (v : (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) :
    (Δ[1] : SSet.{u}) ⟶ C :=
  (simplicialJoinStdIso 0 0).inv ≫ (simplicialOvercategoryVertexEquiv (SSet.const c) v).val

theorem overVertexEdge_target {C : SSet.{u}} (c : C _⦋0⦌)
    (v : (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) :
    edgeVertex (overVertexEdge c v) 1 = c := by
  have h1 : stdSimplex.δ (0 : Fin 2) ≫ overVertexEdge c v = SSet.const c := by
    dsimp only [overVertexEdge]
    rw [← Category.assoc]
    have hδ0 : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
        simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] := by
      rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr 0 0]
      change stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) = _
      congr 1; ext i; fin_cases i; rfl
    rw [hδ0]
    exact (simplicialOvercategoryVertexEquiv (SSet.const c) v).property
  have h2 := (edgeVertex_δ_zero (overVertexEdge c v)).symm.trans h1
  have h3 := congrArg SSet.yonedaEquiv h2
  simpa only [SSet.yonedaEquiv_const] using h3

theorem overVertexEdge_source {C : SSet.{u}} (c : C _⦋0⦌)
    (v : (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) :
    edgeVertex (overVertexEdge c v) 0 =
      (simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)).app (op ⦋0⦌) v := by
  have h1 : stdSimplex.δ (1 : Fin 2) ≫ overVertexEdge c v =
      SSet.const ((simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)).app
        (op ⦋0⦌) v) := by
    dsimp only [overVertexEdge]
    rw [← Category.assoc]
    have hδ1 : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
        simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] := by
      rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl 0 0]
      change stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) = _
      congr 1; ext i; fin_cases i; rfl
    rw [hδ1]
    have hProj := simplicialOvercategoryProjection_homEquiv (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)
      (SSet.const (X := (Δ[0] : SSet.{u})) v)
    have hEquiv : (simplicialOvercategoryHomEquiv (SSet.const c) Δ[0] (SSet.const v)).val =
        (simplicialOvercategoryVertexEquiv (SSet.const c) v).val := by
      have hConst : (SSet.const v : (Δ[0] : SSet.{u}) ⟶ _) = SSet.yonedaEquiv.symm v := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply]
      rw [hConst, ← simplicialOvercategoryVertexEquiv_apply]
    rw [← hEquiv, ← hProj]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const]
  have h2 := (edgeVertex_δ_one (overVertexEdge c v)).symm.trans h1
  have h3 := congrArg SSet.yonedaEquiv h2
  simpa only [SSet.yonedaEquiv_const] using h3

/-- **HTT Definition 6.2.2.1 (Grothendieck topology on an ∞-category).** A Grothendieck topology on
a quasicategory `C` specifies a set of covering sieves on each vertex `c : C _⦋0⦌` satisfying:
1. the maximal sieve `⊤` on `c` is covering;
2. for every edge `f : Δ[1] ⟶ C`, pulling back a covering sieve on `f(1)` along `f` yields a
   covering sieve on `f(0)`;
3. local character / transitivity: if `S` is a covering sieve on `c` and `R` is a sieve on `c`
   whose pullback along every edge `v ∈ S` is covering, then `R` is covering. -/
structure InfinityGrothendieckTopology (C : SSet.{u}) [C.Quasicategory] where
  /-- The set of covering sieves on each vertex `c : C _⦋0⦌`. -/
  sieves : ∀ c : C _⦋0⦌, Set (ObjectSieve c)
  /-- Axiom (1): every maximal sieve is covering. -/
  top_mem' : ∀ c : C _⦋0⦌, (⊤ : ObjectSieve c) ∈ sieves c
  /-- Axiom (2): covering sieves are stable under pullback along edges. -/
  pullback_stable' : ∀ (f : (Δ[1] : SSet.{u}) ⟶ C) (S : ObjectSieve (edgeVertex f 1)),
    S ∈ sieves (edgeVertex f 1) → ObjectSieve.pullback f S ∈ sieves (edgeVertex f 0)
  /-- Axiom (3): transitivity / local character. -/
  transitive' : ∀ (c : C _⦋0⦌) (S R : ObjectSieve c),
    S ∈ sieves c →
    (∀ v : (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌,
      S.obj (SSet.HomotopyCategory.mk v) →
      ObjectSieve.pullback (overVertexEdge c v) ((overVertexEdge_target c v).symm ▸ R) ∈
        sieves (edgeVertex (overVertexEdge c v) 0)) →
    R ∈ sieves c

namespace InfinityGrothendieckTopology

@[ext]
theorem ext {C : SSet.{u}} [C.Quasicategory] {J₁ J₂ : InfinityGrothendieckTopology C}
    (h : ∀ c S, S ∈ J₁.sieves c ↔ S ∈ J₂.sieves c) : J₁ = J₂ := by
  cases J₁; cases J₂; congr; funext c; ext S; exact h c S

end InfinityGrothendieckTopology

/-- **HTT Example 6.2.2.2.** The trivial Grothendieck topology on an ∞-category `C`, in which a
sieve on a vertex `c` is covering if and only if it is the maximal sieve `⊤`. -/
@[expose]
def trivialInfinityGrothendieckTopology (C : SSet.{u}) [C.Quasicategory] :
    InfinityGrothendieckTopology C where
  sieves c := Set.ofPred fun S : ObjectSieve c ↦ S = ⊤
  top_mem' _ := rfl
  pullback_stable' f S hS := by subst hS; exact ObjectSieve.pullback_top f
  transitive' c S R hS hR := by
    subst hS
    -- Apply `hR` to the identity vertex `id_c` of `C_{/c}`:
    let idV : (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌ :=
      (simplicialOvercategoryVertexEquiv (SSet.const c)).symm ⟨SSet.const c, SSet.comp_const _ _⟩
    have hIdEdge : overVertexEdge c idV = SSet.const c := by
      dsimp only [overVertexEdge, idV]
      rw [Equiv.apply_symm_apply, SSet.comp_const]
    have hIdR := hR idV trivial
    change ObjectSieve.pullback (overVertexEdge c idV) ((overVertexEdge_target c idV).symm ▸ R) = ⊤
      at hIdR
    have hSpec := ObjectSieve.pullback_spec (overVertexEdge c idV)
      ((overVertexEdge_target c idV).symm ▸ R)
    rw [hIdR, InfinitySieve.comap_top] at hSpec
    -- Every vertex `w` of `C_{/c}` lifts to a vertex of `C_{/id_c}` via the degeneracy `Δ[2] → Δ[1]`:
    ext x
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    obtain ⟨w, rfl⟩ := SSet.HomotopyCategory.objEquiv.symm.surjective x
    let wMap : simplicialJoin (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u}) ⟶ C :=
      (simplicialJoinStdIso 0 1).hom ≫ stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) ≫
        overVertexEdge c w
    have hwR : simplicialJoinInr (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u}) ≫ wMap =
        overVertexEdge c idV := by
      rw [hIdEdge]
      dsimp only [wMap]
      rw [← Category.assoc, simplicialJoinStdIso_inr 0 1, ← Category.assoc, ← stdSimplex.map_comp]
      have hSimp : AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌ ≫ SimplexCategory.σ (1 : Fin 2) =
          SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.δ (0 : Fin 2) := by
        ext i; fin_cases i <;> rfl
      rw [hSimp, stdSimplex.map_comp, Category.assoc]
      have hδ0 : stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ overVertexEdge c w =
          SSet.const c := by
        change stdSimplex.δ (0 : Fin 2) ≫ overVertexEdge c w = _
        rw [edgeVertex_δ_zero, overVertexEdge_target]
      rw [hδ0, SSet.comp_const]
    let u : (simplicialOvercategory (overVertexEdge c idV)) _⦋0⦌ :=
      (simplicialOvercategoryVertexEquiv (overVertexEdge c idV)).symm ⟨wMap, hwR⟩
    have hTargetU : (overEdgeToTarget (overVertexEdge c idV)).app (op ⦋0⦌) u =
        (overVertexEdge_target c idV).symm ▸ w := by
      have hEqEdge : overVertexEdge c idV = SSet.const c := hIdEdge
      have hSub : ∀ (f : (Δ[1] : SSet.{u}) ⟶ C) (hf : edgeVertex f 1 = c)
          (u' : (simplicialOvercategory f) _⦋0⦌),
          (simplicialOvercategoryVertexEquiv (SSet.const c)
            (hf ▸ (overEdgeToTarget f).app (op ⦋0⦌) u')).val =
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (0 : Fin 2)) ≫
            (simplicialOvercategoryVertexEquiv f u').val := by
        intro f hf u'
        subst hf
        dsimp only
        have h1 : SSet.yonedaEquiv.symm ((overEdgeToTarget f).app (op ⦋0⦌) u') =
            SSet.yonedaEquiv.symm u' ≫ overEdgeToTarget f := by
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        rw [simplicialOvercategoryVertexEquiv_apply, h1]
        dsimp only [overEdgeToTarget]
        rw [simplicialOvercategoryHomEquiv_restrict, ← simplicialOvercategoryVertexEquiv_apply]
      have hWVal : (simplicialOvercategoryVertexEquiv (SSet.const c)
          ((overVertexEdge_target c idV) ▸
            (overEdgeToTarget (overVertexEdge c idV)).app (op ⦋0⦌) u)).val =
          (simplicialOvercategoryVertexEquiv (SSet.const c) w).val := by
        rw [hSub (overVertexEdge c idV) (overVertexEdge_target c idV) u, Equiv.apply_symm_apply]
        dsimp only [wMap, overVertexEdge]
        have hComp : ((simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (0 : Fin 2)) ≫
            (simplicialJoinStdIso 0 1).hom) ≫ stdSimplex.map (SimplexCategory.σ (1 : Fin 2))) ≫
            (simplicialJoinStdIso 0 0).inv = 𝟙 (simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) := by
          rw [Iso.comp_inv_eq, Category.id_comp]
          have hNat := simplicialJoinStdIso_naturality (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 2))
          simp only [CategoryTheory.Functor.map_id] at hNat
          change simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (0 : Fin 2)) ≫
            (simplicialJoinStdIso 0 1).hom = _ at hNat
          rw [hNat, Category.assoc, ← stdSimplex.map_comp]
          have hId : (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 2))) ≫
              SimplexCategory.σ (1 : Fin 2) = 𝟙 ⦋1⦌ := by
            ext i; fin_cases i <;> rfl
          rw [hId, CategoryTheory.Functor.map_id, Category.comp_id]
        rw [← Category.assoc, ← Category.assoc, ← Category.assoc, hComp, Category.id_comp]
      have hEqW := (simplicialOvercategoryVertexEquiv (SSet.const c)).injective
        (Subtype.ext hWVal)
      have hRec : ∀ {a b : C _⦋0⦌} (h : a = b)
          (x' : (simplicialOvercategory (SSet.const a : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌)
          (y' : (simplicialOvercategory (SSet.const b : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌),
          h ▸ x' = y' → x' = h.symm ▸ y' := by
        rintro _ _ rfl _ _ hx; exact hx
      exact hRec (overVertexEdge_target c idV) _ w hEqW
    have hMemU : (((overVertexEdge_target c idV).symm ▸ R).comap (overEdgeToTarget (overVertexEdge c idV))).obj
        (SSet.HomotopyCategory.mk u) := by
      rw [← hSpec]; exact trivial
    have hMemW : ((overVertexEdge_target c idV).symm ▸ R).obj
        (SSet.HomotopyCategory.mk ((overEdgeToTarget (overVertexEdge c idV)).app (op ⦋0⦌) u)) :=
      hMemU
    rw [hTargetU] at hMemW
    have hCast : ∀ {c₁ c₂ : C _⦋0⦌} (hc : c₁ = c₂) (R' : ObjectSieve c₂)
        (w' : (simplicialOvercategory (SSet.const c₂ : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌),
        (hc.symm ▸ R').obj (SSet.HomotopyCategory.mk (hc.symm ▸ w')) →
        R'.obj (SSet.HomotopyCategory.mk w') := by
      rintro _ _ rfl _ _ h; exact h
    exact hCast (overVertexEdge_target c idV) R w hMemW

/-! ### Section 3: Comparison with Grothendieck topologies on `hC` (HTT Remark 6.2.2.3) -/

/-- The `Edge` in `C` classified by a vertex `v` of `C_{/c}`. -/
@[expose]
def overVertexEdgeStruct {C : SSet.{u}} (c : C _⦋0⦌)
    (v : (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) :
    C.Edge ((simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)).app (op ⦋0⦌) v) c :=
  SSet.Edge.mk (SSet.yonedaEquiv (overVertexEdge c v))
    (by rw [edge_δ_one, overVertexEdge_source])
    (by rw [edge_δ_zero, overVertexEdge_target])

/-- Given an edge `e` in `C_{/c}` from `v₀` to `v₁`, its image under `simplicialOvercategoryHomEquiv`
is a 2-simplex `Δ[2] ⟶ C` witnessing `homMk (proj e) ≫ homMk (edge v₁) = homMk (edge v₀)`. -/
theorem overEdge_comp_homMk {C : SSet.{u}} (c : C _⦋0⦌)
    {v₀ v₁ : (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (e : (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)).Edge v₀ v₁) :
    SSet.HomotopyCategory.homMk
        (e.map (simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C))) ≫
      SSet.HomotopyCategory.homMk (overVertexEdgeStruct c v₁) =
      SSet.HomotopyCategory.homMk (overVertexEdgeStruct c v₀) := by
  let σ : (Δ[2] : SSet.{u}) ⟶ C :=
    (simplicialJoinStdIso 1 0).inv ≫
      (simplicialOvercategoryHomEquiv (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C) Δ[1]
        (SSet.yonedaEquiv.symm e.edge)).val
  have hFace (i : Fin 3) :
      C.δ i (SSet.yonedaEquiv σ) = SSet.yonedaEquiv (stdSimplex.δ i ≫ σ) :=
    δ_yonedaEquiv σ i
  have h0 : stdSimplex.δ (0 : Fin 3) ≫ σ = overVertexEdge c v₁ := by
    dsimp only [σ, overVertexEdge]
    rw [← Category.assoc]
    have hJoin : stdSimplex.δ (0 : Fin 3) ≫ (simplicialJoinStdIso 1 0).inv =
        (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
      have hNat := simplicialJoinStdIso_naturality (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌)
      simp only [CategoryTheory.Functor.map_id] at hNat
      change simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        (simplicialJoinStdIso 1 0).hom = _ at hNat
      rw [hNat]
      change (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) = _
      congr 2; ext j; fin_cases j <;> rfl
    rw [hJoin, Category.assoc]
    congr 1
    have hNat := simplicialOvercategoryHomEquiv_naturality (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)
      (stdSimplex.δ (0 : Fin 2)) (SSet.yonedaEquiv.symm e.edge)
    have hTarget : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge =
        SSet.yonedaEquiv.symm v₁ := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, ← δ_yonedaEquiv, Equiv.apply_symm_apply]
      exact e.tgt_eq
    rw [← hNat, hTarget, ← simplicialOvercategoryVertexEquiv_apply]
  have h1 : stdSimplex.δ (1 : Fin 3) ≫ σ = overVertexEdge c v₀ := by
    dsimp only [σ, overVertexEdge]
    rw [← Category.assoc]
    have hJoin : stdSimplex.δ (1 : Fin 3) ≫ (simplicialJoinStdIso 1 0).inv =
        (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
      have hNat := simplicialJoinStdIso_naturality (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋0⦌)
      simp only [CategoryTheory.Functor.map_id] at hNat
      change simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        (simplicialJoinStdIso 1 0).hom = _ at hNat
      rw [hNat]
      change (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) = _
      congr 2; ext j; fin_cases j <;> rfl
    rw [hJoin, Category.assoc]
    congr 1
    have hNat := simplicialOvercategoryHomEquiv_naturality (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)
      (stdSimplex.δ (1 : Fin 2)) (SSet.yonedaEquiv.symm e.edge)
    have hSource : stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge =
        SSet.yonedaEquiv.symm v₀ := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, ← δ_yonedaEquiv, Equiv.apply_symm_apply]
      exact e.src_eq
    rw [← hNat, hSource, ← simplicialOvercategoryVertexEquiv_apply]
  have h2 : stdSimplex.δ (2 : Fin 3) ≫ σ =
      SSet.yonedaEquiv.symm e.edge ≫ simplicialOvercategoryProjection (SSet.const c) := by
    dsimp only [σ]
    rw [← Category.assoc]
    have hJoin : stdSimplex.δ (2 : Fin 3) ≫ (simplicialJoinStdIso 1 0).inv =
        simplicialJoinInl (Δ[1] : SSet.{u}) Δ[0] := by
      rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl 1 0]
      change stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) = _
      congr 1; ext j; fin_cases j <;> rfl
    rw [hJoin, ← simplicialOvercategoryProjection_homEquiv]
  let cs : SSet.Edge.CompStruct
      (e.map (simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)))
      (overVertexEdgeStruct c v₁) (overVertexEdgeStruct c v₀) :=
    SSet.Edge.CompStruct.mk (SSet.yonedaEquiv σ)
      (by rw [hFace 2, h2, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl)
      (by rw [hFace 0, h0]; rfl)
      (by rw [hFace 1, h1]; rfl)
  exact SSet.HomotopyCategory.homMk_comp_homMk cs

/-- **HTT Remark 6.2.2.3 (comparison functor `η`).** For any simplicial set `C` and vertex
`c : C _⦋0⦌`, the canonical functor `η : h(C_{/c}) ⥤ (hC)_{/c}`. -/
@[expose]
def overHomotopyFunctor {C : SSet.{u}} (c : C _⦋0⦌) :
    (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)).HomotopyCategory ⥤
      Over (SSet.HomotopyCategory.mk c) :=
  SSet.Truncated.HomotopyCategory.lift
    (V := (SSet.truncation 2).obj (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)))
    (fun v ↦ Over.mk (SSet.HomotopyCategory.homMk (overVertexEdgeStruct c v)))
    (fun e ↦ Over.homMk
      (SSet.HomotopyCategory.homMk
        ((SSet.Edge.ofTruncated e).map
          (simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C))))
      (overEdge_comp_homMk c (SSet.Edge.ofTruncated e)))
    (fun v ↦ by
      apply Over.OverMorphism.ext
      change SSet.HomotopyCategory.homMk
        ((SSet.Edge.ofTruncated (SSet.Truncated.Edge.id v)).map
          (simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C))) = 𝟙 _
      have hEdge : (SSet.Edge.ofTruncated (SSet.Truncated.Edge.id v)).map
          (simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)) =
          SSet.Edge.id ((simplicialOvercategoryProjection
            (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)).app (op ⦋0⦌) v) := by
        apply SSet.Edge.ext
        exact NatTrans.naturality_apply
          (simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C))
          (SimplexCategory.σ (0 : Fin 1)).op v
      rw [hEdge]
      exact SSet.HomotopyCategory.homMk_id _)
    (fun t ↦ by
      apply Over.OverMorphism.ext
      exact SSet.HomotopyCategory.homMk_comp_homMk
        ((SSet.Edge.CompStruct.mk
          (e₀₁ := SSet.Edge.ofTruncated _)
          (e₁₂ := SSet.Edge.ofTruncated _)
          (e₀₂ := SSet.Edge.ofTruncated _)
          t.simplex t.d₂ t.d₀ t.d₁).map
          (simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C))))

@[simp]
theorem overHomotopyFunctor_obj_mk {C : SSet.{u}} (c : C _⦋0⦌)
    (v : (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) :
    (overHomotopyFunctor c).obj (SSet.HomotopyCategory.mk v) =
      Over.mk (SSet.HomotopyCategory.homMk (overVertexEdgeStruct c v)) :=
  rfl

theorem overHomotopyFunctor_map_homMk {C : SSet.{u}} (c : C _⦋0⦌)
    {v₀ v₁ : (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (e : (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)).Edge v₀ v₁) :
    (overHomotopyFunctor c).map (SSet.HomotopyCategory.homMk e) =
      Over.homMk
        (SSet.HomotopyCategory.homMk
          (e.map (simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C))))
        (overEdge_comp_homMk c e) :=
  SSet.Truncated.HomotopyCategory.lift_map_homMk _ _ _ _ e.toTruncated

/-- **HTT Remark 6.2.2.3 (surjectivity on objects of `η`).** In a quasicategory `C`, every object
of `(hC)_{/c}` is in the literal image of `overHomotopyFunctor c`. -/
theorem overHomotopyFunctor_obj_surjective {C : SSet.{u}} [C.Quasicategory] (c : C _⦋0⦌) :
    Function.Surjective (overHomotopyFunctor c).obj := by
  intro o
  obtain ⟨d, hd⟩ := SSet.HomotopyCategory.objEquiv.symm.surjective o.left
  obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom o.hom
  let vMap : simplicialJoin (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ C :=
    (simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm e.edge
  have hvR : simplicialJoinInr (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ vMap = SSet.const c := by
    dsimp only [vMap]
    rw [← Category.assoc, simplicialJoinStdIso_inr 0 0]
    have hEq : AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ (0 : Fin 2) := by
      ext i; fin_cases i; rfl
    rw [hEq]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    change SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge) = c
    rw [← δ_yonedaEquiv, Equiv.apply_symm_apply]
    exact e.tgt_eq
  let v : (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌ :=
    (simplicialOvercategoryVertexEquiv (SSet.const c)).symm ⟨vMap, hvR⟩
  refine ⟨SSet.HomotopyCategory.mk v, ?_⟩
  rw [overHomotopyFunctor_obj_mk]
  have hEdgeEq : overVertexEdge c v = SSet.yonedaEquiv.symm e.edge := by
    dsimp only [overVertexEdge, v, vMap]
    rw [Equiv.apply_symm_apply, Iso.inv_hom_id_assoc]
  have hSrcEq : (simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)).app
      (op ⦋0⦌) v = SSet.HomotopyCategory.objEquiv o.left := by
    rw [← overVertexEdge_source c v, hEdgeEq, ← edge_δ_one, Equiv.apply_symm_apply]
    exact e.src_eq
  rcases o with ⟨oL, ⟨⟨⟩⟩, oHom⟩
  dsimp only at he hSrcEq
  have hObj : SSet.HomotopyCategory.mk
      ((simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)).app (op ⦋0⦌) v) =
      oL := by
    rw [hSrcEq]; exact SSet.HomotopyCategory.objEquiv.symm_apply_apply oL
  have hHomEq : Arrow.mk (SSet.HomotopyCategory.homMk (overVertexEdgeStruct c v)) =
      Arrow.mk oHom := by
    change SSet.HomotopyCategory.homMk e = oHom at he
    rw [← he]
    exact Truncated.HomotopyCategory.congr_arrowMk_homMk
      (overVertexEdgeStruct c v).toTruncated e.toTruncated (by
        change SSet.yonedaEquiv (overVertexEdge c v) = e.edge
        rw [hEdgeEq, Equiv.apply_symm_apply])
  have aux : ∀ {a b : C.HomotopyCategory} (h : a = b)
      (f : a ⟶ SSet.HomotopyCategory.mk c) (g : b ⟶ SSet.HomotopyCategory.mk c),
      Arrow.mk f = Arrow.mk g → Over.mk f = Over.mk g := by
    rintro _ _ rfl f g hfg
    have : f = g := (Arrow.mk_inj _ _).mp hfg
    subst this; rfl
  exact aux hObj _ _ hHomEq

/-- **HTT Remark 6.2.2.3 (fullness of `η`).** In a quasicategory `C`, the comparison functor
`η : h(C_{/c}) ⥤ (hC)_{/c}` is full (surjective on Hom sets). -/
instance overHomotopyFunctor_full {C : SSet.{u}} [C.Quasicategory] (c : C _⦋0⦌) :
    (overHomotopyFunctor c).Full := by
  refine Functor.Full.mk fun {x y} α ↦ ?_
  obtain ⟨v₀, hv₀⟩ := SSet.HomotopyCategory.objEquiv.symm.surjective x
  rw [homotopyCategory_objEquiv_symm] at hv₀; subst hv₀
  obtain ⟨v₁, hv₁⟩ := SSet.HomotopyCategory.objEquiv.symm.surjective y
  rw [homotopyCategory_objEquiv_symm] at hv₁; subst hv₁
  obtain ⟨k, hk⟩ := exists_edge_of_homotopyCategory_hom α.left
  have hCompEq : SSet.HomotopyCategory.homMk k ≫
      SSet.HomotopyCategory.homMk (overVertexEdgeStruct c v₁) =
      SSet.HomotopyCategory.homMk (overVertexEdgeStruct c v₀) := by
    rw [hk]
    exact Over.w α
  obtain ⟨cs⟩ := compStruct_of_homMk_comp_eq hCompEq
  let σ : (Δ[2] : SSet.{u}) ⟶ C := SSet.yonedaEquiv.symm cs.simplex
  have hFaceEq (i : Fin 3) :
      SSet.yonedaEquiv (stdSimplex.δ i ≫ σ) = C.δ i cs.simplex := by
    rw [← δ_yonedaEquiv, Equiv.apply_symm_apply]
  let jMap : simplicialJoin (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ C :=
    (simplicialJoinStdIso 1 0).hom ≫ σ
  have hjR : simplicialJoinInr (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ jMap = SSet.const c := by
    dsimp only [jMap]
    rw [← Category.assoc, simplicialJoinStdIso_inr 1 0]
    have h0 : stdSimplex.δ (0 : Fin 3) ≫ σ = overVertexEdge c v₁ := by
      apply SSet.yonedaEquiv.injective
      rw [hFaceEq 0, cs.d₀]; rfl
    have hSimp : AugmentedSimplexCategory.inr' ⦋1⦌ ⦋0⦌ =
        SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) := by
      ext i; fin_cases i; rfl
    rw [hSimp, stdSimplex.map_comp, Category.assoc]
    change stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫ _ = _
    rw [h0, edgeVertex_δ_zero, overVertexEdge_target]
  let eMap : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C) :=
    (simplicialOvercategoryHomEquiv (SSet.const c) Δ[1]).symm ⟨jMap, hjR⟩
  have heSrc : (simplicialOvercategory (SSet.const c)).δ 1 (SSet.yonedaEquiv eMap) = v₀ := by
    apply (simplicialOvercategoryVertexEquiv (SSet.const c)).injective
    apply Subtype.ext
    have h1 : SSet.yonedaEquiv.symm
        ((simplicialOvercategory (SSet.const c)).δ 1 (SSet.yonedaEquiv eMap)) =
        stdSimplex.δ (1 : Fin 2) ≫ eMap := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, ← δ_yonedaEquiv]
    rw [simplicialOvercategoryVertexEquiv_apply, h1, simplicialOvercategoryHomEquiv_naturality,
      Equiv.apply_symm_apply]
    dsimp only [jMap]
    rw [← Category.assoc]
    have hNat := simplicialJoinStdIso_naturality (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋0⦌)
    simp only [CategoryTheory.Functor.map_id] at hNat
    change (simplicialJoinBifunctor.map (stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ×ₘ 𝟙 Δ[0]) ≫
      (simplicialJoinStdIso (0 + 1) 0).hom) ≫ σ = _
    rw [hNat, Category.assoc]
    have hD1 : stdSimplex.map (AugmentedSimplexCategory.tensorHomOf
        (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋0⦌)) = stdSimplex.δ (1 : Fin 3) := by
      change stdSimplex.map _ = stdSimplex.map _
      congr 1; ext j; fin_cases j <;> rfl
    rw [hD1]
    have hEq1 : stdSimplex.δ (1 : Fin 3) ≫ σ = overVertexEdge c v₀ := by
      apply SSet.yonedaEquiv.injective
      rw [hFaceEq 1, cs.d₁]; rfl
    rw [hEq1]
    dsimp only [overVertexEdge]
    rw [Iso.hom_inv_id_assoc]
  have heTgt : (simplicialOvercategory (SSet.const c)).δ 0 (SSet.yonedaEquiv eMap) = v₁ := by
    apply (simplicialOvercategoryVertexEquiv (SSet.const c)).injective
    apply Subtype.ext
    have h1 : SSet.yonedaEquiv.symm
        ((simplicialOvercategory (SSet.const c)).δ 0 (SSet.yonedaEquiv eMap)) =
        stdSimplex.δ (0 : Fin 2) ≫ eMap := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, ← δ_yonedaEquiv]
    rw [simplicialOvercategoryVertexEquiv_apply, h1, simplicialOvercategoryHomEquiv_naturality,
      Equiv.apply_symm_apply]
    dsimp only [jMap]
    rw [← Category.assoc]
    have hNat := simplicialJoinStdIso_naturality (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌)
    simp only [CategoryTheory.Functor.map_id] at hNat
    change (simplicialJoinBifunctor.map (stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ×ₘ 𝟙 Δ[0]) ≫
      (simplicialJoinStdIso (0 + 1) 0).hom) ≫ σ = _
    rw [hNat, Category.assoc]
    have hD0 : stdSimplex.map (AugmentedSimplexCategory.tensorHomOf
        (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌)) = stdSimplex.δ (0 : Fin 3) := by
      change stdSimplex.map _ = stdSimplex.map _
      congr 1; ext j; fin_cases j <;> rfl
    rw [hD0]
    have hEq0 : stdSimplex.δ (0 : Fin 3) ≫ σ = overVertexEdge c v₁ := by
      apply SSet.yonedaEquiv.injective
      rw [hFaceEq 0, cs.d₀]; rfl
    rw [hEq0]
    dsimp only [overVertexEdge]
    rw [Iso.hom_inv_id_assoc]
  let e : (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)).Edge v₀ v₁ :=
    SSet.Edge.mk (SSet.yonedaEquiv eMap) heSrc heTgt
  refine ⟨SSet.HomotopyCategory.homMk e, ?_⟩
  rw [overHomotopyFunctor_map_homMk]
  apply Over.OverMorphism.ext
  change SSet.HomotopyCategory.homMk
    (e.map (simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C))) = α.left
  rw [← hk]
  congr 1
  apply SSet.Edge.ext
  have hProj : eMap ≫ simplicialOvercategoryProjection (SSet.const c) = stdSimplex.δ (2 : Fin 3) ≫ σ := by
    rw [simplicialOvercategoryProjection_homEquiv, Equiv.apply_symm_apply]
    dsimp only [jMap]
    rw [← Category.assoc, simplicialJoinStdIso_inl 1 0]
    change stdSimplex.map _ ≫ σ = stdSimplex.map _ ≫ σ
    congr 2; ext j; fin_cases j <;> rfl
  have hProjY := congrArg SSet.yonedaEquiv hProj
  rw [SSet.yonedaEquiv_comp, hFaceEq 2, cs.d₂] at hProjY
  exact hProjY

instance overHomotopyFunctor_essSurj {C : SSet.{u}} [C.Quasicategory] (c : C _⦋0⦌) :
    (overHomotopyFunctor c).EssSurj :=
  ⟨fun o ↦ let ⟨x, hx⟩ := overHomotopyFunctor_obj_surjective c o; ⟨x, ⟨eqToIso hx⟩⟩⟩

/-- **HTT Remark 6.2.2.3 (order isomorphism of sieves).** For every vertex `c` of a quasicategory `C`,
pullback along `overHomotopyFunctor c : h(C_{/c}) ⥤ (hC)_{/c}` induces an order isomorphism between
ordinary sieves on `c` in `hC` and ∞-sieves on `c` in `C`. -/
@[expose]
def sieveEquivObjectSieve {C : SSet.{u}} [C.Quasicategory] (c : C _⦋0⦌) :
    Sieve (SSet.HomotopyCategory.mk c) ≃o ObjectSieve c where
  toFun S :=
    { obj := fun x ↦ S.arrows ((overHomotopyFunctor c).obj x).hom
      closed := fun x y a hy ↦ by
        have hW := Over.w ((overHomotopyFunctor c).map a)
        rw [← hW]
        exact S.downward_closed hy _ }
  invFun T :=
    { arrows := fun d u ↦
        let x := (overHomotopyFunctor c).objPreimage (Over.mk u)
        T.obj x
      downward_closed := fun {d₁ d₂} {u} hu g ↦ by
        let x₁ := (overHomotopyFunctor c).objPreimage (Over.mk u)
        let x₂ := (overHomotopyFunctor c).objPreimage (Over.mk (g ≫ u))
        let α : (overHomotopyFunctor c).obj x₂ ⟶ (overHomotopyFunctor c).obj x₁ :=
          ((overHomotopyFunctor c).objObjPreimageIso (Over.mk (g ≫ u))).hom ≫
            Over.homMk (U := Over.mk (g ≫ u)) (V := Over.mk u) g rfl ≫
            ((overHomotopyFunctor c).objObjPreimageIso (Over.mk u)).inv
        exact T.closed ((overHomotopyFunctor c).preimage α) hu }
  left_inv S := by
    ext d u
    let x := (overHomotopyFunctor c).objPreimage (Over.mk u)
    let iso := (overHomotopyFunctor c).objObjPreimageIso (Over.mk u)
    constructor
    · intro hx
      have hW : iso.inv.left ≫ ((overHomotopyFunctor c).obj x).hom = u := Over.w iso.inv
      rw [← hW]
      exact S.downward_closed hx _
    · intro hu
      have hW : iso.hom.left ≫ u = ((overHomotopyFunctor c).obj x).hom := Over.w iso.hom
      change S.arrows ((overHomotopyFunctor c).obj x).hom
      rw [← hW]
      exact S.downward_closed hu _
  right_inv T := by
    ext x
    let o := (overHomotopyFunctor c).obj x
    let x' := (overHomotopyFunctor c).objPreimage (Over.mk o.hom)
    let iso : (overHomotopyFunctor c).obj x' ≅ (overHomotopyFunctor c).obj x :=
      (overHomotopyFunctor c).objObjPreimageIso (Over.mk o.hom)
    constructor
    · intro hx'
      exact T.closed ((overHomotopyFunctor c).preimage iso.inv) hx'
    · intro hx
      exact T.closed ((overHomotopyFunctor c).preimage iso.hom) hx
  map_rel_iff' {S₁ S₂} := by
    constructor
    · intro h d u hu
      obtain ⟨x, hx⟩ := overHomotopyFunctor_obj_surjective c (Over.mk u)
      have hu' : S₁.arrows ((overHomotopyFunctor c).obj x).hom := by
        have hW : (eqToIso hx).hom.left ≫ u = ((overHomotopyFunctor c).obj x).hom :=
          Over.w (eqToIso hx).hom
        rw [← hW]; exact S₁.downward_closed hu _
      have h2 := h x hu'
      have hW' : (eqToIso hx).inv.left ≫ ((overHomotopyFunctor c).obj x).hom = u :=
        Over.w (eqToIso hx).inv
      rw [← hW']; exact S₂.downward_closed h2 _
    · intro h x hx
      exact h _ hx

@[simp]
theorem sieveEquivObjectSieve_apply_obj {C : SSet.{u}} [C.Quasicategory] (c : C _⦋0⦌)
    (S : Sieve (SSet.HomotopyCategory.mk c))
    (x : (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)).HomotopyCategory) :
    (sieveEquivObjectSieve c S).obj x ↔ S.arrows ((overHomotopyFunctor c).obj x).hom :=
  Iff.rfl

/-- `sieveEquivObjectSieve` commutes with pullback along every edge `f : Δ[1] ⟶ C`. -/
theorem sieveEquivObjectSieve_pullback {C : SSet.{u}} [C.Quasicategory]
    (f : (Δ[1] : SSet.{u}) ⟶ C) (S : Sieve (SSet.HomotopyCategory.mk (edgeVertex f 1))) :
    sieveEquivObjectSieve (edgeVertex f 0)
        (S.pullback (SSet.HomotopyCategory.homMk (edgeOfMap f))) =
      ObjectSieve.pullback f (sieveEquivObjectSieve (edgeVertex f 1) S) := by
  let fEdge : C.Edge (edgeVertex f 0) (edgeVertex f 1) := edgeOfMap f
  apply ObjectSieve.pullback_unique
  ext x
  obtain ⟨u, rfl⟩ := SSet.HomotopyCategory.objEquiv.symm.surjective x
  rw [homotopyCategory_objEquiv_symm]
  simp only [InfinitySieve.comap_obj, sieveEquivObjectSieve_apply_obj,
    SSet.mapHomotopyCategory_obj_mk, overHomotopyFunctor_obj_mk, Sieve.pullback_apply]
  -- A vertex `u` of `C_{/f}` is a 2-simplex `Δ[0] ⋆ Δ[1] ≅ Δ[2] ⟶ C` witnessing
  -- `homMk (overVertexEdge (f 0) (src u)) ≫ homMk fEdge = homMk (overVertexEdge (f 1) (tgt u))`!
  let σ : (Δ[2] : SSet.{u}) ⟶ C :=
    (simplicialJoinStdIso 0 1).inv ≫ (simplicialOvercategoryVertexEquiv f u).val
  have hFace (i : Fin 3) :
      C.δ i (SSet.yonedaEquiv σ) = SSet.yonedaEquiv (stdSimplex.δ i ≫ σ) :=
    δ_yonedaEquiv σ i
  have h0 : stdSimplex.δ (0 : Fin 3) ≫ σ = f := by
    dsimp only [σ]
    rw [← Category.assoc]
    have hJoin : stdSimplex.δ (0 : Fin 3) ≫ (simplicialJoinStdIso 0 1).inv =
        simplicialJoinInr (Δ[0] : SSet.{u}) Δ[1] := by
      rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr 0 1]
      change stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) = _
      congr 1; ext j; fin_cases j <;> rfl
    rw [hJoin]
    exact (simplicialOvercategoryVertexEquiv f u).property
  have hRestr (k : (Δ[0] : SSet.{u}) ⟶ Δ[1]) (r : (Δ[0] : SSet.{u}) ⟶ C) (hk : k ≫ f = r) :
      (simplicialOvercategoryVertexEquiv r
        ((simplicialOvercategoryRestrict (p := f) (r := r) k hk).app (op ⦋0⦌) u)).val =
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ k) ≫
          (simplicialOvercategoryVertexEquiv f u).val := by
    have h1 : SSet.yonedaEquiv.symm
        ((simplicialOvercategoryRestrict (p := f) (r := r) k hk).app (op ⦋0⦌) u) =
        SSet.yonedaEquiv.symm u ≫ simplicialOvercategoryRestrict (p := f) (r := r) k hk := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [simplicialOvercategoryVertexEquiv_apply, h1, simplicialOvercategoryHomEquiv_restrict,
      ← simplicialOvercategoryVertexEquiv_apply]
  have h1 : stdSimplex.δ (1 : Fin 3) ≫ σ =
      overVertexEdge (edgeVertex f 1) ((overEdgeToTarget f).app (op ⦋0⦌) u) := by
    dsimp only [σ, overVertexEdge, overEdgeToTarget]
    rw [hRestr, ← Category.assoc, ← Category.assoc]
    congr 1
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    have hNat := simplicialJoinStdIso_naturality (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 2))
    simp only [CategoryTheory.Functor.map_id] at hNat
    change simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (0 : Fin 2)) ≫
      (simplicialJoinStdIso 0 1).hom = _ at hNat
    rw [hNat]
    change (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) = _
    congr 2; ext j; fin_cases j <;> rfl
  have h2 : stdSimplex.δ (2 : Fin 3) ≫ σ =
      overVertexEdge (edgeVertex f 0) ((overEdgeToSource f).app (op ⦋0⦌) u) := by
    dsimp only [σ, overVertexEdge, overEdgeToSource]
    rw [hRestr, ← Category.assoc, ← Category.assoc]
    congr 1
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    have hNat := simplicialJoinStdIso_naturality (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2))
    simp only [CategoryTheory.Functor.map_id] at hNat
    change simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (1 : Fin 2)) ≫
      (simplicialJoinStdIso 0 1).hom = _ at hNat
    rw [hNat]
    change (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) = _
    congr 2; ext j; fin_cases j <;> rfl
  have hProjEq :
      (simplicialOvercategoryProjection (SSet.const (edgeVertex f 0))).app (op ⦋0⦌)
          ((overEdgeToSource f).app (op ⦋0⦌) u) =
        (simplicialOvercategoryProjection (SSet.const (edgeVertex f 1))).app (op ⦋0⦌)
          ((overEdgeToTarget f).app (op ⦋0⦌) u) := by
    have hS : (overEdgeToSource f ≫ simplicialOvercategoryProjection _).app (op ⦋0⦌) u =
        (simplicialOvercategoryProjection f).app (op ⦋0⦌) u := by
      rw [overEdgeToSource, simplicialOvercategoryRestrict_projection]
    have hT : (overEdgeToTarget f ≫ simplicialOvercategoryProjection _).app (op ⦋0⦌) u =
        (simplicialOvercategoryProjection f).app (op ⦋0⦌) u := by
      rw [overEdgeToTarget, simplicialOvercategoryRestrict_projection]
    exact hS.trans hT.symm
  let e1 : C.Edge
      ((simplicialOvercategoryProjection (SSet.const (edgeVertex f 0))).app (op ⦋0⦌)
        ((overEdgeToSource f).app (op ⦋0⦌) u))
      (edgeVertex f 1) :=
    SSet.Edge.mk (overVertexEdgeStruct (edgeVertex f 1) ((overEdgeToTarget f).app (op ⦋0⦌) u)).edge
      (by rw [hProjEq]; exact (overVertexEdgeStruct (edgeVertex f 1) ((overEdgeToTarget f).app (op ⦋0⦌) u)).src_eq)
      (overVertexEdgeStruct (edgeVertex f 1) ((overEdgeToTarget f).app (op ⦋0⦌) u)).tgt_eq
  let cs : SSet.Edge.CompStruct
      (overVertexEdgeStruct (edgeVertex f 0) ((overEdgeToSource f).app (op ⦋0⦌) u))
      fEdge e1 :=
    SSet.Edge.CompStruct.mk (SSet.yonedaEquiv σ)
      (by rw [hFace 2, h2]; rfl)
      (by rw [hFace 0, h0]; rfl)
      (by rw [hFace 1, h1]; rfl)
  have hComp := SSet.HomotopyCategory.homMk_comp_homMk cs
  dsimp only [Over.mk_hom]
  rw [hComp]
  have hEq : Arrow.mk (SSet.HomotopyCategory.homMk e1) =
      Arrow.mk (SSet.HomotopyCategory.homMk
        (overVertexEdgeStruct (edgeVertex f 1) ((overEdgeToTarget f).app (op ⦋0⦌) u))) :=
    Truncated.HomotopyCategory.congr_arrowMk_homMk e1.toTruncated _ rfl
  have hS_iff : ∀ {d₁ d₂ : C.HomotopyCategory} (hd : d₁ = d₂)
      {a : d₁ ⟶ SSet.HomotopyCategory.mk (edgeVertex f 1)}
      {b : d₂ ⟶ SSet.HomotopyCategory.mk (edgeVertex f 1)},
      Arrow.mk a = Arrow.mk b → (S.arrows a ↔ S.arrows b) := by
    rintro _ _ rfl a b hab
    have : a = b := (Arrow.mk_inj _ _).mp hab
    subst this; exact Iff.rfl
  exact hS_iff (congrArg SSet.HomotopyCategory.mk hProjEq) hEq

/-- **HTT Remark 6.2.2.3 (bijection with Grothendieck topologies on `hC`).** For every quasicategory
`C`, Grothendieck topologies on `C` are in canonical bijection with ordinary Grothendieck topologies
on its homotopy category `C.HomotopyCategory`. -/
@[expose]
def infinityGrothendieckTopologyEquivHomotopy (C : SSet.{u}) [C.Quasicategory] :
    InfinityGrothendieckTopology C ≃ CategoryTheory.GrothendieckTopology C.HomotopyCategory where
  toFun J :=
    { sieves := fun x ↦
        Set.ofPred fun S : Sieve x ↦
          sieveEquivObjectSieve (SSet.HomotopyCategory.objEquiv x)
            (SSet.HomotopyCategory.objEquiv.symm_apply_apply x ▸ S) ∈
            J.sieves (SSet.HomotopyCategory.objEquiv x)
      top_mem' := fun x ↦ by
        obtain ⟨c, hc⟩ := SSet.HomotopyCategory.objEquiv.symm.surjective x
        rw [homotopyCategory_objEquiv_symm] at hc; subst hc
        change sieveEquivObjectSieve c ⊤ ∈ J.sieves c
        rw [OrderIso.map_top]
        exact J.top_mem' c
      pullback_stable' := fun x y S a hS ↦ by
        obtain ⟨c, hc⟩ := SSet.HomotopyCategory.objEquiv.symm.surjective x
        rw [homotopyCategory_objEquiv_symm] at hc; subst hc
        obtain ⟨d, hd⟩ := SSet.HomotopyCategory.objEquiv.symm.surjective y
        rw [homotopyCategory_objEquiv_symm] at hd; subst hd
        change sieveEquivObjectSieve c S ∈ J.sieves c at hS
        obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom a
        let f : (Δ[1] : SSet.{u}) ⟶ C := SSet.yonedaEquiv.symm e.edge
        have hf0 : edgeVertex f 0 = d := by
          rw [← edge_δ_one f, Equiv.apply_symm_apply]; exact e.src_eq
        have hf1 : edgeVertex f 1 = c := by
          rw [← edge_δ_zero f, Equiv.apply_symm_apply]; exact e.tgt_eq
        have hS' : (hf1.symm ▸ sieveEquivObjectSieve c S) ∈ J.sieves (edgeVertex f 1) := by
          have aux : ∀ {c' : C _⦋0⦌} (hc' : c' = c) (T : ObjectSieve c),
              T ∈ J.sieves c → (hc'.symm ▸ T) ∈ J.sieves c' := by
            rintro _ rfl _ h; exact h
          exact aux hf1 _ hS
        have hStab := J.pullback_stable' f (hf1.symm ▸ sieveEquivObjectSieve c S) hS'
        have hPb := sieveEquivObjectSieve_pullback f (hf1.symm ▸ S)
        have hCast : ∀ {d' c' : C _⦋0⦌} (hd' : d' = d) (hc' : c' = c)
            (e' : C.Edge d' c'), e'.edge = e.edge →
            sieveEquivObjectSieve d (S.pullback (SSet.HomotopyCategory.homMk e)) =
              hd' ▸ sieveEquivObjectSieve d' ((hc'.symm ▸ S).pullback
                (SSet.HomotopyCategory.homMk e')) := by
          rintro _ _ rfl rfl e' he
          have : e' = e := SSet.Edge.ext he
          subst this; rfl
        have hEqS := hCast hf0 hf1 (edgeOfMap f) (SSet.yonedaEquiv.apply_symm_apply e.edge)
        change sieveEquivObjectSieve d (S.pullback (SSet.HomotopyCategory.homMk e)) ∈ J.sieves d
        rw [hEqS, hPb]
        have hComm : ∀ {c' : C _⦋0⦌} (hc' : c' = c),
            sieveEquivObjectSieve c' (hc'.symm ▸ S) = hc'.symm ▸ sieveEquivObjectSieve c S := by
          rintro _ rfl; rfl
        rw [hComm hf1]
        have hDone : ∀ {d' : C _⦋0⦌} (hd' : d' = d) (T : ObjectSieve d'),
            T ∈ J.sieves d' → (hd' ▸ T) ∈ J.sieves d := by
          rintro _ rfl _ h; exact h
        exact hDone hf0 _ hStab
      transitive' := fun x S hS R hR ↦ by
        obtain ⟨c, hc⟩ := SSet.HomotopyCategory.objEquiv.symm.surjective x
        rw [homotopyCategory_objEquiv_symm] at hc; subst hc
        change sieveEquivObjectSieve c S ∈ J.sieves c at hS
        change sieveEquivObjectSieve c R ∈ J.sieves c
        refine J.transitive' c (sieveEquivObjectSieve c S) (sieveEquivObjectSieve c R) hS ?_
        intro v hv
        have hMem : S.arrows (SSet.HomotopyCategory.homMk (overVertexEdgeStruct c v)) := hv
        have hPull := hR hMem
        change sieveEquivObjectSieve _ _ ∈ J.sieves _ at hPull
        have hPb := sieveEquivObjectSieve_pullback (overVertexEdge c v)
          ((overVertexEdge_target c v).symm ▸ R)
        have hComm : ∀ {c' : C _⦋0⦌} (hc' : c' = c),
            sieveEquivObjectSieve c' (hc'.symm ▸ R) = hc'.symm ▸ sieveEquivObjectSieve c R := by
          rintro _ rfl; rfl
        rw [hComm (overVertexEdge_target c v)] at hPb
        rw [← hPb]
        have hCast : ∀ {d' c' : C _⦋0⦌} (hd' : d' = (simplicialOvercategoryProjection
            (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)).app (op ⦋0⦌) v) (hc' : c' = c)
            (e' : C.Edge d' c'), e'.edge = (overVertexEdgeStruct c v).edge →
            sieveEquivObjectSieve d' ((hc'.symm ▸ R).pullback (SSet.HomotopyCategory.homMk e')) ∈
              J.sieves d' := by
          intro d' c' hd' hc' e' he
          subst d'; subst c'
          have : e' = overVertexEdgeStruct c v := SSet.Edge.ext he
          subst this; exact hPull
        exact hCast (overVertexEdge_source c v) (overVertexEdge_target c v)
          (edgeOfMap (overVertexEdge c v)) rfl }
  invFun K :=
    { sieves := fun c ↦
        Set.ofPred fun S : ObjectSieve c ↦
          (sieveEquivObjectSieve c).symm S ∈ K (SSet.HomotopyCategory.mk c)
      top_mem' := fun c ↦ by
        rw [Set.mem_ofPred_eq, OrderIso.map_top]
        exact K.top_mem (SSet.HomotopyCategory.mk c)
      pullback_stable' := fun f S hS ↦ by
        rw [Set.mem_ofPred_eq] at hS ⊢
        have hPb := sieveEquivObjectSieve_pullback f ((sieveEquivObjectSieve (edgeVertex f 1)).symm S)
        rw [OrderIso.apply_symm_apply] at hPb
        rw [← hPb, OrderIso.symm_apply_apply]
        exact K.pullback_stable (SSet.HomotopyCategory.homMk (edgeOfMap f)) hS
      transitive' := fun c S R hS hR ↦ by
        rw [Set.mem_ofPred_eq] at hS ⊢
        refine K.transitive hS ((sieveEquivObjectSieve c).symm R) fun d a ha ↦ ?_
        obtain ⟨v₀, hv₀⟩ := overHomotopyFunctor_obj_surjective c (Over.mk a)
        obtain ⟨v, rfl⟩ := SSet.HomotopyCategory.objEquiv.symm.surjective v₀
        rw [homotopyCategory_objEquiv_symm] at hv₀
        have hvS : S.obj (SSet.HomotopyCategory.mk v) := by
          have h1 : (sieveEquivObjectSieve c ((sieveEquivObjectSieve c).symm S)).obj
              (SSet.HomotopyCategory.mk v) := by
            rw [sieveEquivObjectSieve_apply_obj, hv₀]; exact ha
          simpa only [OrderIso.apply_symm_apply] using h1
        have hPull := hR v hvS
        rw [Set.mem_ofPred_eq] at hPull
        have hPb := sieveEquivObjectSieve_pullback (overVertexEdge c v)
          ((overVertexEdge_target c v).symm ▸ (sieveEquivObjectSieve c).symm R)
        have hComm : ∀ {c' : C _⦋0⦌} (hc : c' = c) (R' : ObjectSieve c),
            sieveEquivObjectSieve c' (hc.symm ▸ (sieveEquivObjectSieve c).symm R') = hc.symm ▸ R' := by
          intro c' hc R'; subst c'; exact (sieveEquivObjectSieve c).apply_symm_apply R'
        rw [hComm (overVertexEdge_target c v) R] at hPb
        rw [← hPb, OrderIso.symm_apply_apply] at hPull
        have hCast : ∀ {d' c' : C _⦋0⦌} (hd : d' = (simplicialOvercategoryProjection
            (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)).app (op ⦋0⦌) v) (hc : c' = c)
            (e' : C.Edge d' c'), e'.edge = (overVertexEdgeStruct c v).edge →
            ((hc.symm ▸ (sieveEquivObjectSieve c).symm R).pullback
              (SSet.HomotopyCategory.homMk e')) ∈ K (SSet.HomotopyCategory.mk d') →
            (((sieveEquivObjectSieve c).symm R).pullback
              (SSet.HomotopyCategory.homMk (overVertexEdgeStruct c v))) ∈
              K (SSet.HomotopyCategory.mk ((simplicialOvercategoryProjection
                (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)).app (op ⦋0⦌) v)) := by
          intro d' c' hd hc e' he h
          subst d'; subst c'
          have : e' = overVertexEdgeStruct c v := SSet.Edge.ext he
          subst this; exact h
        have hPull' := hCast (overVertexEdge_source c v) (overVertexEdge_target c v)
          (edgeOfMap (overVertexEdge c v)) rfl hPull
        have hIso : Over.mk (SSet.HomotopyCategory.homMk (overVertexEdgeStruct c v)) = Over.mk a := by
          rw [← overHomotopyFunctor_obj_mk c v]; exact hv₀
        have hObjEq : SSet.HomotopyCategory.mk
            ((simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)).app (op ⦋0⦌) v) =
            d := congrArg Over.left hIso
        have hHomEq : ∀ {d₁ d₂ : C.HomotopyCategory} (hd : d₁ = d₂)
            (u₁ : d₁ ⟶ SSet.HomotopyCategory.mk c) (u₂ : d₂ ⟶ SSet.HomotopyCategory.mk c),
            Over.mk u₁ = Over.mk u₂ →
            ((sieveEquivObjectSieve c).symm R).pullback u₁ ∈ K d₁ →
            ((sieveEquivObjectSieve c).symm R).pullback u₂ ∈ K d₂ := by
          rintro _ _ rfl u₁ u₂ hu h
          have hArr : Arrow.mk u₁ = Arrow.mk u₂ := congrArg (fun o : Over _ ↦ Arrow.mk o.hom) hu
          have : u₁ = u₂ := (Arrow.mk_inj _ _).mp hArr
          subst this; exact h
        exact hHomEq hObjEq _ _ hIso hPull' }
  left_inv J := by
    ext c S
    change sieveEquivObjectSieve c ((sieveEquivObjectSieve c).symm S) ∈ J.sieves c ↔ S ∈ J.sieves c
    rw [OrderIso.apply_symm_apply]
  right_inv K := by
    apply CategoryTheory.GrothendieckTopology.ext
    funext x
    obtain ⟨c, hc⟩ := SSet.HomotopyCategory.objEquiv.symm.surjective x
    rw [homotopyCategory_objEquiv_symm] at hc; subst hc
    ext S
    change (sieveEquivObjectSieve c).symm (sieveEquivObjectSieve c S) ∈ K _ ↔ S ∈ K _
    rw [OrderIso.symm_apply_apply]

/-- Transport an ordinary Grothendieck topology across an equivalence of categories `e : C ≌ D`. -/
@[expose]
def grothendieckTopologyEquivOfEquivalence {C D : Type u} [Category.{u} C] [Category.{u} D]
    (e : C ≌ D) :
    CategoryTheory.GrothendieckTopology C ≃ CategoryTheory.GrothendieckTopology D where
  toFun J :=
    { sieves := fun d ↦
        Set.ofPred fun S : Sieve d ↦
          Sieve.functorPullback e.functor (S.pullback (e.counit.app d)) ∈ J (e.inverse.obj d)
      top_mem' := fun d ↦ by
        have hTop : Sieve.functorPullback e.functor
            ((⊤ : Sieve d).pullback (e.counit.app d)) = ⊤ := by
          ext _ _; exact ⟨fun _ ↦ trivial, fun _ ↦ trivial⟩
        rw [Set.mem_ofPred_eq, hTop]
        exact J.top_mem _
      pullback_stable' := fun d₁ d₂ S f hS ↦ by
        rw [Set.mem_ofPred_eq] at hS ⊢
        have hEq : Sieve.functorPullback e.functor
            ((S.pullback f).pullback (e.counit.app d₂)) =
            (Sieve.functorPullback e.functor (S.pullback (e.counit.app d₁))).pullback
              (e.inverse.map f) := by
          ext c g
          change S.arrows ((e.functor.map g ≫ e.counit.app d₂) ≫ f) ↔
            S.arrows (e.functor.map (g ≫ e.inverse.map f) ≫ e.counit.app d₁)
          rw [Functor.map_comp, Category.assoc, Category.assoc, e.counit_naturality]
        rw [hEq]
        exact J.pullback_stable (e.inverse.map f) hS
      transitive' := fun d S hS R hR ↦ by
        rw [Set.mem_ofPred_eq] at hS ⊢
        refine J.transitive hS _ fun c g hg ↦ ?_
        have hMem : S.arrows (e.functor.map g ≫ e.counit.app d) := hg
        have hPull := hR hMem
        rw [Set.mem_ofPred_eq] at hPull
        have hEq : (Sieve.functorPullback e.functor (R.pullback (e.counit.app d))).pullback g =
            (Sieve.functorPullback e.functor
              ((R.pullback (e.functor.map g ≫ e.counit.app d)).pullback
                (e.counit.app (e.functor.obj c)))).pullback (e.unit.app c) := by
          ext c' h
          change R.arrows (e.functor.map (h ≫ g) ≫ e.counit.app d) ↔
            R.arrows ((e.functor.map (h ≫ e.unit.app c) ≫ e.counit.app (e.functor.obj c)) ≫
              e.functor.map g ≫ e.counit.app d)
          simp only [Functor.map_comp, Category.assoc, e.functor_unit_comp_assoc]
        rw [hEq]
        exact J.pullback_stable (e.unit.app c) hPull }
  invFun K :=
    { sieves := fun c ↦
        Set.ofPred fun S : Sieve c ↦
          Sieve.functorPullback e.inverse (S.pullback (e.unitInv.app c)) ∈ K (e.functor.obj c)
      top_mem' := fun c ↦ by
        have hTop : Sieve.functorPullback e.inverse
            ((⊤ : Sieve c).pullback (e.unitInv.app c)) = ⊤ := by
          ext _ _; exact ⟨fun _ ↦ trivial, fun _ ↦ trivial⟩
        rw [Set.mem_ofPred_eq, hTop]
        exact K.top_mem _
      pullback_stable' := fun c₁ c₂ S f hS ↦ by
        rw [Set.mem_ofPred_eq] at hS ⊢
        have hEq : Sieve.functorPullback e.inverse
            ((S.pullback f).pullback (e.unitInv.app c₂)) =
            (Sieve.functorPullback e.inverse (S.pullback (e.unitInv.app c₁))).pullback
              (e.functor.map f) := by
          ext d g
          change S.arrows ((e.inverse.map g ≫ e.unitInv.app c₂) ≫ f) ↔
            S.arrows (e.inverse.map (g ≫ e.functor.map f) ≫ e.unitInv.app c₁)
          rw [Functor.map_comp, Category.assoc, Category.assoc, e.unitInv_naturality]
        rw [hEq]
        exact K.pullback_stable (e.functor.map f) hS
      transitive' := fun c S hS R hR ↦ by
        rw [Set.mem_ofPred_eq] at hS ⊢
        refine K.transitive hS _ fun d g hg ↦ ?_
        have hMem : S.arrows (e.inverse.map g ≫ e.unitInv.app c) := hg
        have hPull := hR hMem
        rw [Set.mem_ofPred_eq] at hPull
        have hEq : (Sieve.functorPullback e.inverse (R.pullback (e.unitInv.app c))).pullback g =
            (Sieve.functorPullback e.inverse
              ((R.pullback (e.inverse.map g ≫ e.unitInv.app c)).pullback
                (e.unitInv.app (e.inverse.obj d)))).pullback (e.counitInv.app d) := by
          ext d' h
          change R.arrows (e.inverse.map (h ≫ g) ≫ e.unitInv.app c) ↔
            R.arrows ((e.inverse.map (h ≫ e.counitInv.app d) ≫ e.unitInv.app (e.inverse.obj d)) ≫
              e.inverse.map g ≫ e.unitInv.app c)
          simp only [Functor.map_comp, Category.assoc, e.inverse_counitInv_comp_assoc]
        rw [hEq]
        exact K.pullback_stable (e.counitInv.app d) hPull }
  left_inv J := by
    apply CategoryTheory.GrothendieckTopology.ext
    funext c; ext S
    have hEq : Sieve.functorPullback e.functor
        ((Sieve.functorPullback e.inverse (S.pullback (e.unitInv.app c))).pullback
          (e.counit.app (e.functor.obj c))) =
        S.pullback (e.unitInv.app c) := by
      ext c' g
      change S.arrows (e.inverse.map (e.functor.map g ≫ e.counit.app (e.functor.obj c)) ≫
          e.unitInv.app c) ↔ S.arrows (g ≫ e.unitInv.app c)
      rw [Functor.map_comp, Category.assoc, ← e.unitInv_app_inverse (e.functor.obj c),
        ← Category.assoc]
      have hNat : e.inverse.map (e.functor.map g) ≫ e.unitInv.app (e.inverse.obj (e.functor.obj c)) =
          e.unitInv.app c' ≫ g := e.unitInv.naturality g
      rw [hNat, Category.assoc]
      exact ⟨fun h ↦ by simpa [Category.assoc] using S.downward_closed h (e.unit.app c'),
        fun h ↦ S.downward_closed h (e.unitInv.app c')⟩
    change Sieve.functorPullback e.functor
        ((Sieve.functorPullback e.inverse (S.pullback (e.unitInv.app c))).pullback
          (e.counit.app (e.functor.obj c))) ∈ J (e.inverse.obj (e.functor.obj c)) ↔ S ∈ J c
    rw [hEq]
    constructor
    · intro h
      have h2 := J.pullback_stable (e.unit.app c) h
      rwa [← Sieve.pullback_comp, e.unitIso.hom_inv_id_app, Sieve.pullback_id] at h2
    · intro h
      exact J.pullback_stable (e.unitInv.app c) h
  right_inv K := by
    apply CategoryTheory.GrothendieckTopology.ext
    funext d; ext S
    have hEq : Sieve.functorPullback e.inverse
        ((Sieve.functorPullback e.functor (S.pullback (e.counit.app d))).pullback
          (e.unitInv.app (e.inverse.obj d))) =
        S.pullback (e.counit.app d) := by
      ext d' g
      change S.arrows (e.functor.map (e.inverse.map g ≫ e.unitInv.app (e.inverse.obj d)) ≫
          e.counit.app d) ↔ S.arrows (g ≫ e.counit.app d)
      rw [Functor.map_comp, Category.assoc, ← e.counit_app_functor (e.inverse.obj d),
        ← Category.assoc]
      have hNat : e.functor.map (e.inverse.map g) ≫ e.counit.app (e.functor.obj (e.inverse.obj d)) =
          e.counit.app d' ≫ g := e.counit.naturality g
      rw [hNat, Category.assoc]
      exact ⟨fun h ↦ by simpa [Category.assoc] using S.downward_closed h (e.counitInv.app d'),
        fun h ↦ S.downward_closed h (e.counit.app d')⟩
    change Sieve.functorPullback e.inverse
        ((Sieve.functorPullback e.functor (S.pullback (e.counit.app d))).pullback
          (e.unitInv.app (e.inverse.obj d))) ∈ K (e.functor.obj (e.inverse.obj d)) ↔ S ∈ K d
    rw [hEq]
    constructor
    · intro h
      have h2 := K.pullback_stable (e.counitInv.app d) h
      rwa [← Sieve.pullback_comp, e.counitIso.inv_hom_id_app, Sieve.pullback_id] at h2
    · intro h
      exact K.pullback_stable (e.counit.app d) h

/-- **HTT Remark 6.2.2.3 (ordinary-category specialization).** For any ordinary small category `A`,
Grothendieck topologies on `nerve A` are in canonical bijection with ordinary Grothendieck
topologies on `A`. -/
@[expose]
def infinityGrothendieckTopologyNerveEquiv (A : Type u) [SmallCategory.{u} A] :
    InfinityGrothendieckTopology (nerve A) ≃ CategoryTheory.GrothendieckTopology A :=
  (infinityGrothendieckTopologyEquivHomotopy (nerve A)).trans
    (grothendieckTopologyEquivOfEquivalence
      (Cat.equivOfIso (asIso (nerveAdjunction.counit.app (Cat.of A)))))

/-! ### Section 4: The covering-sieve category `Cov(C)` and Cartesian fibration `Cov(C) ⟶ C`
(HTT Notation 6.2.2.8) -/

/-- **HTT Notation 6.2.2.8 (ordinary `Cov(C)`).** Objects are pairs `(c, S)` consisting of an object
`c : C` and a covering sieve `S ∈ J c`. -/
structure CovCat {C : Type u} [SmallCategory.{u} C]
    (J : CategoryTheory.GrothendieckTopology C) : Type u where
  /-- Underlying object of `C`. -/
  obj : C
  /-- Covering sieve on `obj`. -/
  sieve : Sieve obj
  /-- Proof that `sieve` is covering in `J`. -/
  mem : sieve ∈ J obj

namespace CovCat

variable {C : Type u} [SmallCategory.{u} C] {J : CategoryTheory.GrothendieckTopology C}

/-- Morphisms `(c, S) ⟶ (d, T)` in `CovCat J`: morphisms `u : c ⟶ d` in `C` such that every arrow
in `S` composes with `u` into `T` (equivalently `S ≤ T.pullback u`). -/
structure Hom (X Y : CovCat J) : Type u where
  /-- Underlying morphism in `C`. -/
  hom : X.obj ⟶ Y.obj
  /-- Pullback condition: `∀ f ∈ X.sieve, f ≫ hom ∈ Y.sieve`. -/
  le_pullback : X.sieve ≤ Y.sieve.pullback hom

@[ext]
theorem Hom.ext {X Y : CovCat J} {f g : Hom X Y} (h : f.hom = g.hom) : f = g := by
  cases f; cases g; congr

instance : SmallCategory.{u} (CovCat J) where
  Hom := Hom
  id X := ⟨𝟙 X.obj, by rw [Sieve.pullback_id]⟩
  comp f g := ⟨f.hom ≫ g.hom, f.le_pullback.trans (by
    rw [Sieve.pullback_comp]
    exact Sieve.pullback_monotone f.hom g.le_pullback)⟩
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _)

/-- The forgetful functor `Cov(C) ⥤ C` sending `(c, S) ↦ c`. -/
@[expose]
def forget (J : CategoryTheory.GrothendieckTopology C) : CovCat J ⥤ C where
  obj X := X.obj
  map f := f.hom

/-- The pullback morphism `(c, u^* T) ⟶ (d, T)` in `CovCat J` is strongly Cartesian for
`CovCat.forget J`. -/
theorem isStronglyCartesian_pullback (J : CategoryTheory.GrothendieckTopology C)
    (Y : CovCat J) {c : C} (u : c ⟶ Y.obj) :
    (forget J).IsStronglyCartesian u
      (⟨u, le_rfl⟩ :
        (⟨c, Y.sieve.pullback u, J.pullback_stable u Y.mem⟩ : CovCat J) ⟶ Y) where
  toIsHomLift := IsHomLift.of_fac (forget J) u
    (⟨u, le_rfl⟩ : (⟨c, Y.sieve.pullback u, J.pullback_stable u Y.mem⟩ : CovCat J) ⟶ Y)
    rfl rfl (by change u = eqToHom rfl ≫ u ≫ eqToHom rfl; simp)
  universal_property' := by
    intro Z g ψ hLift
    have hComp : g ≫ u = ψ.hom :=
      @IsHomLift.eq_of_isHomLift _ _ _ _ (forget J) _ _ (g ≫ u) ψ hLift
    let χ : Z ⟶ (⟨c, Y.sieve.pullback u, J.pullback_stable u Y.mem⟩ : CovCat J) :=
      (⟨g, by
        change Z.sieve ≤ (Y.sieve.pullback u).pullback g
        rw [← Sieve.pullback_comp, hComp]
        exact ψ.le_pullback⟩ : CovCat.Hom _ _)
    refine ⟨χ, ⟨IsHomLift.of_fac (forget J) g χ rfl rfl
        (by change g = eqToHom rfl ≫ g ≫ eqToHom rfl; simp),
      Hom.ext hComp⟩,
      fun χ' ⟨hLift', _⟩ ↦ ?_⟩
    apply Hom.ext
    exact (@IsHomLift.eq_of_isHomLift _ _ _ _ (forget J) _ _ g χ' hLift').symm

/-- **HTT Notation 6.2.2.8 (Grothendieck fibration).** The forgetful functor `Cov(C) ⥤ C` is a
Grothendieck fibration (`Functor.IsFibered`). -/
instance isFibered_forget (J : CategoryTheory.GrothendieckTopology C) :
    (forget J).IsFibered :=
  Functor.IsFibered.of_exists_isStronglyCartesian fun Y c u ↦
    ⟨⟨c, Y.sieve.pullback u, J.pullback_stable u Y.mem⟩, ⟨u, le_rfl⟩,
      isStronglyCartesian_pullback J Y u⟩

/-- The nerve of `Cov(C) ⥤ C` is a Cartesian fibration. -/
theorem isCartesianFibration_nerveMap_forget (J : CategoryTheory.GrothendieckTopology C) :
    IsCartesianFibration (nerveMap (forget J)) :=
  isCartesianFibration_nerveMap (forget J)

/-- The poset of covering sieves on an object `c : C` (the fiber of `CovCat.forget J` over `c`). -/
abbrev Fiber (J : CategoryTheory.GrothendieckTopology C) (c : C) : Type u :=
  { S : Sieve c // S ∈ J c }

/-- Inclusion of the covering-sieve poset `Fiber J c` into `CovCat J`. -/
@[expose]
def fiberInclusion (J : CategoryTheory.GrothendieckTopology C) (c : C) :
    Fiber J c ⥤ CovCat J where
  obj S := ⟨c, S.1, S.2⟩
  map f := ⟨𝟙 c, by rw [Sieve.pullback_id]; exact leOfHom f⟩
  map_id _ := Hom.ext rfl
  map_comp _ _ := Hom.ext (Category.id_comp _).symm

/-- The nerve of the covering-sieve poset `Fiber J c` is the strict simplicial fiber of
`nerveMap (CovCat.forget J)` over the vertex `c`. -/
theorem nerveMap_fiberInclusion_isPullback (J : CategoryTheory.GrothendieckTopology C) (c : C) :
    IsPullback (nerveMap (fiberInclusion J c)) (stdSimplex.isTerminalObj₀.from _)
      (nerveMap (forget J)) (SSet.const (ComposableArrows.mk₀ c)) := by
  apply IsPullback.of_forall_isPullback_app
  intro ⟨d⟩
  induction d using SimplexCategory.rec with | _ n => ?_
  have hComm : (nerveMap (fiberInclusion J c) ≫ nerveMap (forget J)).app (op ⦋n⦌) =
      (stdSimplex.isTerminalObj₀.from (nerve (Fiber J c)) ≫
        SSet.const (ComposableArrows.mk₀ c)).app (op ⦋n⦌) := by
    ext x
    refine ComposableArrows.ext (fun _ ↦ rfl) (fun i hi ↦ ?_)
    change 𝟙 c = eqToHom rfl ≫ 𝟙 c ≫ eqToHom rfl
    simp only [eqToHom_refl, Category.comp_id]
  refine (Types.isPullback_iff _ _ _ _).2 ⟨hComm, ⟨fun z₁ z₂ ⟨hz, _⟩ ↦ ?_, fun x y hxy ↦ ?_⟩⟩
  · refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
    apply Subtype.ext
    have hi : (⟨c, (z₁.obj i).1, (z₁.obj i).2⟩ : CovCat J) = ⟨c, (z₂.obj i).1, (z₂.obj i).2⟩ :=
      congrArg (fun w : ComposableArrows (CovCat J) n ↦ w.obj i) hz
    have aux : ∀ {S₁ S₂ : Sieve c} {m₁ : S₁ ∈ J c} {m₂ : S₂ ∈ J c},
        (⟨c, S₁, m₁⟩ : CovCat J) = ⟨c, S₂, m₂⟩ → S₁ = S₂ := by
      rintro _ _ _ _ h; cases h; rfl
    exact aux hi
  · -- `x : (nerve (CovCat J)) _⦋n⦌` maps to the constant simplex on `c`:
    have hObj (i : Fin (n + 1)) : (x.obj i).obj = c :=
      congrArg (fun z : ComposableArrows C n ↦ z.obj i) hxy
    have hHom (i j : Fin (n + 1)) (hij : i ≤ j) :
        (x.map (homOfLE hij)).hom = eqToHom (hObj i) ≫ eqToHom (hObj j).symm := by
      have hMap := Functor.congr_hom hxy (homOfLE hij)
      change (x.map (homOfLE hij)).hom = eqToHom (hObj i) ≫ 𝟙 c ≫ eqToHom (hObj j).symm at hMap
      rwa [Category.id_comp] at hMap
    have hSieveLe (i j : Fin (n + 1)) (hij : i ≤ j) :
        (hObj i ▸ (x.obj i).sieve : Sieve c) ≤ (hObj j ▸ (x.obj j).sieve : Sieve c) := by
      have hLe := (x.map (homOfLE hij)).le_pullback
      have hM := hHom i j hij
      have aux : ∀ {c₁ c₂ : C} (h₁ : c₁ = c) (h₂ : c₂ = c) (S₁ : Sieve c₁) (S₂ : Sieve c₂)
          (u : c₁ ⟶ c₂), u = eqToHom h₁ ≫ eqToHom h₂.symm → S₁ ≤ S₂.pullback u →
          (h₁ ▸ S₁ : Sieve c) ≤ (h₂ ▸ S₂ : Sieve c) := by
        rintro _ _ rfl rfl S₁ S₂ u hu hL
        rw [eqToHom_refl, Category.id_comp] at hu
        subst hu; simpa only [Sieve.pullback_id] using hL
      exact aux (hObj i) (hObj j) (x.obj i).sieve (x.obj j).sieve _ hM hLe
    let z : ComposableArrows (Fiber J c) n :=
      { obj := fun i ↦ ⟨hObj i ▸ (x.obj i).sieve, by
          have aux : ∀ {c₁ : C} (h₁ : c₁ = c) (S₁ : Sieve c₁), S₁ ∈ J c₁ → (h₁ ▸ S₁) ∈ J c := by
            rintro _ rfl _ h; exact h
          exact aux (hObj i) (x.obj i).sieve (x.obj i).mem⟩
        map := fun {i j} f ↦ homOfLE (hSieveLe i j (leOfHom f)) }
    have hTerm : ∀ a b : (Δ[0] : SSet.{u}) _⦋n⦌, a = b := fun a b ↦
      SSet.stdSimplex.objEquiv.injective (by
        ext i
        exact congrArg Fin.val ((Fin.eq_zero ((SSet.stdSimplex.objEquiv a).toOrderHom i)).trans
          (Fin.eq_zero ((SSet.stdSimplex.objEquiv b).toOrderHom i)).symm))
    refine ⟨z, ?_, hTerm _ _⟩
    refine ComposableArrows.ext (fun i ↦ ?_) (fun i hi ↦ ?_)
    · have aux : ∀ (X : CovCat J) (h : X.obj = c) (m : (h ▸ X.sieve) ∈ J c),
          (⟨c, h ▸ X.sieve, m⟩ : CovCat J) = X := by
        rintro ⟨oi, si, mi⟩ rfl _; rfl
      exact aux (x.obj i) (hObj i) _
    · have hi' : i < n := hi
      apply Hom.ext
      have hAux : ∀ {c₀ : C} (X₁ X₂ : CovCat J) (h₁ : X₁.obj = c₀) (h₂ : X₂.obj = c₀)
          (m₁ : (h₁ ▸ X₁.sieve) ∈ J c₀) (m₂ : (h₂ ▸ X₂.sieve) ∈ J c₀)
          (e₁ : (⟨c₀, h₁ ▸ X₁.sieve, m₁⟩ : CovCat J) = X₁)
          (e₂ : X₂ = (⟨c₀, h₂ ▸ X₂.sieve, m₂⟩ : CovCat J))
          (u : X₁ ⟶ X₂),
          u.hom = eqToHom h₁ ≫ eqToHom h₂.symm →
          𝟙 c₀ = ((eqToHom e₁ : (⟨c₀, h₁ ▸ X₁.sieve, m₁⟩ : CovCat J) ⟶ X₁) ≫ u ≫
            (eqToHom e₂ : X₂ ⟶ ⟨c₀, h₂ ▸ X₂.sieve, m₂⟩)).hom := by
        intro c₀ ⟨o₁, s₁, mm₁⟩ ⟨o₂, s₂, mm₂⟩ h₁ h₂ m₁ m₂ e₁ e₂ u hu
        dsimp only at h₁ h₂
        subst h₁; subst h₂
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hu ⊢
        exact hu.symm
      exact hAux (x.obj ⟨i, by omega⟩) (x.obj ⟨i + 1, by omega⟩)
        (hObj ⟨i, by omega⟩) (hObj ⟨i + 1, by omega⟩) _ _ _ _ _
        (hHom ⟨i, by omega⟩ ⟨i + 1, by omega⟩ (by simp))

end CovCat

/-- **HTT Notation 6.2.2.8 (`Cov(C)` for an ∞-category).** For a quasicategory `C` equipped with a
Grothendieck topology `J`, `covInfinityCat J` is the fiber product `C ×_{N(hC)} N(Cov(hC))`. -/
@[expose]
def covInfinityCat {C : SSet.{u}} [C.Quasicategory] (J : InfinityGrothendieckTopology C) :
    SSet.{u} :=
  pullback (nerveAdjunction.unit.app C)
    (nerveMap (CovCat.forget (infinityGrothendieckTopologyEquivHomotopy C J)))

/-- The forgetful projection `ρ : Cov(C) ⟶ C` (HTT Notation 6.2.2.8). -/
@[expose]
def covForget {C : SSet.{u}} [C.Quasicategory] (J : InfinityGrothendieckTopology C) :
    covInfinityCat J ⟶ C :=
  pullback.fst (nerveAdjunction.unit.app C)
    (nerveMap (CovCat.forget (infinityGrothendieckTopologyEquivHomotopy C J)))

/-- **HTT Notation 6.2.2.8 (Cartesian fibration).** The forgetful functor `ρ : Cov(C) ⟶ C` is a
Cartesian fibration. -/
theorem isCartesianFibration_covForget {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) :
    IsCartesianFibration (covForget J) :=
  isCartesianFibration_of_isPullback
    (IsPullback.of_hasPullback (nerveAdjunction.unit.app C)
      (nerveMap (CovCat.forget (infinityGrothendieckTopologyEquivHomotopy C J)))).flip
    (CovCat.isCartesianFibration_nerveMap_forget (infinityGrothendieckTopologyEquivHomotopy C J))

/-- **HTT Notation 6.2.2.8 (`Cov(C)` is an ∞-category).** Since `ρ : Cov(C) ⟶ C` is a Cartesian
(hence inner) fibration over the quasicategory `C`, `covInfinityCat J` is a quasicategory. -/
theorem quasicategory_covInfinityCat {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) :
    (covInfinityCat J).Quasicategory := by
  let : SSet.InnerFibration (covForget J) := (isCartesianFibration_covForget J).innerFibration
  exact SSet.quasicategory_of_innerFibration (covForget J)

/-- **HTT Notation 6.2.2.8 (fibers of `ρ : Cov(C) ⟶ C`).** The strict fiber of `covForget J` over
a vertex `c : C _⦋0⦌` is isomorphic to the nerve of the poset of covering sieves on `c`. -/
@[expose]
def covInfinityCatFiberIso {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) (c : C _⦋0⦌) :
    pullback (covForget J) (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C) ≅
      nerve (CovCat.Fiber (infinityGrothendieckTopologyEquivHomotopy C J)
        (SSet.HomotopyCategory.mk c)) := by
  have hUnit : (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C) ≫ nerveAdjunction.unit.app C =
      SSet.const (X := (Δ[0] : SSet.{u})) (Y := nerve C.HomotopyCategory)
        (ComposableArrows.mk₀ (SSet.HomotopyCategory.mk c) : (nerve C.HomotopyCategory) _⦋0⦌) := by
    apply SSet.yonedaEquiv.injective
    have hL : SSet.yonedaEquiv
        ((SSet.const c : (Δ[0] : SSet.{u}) ⟶ C) ≫ nerveAdjunction.unit.app C) =
        (nerveAdjunction.unit.app C).app (op ⦋0⦌) c := by
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    have hR : SSet.yonedaEquiv
        (SSet.const (X := (Δ[0] : SSet.{u})) (Y := nerve C.HomotopyCategory)
          (ComposableArrows.mk₀ (SSet.HomotopyCategory.mk c) : (nerve C.HomotopyCategory) _⦋0⦌)) =
        ComposableArrows.mk₀ (SSet.HomotopyCategory.mk c) :=
      SSet.yonedaEquiv_const _
    exact hL.trans ((nerveEquiv.injective (nerveAdjunction_unit_vertex c)).trans hR.symm)
  have hOuter : IsPullback
      (pullback.fst (covForget J) (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C) ≫ pullback.snd _ _)
      (pullback.snd (covForget J) (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C))
      (nerveMap (CovCat.forget (infinityGrothendieckTopologyEquivHomotopy C J)))
      (SSet.const (X := (Δ[0] : SSet.{u})) (Y := nerve C.HomotopyCategory)
        (ComposableArrows.mk₀ (SSet.HomotopyCategory.mk c) : (nerve C.HomotopyCategory) _⦋0⦌)) := by
    have hPaste := ((IsPullback.of_hasPullback (covForget J)
        (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)).flip.paste_vert
      (IsPullback.of_hasPullback (nerveAdjunction.unit.app C)
        (nerveMap (CovCat.forget (infinityGrothendieckTopologyEquivHomotopy C J))))).flip
    rw [hUnit] at hPaste
    exact hPaste
  exact hOuter.isoIsPullback _ _
    (CovCat.nerveMap_fiberInclusion_isPullback
      (infinityGrothendieckTopologyEquivHomotopy C J) (SSet.HomotopyCategory.mk c))

end

end HigherToposTheory
