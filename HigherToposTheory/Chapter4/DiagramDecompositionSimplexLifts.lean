module

public import HigherToposTheory.Chapter4.DiagramDecomposition
public import Mathlib.CategoryTheory.Elements

/-!
# Categories of lifts in a diagram decomposition

[HTT Notation 4.2.3.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=270),
April 2017 IAS edition, printed p. 252. For each simplex `σ` of the base
of a diagram `F`, the category `I_σ` is the category of elements of its
fiber functor. The full subcategory `I⁰_σ` selects the lifts that are
degenerate in their own simplicial set.

Chains in `I_σ` identify with mixed simplices of the corresponding cut
in `K_F` whose prefix simplex is `σ`.
-/

@[expose] public section

open CategoryTheory Opposite SimplexCategory
open scoped Simplicial

universe u

namespace HigherToposTheory.DiagramDecomposition

variable {K : SSet.{u}} {I : Type u} [SmallCategory I] (F : I ⥤ Over K)
variable {n : ℕ}

/-- The fiber over `σ` in degree `n`, with transport along the arrows of `F`. -/
def simplexLiftFunctor (σ : K _⦋n⦌) : I ⥤ Type u where
  obj i := {x : (F.obj i).left _⦋n⦌ // (F.obj i).hom.app _ x = σ}
  map f := ↾fun x ↦ ⟨(F.map f).left.app _ x.val, by
    change ((F.map f).left ≫ _).app _ x.val = σ
    rw [Over.w]
    exact x.property⟩
  map_id i := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    change (F.map (𝟙 i)).left.app _ x.val = x.val
    rw [F.map_id, Over.id_left]
    rfl
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    change (F.map (f ≫ g)).left.app _ x.val =
      ((F.map f).left ≫ (F.map g).left).app _ x.val
    rw [F.map_comp, Over.comp_left]

/-- The category `I_σ` of lifts of a fixed simplex (HTT Notation 4.2.3.7). -/
abbrev SimplexLiftCategory (σ : K _⦋n⦌) := (simplexLiftFunctor F σ).Elements

/-- Degeneracy of the lifted simplex, measured in the original simplicial set. -/
def degenerateLift (σ : K _⦋n⦌) : ObjectProperty (SimplexLiftCategory F σ) :=
  fun x ↦ x.val.val ∈ (F.obj x.obj).left.degenerate n

/-- The full subcategory `I⁰_σ` of degenerate lifts. Its inclusion is
`(degenerateLift F σ).ι`. -/
abbrev DegenerateSimplexLiftCategory (σ : K _⦋n⦌) := (degenerateLift F σ).FullSubcategory

/-- A nondegenerate base simplex has no degenerate lift. -/
theorem isEmpty_degenerateSimplexLiftCategory {σ : K _⦋n⦌}
    (hσ : σ ∈ K.nonDegenerate n) : IsEmpty (DegenerateSimplexLiftCategory F σ) :=
  ⟨fun x ↦ hσ (x.obj.val.property ▸
    SSet.degenerate_app_apply x.property (F.obj x.obj.obj).hom)⟩

variable {F}

/-- Every arrow of `I_σ` preserves degeneracy of the lift. -/
theorem degenerateLift_of_hom {σ : K _⦋n⦌} {x y : SimplexLiftCategory F σ} (f : x ⟶ y)
    (hx : degenerateLift F σ x) : degenerateLift F σ y := by
  have h := SSet.degenerate_app_apply hx (F.map f.hom).left
  change y.val.val ∈ (F.obj y.obj).left.degenerate n
  exact congrArg Subtype.val f.map_val ▸ h

/-- Recover a chain of lifts by transporting its first lift to each index. -/
def MixedData.simplexLiftChain {σ : K _⦋n⦌} {l : ℕ} (x : MixedData F n l) (hx : x.base = σ) :
    ComposableArrows (SimplexLiftCategory F σ) l where
  obj j := (simplexLiftFunctor F σ).elementsMk (x.chain.obj j)
    ⟨(chainMap F x.chain (Fin.zero_le j)).app _ x.lift,
      (chainMap_hom_app x.chain (Fin.zero_le j) x.lift).trans hx⟩
  map {i j} f := Functor.Elements.homMk (x.chain.map f) (by
    apply Subtype.ext
    exact chainMap_app_comp x.chain (Fin.zero_le i) (leOfHom f) x.lift)
  map_id j := by
    apply Functor.Elements.hom_ext
    exact x.chain.map_id j
  map_comp f g := by
    apply Functor.Elements.hom_ext
    exact x.chain.map_comp f g

/-- A chain of lifts is the mixed data of a simplex with prefix `σ`; it
records the underlying index chain and the first lift in that chain. -/
def simplexLiftChainEquiv (F : I ⥤ Over K) (σ : K _⦋n⦌) (l : ℕ) :
    ComposableArrows (SimplexLiftCategory F σ) l ≃ {x : MixedData F n l // x.base = σ} where
  toFun c := ⟨⟨c ⋙ Functor.Elements.π _, (c.obj 0).val.val⟩, (c.obj 0).val.property⟩
  invFun x := x.val.simplexLiftChain x.property
  left_inv c := by
    let x : MixedData F n l := ⟨c ⋙ Functor.Elements.π _, (c.obj 0).val.val⟩
    have hx : x.base = σ := (c.obj 0).val.property
    have hObj (j : Fin (l + 1)) : (x.simplexLiftChain hx).obj j = c.obj j :=
      Functor.Elements.ext _ _ rfl (by
        let a : (simplexLiftFunctor F σ).obj (c.obj j).obj :=
          ((x.simplexLiftChain hx).obj j).val
        change (simplexLiftFunctor F σ).map (𝟙 (c.obj j).obj) a = (c.obj j).val
        exact (congrArg (fun q ↦ q a) ((simplexLiftFunctor F σ).map_id (c.obj j).obj)).trans
          (c.map (homOfLE (Fin.zero_le j))).map_val)
    refine CategoryTheory.Functor.ext hObj fun i j f ↦ ?_
    apply Functor.Elements.hom_ext
    change (c.map f).hom = (Functor.Elements.π _).map (eqToHom (hObj i) ≫ c.map f ≫
      eqToHom (hObj j).symm)
    rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    change (c.map f).hom = eqToHom (show (c.obj i).obj = (c.obj i).obj from rfl) ≫
      (c.map f).hom ≫ eqToHom (show (c.obj j).obj = (c.obj j).obj from rfl)
    simp
  right_inv x := by
    apply Subtype.ext
    obtain ⟨⟨c, e⟩, h⟩ := x
    change MixedData.mk c ((chainMap F c (Fin.zero_le 0)).app _ e) = MixedData.mk c e
    rw [chainMap_self]
    rfl

/-- Restricting the suffix of a chain transports the first lift along the
arrow to the first retained index, agreeing with restriction in `K_F`. -/
theorem simplexLiftChainEquiv_reindex (F : I ⥤ Over K) {σ : K _⦋n⦌} {l l' : ℕ}
    (c : ComposableArrows (SimplexLiftCategory F σ) l) (β : Fin (l' + 1) →o Fin (l + 1)) :
    (simplexLiftChainEquiv F σ l' (DiagramDecompositionRetraction.Assembly.reindex c β)).val =
      ((simplexLiftChainEquiv F σ l c).val).restrict OrderHom.id β := by
  have h := congrArg Subtype.val (c.map (homOfLE (Fin.zero_le (β 0)))).map_val
  let chain := DiagramDecompositionRetraction.Assembly.reindex
    (c ⋙ Functor.Elements.π _) β
  change MixedData.mk chain (c.obj (β 0)).val.val =
    MixedData.mk chain
      ((chainMap F (c ⋙ Functor.Elements.π _) (Fin.zero_le (β 0))).app _
        ((F.obj (c.obj 0).obj).left.map (mkHom OrderHom.id).op (c.obj 0).val.val))
  rw [show mkHom (OrderHom.id : Fin (n + 1) →o Fin (n + 1)) = 𝟙 ⦋n⦌ from rfl,
    op_id, Functor.map_id_apply]
  exact congrArg (MixedData.mk _) h.symm

/-- A chain of lifts consists entirely of degenerate lifts exactly when
its first lift is degenerate. -/
theorem degenerateLift_chain_iff {σ : K _⦋n⦌} {l : ℕ}
    (c : ComposableArrows (SimplexLiftCategory F σ) l) :
    (∀ j, degenerateLift F σ (c.obj j)) ↔ degenerateLift F σ (c.obj 0) :=
  ⟨fun h ↦ h 0, fun h j ↦ degenerateLift_of_hom (c.map (homOfLE (Fin.zero_le j))) h⟩

end HigherToposTheory.DiagramDecomposition
