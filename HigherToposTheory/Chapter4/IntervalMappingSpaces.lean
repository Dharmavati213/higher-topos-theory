module

public import HigherToposTheory.Chapter4.CategoricalIntervals
public import HigherToposTheory.Chapter4.NecklaceRightMapping
import LeanFormalizations.Quasicategories.RightMappingWeightPushout
import Mathlib.CategoryTheory.Limits.Types.Pushouts

/-!
# The right mapping spaces of the intervals

The interval `Iⁿ = (Δ[n] ⋆ Δ[0]) / Δ[n]` of Hebestreit, Heuts and Ruit, *A short proof of the
straightening theorem* (arXiv:2111.00069), §6.2, is `rightMappingInterval n`. This module
computes its doubly pointed maps and its right mapping space. It is a follow-up to unit U5d of
the HHR route to HTT Proposition 2.2.4.1 and is not a statement of HTT.

## The collapse map

Through `Δ[n] ⋆ Δ[0] ≅ Δ[n + 1]`, the interval `Iⁿ` is the pushout of `Δ[0] ⟵ Δ[n] ⟶ Δ[n + 1]`
along the face missing the last vertex (`isPushout_rightMappingIntervalCollapse`, from the
shared `RightMappingWeightPushout.isPushout`). The map `Δ[n + 1] ⟶ Iⁿ` is
`rightMappingIntervalCollapse n`. Every simplex of `Iⁿ` is the image of a simplex of
`Δ[n + 1]`, since `Δ[n] ⟶ Δ[0]` is surjective in each degree. Two ordinal sums `f ⊕ [0]` and
`f' ⊕ [0]` with the same image are equal, since they lie outside the collapsed face
(`eq_of_tensorHomOf_comp_rightMappingIntervalCollapse`). A private height map `Iⁿ ⟶ Δ[1]`,
which sends the cone point to `1` and the collapsed base to `0`, detects which vertices of a
simplex are the cone point.

## Maps of intervals

A doubly pointed map `g : Iᵐ ⟶ Iⁿ` sends the top simplex of `Iᵐ` to a simplex
`α : [m + 1] ⟶ [n + 1]` of `Iⁿ` whose last vertex is the cone point and whose other vertices
lie in the collapsed base. So `α` is the ordinal sum `f ⊕ [0]` of a map `f : [m] ⟶ [n]`, and
`g` is the interval map of `f`. Hence `rightMappingIntervalMap` is a bijection between maps
`Δ[m] ⟶ Δ[n]` and doubly pointed maps `Iᵐ ⟶ Iⁿ` (`rightMappingIntervalEquiv`). Composing with
`stdSimplex.fullyFaithful.homEquiv` identifies both with the monotone maps `[m] ⟶ [n]`.

## The right mapping space of `Iⁿ`

The `k`-simplices of `Hom^R_{Iⁿ}(0, 1)` are the doubly pointed maps `Iᵏ ⟶ Iⁿ`
(`rightMappingSimplexEquiv`), so by the bijection they are the `k`-simplices of `Δ[n]`. The
comparison `Δ[n] ⟶ Hom^R_{Iⁿ}(0, 1)` is the simplex `rightMappingIntervalSimplex n` whose doubly
pointed map is the identity of `Iⁿ`. It is an isomorphism, and its inverse
`rightMappingIntervalSpaceIso n : Hom^R_{Iⁿ}(0, 1) ≅ Δ[n]` is natural in maps `Δ[m] ⟶ Δ[n]`
acting on `Hom^R` through `rightMappingSpaceMapOfEq`.

## Interval shapes

Every interval of the family `intervalShape` is a categorical interval at its two points
(`isCategoricalInterval_intervalShape`). The shaped objects over a doubly pointed simplicial set
`X` are the category of simplices of `Hom^R_X(0, 1)`:
`intervalShapeEquivalence X : ShapedOver intervalShape X ≌ Δ/Hom^R_X(0, 1)`. This is the
identification `I•/X_{0,1} = Δ/Hom^R_X(0, 1)` of HHR §6.2 for the family of intervals.
Consequently `ShapedOver intervalShape X` has a weakly contractible nerve whenever
`Hom^R_X(0, 1)` is trivially fibrant, in particular when `X` is a quasicategory that is a
categorical interval at its two points.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet LeanFormalizations
open LeanFormalizations.Quasicategories (rightMappingConeSource rightMappingConeTarget)
open AugmentedSimplexCategory (inl' inr' tensorHomOf)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Pushouts of types -/

/-- In a pushout square of types, the right map `r` is injective at every element outside the
image of the top map `t`: the predicates `z = x` on `X₂` and `False` on `X₃` glue to a
predicate on `X₄`. This is a Mathlib candidate, next to `Types.eq_or_eq_of_isPushout'`. -/
theorem eq_of_isPushout_of_notMem_range {X₁ X₂ X₃ X₄ : Type u} {t : X₁ ⟶ X₂} {l : X₁ ⟶ X₃}
    {r : X₂ ⟶ X₄} {b : X₃ ⟶ X₄} (h : IsPushout t l r b) {x y : X₂} (hx : x ∉ Set.range t)
    (hxy : r x = r y) : x = y := by
  have w : t ≫ TypeCat.ofHom (fun z ↦ ULift.up.{u} (z = x)) =
      l ≫ TypeCat.ofHom (fun _ ↦ ULift.up.{u} False) := by
    ext s; exact ⟨fun hs ↦ hx ⟨s, hs⟩, False.elim⟩
  have hr := ConcreteCategory.congr_hom (h.inl_desc _ _ w)
  have := (hr x).symm.trans ((congrArg (h.desc _ _ w) hxy).trans (hr y))
  exact ((congrArg ULift.down this).mp rfl).symm

/-! ### Ordinal sums with a point -/

section Ordinals

/-- The first block `[n] ⟶ [n + 1]` of `[n] ⊕ [0]` is the inclusion of values. -/
private theorem inl'_val (n : ℕ) (i : Fin (n + 1)) :
    ((inl' ⦋n⦌ ⦋0⦌).toOrderHom i : ℕ) = i := by
  simp [AugmentedSimplexCategory.inl'_eval]

/-- The second block `[0] ⟶ [n + 1]` of `[n] ⊕ [0]` is the last vertex. -/
private theorem inr'_val (n : ℕ) (i : Fin 1) : ((inr' ⦋n⦌ ⦋0⦌).toOrderHom i : ℕ) = n + 1 := by
  simp [AugmentedSimplexCategory.inr'_eval]

private instance mono_inl' (n : ℕ) : Mono (inl' ⦋n⦌ ⦋0⦌) := by
  rw [SimplexCategory.mono_iff_injective]
  intro i j hij
  exact Fin.ext ((inl'_val n i).symm.trans ((congrArg Fin.val hij).trans (inl'_val n j)))

/-- The ordinal sum `f ⊕ [0]` restricts to `f` on the first block. -/
theorem inl'_comp_tensorHomOf_id {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    inl' ⦋m⦌ ⦋0⦌ ≫ tensorHomOf f (𝟙 ⦋0⦌) = f ≫ inl' ⦋n⦌ ⦋0⦌ :=
  AugmentedSimplexCategory.inl_comp_tensorHom (x₁ := .of ⦋m⦌) (y₁ := .of ⦋n⦌) (x₂ := .of ⦋0⦌)
    (y₂ := .of ⦋0⦌) f (𝟙 _)

/-- The ordinal sum `f ⊕ [0]` preserves the last vertex. -/
theorem inr'_comp_tensorHomOf_id {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    inr' ⦋m⦌ ⦋0⦌ ≫ tensorHomOf f (𝟙 ⦋0⦌) = inr' ⦋n⦌ ⦋0⦌ :=
  (AugmentedSimplexCategory.inr_comp_tensorHom (x₁ := .of ⦋m⦌) (y₁ := .of ⦋n⦌) (x₂ := .of ⦋0⦌)
    (y₂ := .of ⦋0⦌) f (𝟙 _)).trans (Category.id_comp _)

/-- The height `[n + 1] ⟶ [1]`, sending the last vertex to `1` and the others to `0`. -/
private def height (n : ℕ) : ⦋n + 1⦌ ⟶ ⦋1⦌ :=
  SimplexCategory.mkHom ⟨fun j ↦ if (j : ℕ) = n + 1 then 1 else 0, by
    intro a b hab
    have := b.isLt
    rw [Fin.le_def] at hab
    dsimp only
    split_ifs with h₁ h₂ h₂
    · exact le_rfl
    · omega
    · exact Fin.zero_le _
    · exact le_rfl⟩

private theorem height_apply (n : ℕ) (j : Fin (n + 2)) :
    (height n).toOrderHom j = if (j : ℕ) = n + 1 then 1 else 0 :=
  rfl

private theorem inl'_comp_height (n : ℕ) :
    inl' ⦋n⦌ ⦋0⦌ ≫ height n = SimplexCategory.const ⦋n⦌ ⦋1⦌ 0 := by
  ext i : 3
  have := i.isLt
  simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
    height_apply, inl'_val, SimplexCategory.const_apply]
  simp only [SimplexCategory.len_mk] at this ⊢
  split_ifs with h
  · omega
  · rfl

private theorem inr'_comp_height (n : ℕ) :
    inr' ⦋n⦌ ⦋0⦌ ≫ height n = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 := by
  ext i : 3
  simp [height_apply, inr'_val]

/-- A map of height `0` misses the last vertex, so it factors through the first block. -/
private theorem exists_eq_comp_inl'_of_comp_height {k n : ℕ} (v : ⦋k⦌ ⟶ ⦋n + 1⦌)
    (hv : v ≫ height n = SimplexCategory.const ⦋k⦌ ⦋1⦌ 0) :
    ∃ f : ⦋k⦌ ⟶ ⦋n⦌, v = f ≫ inl' ⦋n⦌ ⦋0⦌ := by
  have h (x : Fin (k + 1)) : ((v.toOrderHom x : Fin (n + 2)) : ℕ) ≤ n := by
    have hx := congrArg (fun g ↦ g.toOrderHom x) hv
    simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
      height_apply, SimplexCategory.const_apply] at hx
    have := (v.toOrderHom x).isLt
    simp only [SimplexCategory.len_mk] at this
    split_ifs at hx with h
    · exact absurd hx (by decide)
    · omega
  refine ⟨SimplexCategory.mkHom ⟨fun x ↦ ⟨v.toOrderHom x, by have := h x; omega⟩,
    fun a b hab ↦ v.toOrderHom.monotone hab⟩, ?_⟩
  ext x : 3
  apply Fin.ext
  rw [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply, inl'_val]
  rfl

/-- A vertex of height `1` is the last vertex. -/
private theorem eq_inr'_of_comp_height {n : ℕ} (v : ⦋0⦌ ⟶ ⦋n + 1⦌)
    (hv : v ≫ height n = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) : v = inr' ⦋n⦌ ⦋0⦌ := by
  ext x : 3
  have hx := congrArg (fun g ↦ g.toOrderHom x) hv
  simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
    height_apply, SimplexCategory.const_apply] at hx
  split_ifs at hx with h
  · exact Fin.ext (h.trans (inr'_val n x).symm)
  · exact absurd hx (by decide)

/-- A map `[m + 1] ⟶ [n + 1]` that sends the first block to height `0` and the last vertex to
height `1` is an ordinal sum `f ⊕ [0]`. -/
private theorem exists_eq_tensorHomOf {m n : ℕ} (α : ⦋m + 1⦌ ⟶ ⦋n + 1⦌)
    (h₀ : inl' ⦋m⦌ ⦋0⦌ ≫ α ≫ height n = SimplexCategory.const ⦋m⦌ ⦋1⦌ 0)
    (h₁ : inr' ⦋m⦌ ⦋0⦌ ≫ α ≫ height n = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) :
    ∃ f : ⦋m⦌ ⟶ ⦋n⦌, α = tensorHomOf f (𝟙 ⦋0⦌) := by
  obtain ⟨f, hf⟩ := exists_eq_comp_inl'_of_comp_height (inl' ⦋m⦌ ⦋0⦌ ≫ α)
    ((Category.assoc _ _ _).trans h₀)
  have hr := eq_inr'_of_comp_height (inr' ⦋m⦌ ⦋0⦌ ≫ α) ((Category.assoc _ _ _).trans h₁)
  exact ⟨f, AugmentedSimplexCategory.tensorObj_hom_ext (x := .of ⦋m⦌) (y := .of ⦋0⦌)
    (z := .of ⦋n + 1⦌) α (tensorHomOf f (𝟙 ⦋0⦌)) (hf.trans (inl'_comp_tensorHomOf_id f).symm)
    (hr.trans (inr'_comp_tensorHomOf_id f).symm)⟩

end Ordinals

/-! ### The collapse map -/

section Collapse

/-- The collapse `Δ[n + 1] ≅ Δ[n] ⋆ Δ[0] ⟶ Iⁿ` of the face missing the last vertex. -/
def rightMappingIntervalCollapse (n : ℕ) :
    (Δ[n + 1] : SSet.{u}) ⟶ (rightMappingInterval.{u} n).toSSet :=
  (Quasicategories.simplicialJoinStdIso n 0).inv ≫
    pushout.inl (Quasicategories.simplicialJoinInl (Δ[n] : SSet.{u}) Δ[0])
      (stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u}))

/-- The collapse is the cone leg of the shared `RightMappingWeightPushout` for the identity
realization, so the shared `coneLeg` lemmas apply to it. -/
theorem rightMappingIntervalCollapse_eq_coneLeg (n : ℕ) :
    rightMappingIntervalCollapse.{u} n =
      Quasicategories.RightMappingWeightPushout.coneLeg (R := 𝟭 SSet.{u})
        (CategoryTheory.Functor.rightUnitor SSet.stdSimplex) n :=
  (Category.id_comp _).symm

/-- The vertex `0` of `Iⁿ`, the collapsed base, as a map from `Δ[0]`. -/
@[expose]
def rightMappingIntervalSource (n : ℕ) : (Δ[0] : SSet.{u}) ⟶ (rightMappingInterval.{u} n).toSSet :=
  rightMappingConeSource Δ[n]

/-- The vertex `1` of `Iⁿ`, the cone point, as a map from `Δ[0]`. -/
@[expose]
def rightMappingIntervalTarget (n : ℕ) : (Δ[0] : SSet.{u}) ⟶ (rightMappingInterval.{u} n).toSSet :=
  rightMappingConeTarget Δ[n]

/-- The map `rightMappingIntervalSource n` represents the vertex `0` of `Iⁿ`. -/
theorem yonedaEquiv_rightMappingIntervalSource (n : ℕ) :
    yonedaEquiv (rightMappingIntervalSource.{u} n) = (rightMappingInterval n).src :=
  rfl

/-- The map `rightMappingIntervalTarget n` represents the vertex `1` of `Iⁿ`. -/
theorem yonedaEquiv_rightMappingIntervalTarget (n : ℕ) :
    yonedaEquiv (rightMappingIntervalTarget.{u} n) = (rightMappingInterval n).tgt :=
  rfl

/-- The interval `Iⁿ` is the pushout of `Δ[0] ⟵ Δ[n] ⟶ Δ[n + 1]` along the face missing the last
vertex. This is the shared `RightMappingWeightPushout.isPushout` for the identity
realization. -/
theorem isPushout_rightMappingIntervalCollapse (n : ℕ) :
    IsPushout (stdSimplex.map (inl' ⦋n⦌ ⦋0⦌)) (stdSimplex.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0))
      (rightMappingIntervalCollapse.{u} n) (rightMappingIntervalSource n) :=
  Quasicategories.RightMappingWeightPushout.isPushout (R := 𝟭 SSet.{u})
    (CategoryTheory.Functor.rightUnitor SSet.stdSimplex) n

/-- The collapse sends the last vertex of `Δ[n + 1]` to the cone point. -/
theorem stdSimplex_map_inr'_comp_rightMappingIntervalCollapse (n : ℕ) :
    stdSimplex.map (inr' ⦋n⦌ ⦋0⦌) ≫ rightMappingIntervalCollapse.{u} n =
      rightMappingIntervalTarget n := by
  have hr : stdSimplex.map (inr' ⦋n⦌ ⦋0⦌) ≫ (Quasicategories.simplicialJoinStdIso.{u} n 0).inv =
      Quasicategories.simplicialJoinInr _ _ := by
    rw [← Quasicategories.simplicialJoinStdIso_inr, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hr)

/-- On collapse maps, the interval map of `f : [m] ⟶ [n]` is the ordinal sum `f ⊕ [0]`. This is
the shared `RightMappingWeightPushout.coneLeg_naturality` for the identity realization. -/
theorem rightMappingIntervalCollapse_comp_rightMappingIntervalMap {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    rightMappingIntervalCollapse.{u} m ≫ (rightMappingIntervalMap (stdSimplex.map f)).hom =
      stdSimplex.map (tensorHomOf f (𝟙 ⦋0⦌)) ≫ rightMappingIntervalCollapse n :=
  Quasicategories.RightMappingWeightPushout.coneLeg_naturality (R := 𝟭 SSet.{u})
    (CategoryTheory.Functor.rightUnitor SSet.stdSimplex) f

/-- A doubly pointed map of intervals preserves the collapsed base. -/
@[reassoc (attr := simp)]
theorem rightMappingIntervalSource_comp_hom {m n : ℕ}
    (g : rightMappingInterval.{u} m ⟶ rightMappingInterval n) :
    rightMappingIntervalSource m ≫ g.hom = rightMappingIntervalSource n :=
  yonedaEquiv.injective ((yonedaEquiv_comp _ _).trans g.map_src)

/-- A doubly pointed map of intervals preserves the cone point. -/
@[reassoc (attr := simp)]
theorem rightMappingIntervalTarget_comp_hom {m n : ℕ}
    (g : rightMappingInterval.{u} m ⟶ rightMappingInterval n) :
    rightMappingIntervalTarget m ≫ g.hom = rightMappingIntervalTarget n :=
  yonedaEquiv.injective ((yonedaEquiv_comp _ _).trans g.map_tgt)

/-- Every simplex of `Iⁿ` is the image of a simplex of `Δ[n + 1]` under the collapse. The
other leg of the pushout adds nothing, since `Δ[n] ⟶ Δ[0]` is surjective in each degree. -/
theorem exists_eq_stdSimplex_map_comp_rightMappingIntervalCollapse {k n : ℕ}
    (a : (Δ[k] : SSet.{u}) ⟶ (rightMappingInterval.{u} n).toSSet) :
    ∃ α : ⦋k⦌ ⟶ ⦋n + 1⦌, a = stdSimplex.map α ≫ rightMappingIntervalCollapse n := by
  have h := (isPushout_rightMappingIntervalCollapse.{u} n).map
    ((evaluation _ (Type u)).obj (op ⦋k⦌))
  obtain ⟨y, hy⟩ | ⟨z, -, hz⟩ := Types.eq_or_eq_of_isPushout' h (yonedaEquiv a)
  · refine ⟨stdSimplex.objEquiv y, yonedaEquiv.injective ?_⟩
    rw [yonedaEquiv_comp, SSet.yonedaEquiv_map, Equiv.symm_apply_apply]
    exact hy.symm
  · exact absurd ⟨stdSimplex.objEquiv.symm (SimplexCategory.const ⦋k⦌ ⦋n⦌ 0),
      stdSimplex.ext _ _ fun _ ↦ Subsingleton.elim (α := Fin 1) _ _⟩ hz

/-- Two ordinal sums `f ⊕ [0]` and `f' ⊕ [0]` with the same image in `Iⁿ` are equal. They
contain the last vertex, so they lie outside the collapsed face. -/
theorem eq_of_tensorHomOf_comp_rightMappingIntervalCollapse {m n : ℕ} {f f' : ⦋m⦌ ⟶ ⦋n⦌}
    (h : stdSimplex.map (tensorHomOf f (𝟙 ⦋0⦌)) ≫ rightMappingIntervalCollapse.{u} n =
      stdSimplex.map (tensorHomOf f' (𝟙 ⦋0⦌)) ≫ rightMappingIntervalCollapse n) : f = f' := by
  have hP := (isPushout_rightMappingIntervalCollapse.{u} n).map
    ((evaluation _ (Type u)).obj (op ⦋m + 1⦌))
  have hx : stdSimplex.objEquiv.symm (tensorHomOf f (𝟙 ⦋0⦌)) ∉ Set.range
      (((evaluation _ (Type u)).obj (op ⦋m + 1⦌)).map (stdSimplex.map (inl' ⦋n⦌ ⦋0⦌))) := by
    rintro ⟨y, hy⟩
    have hy' : stdSimplex.objEquiv y ≫ inl' ⦋n⦌ ⦋0⦌ = tensorHomOf f (𝟙 ⦋0⦌) :=
      congrArg stdSimplex.objEquiv hy
    have h₀ := congrArg (fun g ↦ ((inr' ⦋m⦌ ⦋0⦌ ≫ g).toOrderHom 0 : ℕ)) hy'
    simp only [inr'_comp_tensorHomOf_id, inr'_val, SimplexCategory.comp_toOrderHom,
      OrderHom.comp_coe, Function.comp_apply, inl'_val] at h₀
    have := ((stdSimplex.objEquiv y).toOrderHom ((inr' ⦋m⦌ ⦋0⦌).toOrderHom 0)).isLt
    simp only [SimplexCategory.len_mk] at this
    omega
  have hxy := eq_of_isPushout_of_notMem_range hP hx
    (y := stdSimplex.objEquiv.symm (tensorHomOf f' (𝟙 ⦋0⦌))) (by
      have := congrArg yonedaEquiv h
      rw [yonedaEquiv_comp, yonedaEquiv_comp, SSet.yonedaEquiv_map, SSet.yonedaEquiv_map] at this
      exact this)
  have h' := congrArg (fun g ↦ inl' ⦋m⦌ ⦋0⦌ ≫ g) (stdSimplex.objEquiv.symm.injective hxy)
  simp only [inl'_comp_tensorHomOf_id] at h'
  exact (cancel_mono (inl' ⦋n⦌ ⦋0⦌)).1 h'

/-- The height `Iⁿ ⟶ Δ[1]`, sending the cone point to `1` and the collapsed base to `0`. -/
private def rightMappingIntervalHeight (n : ℕ) :
    (rightMappingInterval.{u} n).toSSet ⟶ Δ[1] :=
  (isPushout_rightMappingIntervalCollapse.{u} n).desc (stdSimplex.map (height n))
    (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)) (by
      rw [← Functor.map_comp, ← Functor.map_comp, inl'_comp_height, SimplexCategory.const_comp]
      rfl)

private theorem rightMappingIntervalCollapse_comp_height (n : ℕ) :
    rightMappingIntervalCollapse.{u} n ≫ rightMappingIntervalHeight n =
      stdSimplex.map (height n) :=
  IsPushout.inl_desc _ _ _ _

private theorem rightMappingIntervalSource_comp_height (n : ℕ) :
    rightMappingIntervalSource.{u} n ≫ rightMappingIntervalHeight n =
      stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) :=
  IsPushout.inr_desc _ _ _ _

private theorem rightMappingIntervalTarget_comp_height (n : ℕ) :
    rightMappingIntervalTarget.{u} n ≫ rightMappingIntervalHeight n =
      stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) := by
  rw [← stdSimplex_map_inr'_comp_rightMappingIntervalCollapse, Category.assoc,
    rightMappingIntervalCollapse_comp_height, ← Functor.map_comp, inr'_comp_height]

end Collapse

/-! ### Maps of intervals -/

section Maps

/-- Different maps `Δ[m] ⟶ Δ[n]` induce different maps of intervals `Iᵐ ⟶ Iⁿ`. -/
theorem rightMappingIntervalMap_injective (m n : ℕ) :
    Function.Injective (rightMappingIntervalMap.{u} (m := m) (n := n)) := by
  intro f f' h
  obtain ⟨k, rfl⟩ : ∃ k : ⦋m⦌ ⟶ ⦋n⦌, stdSimplex.{u}.map k = f := ⟨_, stdSimplex.map_preimage f⟩
  obtain ⟨k', rfl⟩ : ∃ k' : ⦋m⦌ ⟶ ⦋n⦌, stdSimplex.{u}.map k' = f' :=
    ⟨_, stdSimplex.map_preimage f'⟩
  have h' := congrArg (fun g ↦ rightMappingIntervalCollapse m ≫ g.hom) h
  simp only [rightMappingIntervalCollapse_comp_rightMappingIntervalMap] at h'
  rw [eq_of_tensorHomOf_comp_rightMappingIntervalCollapse h']

/-- Every doubly pointed map of intervals `Iᵐ ⟶ Iⁿ` is induced by a map `Δ[m] ⟶ Δ[n]`. -/
theorem rightMappingIntervalMap_surjective (m n : ℕ) :
    Function.Surjective (rightMappingIntervalMap.{u} (m := m) (n := n)) := by
  intro g
  obtain ⟨α, hα⟩ := exists_eq_stdSimplex_map_comp_rightMappingIntervalCollapse
    (rightMappingIntervalCollapse m ≫ g.hom)
  have hH : stdSimplex.map α ≫ stdSimplex.map (height n) =
      (rightMappingIntervalCollapse m ≫ g.hom) ≫ rightMappingIntervalHeight n := by
    rw [hα, Category.assoc, rightMappingIntervalCollapse_comp_height]
  have h₀ : inl' ⦋m⦌ ⦋0⦌ ≫ α ≫ height n = SimplexCategory.const ⦋m⦌ ⦋1⦌ 0 := by
    apply stdSimplex.{u}.map_injective
    rw [Functor.map_comp, Functor.map_comp, hH, ← Category.assoc, ← Category.assoc,
      (isPushout_rightMappingIntervalCollapse m).w, Category.assoc, Category.assoc,
      rightMappingIntervalSource_comp_hom_assoc, rightMappingIntervalSource_comp_height,
      ← Functor.map_comp, SimplexCategory.const_comp]
    rfl
  have h₁ : inr' ⦋m⦌ ⦋0⦌ ≫ α ≫ height n = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 := by
    apply stdSimplex.{u}.map_injective
    rw [Functor.map_comp, Functor.map_comp, hH, ← Category.assoc, ← Category.assoc,
      stdSimplex_map_inr'_comp_rightMappingIntervalCollapse, rightMappingIntervalTarget_comp_hom,
      rightMappingIntervalTarget_comp_height]
  obtain ⟨f, rfl⟩ := exists_eq_tensorHomOf α h₀ h₁
  refine ⟨stdSimplex.map f, DoublyPointedSSet.hom_ext ?_⟩
  apply (isPushout_rightMappingIntervalCollapse m).hom_ext
  · rw [rightMappingIntervalCollapse_comp_rightMappingIntervalMap, ← hα]
  · rw [rightMappingIntervalSource_comp_hom, rightMappingIntervalSource_comp_hom]

/-- `rightMappingIntervalMap` is a bijection between maps `Δ[m] ⟶ Δ[n]` and doubly pointed maps
`Iᵐ ⟶ Iⁿ`. -/
theorem rightMappingIntervalMap_bijective (m n : ℕ) :
    Function.Bijective (rightMappingIntervalMap.{u} (m := m) (n := n)) :=
  ⟨rightMappingIntervalMap_injective m n, rightMappingIntervalMap_surjective m n⟩

/-- The doubly pointed maps `Iᵐ ⟶ Iⁿ` are the maps `Δ[m] ⟶ Δ[n]`, through
`rightMappingIntervalMap`. Composing with `stdSimplex.fullyFaithful.homEquiv` identifies them
with the monotone maps `[m] ⟶ [n]`. -/
@[expose]
def rightMappingIntervalEquiv (m n : ℕ) :
    ((Δ[m] : SSet.{u}) ⟶ Δ[n]) ≃ (rightMappingInterval.{u} m ⟶ rightMappingInterval n) :=
  Equiv.ofBijective _ (rightMappingIntervalMap_bijective m n)

/-- The bijection sends `f` to its interval map. -/
@[simp]
theorem rightMappingIntervalEquiv_apply {m n : ℕ} (f : (Δ[m] : SSet.{u}) ⟶ Δ[n]) :
    rightMappingIntervalEquiv m n f = rightMappingIntervalMap f :=
  rfl

/-- The interval map of the inverse of a doubly pointed map is that map. -/
@[simp]
theorem rightMappingIntervalMap_rightMappingIntervalEquiv_symm {m n : ℕ}
    (g : rightMappingInterval.{u} m ⟶ rightMappingInterval n) :
    rightMappingIntervalMap ((rightMappingIntervalEquiv m n).symm g) = g :=
  (rightMappingIntervalEquiv m n).apply_symm_apply g

/-- The inverse of the bijection sends an interval map to its map of standard simplices. -/
@[simp]
theorem rightMappingIntervalEquiv_symm_rightMappingIntervalMap {m n : ℕ}
    (f : (Δ[m] : SSet.{u}) ⟶ Δ[n]) :
    (rightMappingIntervalEquiv m n).symm (rightMappingIntervalMap f) = f :=
  (rightMappingIntervalEquiv m n).symm_apply_apply f

end Maps

/-! ### The right mapping space of `Iⁿ` -/

section MappingSpace

/-- The doubly pointed map of a simplex composed with the map of right mapping spaces of `f` is
the doubly pointed map of the simplex followed by `f`, for prescribed endpoints. -/
theorem rightMappingSimplexHom_comp_rightMappingSpaceMapOfEq {X Y : SSet.{u}} (f : X ⟶ Y)
    {x y : X _⦋0⦌} {x' y' : Y _⦋0⦌} (hx : f.app (op ⦋0⦌) x = x')
    (hy : f.app (op ⦋0⦌) y = y') {n : ℕ} (σ : (Δ[n] : SSet.{u}) ⟶ rightMappingSpace x y) :
    rightMappingSimplexHom (σ ≫ rightMappingSpaceMapOfEq f hx hy) =
      rightMappingSimplexHom σ ≫ DoublyPointedSSet.homMk f hx hy := by
  subst hx hy
  rw [rightMappingSpaceMapOfEq_rfl]
  exact rightMappingSimplexHom_postcomp f x y σ

/-- The `n`-simplex of `Hom^R_{Iⁿ}(0, 1)` whose doubly pointed map is the identity of `Iⁿ`. -/
@[expose]
def rightMappingIntervalSimplex (n : ℕ) :
    (Δ[n] : SSet.{u}) ⟶
      rightMappingSpace (rightMappingInterval.{u} n).src (rightMappingInterval n).tgt :=
  (rightMappingSimplexEquiv n).symm (𝟙 (rightMappingInterval n))

/-- The doubly pointed map of `rightMappingIntervalSimplex n` is the identity of `Iⁿ`. -/
@[simp]
theorem rightMappingSimplexHom_rightMappingIntervalSimplex (n : ℕ) :
    rightMappingSimplexHom (rightMappingIntervalSimplex.{u} n) = 𝟙 (rightMappingInterval n) :=
  (rightMappingSimplexEquiv n).apply_symm_apply _

/-- The face of `rightMappingIntervalSimplex n` along `f : Δ[m] ⟶ Δ[n]` has doubly pointed map
`rightMappingIntervalMap f`. -/
@[simp]
theorem rightMappingSimplexHom_comp_rightMappingIntervalSimplex {m n : ℕ}
    (f : (Δ[m] : SSet.{u}) ⟶ Δ[n]) :
    rightMappingSimplexHom (f ≫ rightMappingIntervalSimplex n) = rightMappingIntervalMap f := by
  rw [← rightMappingIntervalMap_comp_rightMappingSimplexHom,
    rightMappingSimplexHom_rightMappingIntervalSimplex, Category.comp_id]

/-- The simplices `rightMappingIntervalSimplex` are natural in `f : Δ[m] ⟶ Δ[n]`, which acts on
`Hom^R` by the map of right mapping spaces of the interval map of `f`. -/
@[reassoc]
theorem rightMappingIntervalSimplex_naturality {m n : ℕ} (f : (Δ[m] : SSet.{u}) ⟶ Δ[n]) :
    rightMappingIntervalSimplex m ≫ rightMappingSpaceMapOfEq (rightMappingIntervalMap f).hom
        (rightMappingIntervalMap f).map_src (rightMappingIntervalMap f).map_tgt =
      f ≫ rightMappingIntervalSimplex n := by
  apply (rightMappingSimplexEquiv m).injective
  rw [rightMappingSimplexEquiv_apply, rightMappingSimplexEquiv_apply,
    rightMappingSimplexHom_comp_rightMappingSpaceMapOfEq,
    rightMappingSimplexHom_rightMappingIntervalSimplex,
    rightMappingSimplexHom_comp_rightMappingIntervalSimplex, Category.id_comp]
  rfl

/-- The comparison `Δ[n] ⟶ Hom^R_{Iⁿ}(0, 1)` is an isomorphism: on `k`-simplices it is the
bijection `rightMappingIntervalEquiv k n` followed by `rightMappingSimplexEquiv k`. -/
instance isIso_rightMappingIntervalSimplex (n : ℕ) :
    IsIso (rightMappingIntervalSimplex.{u} n) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro d
  induction d using Opposite.rec with | op d => ?_
  induction d using SimplexCategory.rec with | _ k => ?_
  rw [isIso_iff_bijective]
  have h : ⇑((rightMappingIntervalSimplex.{u} n).app (op ⦋k⦌)) =
      yonedaEquiv ∘ (rightMappingSimplexEquiv k).symm ∘ rightMappingIntervalEquiv k n ∘
        yonedaEquiv.symm := by
    funext x
    simp only [Function.comp_apply, rightMappingIntervalEquiv_apply]
    rw [← rightMappingSimplexHom_comp_rightMappingIntervalSimplex,
      ← rightMappingSimplexEquiv_apply, Equiv.symm_apply_apply, yonedaEquiv_comp,
      Equiv.apply_symm_apply]
  rw [h]
  exact yonedaEquiv.bijective.comp ((rightMappingSimplexEquiv k).symm.bijective.comp
    ((rightMappingIntervalEquiv k n).bijective.comp yonedaEquiv.symm.bijective))

/-- The right mapping space of the interval `Iⁿ` between its two points is the standard
simplex: `Hom^R_{Iⁿ}(0, 1) ≅ Δ[n]`. Its inverse is `rightMappingIntervalSimplex n`. -/
@[expose]
def rightMappingIntervalSpaceIso (n : ℕ) :
    rightMappingSpace (rightMappingInterval.{u} n).src (rightMappingInterval n).tgt ≅ Δ[n] :=
  (asIso (rightMappingIntervalSimplex n)).symm

/-- The inverse of `rightMappingIntervalSpaceIso n` is `rightMappingIntervalSimplex n`. -/
@[simp]
theorem rightMappingIntervalSpaceIso_inv (n : ℕ) :
    (rightMappingIntervalSpaceIso.{u} n).inv = rightMappingIntervalSimplex n :=
  rfl

/-- The isomorphism `Hom^R_{Iⁿ}(0, 1) ≅ Δ[n]` is natural in `f : Δ[m] ⟶ Δ[n]`, which acts on
`Hom^R` by the map of right mapping spaces of the interval map of `f`. -/
@[reassoc]
theorem rightMappingIntervalSpaceIso_hom_naturality {m n : ℕ} (f : (Δ[m] : SSet.{u}) ⟶ Δ[n]) :
    rightMappingSpaceMapOfEq (rightMappingIntervalMap f).hom (rightMappingIntervalMap f).map_src
        (rightMappingIntervalMap f).map_tgt ≫ (rightMappingIntervalSpaceIso n).hom =
      (rightMappingIntervalSpaceIso m).hom ≫ f := by
  rw [← cancel_epi (rightMappingIntervalSpaceIso m).inv, Iso.inv_hom_id_assoc,
    rightMappingIntervalSpaceIso_inv, rightMappingIntervalSimplex_naturality_assoc,
    ← rightMappingIntervalSpaceIso_inv, Iso.inv_hom_id, Category.comp_id]

end MappingSpace

/-! ### Interval shapes -/

section Shapes

/-- The intervals `Iⁿ` as a family of shapes, indexed by `ULift ℕ` to lie in `Type u`. -/
abbrev intervalShape : ULift.{u} ℕ → DoublyPointedSSet.{u} :=
  fun n ↦ rightMappingInterval n.down

/-- Every interval `Iⁿ` of the family `intervalShape` is a categorical interval at its two
points (`isCategoricalInterval_rightMappingWeight`). This is the hypothesis on the shapes in the
replacement proof of HHR Proposition 6.9, for the family of intervals. -/
theorem isCategoricalInterval_intervalShape (n : ULift.{u} ℕ) :
    IsCategoricalInterval (intervalShape n).toSSet (intervalShape n).src (intervalShape n).tgt :=
  isCategoricalInterval_rightMappingWeight n.down

/-- Over the interval `Iⁿ`, the identity is a terminal shaped object of the interval family, so
the shaped objects over `Iⁿ` form a category with weakly contractible nerve. This is the
hypothesis of `simplicialGeometricWeakEquivalences_nerveMap_necklaceRightProjection` for the
interval family. -/
theorem isWeaklyContractible_nerve_shapedOver_intervalShape_rightMappingInterval (n : ℕ) :
    IsWeaklyContractible (nerve (ShapedOver intervalShape (rightMappingInterval.{u} n))) :=
  isWeaklyContractible_nerve_of_isTerminal
    (ShapedOver.isTerminalMk (real := intervalShape) (a := ULift.up n) (𝟙 _))

variable (X : DoublyPointedSSet.{u})

/-- The functor `Δ/Hom^R_X(0, 1) ⥤ ShapedOver intervalShape X` sending a simplex
`σ : Δ[n] ⟶ Hom^R_X(0, 1)` to its doubly pointed map `Iⁿ ⟶ X`, and a map of simplices to the
induced map of intervals. -/
@[expose]
def simplexToIntervalShape :
    CategoryOfSimplices (rightMappingSpace X.src X.tgt) ⥤ ShapedOver intervalShape X where
  obj x := ShapedOver.mk (real := intervalShape) (ULift.up x.dim)
    (rightMappingSimplexHom x.simplex)
  map f := ShapedOver.homMk (rightMappingIntervalMap f.hom.left)
    ((rightMappingIntervalMap_comp_rightMappingSimplexHom _ _).trans
      (congrArg _ (CategoryOfSimplices.w f)))
  map_id x := by
    apply ShapedOver.hom_ext
    exact rightMappingIntervalMap_id x.dim
  map_comp f g := by
    apply ShapedOver.hom_ext
    exact rightMappingIntervalMap_comp f.hom.left g.hom.left

/-- The functor sends a simplex to its dimension and doubly pointed map. -/
theorem simplexToIntervalShape_obj (x : CategoryOfSimplices (rightMappingSpace X.src X.tgt)) :
    (simplexToIntervalShape X).obj x =
      ShapedOver.mk (real := intervalShape) (ULift.up x.dim) (rightMappingSimplexHom x.simplex) :=
  rfl

/-- The functor sends a map of simplices to its interval map. -/
@[simp]
theorem simplexToIntervalShape_map_hom_left
    {x y : CategoryOfSimplices (rightMappingSpace X.src X.tgt)} (f : x ⟶ y) :
    ((simplexToIntervalShape X).map f).hom.left = rightMappingIntervalMap f.hom.left :=
  rfl

/-- `simplexToIntervalShape X` is fully faithful: maps of intervals over `X` are interval maps
of unique maps of simplices over `Hom^R_X(0, 1)`. -/
def fullyFaithfulSimplexToIntervalShape : (simplexToIntervalShape X).FullyFaithful where
  preimage {x y} φ := CategoryOfSimplices.homMk ((rightMappingIntervalEquiv _ _).symm φ.hom.left)
    ((rightMappingSimplexEquiv x.dim).injective
      ((rightMappingIntervalMap_comp_rightMappingSimplexHom _ y.simplex).symm.trans
        ((congrArg (· ≫ rightMappingSimplexHom y.simplex)
          (rightMappingIntervalMap_rightMappingIntervalEquiv_symm φ.hom.left)).trans
            (ShapedOver.w φ))))
  map_preimage φ :=
    ShapedOver.hom_ext (rightMappingIntervalMap_rightMappingIntervalEquiv_symm φ.hom.left)
  preimage_map f := CategoryOfSimplices.hom_ext
    ((rightMappingIntervalEquiv _ _).symm_apply_apply f.hom.left)

instance : (simplexToIntervalShape X).Full :=
  (fullyFaithfulSimplexToIntervalShape X).full

instance : (simplexToIntervalShape X).Faithful :=
  (fullyFaithfulSimplexToIntervalShape X).faithful

instance : (simplexToIntervalShape X).EssSurj where
  mem_essImage y := ⟨CategoryOfSimplices.mk ((rightMappingSimplexEquiv y.shape.down).symm y.arrow),
    ⟨eqToIso (by
      change ShapedOver.mk (ULift.up y.shape.down)
        (rightMappingSimplexEquiv _ ((rightMappingSimplexEquiv y.shape.down).symm y.arrow)) = y
      rw [Equiv.apply_symm_apply]
      rfl)⟩⟩

instance : (simplexToIntervalShape X).IsEquivalence where

/-- The functor `ShapedOver intervalShape X ⥤ Δ/Hom^R_X(0, 1)` sending a doubly pointed map
`Iⁿ ⟶ X` to its simplex `Δ[n] ⟶ Hom^R_X(0, 1)`, and a map of intervals over `X` to the unique
map of standard simplices inducing it. -/
@[expose]
def intervalShapeToSimplex :
    ShapedOver intervalShape X ⥤ CategoryOfSimplices (rightMappingSpace X.src X.tgt) where
  obj y := CategoryOfSimplices.mk ((rightMappingSimplexEquiv y.shape.down).symm y.arrow)
  map {x y} φ := CategoryOfSimplices.homMk ((rightMappingIntervalEquiv _ _).symm φ.hom.left)
    ((rightMappingSimplexEquiv x.shape.down).injective
      ((rightMappingIntervalMap_comp_rightMappingSimplexHom _ _).symm.trans
        ((congrArg₂ (· ≫ ·) (rightMappingIntervalMap_rightMappingIntervalEquiv_symm φ.hom.left)
          ((rightMappingSimplexEquiv _).apply_symm_apply y.arrow)).trans
          ((ShapedOver.w φ).trans ((rightMappingSimplexEquiv _).apply_symm_apply x.arrow).symm))))
  map_id x := CategoryOfSimplices.hom_ext (by
    rw [CategoryOfSimplices.homMk_hom_left, CategoryOfSimplices.id_hom_left,
      ShapedOver.id_hom_left, ← rightMappingIntervalMap_id,
      rightMappingIntervalEquiv_symm_rightMappingIntervalMap])
  map_comp f g := CategoryOfSimplices.hom_ext (by
    rw [CategoryOfSimplices.homMk_hom_left, CategoryOfSimplices.comp_hom_left,
      CategoryOfSimplices.homMk_hom_left, CategoryOfSimplices.homMk_hom_left,
      ShapedOver.comp_hom_left, Equiv.symm_apply_eq, rightMappingIntervalEquiv_apply,
      rightMappingIntervalMap_comp, rightMappingIntervalMap_rightMappingIntervalEquiv_symm,
      rightMappingIntervalMap_rightMappingIntervalEquiv_symm])

/-- For the family of intervals, the shaped objects over `X` are the simplices of the right
mapping space: `ShapedOver intervalShape X ≌ Δ/Hom^R_X(0, 1)`. This is the identification
`I•/X_{0,1} = Δ/Hom^R_X(0, 1)` of HHR §6.2. The functor is `intervalShapeToSimplex X` and the
inverse functor is `simplexToIntervalShape X`. The unit and the counit are identities of
intervals and of standard simplices. -/
@[expose]
def intervalShapeEquivalence :
    ShapedOver intervalShape X ≌ CategoryOfSimplices (rightMappingSpace X.src X.tgt) where
  functor := intervalShapeToSimplex X
  inverse := simplexToIntervalShape X
  unitIso := NatIso.ofComponents (fun y ↦
    { hom := ShapedOver.homMk (𝟙 _)
        ((Category.id_comp _).trans ((rightMappingSimplexEquiv _).apply_symm_apply y.arrow))
      inv := ShapedOver.homMk (𝟙 _)
        ((Category.id_comp _).trans ((rightMappingSimplexEquiv _).apply_symm_apply y.arrow).symm)
      hom_inv_id := ShapedOver.hom_ext (Category.id_comp _)
      inv_hom_id := ShapedOver.hom_ext (Category.id_comp _) })
    fun φ ↦ ShapedOver.hom_ext ((Category.comp_id φ.hom.left).trans
      ((rightMappingIntervalMap_rightMappingIntervalEquiv_symm φ.hom.left).symm.trans
        (Category.id_comp _).symm))
  counitIso := NatIso.ofComponents (fun x ↦
    { hom := CategoryOfSimplices.homMk (𝟙 _)
        ((Category.id_comp _).trans ((rightMappingSimplexEquiv _).symm_apply_apply x.simplex).symm)
      inv := CategoryOfSimplices.homMk (𝟙 _)
        ((Category.id_comp _).trans ((rightMappingSimplexEquiv _).symm_apply_apply x.simplex))
      hom_inv_id := CategoryOfSimplices.hom_ext (Category.id_comp _)
      inv_hom_id := CategoryOfSimplices.hom_ext (Category.id_comp _) })
    fun f ↦ CategoryOfSimplices.hom_ext ((Category.comp_id _).trans
      ((rightMappingIntervalEquiv_symm_rightMappingIntervalMap f.hom.left).trans
        (Category.id_comp f.hom.left).symm))
  functor_unitIso_comp y := CategoryOfSimplices.hom_ext ((Category.comp_id _).trans
    ((congrArg _ (rightMappingIntervalMap_id y.shape.down).symm).trans
      (rightMappingIntervalEquiv_symm_rightMappingIntervalMap _)))

/-- The functor of `intervalShapeEquivalence X` is `intervalShapeToSimplex X`. -/
@[simp]
theorem intervalShapeEquivalence_functor :
    (intervalShapeEquivalence X).functor = intervalShapeToSimplex X :=
  rfl

/-- The inverse functor of `intervalShapeEquivalence X` is `simplexToIntervalShape X`. -/
@[simp]
theorem intervalShapeEquivalence_inverse :
    (intervalShapeEquivalence X).inverse = simplexToIntervalShape X :=
  rfl

/-- If the right mapping space `Hom^R_X(0, 1)` is trivially fibrant, then the shaped objects over
`X` for the family of intervals form a category with weakly contractible nerve. By
`intervalShapeEquivalence` this is the category of simplices of `Hom^R_X(0, 1)`, which is
weakly contractible by `isWeaklyContractible_nerve_categoryOfSimplices_of_rlp`. -/
theorem isWeaklyContractible_nerve_shapedOver_intervalShape_of_rlp
    (hX : (monomorphisms SSet.{u}).rlp (terminal.from (rightMappingSpace X.src X.tgt))) :
    IsWeaklyContractible (nerve (ShapedOver intervalShape X)) :=
  (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
    (simplicialGeometricWeakEquivalences_nerveMap_of_isEquivalence
      (simplexToIntervalShape X))).1
    (isWeaklyContractible_nerve_categoryOfSimplices_of_rlp _ hX)

end Shapes

/-- For a quasicategory `X` that is a categorical interval at its two points, the shaped
objects over `X` for the family of intervals form a category with weakly contractible nerve.
It is the hypothesis on shaped objects over categorical intervals in the replacement proof of
HHR Proposition 6.9, for the family of intervals. -/
theorem IsCategoricalInterval.isWeaklyContractible_nerve_shapedOver_intervalShape
    {X : DoublyPointedSSet.{u}} [X.toSSet.Quasicategory]
    (h : IsCategoricalInterval X.toSSet X.src X.tgt) :
    IsWeaklyContractible (nerve (ShapedOver intervalShape X)) :=
  isWeaklyContractible_nerve_shapedOver_intervalShape_of_rlp X h.rlp_rightMappingSpace_self

end

end HigherToposTheory
