module

public import HigherToposTheory.Chapter1.SimplicialJoin
public import LeanFormalizations.Quasicategories.SimplicialJoinDegreewise
public import LeanFormalizations.Quasicategories.StandardCylinderPointJoin

/-!
# Products with a right cone

For simplicial sets `K` and `B` we construct a natural comparison
`K ⊗ (B ⋆ Δ⁰) ⟶ (K ⊗ B) ⋆ Δ⁰`. On `K ⊗ B` it is the inclusion, and it sends
every pair `(k, ∞)` to the cone point. Here `⊗` is the cartesian product of
simplicial sets and `⋆` is the Book join of HTT Definition 1.2.8.1.

This is infrastructure for a Book proof of the forward direction of HTT
Proposition 5.3.1.22 (April 9, 2017, printed p. 388,
[PDF p. 406](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=406)). Let
`w : K ⊗ (Δ⁰ ⋆ L) ⟶ C` restrict on `K ⊗ L` to `σ : L ⟶ C` composed with the
projection. Composing the comparison for `B = Δ⁰ ⋆ L` with `w ⋆ Δ⁰` and a cone on
the images of `w` and `σ` extends `w` over `K ⊗ ((Δ⁰ ⋆ L) ⋆ Δ⁰)`. The image of
`σ` is included so that the case `K = ∅` is covered. The printed proof instead
identifies the relevant fiber product with an undercategory.

The construction has two steps.

* `coneCylinderCollapse K : Δ¹ ⊗ K ⟶ K ⋆ Δ⁰` is the inclusion of `K` over the
  vertex `0` and is constant at the cone point over `1`. It extends Keima
  Akasaka's shared collapse `cylinderToSuffixPointJoin` of standard simplices
  (module `LeanFormalizations.Quasicategories.StandardCylinderPointJoin` at the
  pinned revision `261fbe0d`) simplex by simplex.
* `simplicialJoinProdLift` identifies `(X₁ ⊗ X₂) ⋆ Y` with the fiber product of
  `X₁ ⋆ Y` and `X₂ ⋆ Y` over `Δ⁰ ⋆ Y`. In each degree it uses the shared
  description of join simplices by cuts, `simplicialJoinDegreeEquiv`.

The comparison `coneCylinderComparison` pairs the collapse, evaluated at the
cone coordinate of `B ⋆ Δ⁰`, with the projection to `B ⋆ Δ⁰`.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

local notation "toPoint" => SSet.stdSimplex.isTerminalObj₀.from

private theorem hom_ext_of_simplices {T W : SSet.{u}} {f g : T ⟶ W}
    (h : ∀ n (s : Δ[n] ⟶ T), s ≫ f = s ≫ g) : f = g := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro z
  obtain ⟨s, rfl⟩ := SSet.yonedaEquiv.surjective z
  exact congrArg SSet.yonedaEquiv (h n s)

private theorem simplicialJoin_map_left_comp {X X' X'' Y : SSet.{u}} (f : X ⟶ X')
    (g : X' ⟶ X'') :
    simplicialJoinBifunctor.map (f ×ₘ 𝟙 Y) ≫ simplicialJoinBifunctor.map (g ×ₘ 𝟙 Y) =
      simplicialJoinBifunctor.map ((f ≫ g) ×ₘ 𝟙 Y) := by
  rw [← Functor.map_comp, prod_comp, Category.comp_id]

/-! ### The cone coordinate -/

/-- The cone coordinate of the right cone `X ⋆ Δ⁰`. The simplices of `X` lie over
the vertex `0` of `Δ¹` and the cone point over `1`. -/
def simplicialRightConeCoordinate (X : SSet.{u}) :
    simplicialJoin X (Δ[0] : SSet.{u}) ⟶ Δ[1] :=
  simplicialJoinBifunctor.map (toPoint X ×ₘ 𝟙 Δ[0]) ≫ (simplicialJoinStdIso 0 0).hom

/-- The diagram lies over the initial vertex. -/
theorem simplicialJoinInl_simplicialRightConeCoordinate (X : SSet.{u}) :
    simplicialJoinInl X Δ[0] ≫ simplicialRightConeCoordinate X =
      SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) := by
  rw [simplicialRightConeCoordinate, ← Category.assoc, simplicialJoinInl_naturality,
    Category.assoc, simplicialJoinStdIso_inl]
  change toPoint X ≫ SSet.stdSimplex.δ (1 : Fin 2) = _
  rw [SSet.stdSimplex.δ_one_eq_const, SSet.comp_const]

/-- The cone point lies over the final vertex. -/
theorem simplicialJoinInr_simplicialRightConeCoordinate (X : SSet.{u}) :
    simplicialJoinInr X Δ[0] ≫ simplicialRightConeCoordinate X =
      SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) := by
  rw [simplicialRightConeCoordinate, ← Category.assoc, simplicialJoinInr_naturality,
    Category.assoc, simplicialJoinStdIso_inr, Category.id_comp]
  decide

/-- The cone coordinate is natural in the diagram. -/
@[reassoc]
theorem simplicialRightConeCoordinate_naturality {X X' : SSet.{u}} (f : X ⟶ X') :
    simplicialJoinBifunctor.map (f ×ₘ 𝟙 Δ[0]) ≫ simplicialRightConeCoordinate X' =
      simplicialRightConeCoordinate X := by
  rw [simplicialRightConeCoordinate, simplicialRightConeCoordinate, ← Category.assoc,
    simplicialJoin_map_left_comp, SSet.stdSimplex.isTerminalObj₀.comp_from]

/-- For the point, the cone coordinate is the standard isomorphism `Δ⁰ ⋆ Δ⁰ ≅ Δ¹`. -/
theorem simplicialRightConeCoordinate_point :
    simplicialRightConeCoordinate (Δ[0] : SSet.{u}) = (simplicialJoinStdIso 0 0).hom := by
  rw [simplicialRightConeCoordinate, SSet.stdSimplex.isTerminalObj₀.from_self]
  exact (congrArg (· ≫ _) (simplicialJoinBifunctor.map_id (Δ[0], Δ[0]))).trans
    (Category.id_comp _)

/-! ### The cylinder collapse -/

private abbrev cylinderCollapseStd (n : ℕ) :
    (Δ[1] : SSet.{u}) ⊗ Δ[n] ⟶ simplicialJoin Δ[n] (Δ[0] : SSet.{u}) :=
  LeanFormalizations.Quasicategories.cylinderToSuffixPointJoin n

private theorem cylinderCollapseStd_naturality {m n : ℕ} (b : ⦋m⦌ ⟶ ⦋n⦌) :
    ((Δ[1] : SSet.{u}) ◁ SSet.stdSimplex.map b) ≫ cylinderCollapseStd n =
      cylinderCollapseStd m ≫ simplicialJoinBifunctor.map (SSet.stdSimplex.map b ×ₘ 𝟙 Δ[0]) :=
  LeanFormalizations.Quasicategories.cylinderToSuffixPointJoin_naturality b

private theorem cylinderCollapseStd_zero (n : ℕ) :
    LeanFormalizations.Quasicategories.leftCylinderEndpoint 0 Δ[n] ≫ cylinderCollapseStd.{u} n =
      simplicialJoinInl Δ[n] Δ[0] :=
  (LeanFormalizations.Quasicategories.cylinderToSuffixPointJoin_endpoints n).1

private theorem cylinderCollapseStd_one (n : ℕ) :
    LeanFormalizations.Quasicategories.leftCylinderEndpoint 1 Δ[n] ≫ cylinderCollapseStd.{u} n =
      SSet.stdSimplex.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0) ≫ simplicialJoinInr Δ[n] Δ[0] :=
  (LeanFormalizations.Quasicategories.cylinderToSuffixPointJoin_endpoints n).2

private theorem cylinderCollapseStd_zero_std :
    cylinderCollapseStd.{u} 0 ≫ (simplicialJoinStdIso 0 0).hom = fst _ _ := by
  have h : (simplicialJoinStdIso.{u} 0 0).hom =
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom := by
    apply LeanFormalizations.Quasicategories.simplicialJoinStd_hom_ext
    · exact (simplicialJoinStdIso_inl 0 0).trans
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl 0 0).symm
    · exact (simplicialJoinStdIso_inr 0 0).trans
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr 0 0).symm
  rw [h]
  exact LeanFormalizations.Quasicategories.cylinderToSuffixPointJoin_zero_comp_std

-- The collapse on the simplex `(e, k)` of `Δ¹ ⊗ K`.
private def collapseSimplex {K : SSet.{u}} {n : ℕ} (e : Δ[n] ⟶ Δ[1]) (k : Δ[n] ⟶ K) :
    Δ[n] ⟶ simplicialJoin K (Δ[0] : SSet.{u}) :=
  lift e (𝟙 _) ≫ cylinderCollapseStd n ≫ simplicialJoinBifunctor.map (k ×ₘ 𝟙 Δ[0])

private theorem collapseSimplex_precomp {K : SSet.{u}} {m n : ℕ} (b : ⦋m⦌ ⟶ ⦋n⦌)
    (e : Δ[n] ⟶ Δ[1]) (k : Δ[n] ⟶ K) :
    SSet.stdSimplex.map b ≫ collapseSimplex e k =
      collapseSimplex (SSet.stdSimplex.map b ≫ e) (SSet.stdSimplex.map b ≫ k) := by
  have hl : SSet.stdSimplex.map b ≫ lift e (𝟙 _) =
      lift (SSet.stdSimplex.map b ≫ e) (𝟙 _) ≫ ((Δ[1] : SSet.{u}) ◁ SSet.stdSimplex.map b) := by
    rw [lift_whiskerLeft, comp_lift, Category.comp_id, Category.id_comp]
  rw [collapseSimplex, collapseSimplex, reassoc_of% hl, reassoc_of% cylinderCollapseStd_naturality,
    simplicialJoin_map_left_comp]

/-- The right cylinder collapse `Δ¹ ⊗ K ⟶ K ⋆ Δ⁰`. Over the vertex `0` it is the
inclusion of `K`, and over the vertex `1` it is constant at the cone point. On
standard simplices it is the shared `cylinderToSuffixPointJoin`. -/
def coneCylinderCollapse (K : SSet.{u}) :
    (Δ[1] : SSet.{u}) ⊗ K ⟶ simplicialJoin K (Δ[0] : SSet.{u}) where
  app d := ↾fun z ↦ SSet.yonedaEquiv
    (collapseSimplex (SSet.yonedaEquiv.symm z.1) (SSet.yonedaEquiv.symm z.2))
  naturality := by
    rintro ⟨⟨m⟩⟩ ⟨⟨n⟩⟩ a
    apply ConcreteCategory.hom_ext
    intro z
    let b := a.unop
    change SSet.yonedaEquiv (collapseSimplex
        (SSet.yonedaEquiv.symm ((Δ[1] : SSet.{u}).map b.op z.1))
        (SSet.yonedaEquiv.symm (K.map b.op z.2))) =
      (simplicialJoin K (Δ[0] : SSet.{u})).map b.op (SSet.yonedaEquiv
        (collapseSimplex (SSet.yonedaEquiv.symm z.1) (SSet.yonedaEquiv.symm z.2)))
    rw [SSet.yonedaEquiv_naturality, collapseSimplex_precomp,
      ← SSet.yonedaEquiv_symm_naturality_left, ← SSet.yonedaEquiv_symm_naturality_left]

@[reassoc]
private theorem lift_comp_coneCylinderCollapse {K : SSet.{u}} {n : ℕ} (e : Δ[n] ⟶ Δ[1])
    (k : Δ[n] ⟶ K) : lift e k ≫ coneCylinderCollapse K = collapseSimplex e k := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  change SSet.yonedaEquiv (collapseSimplex (SSet.yonedaEquiv.symm (SSet.yonedaEquiv e))
    (SSet.yonedaEquiv.symm (SSet.yonedaEquiv k))) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- On a standard simplex the collapse is the shared `cylinderToSuffixPointJoin`. -/
theorem coneCylinderCollapse_stdSimplex (n : ℕ) :
    coneCylinderCollapse (Δ[n] : SSet.{u}) =
      LeanFormalizations.Quasicategories.cylinderToSuffixPointJoin n := by
  change coneCylinderCollapse (Δ[n] : SSet.{u}) = cylinderCollapseStd n
  apply hom_ext_of_simplices
  intro m s
  rw [← lift_comp_fst_snd s, lift_comp_coneCylinderCollapse, collapseSimplex,
    ← SSet.stdSimplex.map_preimage (s ≫ snd _ _), ← cylinderCollapseStd_naturality,
    lift_whiskerLeft_assoc, Category.id_comp]

/-- The collapse is natural in `K`. -/
@[reassoc]
theorem coneCylinderCollapse_naturality {K K' : SSet.{u}} (f : K ⟶ K') :
    ((Δ[1] : SSet.{u}) ◁ f) ≫ coneCylinderCollapse K' =
      coneCylinderCollapse K ≫ simplicialJoinBifunctor.map (f ×ₘ 𝟙 Δ[0]) := by
  apply hom_ext_of_simplices
  intro n s
  rw [← lift_comp_fst_snd s, lift_whiskerLeft_assoc, lift_comp_coneCylinderCollapse,
    lift_comp_coneCylinderCollapse_assoc, collapseSimplex, collapseSimplex]
  simp only [Category.assoc, simplicialJoin_map_left_comp]

/-- Over the vertex `0` the collapse is the inclusion of `K`. -/
theorem leftCylinderEndpoint_zero_coneCylinderCollapse (K : SSet.{u}) :
    LeanFormalizations.Quasicategories.leftCylinderEndpoint 0 K ≫ coneCylinderCollapse K =
      simplicialJoinInl K Δ[0] := by
  apply hom_ext_of_simplices
  intro n s
  have h := cylinderCollapseStd_zero.{u} n
  rw [LeanFormalizations.Quasicategories.leftCylinderEndpoint] at h ⊢
  rw [comp_lift_assoc, SSet.comp_const, Category.comp_id, lift_comp_coneCylinderCollapse,
    collapseSimplex, reassoc_of% h]
  exact simplicialJoinInl_naturality s (𝟙 Δ[0])

/-- Over the vertex `1` the collapse is constant at the cone point. -/
theorem leftCylinderEndpoint_one_coneCylinderCollapse (K : SSet.{u}) :
    LeanFormalizations.Quasicategories.leftCylinderEndpoint 1 K ≫ coneCylinderCollapse K =
      toPoint K ≫ simplicialJoinInr K Δ[0] := by
  apply hom_ext_of_simplices
  intro n s
  have h := cylinderCollapseStd_one.{u} n
  rw [LeanFormalizations.Quasicategories.leftCylinderEndpoint] at h ⊢
  rw [comp_lift_assoc, SSet.comp_const, Category.comp_id, lift_comp_coneCylinderCollapse,
    collapseSimplex, reassoc_of% h, simplicialJoinInr_naturality, Category.id_comp,
    ← Category.assoc, SSet.stdSimplex.isTerminalObj₀.hom_ext (SSet.stdSimplex.map _) (s ≫ _)]

private theorem cylinderCollapseStd_coordinate (n : ℕ) :
    cylinderCollapseStd.{u} n ≫ simplicialRightConeCoordinate Δ[n] = fst _ _ := by
  let c : (Δ[n] : SSet.{u}) ⟶ Δ[0] := SSet.stdSimplex.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0)
  rw [← simplicialRightConeCoordinate_naturality c, simplicialRightConeCoordinate_point,
    ← reassoc_of% cylinderCollapseStd_naturality, cylinderCollapseStd_zero_std, whiskerLeft_fst]

/-- The collapse lies over the cylinder coordinate. -/
@[reassoc]
theorem coneCylinderCollapse_coordinate (K : SSet.{u}) :
    coneCylinderCollapse K ≫ simplicialRightConeCoordinate K = fst _ _ := by
  apply hom_ext_of_simplices
  intro n s
  rw [← lift_comp_fst_snd s, lift_comp_coneCylinderCollapse_assoc, collapseSimplex,
    Category.assoc, Category.assoc, simplicialRightConeCoordinate_naturality,
    cylinderCollapseStd_coordinate, lift_fst, lift_fst]

/-! ### Joins with a product on the left -/

local notation "augment" => LeanFormalizations.Quasicategories.terminalAugmentation
local notation "cutEquiv" => LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv

private theorem augment_prod_ext {X₁ X₂ : SSet.{u}} (a : AugmentedSimplexCategoryᵒᵖ)
    {w w' : ((augment).obj (X₁ ⊗ X₂)).obj a}
    (h₁ : ((augment).map (fst X₁ X₂)).app a w = ((augment).map (fst X₁ X₂)).app a w')
    (h₂ : ((augment).map (snd X₁ X₂)).app a w = ((augment).map (snd X₁ X₂)).app a w') :
    w = w' := by
  rcases a with ⟨_ | _⟩
  · exact Prod.ext h₁ h₂
  · rfl

private theorem augment_prod_surj {X₁ X₂ : SSet.{u}} (a : AugmentedSimplexCategoryᵒᵖ)
    (x₁ : ((augment).obj X₁).obj a) (x₂ : ((augment).obj X₂).obj a) :
    ∃ w : ((augment).obj (X₁ ⊗ X₂)).obj a, ((augment).map (fst X₁ X₂)).app a w = x₁ ∧
      ((augment).map (snd X₁ X₂)).app a w = x₂ := by
  rcases a with ⟨_ | _⟩
  · exact ⟨(x₁, x₂), rfl, rfl⟩
  · exact ⟨PUnit.unit, rfl, rfl⟩

private theorem augment_map_id_apply (Y : SSet.{u}) (a : AugmentedSimplexCategoryᵒᵖ)
    (y : ((augment).obj Y).obj a) : ((augment).map (𝟙 Y)).app a y = y := by
  rw [CategoryTheory.Functor.map_id]
  rfl

private theorem cutEquiv_map {X Y X' Y' : SSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y')
    (d : SimplexCategoryᵒᵖ) (c : Fin (d.unop.len + 2))
    (p : LeanFormalizations.Quasicategories.simplicialJoinCutTerms X Y d c) :
    (simplicialJoinBifunctor.map (f ×ₘ g)).app d (cutEquiv X Y d ⟨c, p⟩) =
      cutEquiv X' Y' d ⟨c, (((augment).map f).app _ p.1, ((augment).map g).app _ p.2)⟩ :=
  LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv_map f g d c p

private theorem eq_of_map_fst_snd {X₁ X₂ Y : SSet.{u}} {d : SimplexCategoryᵒᵖ}
    {t t' : (simplicialJoin (X₁ ⊗ X₂) Y).obj d}
    (h₁ : (simplicialJoinBifunctor.map (fst X₁ X₂ ×ₘ 𝟙 Y)).app d t =
      (simplicialJoinBifunctor.map (fst X₁ X₂ ×ₘ 𝟙 Y)).app d t')
    (h₂ : (simplicialJoinBifunctor.map (snd X₁ X₂ ×ₘ 𝟙 Y)).app d t =
      (simplicialJoinBifunctor.map (snd X₁ X₂ ×ₘ 𝟙 Y)).app d t') : t = t' := by
  obtain ⟨⟨c, p⟩, rfl⟩ := (cutEquiv (X₁ ⊗ X₂) Y d).surjective t
  obtain ⟨⟨c', p'⟩, rfl⟩ := (cutEquiv (X₁ ⊗ X₂) Y d).surjective t'
  rw [cutEquiv_map, cutEquiv_map] at h₁ h₂
  obtain ⟨rfl, e₁⟩ := Sigma.mk.inj_iff.mp ((cutEquiv _ _ d).injective h₁)
  obtain ⟨-, e₂⟩ := Sigma.mk.inj_iff.mp ((cutEquiv _ _ d).injective h₂)
  obtain ⟨e₁, e⟩ := Prod.mk.inj (eq_of_heq e₁)
  obtain ⟨e₂, -⟩ := Prod.mk.inj (eq_of_heq e₂)
  rw [augment_map_id_apply, augment_map_id_apply] at e
  rw [Prod.ext (augment_prod_ext _ e₁ e₂) e]

private theorem exists_map_fst_snd {X₁ X₂ Y : SSet.{u}} {d : SimplexCategoryᵒᵖ}
    (x₁ : (simplicialJoin X₁ Y).obj d) (x₂ : (simplicialJoin X₂ Y).obj d)
    (h : (simplicialJoinBifunctor.map (toPoint X₁ ×ₘ 𝟙 Y)).app d x₁ =
      (simplicialJoinBifunctor.map (toPoint X₂ ×ₘ 𝟙 Y)).app d x₂) :
    ∃ t : (simplicialJoin (X₁ ⊗ X₂) Y).obj d,
      (simplicialJoinBifunctor.map (fst X₁ X₂ ×ₘ 𝟙 Y)).app d t = x₁ ∧
        (simplicialJoinBifunctor.map (snd X₁ X₂ ×ₘ 𝟙 Y)).app d t = x₂ := by
  obtain ⟨⟨c, p⟩, rfl⟩ := (cutEquiv X₁ Y d).surjective x₁
  obtain ⟨⟨c', q⟩, rfl⟩ := (cutEquiv X₂ Y d).surjective x₂
  rw [cutEquiv_map, cutEquiv_map] at h
  obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.mp ((cutEquiv _ _ d).injective h)
  obtain ⟨-, e⟩ := Prod.mk.inj (eq_of_heq e)
  rw [augment_map_id_apply, augment_map_id_apply] at e
  obtain ⟨w, hw₁, hw₂⟩ := augment_prod_surj _ p.1 q.1
  refine ⟨cutEquiv _ _ d ⟨c, (w, p.2)⟩, ?_, ?_⟩
  · rw [cutEquiv_map, hw₁, augment_map_id_apply]
  · rw [cutEquiv_map, hw₂, augment_map_id_apply, e]

private def prodLiftApp {T X₁ X₂ Y : SSet.{u}} (x₁ : T ⟶ simplicialJoin X₁ Y)
    (x₂ : T ⟶ simplicialJoin X₂ Y)
    (h : x₁ ≫ simplicialJoinBifunctor.map (toPoint X₁ ×ₘ 𝟙 Y) =
      x₂ ≫ simplicialJoinBifunctor.map (toPoint X₂ ×ₘ 𝟙 Y))
    (d : SimplexCategoryᵒᵖ) (z : T.obj d) : (simplicialJoin (X₁ ⊗ X₂) Y).obj d :=
  (exists_map_fst_snd (x₁.app d z) (x₂.app d z)
    (ConcreteCategory.congr_hom (NatTrans.congr_app h d) z)).choose

private theorem prodLiftApp_spec {T X₁ X₂ Y : SSet.{u}} (x₁ : T ⟶ simplicialJoin X₁ Y)
    (x₂ : T ⟶ simplicialJoin X₂ Y)
    (h : x₁ ≫ simplicialJoinBifunctor.map (toPoint X₁ ×ₘ 𝟙 Y) =
      x₂ ≫ simplicialJoinBifunctor.map (toPoint X₂ ×ₘ 𝟙 Y))
    (d : SimplexCategoryᵒᵖ) (z : T.obj d) :
    (simplicialJoinBifunctor.map (fst X₁ X₂ ×ₘ 𝟙 Y)).app d (prodLiftApp x₁ x₂ h d z) =
        x₁.app d z ∧
      (simplicialJoinBifunctor.map (snd X₁ X₂ ×ₘ 𝟙 Y)).app d (prodLiftApp x₁ x₂ h d z) =
        x₂.app d z :=
  (exists_map_fst_snd (x₁.app d z) (x₂.app d z)
    (ConcreteCategory.congr_hom (NatTrans.congr_app h d) z)).choose_spec

/-- The join `(X₁ ⊗ X₂) ⋆ Y` is the fiber product of `X₁ ⋆ Y` and `X₂ ⋆ Y` over
`Δ⁰ ⋆ Y`: in each degree a simplex is a cut together with simplices of `X₁`, `X₂`
and `Y`, and the cut and the `Y`-part are read off in `Δ⁰ ⋆ Y`. This is the
induced map into the fiber product. -/
def simplicialJoinProdLift {T X₁ X₂ Y : SSet.{u}} (x₁ : T ⟶ simplicialJoin X₁ Y)
    (x₂ : T ⟶ simplicialJoin X₂ Y)
    (h : x₁ ≫ simplicialJoinBifunctor.map (toPoint X₁ ×ₘ 𝟙 Y) =
      x₂ ≫ simplicialJoinBifunctor.map (toPoint X₂ ×ₘ 𝟙 Y)) :
    T ⟶ simplicialJoin (X₁ ⊗ X₂) Y where
  app d := ↾prodLiftApp x₁ x₂ h d
  naturality d e f := by
    apply ConcreteCategory.hom_ext
    intro z
    change prodLiftApp x₁ x₂ h e (T.map f z) =
      (simplicialJoin (X₁ ⊗ X₂) Y).map f (prodLiftApp x₁ x₂ h d z)
    apply eq_of_map_fst_snd
    · rw [(prodLiftApp_spec x₁ x₂ h e _).1, NatTrans.naturality_apply,
        NatTrans.naturality_apply, (prodLiftApp_spec x₁ x₂ h d z).1]
    · rw [(prodLiftApp_spec x₁ x₂ h e _).2, NatTrans.naturality_apply,
        NatTrans.naturality_apply, (prodLiftApp_spec x₁ x₂ h d z).2]

/-- The first component of the induced map. -/
@[reassoc (attr := simp)]
theorem simplicialJoinProdLift_fst {T X₁ X₂ Y : SSet.{u}} (x₁ : T ⟶ simplicialJoin X₁ Y)
    (x₂ : T ⟶ simplicialJoin X₂ Y)
    (h : x₁ ≫ simplicialJoinBifunctor.map (toPoint X₁ ×ₘ 𝟙 Y) =
      x₂ ≫ simplicialJoinBifunctor.map (toPoint X₂ ×ₘ 𝟙 Y)) :
    simplicialJoinProdLift x₁ x₂ h ≫ simplicialJoinBifunctor.map (fst X₁ X₂ ×ₘ 𝟙 Y) = x₁ := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro z
  exact (prodLiftApp_spec x₁ x₂ h d z).1

/-- The second component of the induced map. -/
@[reassoc (attr := simp)]
theorem simplicialJoinProdLift_snd {T X₁ X₂ Y : SSet.{u}} (x₁ : T ⟶ simplicialJoin X₁ Y)
    (x₂ : T ⟶ simplicialJoin X₂ Y)
    (h : x₁ ≫ simplicialJoinBifunctor.map (toPoint X₁ ×ₘ 𝟙 Y) =
      x₂ ≫ simplicialJoinBifunctor.map (toPoint X₂ ×ₘ 𝟙 Y)) :
    simplicialJoinProdLift x₁ x₂ h ≫ simplicialJoinBifunctor.map (snd X₁ X₂ ×ₘ 𝟙 Y) = x₂ := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro z
  exact (prodLiftApp_spec x₁ x₂ h d z).2

/-- Maps into `(X₁ ⊗ X₂) ⋆ Y` are determined by their two components. -/
theorem simplicialJoin_prod_hom_ext {T X₁ X₂ Y : SSet.{u}}
    {f g : T ⟶ simplicialJoin (X₁ ⊗ X₂) Y}
    (h₁ : f ≫ simplicialJoinBifunctor.map (fst X₁ X₂ ×ₘ 𝟙 Y) =
      g ≫ simplicialJoinBifunctor.map (fst X₁ X₂ ×ₘ 𝟙 Y))
    (h₂ : f ≫ simplicialJoinBifunctor.map (snd X₁ X₂ ×ₘ 𝟙 Y) =
      g ≫ simplicialJoinBifunctor.map (snd X₁ X₂ ×ₘ 𝟙 Y)) : f = g := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro z
  exact eq_of_map_fst_snd (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ d) z)
    (ConcreteCategory.congr_hom (NatTrans.congr_app h₂ d) z)

/-! ### The comparison -/

private theorem coneCylinderComparison_compatible (K B : SSet.{u}) :
    (lift (snd K _ ≫ simplicialRightConeCoordinate B) (fst K _) ≫ coneCylinderCollapse K) ≫
        simplicialJoinBifunctor.map (toPoint K ×ₘ 𝟙 Δ[0]) =
      snd K (simplicialJoin B Δ[0]) ≫ simplicialJoinBifunctor.map (toPoint B ×ₘ 𝟙 Δ[0]) := by
  have h : lift (snd K _ ≫ simplicialRightConeCoordinate B) (fst K _) ≫
      coneCylinderCollapse K ≫ simplicialRightConeCoordinate K =
        snd K (simplicialJoin B Δ[0]) ≫ simplicialRightConeCoordinate B := by
    rw [coneCylinderCollapse_coordinate, lift_fst]
  rw [← cancel_mono (simplicialJoinStdIso 0 0).hom]
  simpa only [simplicialRightConeCoordinate, Category.assoc] using h

/-- The comparison `K ⊗ (B ⋆ Δ⁰) ⟶ (K ⊗ B) ⋆ Δ⁰` used for HTT Proposition 5.3.1.22.
It is the identity on `K ⊗ B` and sends each `(k, ∞)` to the cone point. Its
component in `K ⋆ Δ⁰` is the cylinder collapse at the cone coordinate, and its
component in `B ⋆ Δ⁰` is the projection. -/
def coneCylinderComparison (K B : SSet.{u}) :
    K ⊗ simplicialJoin B (Δ[0] : SSet.{u}) ⟶ simplicialJoin (K ⊗ B) (Δ[0] : SSet.{u}) :=
  simplicialJoinProdLift
    (lift (snd _ _ ≫ simplicialRightConeCoordinate B) (fst _ _) ≫ coneCylinderCollapse K)
    (snd _ _) (coneCylinderComparison_compatible K B)

/-- The component in `K ⋆ Δ⁰` collapses along the cone coordinate. -/
@[reassoc]
theorem coneCylinderComparison_fst (K B : SSet.{u}) :
    coneCylinderComparison K B ≫ simplicialJoinBifunctor.map (fst K B ×ₘ 𝟙 Δ[0]) =
      lift (snd _ _ ≫ simplicialRightConeCoordinate B) (fst _ _) ≫ coneCylinderCollapse K :=
  simplicialJoinProdLift_fst _ _ _

/-- The component in `B ⋆ Δ⁰` is the projection. -/
@[reassoc]
theorem coneCylinderComparison_snd (K B : SSet.{u}) :
    coneCylinderComparison K B ≫ simplicialJoinBifunctor.map (snd K B ×ₘ 𝟙 Δ[0]) =
      snd K (simplicialJoin B Δ[0]) :=
  simplicialJoinProdLift_snd _ _ _

/-- On `K ⊗ B` the comparison is the inclusion into the right cone. -/
@[reassoc]
theorem whiskerLeft_simplicialJoinInl_coneCylinderComparison (K B : SSet.{u}) :
    (K ◁ simplicialJoinInl B Δ[0]) ≫ coneCylinderComparison K B =
      simplicialJoinInl (K ⊗ B) Δ[0] := by
  apply simplicialJoin_prod_hom_ext
  · rw [Category.assoc, coneCylinderComparison_fst, simplicialJoinInl_naturality, comp_lift_assoc,
      whiskerLeft_fst, whiskerLeft_snd_assoc, simplicialJoinInl_simplicialRightConeCoordinate,
      SSet.comp_const, ← leftCylinderEndpoint_zero_coneCylinderCollapse,
      LeanFormalizations.Quasicategories.leftCylinderEndpoint, comp_lift_assoc, SSet.comp_const,
      Category.comp_id]
  · rw [Category.assoc, coneCylinderComparison_snd, whiskerLeft_snd,
      simplicialJoinInl_naturality]

/-- Every pair `(k, ∞)` goes to the cone point. -/
@[reassoc]
theorem whiskerLeft_simplicialJoinInr_coneCylinderComparison (K B : SSet.{u}) :
    (K ◁ simplicialJoinInr B Δ[0]) ≫ coneCylinderComparison K B =
      snd K Δ[0] ≫ simplicialJoinInr (K ⊗ B) Δ[0] := by
  apply simplicialJoin_prod_hom_ext
  · rw [Category.assoc, coneCylinderComparison_fst, Category.assoc, simplicialJoinInr_naturality,
      Category.id_comp, comp_lift_assoc, whiskerLeft_fst, whiskerLeft_snd_assoc,
      simplicialJoinInr_simplicialRightConeCoordinate, SSet.comp_const,
      SSet.stdSimplex.isTerminalObj₀.hom_ext (snd K Δ[0]) (fst K Δ[0] ≫ toPoint K),
      Category.assoc, ← leftCylinderEndpoint_one_coneCylinderCollapse,
      LeanFormalizations.Quasicategories.leftCylinderEndpoint, comp_lift_assoc, SSet.comp_const,
      Category.comp_id]
  · rw [Category.assoc, coneCylinderComparison_snd, whiskerLeft_snd, Category.assoc,
      simplicialJoinInr_naturality, Category.id_comp]

/-- The comparison is natural in the base of the cone. -/
@[reassoc]
theorem coneCylinderComparison_naturality_right (K : SSet.{u}) {B B' : SSet.{u}}
    (g : B ⟶ B') :
    (K ◁ simplicialJoinBifunctor.map (g ×ₘ 𝟙 Δ[0])) ≫ coneCylinderComparison K B' =
      coneCylinderComparison K B ≫ simplicialJoinBifunctor.map ((K ◁ g) ×ₘ 𝟙 Δ[0]) := by
  apply simplicialJoin_prod_hom_ext
  · rw [Category.assoc, Category.assoc, coneCylinderComparison_fst,
      simplicialJoin_map_left_comp, whiskerLeft_fst, coneCylinderComparison_fst,
      comp_lift_assoc, whiskerLeft_fst, ← Category.assoc, whiskerLeft_snd, Category.assoc,
      simplicialRightConeCoordinate_naturality]
  · rw [Category.assoc, Category.assoc, coneCylinderComparison_snd, simplicialJoin_map_left_comp,
      whiskerLeft_snd K g, ← simplicialJoin_map_left_comp, coneCylinderComparison_snd_assoc,
      whiskerLeft_snd]

/-- The comparison is natural in the cylinder factor. -/
@[reassoc]
theorem coneCylinderComparison_naturality_left {K K' : SSet.{u}} (f : K ⟶ K')
    (B : SSet.{u}) :
    (f ▷ simplicialJoin B Δ[0]) ≫ coneCylinderComparison K' B =
      coneCylinderComparison K B ≫ simplicialJoinBifunctor.map ((f ▷ B) ×ₘ 𝟙 Δ[0]) := by
  apply simplicialJoin_prod_hom_ext
  · rw [Category.assoc, Category.assoc, coneCylinderComparison_fst,
      simplicialJoin_map_left_comp, whiskerRight_fst, ← simplicialJoin_map_left_comp,
      coneCylinderComparison_fst_assoc, comp_lift_assoc, whiskerRight_fst, ← Category.assoc,
      whiskerRight_snd, ← lift_whiskerLeft, Category.assoc, coneCylinderCollapse_naturality]
  · rw [Category.assoc, Category.assoc, coneCylinderComparison_snd, simplicialJoin_map_left_comp,
      whiskerRight_snd f B, coneCylinderComparison_snd, whiskerRight_snd]

end

end HigherToposTheory
