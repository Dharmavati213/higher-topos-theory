module

public import HigherToposTheory.Chapter4.DiagramDecomposition

/-!
# The join with explicit simplices

[HTT Definition 1.2.8.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=58), printed p. 40
(April 9, 2017). An `n`-simplex of the join `L ⋆ Y` is a cut of `[n]` together with a simplex of
`L` on the vertices before the cut and a simplex of `Y` on the vertices after it, either of which
may be empty. We build this model as a cut family (`joinFamily`, `concreteJoin`). The structure
`CutFamily` supplies the simplicial operators (`CutFamily.toSSet`) and the map to `Δ¹`
(`CutFamily.projection`).

`isIso_concreteJoinComparison` identifies the model with the Book join `simplicialJoin L Y`. It
uses the recognition criterion for joins in lean-formalizations: the inclusions of `L` and `Y` are
the fibres over the two vertices of `Δ¹`, and every pair of simplices extends uniquely to a mixed
simplex. The comparison is natural in the right factor (`concreteJoinComparison_naturality`).

The model is used in `HigherToposTheory.Chapter4.DiagramDecompositionExtension` for the cells of
the decomposition simplicial set `K_F`. The proof of `uniqueMixedSimplices_concreteJoin` adapts
that of `uniqueMixedSimplices_pointDiagram` in `HigherToposTheory.Chapter4.DiagramDecomposition`.
-/

@[expose] public section

universe u

open CategoryTheory Opposite SimplexCategory
open scoped Simplicial CategoryTheory.Prod
open HigherToposTheory.DiagramDecompositionRetraction.Assembly (Shape BlockOperator)
open LeanFormalizations.Quasicategories (UniqueMixedSimplices)

namespace HigherToposTheory.DiagramDecomposition

noncomputable section

variable {L Y : SSet.{u}}

variable (L Y) in
/-- The simplices of the join `L ⋆ Y` of HTT Definition 1.2.8.1 with a given cut shape. -/
abbrev JoinData (s : Shape) : Type u :=
  match s with
  | .leftOnly k => L _⦋k⦌
  | .rightOnly l => Y _⦋l⦌
  | .mixed k l => L _⦋k⦌ × Y _⦋l⦌

/-- Restriction of join data along a cut-preserving operator, factor by factor. -/
def joinAct {new old : Shape} (f : BlockOperator new old) (x : JoinData L Y old) :
    JoinData L Y new :=
  match new, old with
  | .leftOnly _, .leftOnly _ => L.map (mkHom f.front).op x
  | .rightOnly _, .rightOnly _ => Y.map (mkHom f.back).op x
  | .leftOnly _, .mixed _ _ => L.map (mkHom f.front).op x.1
  | .rightOnly _, .mixed _ _ => Y.map (mkHom f.back).op x.2
  | .mixed _ _, .mixed _ _ => (L.map (mkHom f.front).op x.1, Y.map (mkHom f.back).op x.2)
  | .leftOnly _, .rightOnly _ => Fin.elim0 (f.front 0)
  | .mixed _ _, .rightOnly _ => Fin.elim0 (f.front 0)
  | .rightOnly _, .leftOnly _ => Fin.elim0 (f.back 0)
  | .mixed _ _, .leftOnly _ => Fin.elim0 (f.back 0)

theorem joinAct_id {s : Shape} (x : JoinData L Y s) : joinAct (BlockOperator.id s) x = x := by
  cases s with
  | leftOnly n =>
    change L.map (𝟙 ⦋n⦌).op x = x
    rw [op_id, Functor.map_id_apply]
  | rightOnly n =>
    change Y.map (𝟙 ⦋n⦌).op x = x
    rw [op_id, Functor.map_id_apply]
  | mixed k l =>
    change (L.map (𝟙 ⦋k⦌).op x.1, Y.map (𝟙 ⦋l⦌).op x.2) = x
    rw [op_id, op_id, Functor.map_id_apply, Functor.map_id_apply]

theorem joinAct_comp {a b c : Shape} (f : BlockOperator a b) (g : BlockOperator b c)
    (x : JoinData L Y c) : joinAct f (joinAct g x) = joinAct (f.comp g) x := by
  cases a <;> cases b <;> cases c
  all_goals
    first
    | exact Fin.elim0 (f.front 0)
    | exact Fin.elim0 (f.back 0)
    | exact Fin.elim0 (g.front 0)
    | exact Fin.elim0 (g.back 0)
    | exact (Functor.map_comp_apply _ _ _ _).symm
    | exact Prod.ext (Functor.map_comp_apply _ _ _ _).symm (Functor.map_comp_apply _ _ _ _).symm

variable (L Y) in
/-- The cut family of the join `L ⋆ Y`. -/
def joinFamily : CutFamily.{u} where
  Data := JoinData L Y
  act := joinAct
  act_id := joinAct_id
  act_comp := joinAct_comp

variable (L Y) in
/-- The join `L ⋆ Y` with explicit simplices, as in HTT Definition 1.2.8.1. -/
abbrev concreteJoin : SSet.{u} := (joinFamily L Y).toSSet

/-- The inclusion of the left factor of the concrete join. -/
def concreteJoinInl : L ⟶ concreteJoin L Y where
  app n := TypeCat.ofHom fun x ↦ (⟨.leftOnly n.unop.len, rfl, x⟩ : (joinFamily L Y).Simplex _)
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun x ↦
    (CutFamily.Simplex.restrict_leftOnly (D := joinFamily L Y) x f.unop.toOrderHom).symm

/-- The inclusion of the right factor of the concrete join. -/
def concreteJoinInr : Y ⟶ concreteJoin L Y where
  app n := TypeCat.ofHom fun y ↦
    (⟨.rightOnly n.unop.len, Nat.zero_add _, y⟩ : (joinFamily L Y).Simplex _)
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun y ↦
    (CutFamily.Simplex.restrict_rightOnly (D := joinFamily L Y) y f.unop.toOrderHom).symm

instance mono_concreteJoinInl : Mono (concreteJoinInl (L := L) (Y := Y)) :=
  (NatTrans.mono_iff_mono_app _).2 fun _ ↦ (CategoryTheory.mono_iff_injective _).2
    fun _ _ h ↦ eq_of_heq (CutFamily.Simplex.mk.inj h).2

instance mono_concreteJoinInr : Mono (concreteJoinInr (L := L) (Y := Y)) :=
  (NatTrans.mono_iff_mono_app _).2 fun _ ↦ (CategoryTheory.mono_iff_injective _).2
    fun _ _ h ↦ eq_of_heq (CutFamily.Simplex.mk.inj h).2

/-- The map of concrete joins induced by a map of right factors. -/
def concreteJoinMapRight {Y' : SSet.{u}} (g : Y ⟶ Y') : concreteJoin L Y ⟶ concreteJoin L Y' :=
  CutFamily.Hom.toSSetHom (D := joinFamily L Y) (E := joinFamily L Y')
    { app s := match s with
        | .leftOnly _ => fun x ↦ x
        | .rightOnly _ => fun y ↦ g.app _ y
        | .mixed _ _ => fun x ↦ (x.1, g.app _ x.2)
      comm {a b} f x := by
        cases a <;> cases b
        all_goals
          first
          | exact Fin.elim0 (f.front 0)
          | exact Fin.elim0 (f.back 0)
          | rfl
          | exact NatTrans.naturality_apply g _ _
          | exact Prod.ext rfl (NatTrans.naturality_apply g _ _) }

theorem concreteJoinMapRight_comp {Y' Y'' : SSet.{u}} (g : Y ⟶ Y') (g' : Y' ⟶ Y'') :
    concreteJoinMapRight (L := L) (g ≫ g') = concreteJoinMapRight g ≫ concreteJoinMapRight g' := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  rintro ⟨s, hs, d⟩
  cases s <;> rfl

theorem concreteJoinInl_mapRight {Y' : SSet.{u}} (g : Y ⟶ Y') :
    concreteJoinInl ≫ concreteJoinMapRight (L := L) g = concreteJoinInl :=
  rfl

theorem concreteJoinInr_mapRight {Y' : SSet.{u}} (g : Y ⟶ Y') :
    concreteJoinInr ≫ concreteJoinMapRight (L := L) g = g ≫ concreteJoinInr :=
  rfl

/-- Pairs of simplices of `L` and `Y` extend uniquely to mixed simplices of the concrete join. -/
theorem uniqueMixedSimplices_concreteJoin :
    UniqueMixedSimplices (concreteJoinInl (L := L) (Y := Y)) concreteJoinInr := by
  intro p q x y
  have size : (Shape.mixed p q).total = p + q + 1 + 1 := by
    simp only [Shape.total, Shape.frontCount, Shape.backCount]
    omega
  let s : (concreteJoin L Y) _⦋p + q + 1⦌ :=
    ⟨.mixed p q, size, (SSet.yonedaEquiv x, SSet.yonedaEquiv y)⟩
  have hl : (concreteJoin L Y).map (AugmentedSimplexCategory.inl' ⦋p⦌ ⦋q⦌).op s =
      concreteJoinInl.app _ (SSet.yonedaEquiv x) := by
    refine (CutFamily.Simplex.restrict_inl_mixed (D := joinFamily L Y) _ size).trans ?_
    change (⟨.leftOnly p, rfl, L.map (𝟙 ⦋p⦌).op (SSet.yonedaEquiv x)⟩ :
      (joinFamily L Y).Simplex p) = _
    rw [op_id, Functor.map_id_apply]
    rfl
  have hr : (concreteJoin L Y).map (AugmentedSimplexCategory.inr' ⦋p⦌ ⦋q⦌).op s =
      concreteJoinInr.app _ (SSet.yonedaEquiv y) := by
    refine (CutFamily.Simplex.restrict_inr_mixed (D := joinFamily L Y) _ size).trans ?_
    change (⟨.rightOnly q, _, Y.map (𝟙 ⦋q⦌).op (SSet.yonedaEquiv y)⟩ :
      (joinFamily L Y).Simplex q) = _
    rw [op_id, Functor.map_id_apply]
    rfl
  refine ⟨SSet.yonedaEquiv.symm s, ⟨?_, ?_⟩, fun t ⟨ht₁, ht₂⟩ ↦ ?_⟩
  · rw [SSet.yonedaEquiv_symm_naturality_left, hl, ← SSet.yonedaEquiv_symm_comp,
      Equiv.symm_apply_apply]
  · rw [SSet.yonedaEquiv_symm_naturality_left, hr, ← SSet.yonedaEquiv_symm_comp,
      Equiv.symm_apply_apply]
  · rw [Equiv.eq_symm_apply]
    have h₁ := congrArg SSet.yonedaEquiv ht₁
    have h₂ := congrArg SSet.yonedaEquiv ht₂
    rw [← SSet.yonedaEquiv_naturality, SSet.yonedaEquiv_comp] at h₁ h₂
    generalize SSet.yonedaEquiv t = σ at h₁ h₂
    obtain ⟨sh, hs, d⟩ := σ
    let σ : (joinFamily L Y).Simplex (p + q + 1) := ⟨sh, hs, d⟩
    have h₁' : σ.restrict (AugmentedSimplexCategory.inl' ⦋p⦌ ⦋q⦌).toOrderHom =
        ⟨.leftOnly p, rfl, SSet.yonedaEquiv x⟩ := h₁
    have h₂' : σ.restrict (AugmentedSimplexCategory.inr' ⦋p⦌ ⦋q⦌).toOrderHom =
        ⟨.rightOnly q, Nat.zero_add _, SSet.yonedaEquiv y⟩ := h₂
    obtain rfl : sh = .mixed p q := σ.shape_eq_mixed (congrArg CutFamily.Simplex.shape h₁')
      (congrArg CutFamily.Simplex.shape h₂')
    obtain ⟨e₁, e₂⟩ := d
    have h₁'' :=
      (CutFamily.Simplex.restrict_inl_mixed (D := joinFamily L Y) (e₁, e₂) hs).symm.trans h₁'
    have h₂'' :=
      (CutFamily.Simplex.restrict_inr_mixed (D := joinFamily L Y) (e₁, e₂) hs).symm.trans h₂'
    have he₁ : L.map (𝟙 ⦋p⦌).op e₁ = SSet.yonedaEquiv x :=
      eq_of_heq (CutFamily.Simplex.mk.inj h₁'').2
    have he₂ : Y.map (𝟙 ⦋q⦌).op e₂ = SSet.yonedaEquiv y :=
      eq_of_heq (CutFamily.Simplex.mk.inj h₂'').2
    rw [op_id, Functor.map_id_apply] at he₁ he₂
    subst he₁ he₂
    rfl

variable (L Y) in
/-- The comparison from the Book join `L ⋆ Y` to the concrete join. -/
def concreteJoinComparison : simplicialJoin L Y ⟶ concreteJoin L Y :=
  Classical.choose uniqueMixedSimplices_concreteJoin.existsUnique.exists

theorem simplicialJoinInl_concreteJoinComparison :
    simplicialJoinInl L Y ≫ concreteJoinComparison L Y = concreteJoinInl :=
  (Classical.choose_spec uniqueMixedSimplices_concreteJoin.existsUnique.exists).1

theorem simplicialJoinInr_concreteJoinComparison :
    simplicialJoinInr L Y ≫ concreteJoinComparison L Y = concreteJoinInr :=
  (Classical.choose_spec uniqueMixedSimplices_concreteJoin.existsUnique.exists).2

variable (L Y) in
/-- The concrete join is the join of HTT Definition 1.2.8.1. -/
instance isIso_concreteJoinComparison : IsIso (concreteJoinComparison L Y) := by
  refine uniqueMixedSimplices_concreteJoin.isIso (joinFamily L Y).projection
    (NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦
      CutFamily.projection_app_leftOnly (D := joinFamily L Y) x))
    (NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun y ↦
      CutFamily.projection_app_rightOnly (D := joinFamily L Y) y)) (fun n w hw ↦ ?_)
    (fun n w hw ↦ ?_) _ simplicialJoinInl_concreteJoinComparison
    simplicialJoinInr_concreteJoinComparison
  · obtain ⟨x, hx⟩ := CutFamily.exists_leftOnly_of_comp_projection w hw
    refine ⟨SSet.yonedaEquiv.symm (x : L _⦋n⦌), SSet.yonedaEquiv.injective ?_⟩
    rw [SSet.yonedaEquiv_comp, hx]
    exact (congrArg (fun z ↦ (concreteJoinInl (L := L) (Y := Y)).app (op ⦋n⦌) z)
      (Equiv.apply_symm_apply SSet.yonedaEquiv (x : L _⦋n⦌))).symm
  · obtain ⟨y, hy⟩ := CutFamily.exists_rightOnly_of_comp_projection w hw
    refine ⟨SSet.yonedaEquiv.symm (y : Y _⦋n⦌), SSet.yonedaEquiv.injective ?_⟩
    rw [SSet.yonedaEquiv_comp, hy]
    exact (congrArg (fun z ↦ (concreteJoinInr (L := L) (Y := Y)).app (op ⦋n⦌) z)
      (Equiv.apply_symm_apply SSet.yonedaEquiv (y : Y _⦋n⦌))).symm

variable (L Y) in
/-- The Book join `L ⋆ Y` is isomorphic to the concrete join. -/
def concreteJoinIso : simplicialJoin L Y ≅ concreteJoin L Y :=
  asIso (concreteJoinComparison L Y)

/-- The comparison is natural in the right factor. -/
theorem concreteJoinComparison_naturality {Y' : SSet.{u}} (g : Y ⟶ Y') :
    simplicialJoinBifunctor.map (𝟙 L ×ₘ g) ≫ concreteJoinComparison L Y' =
      concreteJoinComparison L Y ≫ concreteJoinMapRight g := by
  have hl : simplicialJoinInl L Y ≫ simplicialJoinBifunctor.map (𝟙 L ×ₘ g) ≫
      concreteJoinComparison L Y' = concreteJoinInl := by
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp,
      simplicialJoinInl_concreteJoinComparison]
  have hr : simplicialJoinInr L Y ≫ simplicialJoinBifunctor.map (𝟙 L ×ₘ g) ≫
      concreteJoinComparison L Y' = g ≫ concreteJoinInr := by
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc,
      simplicialJoinInr_concreteJoinComparison]
  have hl' : simplicialJoinInl L Y ≫ concreteJoinComparison L Y ≫ concreteJoinMapRight g =
      concreteJoinInl := by
    rw [← Category.assoc, simplicialJoinInl_concreteJoinComparison, concreteJoinInl_mapRight]
  have hr' : simplicialJoinInr L Y ≫ concreteJoinComparison L Y ≫ concreteJoinMapRight g =
      g ≫ concreteJoinInr := by
    rw [← Category.assoc, simplicialJoinInr_concreteJoinComparison, concreteJoinInr_mapRight]
  have hu : UniqueMixedSimplices (concreteJoinInl (L := L) (Y := Y'))
      (g ≫ concreteJoinInr) := fun _ _ x y ↦ by
    simpa only [Category.assoc] using uniqueMixedSimplices_concreteJoin x (y ≫ g)
  exact hu.existsUnique.unique ⟨hl, hr⟩ ⟨hl', hr'⟩

theorem concreteJoinInl_comp_inv :
    concreteJoinInl ≫ inv (concreteJoinComparison L Y) = simplicialJoinInl L Y := by
  rw [IsIso.comp_inv_eq, simplicialJoinInl_concreteJoinComparison]

theorem concreteJoinInr_comp_inv :
    concreteJoinInr ≫ inv (concreteJoinComparison L Y) = simplicialJoinInr L Y := by
  rw [IsIso.comp_inv_eq, simplicialJoinInr_concreteJoinComparison]

/-! ### Faces of the mixed simplices -/

/-- A map out of a concrete join sends the face of a mixed simplex spanned by its prefix to the
image of the simplex of `L`. -/
theorem app_mixed_restrict_inl {D : CutFamily.{u}} (G : concreteJoin L Y ⟶ D.toSSet) {p q : ℕ}
    (x : L _⦋p⦌) (y : Y _⦋q⦌) (h : (Shape.mixed p q).total = p + q + 1 + 1) :
    (G.app (op ⦋p + q + 1⦌) (⟨.mixed p q, h, (x, y)⟩ : (joinFamily L Y).Simplex _)).restrict
      (AugmentedSimplexCategory.inl' ⦋p⦌ ⦋q⦌).toOrderHom =
        G.app _ (concreteJoinInl.app (op ⦋p⦌) x) := by
  refine (NatTrans.naturality_apply G (AugmentedSimplexCategory.inl' ⦋p⦌ ⦋q⦌).op _).symm.trans
    (congrArg (G.app _) ?_)
  refine (CutFamily.Simplex.restrict_inl_mixed (D := joinFamily L Y) (x, y) h).trans ?_
  change (⟨.leftOnly p, rfl, L.map (𝟙 ⦋p⦌).op x⟩ : (joinFamily L Y).Simplex p) = _
  rw [op_id, Functor.map_id_apply]
  rfl

/-- A map out of a concrete join sends the face of a mixed simplex spanned by its suffix to the
image of the simplex of `Y`. -/
theorem app_mixed_restrict_inr {D : CutFamily.{u}} (G : concreteJoin L Y ⟶ D.toSSet) {p q : ℕ}
    (x : L _⦋p⦌) (y : Y _⦋q⦌) (h : (Shape.mixed p q).total = p + q + 1 + 1) :
    (G.app (op ⦋p + q + 1⦌) (⟨.mixed p q, h, (x, y)⟩ : (joinFamily L Y).Simplex _)).restrict
      (AugmentedSimplexCategory.inr' ⦋p⦌ ⦋q⦌).toOrderHom =
        G.app _ (concreteJoinInr.app (op ⦋q⦌) y) := by
  refine (NatTrans.naturality_apply G (AugmentedSimplexCategory.inr' ⦋p⦌ ⦋q⦌).op _).symm.trans
    (congrArg (G.app _) ?_)
  refine (CutFamily.Simplex.restrict_inr_mixed (D := joinFamily L Y) (x, y) h).trans ?_
  change (⟨.rightOnly q, _, Y.map (𝟙 ⦋q⦌).op y⟩ : (joinFamily L Y).Simplex q) = _
  rw [op_id, Functor.map_id_apply]
  rfl

/-! ### Simplices over a simplicial subset of the right factor -/

/-- A simplex of the concrete join `L ⋆ Y` lies over `Y' ⊆ Y` when its part in `Y`, if any, is a
simplex of `Y'`. -/
def RightIn (Y' : Y.Subcomplex) (s : Shape) (x : JoinData L Y s) : Prop :=
  match s, x with
  | .leftOnly _, _ => True
  | .rightOnly l, y => y ∈ Y'.obj (op ⦋l⦌)
  | .mixed _ l, x => x.2 ∈ Y'.obj (op ⦋l⦌)

theorem exists_concreteJoinMapRight_eq {Y' : Y.Subcomplex} {m : ℕ}
    (x : (concreteJoin L Y) _⦋m⦌) (hx : RightIn Y' x.shape x.data) :
    ∃ x₁, (concreteJoinMapRight Y'.ι).app _ x₁ = x := by
  obtain ⟨s, hs, d⟩ := x
  cases s with
  | leftOnly _ => exact ⟨⟨_, hs, (d : L _⦋_⦌)⟩, rfl⟩
  | rightOnly _ => exact ⟨⟨_, hs, (⟨d, hx⟩ : Y'.toSSet _⦋_⦌)⟩, rfl⟩
  | mixed _ _ => exact ⟨⟨_, hs, ((d.1, ⟨d.2, hx⟩) : JoinData L Y'.toSSet (.mixed _ _))⟩, rfl⟩

instance mono_concreteJoinMapRight {Y' : SSet.{u}} (g : Y ⟶ Y') [Mono g] :
    Mono (concreteJoinMapRight (L := L) g) := by
  refine (NatTrans.mono_iff_mono_app _).2 fun m ↦ (CategoryTheory.mono_iff_injective _).2 ?_
  have hg : ∀ k, Function.Injective (g.app (op ⦋k⦌)) := fun k ↦
    (CategoryTheory.mono_iff_injective (g.app (op ⦋k⦌))).1 inferInstance
  rintro ⟨s, hs, d⟩ ⟨s', hs', d'⟩ h
  obtain ⟨rfl, hd⟩ := CutFamily.Simplex.mk.inj h
  have hd := eq_of_heq hd
  refine congrArg (CutFamily.Simplex.mk (D := joinFamily L Y) s hs) ?_
  cases s with
  | leftOnly _ => exact hd
  | rightOnly l => exact hg l (show g.app _ (d : Y _⦋l⦌) = g.app _ d' from hd)
  | mixed k l =>
    have hd' : ((d : L _⦋k⦌ × Y _⦋l⦌).1, g.app _ d.2) = (d'.1, g.app _ d'.2) := hd
    have h₁ := congrArg Prod.fst hd'
    have h₂ := congrArg Prod.snd hd'
    exact Prod.ext h₁ (hg l h₂)

end

end HigherToposTheory.DiagramDecomposition
