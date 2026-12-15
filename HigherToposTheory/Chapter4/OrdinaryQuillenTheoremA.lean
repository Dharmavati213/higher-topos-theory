module

public import HigherToposTheory.Chapter1.NerveJoin
public import HigherToposTheory.Chapter4.Idempotents
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic

/-!
# Quillen's Theorem A for ordinary categories

HTT Corollary 4.1.3.3 (April 9, 2017, printed p. 238,
[PDF p. 256](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=256)).

Throughout, `F : C ⥤ D` is a functor of ordinary categories and `d` is an object of `D`.
HTT's fiber product category `C ×_D D_{d/}` is taken to be the comma category
`StructuredArrow d F`, whose objects pair an object `c` of `C` with an arrow `d ⟶ F c`.

Its nerve is isomorphic to the simplicial fiber product `N(C) ×_{N(D)} N(D)_{d/}` of
`N(F)` and the Book undercategory projection at the vertex `d`. An `n`-simplex of
`N(D)_{d/}` is a chain `d ⟶ d₀ ⟶ ⋯ ⟶ dₙ` of `D` starting at `d`, and the projection
forgets `d`. So an `n`-simplex of the fiber product is a chain `c₀ ⟶ ⋯ ⟶ cₙ` of `C`
with an arrow `d ⟶ F c₀`, which is an `n`-simplex of the nerve of the comma category.

The comparison map is assembled from functors. On the join `[0] ⋆ (C ×_D D_{d/})` the
functor to `D` sends the cone point to `d`, an object `(c, d ⟶ F c)` to `F c`, and the
edge into `(c, d ⟶ F c)` to the arrow `d ⟶ F c`. Composing its nerve with the
identification of the nerve of a join with the simplicial join (HTT §1.2.8) gives a map
`Δ⁰ ⋆ N(C ×_D D_{d/}) ⟶ N(D)` that sends the point to `d`. By Remark 1.2.9.5 it
classifies the map from the nerve of the comma category to `N(D)_{d/}`. The comparison
is bijective on maps from every standard simplex, so it is an isomorphism.

With this comparison, Theorem 4.1.3.1 says that `N(F)` is cofinal exactly when every
comma category has a weakly contractible nerve. Corollary 4.1.3.3 then follows from
Proposition 4.1.1.3(3), as in the source.

Under HTT's universe convention (§1.2.15), every category is small relative to a large
enough universe. Here `C` and `D` have objects and morphisms in a common `Type u`, for
every `u`, so their nerves and the comma categories lie in that same universe.
-/

public section

open CategoryTheory Limits Opposite
open scoped Simplicial CategoryTheory.Prod CategoryTheory.Join

universe u v

namespace HigherToposTheory

noncomputable section

namespace NerveStructuredArrow

variable {C D : Type u} [Category.{u} C] [Category.{u} D] (F : C ⥤ D) (d : D)

/-- The category `[0]`, the cone point of the join. -/
private abbrev Pt : Type u := Discrete PUnit.{u + 1}

private abbrev pt : Pt.{u} := ⟨PUnit.unit⟩

/-- The functor `[0] ⋆ (C ×_D D_{d/}) ⥤ D`. The cone point goes to `d`, an object
`(c, d ⟶ F c)` to `F c`, and the edge into it to the arrow `d ⟶ F c`. -/
private def coneFunctor : Join Pt.{u} (StructuredArrow d F) ⥤ D :=
  Join.mkFunctor ((Functor.const _).obj d) (StructuredArrow.proj d F ⋙ F)
    { app := fun p ↦ p.2.hom
      naturality := by
        rintro ⟨_, X⟩ ⟨_, Y⟩ ⟨_, g⟩
        change 𝟙 d ≫ Y.hom = X.hom ≫ F.map g.right
        rw [Category.id_comp, StructuredArrow.w] }

private theorem nerveJoinIso_inl (A B : Type u) [Category.{u} A] [Category.{u} B] :
    simplicialJoinInl _ _ ≫ (nerveJoinIso A B).inv = nerveMap (Join.inclLeft A B) :=
  LeanFormalizations.Quasicategories.nerveJoinIso_inl A B

private theorem nerveJoinIso_inr (A B : Type u) [Category.{u} A] [Category.{u} B] :
    simplicialJoinInr _ _ ≫ (nerveJoinIso A B).inv = nerveMap (Join.inclRight A B) :=
  LeanFormalizations.Quasicategories.nerveJoinIso_inr A B

/-- The map `Δ⁰ ⋆ N(C ×_D D_{d/}) ⟶ N(D)`, the nerve of `coneFunctor` on the join. -/
private def joinMap : simplicialJoin (Δ[0] : SSet.{u}) (nerve (StructuredArrow d F)) ⟶ nerve D :=
  simplicialJoinBifunctor.map (SSet.const (nerveVertex pt) ×ₘ 𝟙 _) ≫
    (nerveJoinIso Pt.{u} (StructuredArrow d F)).inv ≫ nerveMap (coneFunctor F d)

private theorem inl_joinMap :
    simplicialJoinInl _ _ ≫ joinMap F d = SSet.const (nerveVertex d) := by
  rw [joinMap, ← Category.assoc, simplicialJoinInl_naturality, Category.assoc,
    ← Category.assoc (simplicialJoinInl _ _), nerveJoinIso_inl,
    show nerveMap (Join.inclLeft _ _) ≫ nerveMap (coneFunctor F d) =
      nerveMap (Join.inclLeft _ _ ⋙ coneFunctor F d) from rfl, SSet.const_comp]
  rfl

private theorem inr_joinMap :
    simplicialJoinInr _ _ ≫ joinMap F d = nerveMap (StructuredArrow.proj d F) ≫ nerveMap F := by
  rw [joinMap, ← Category.assoc, simplicialJoinInr_naturality, Category.assoc,
    ← Category.assoc (simplicialJoinInr _ _), nerveJoinIso_inr, Category.id_comp]
  rfl

/-- The map `N(C ×_D D_{d/}) ⟶ N(D)_{d/}` classified by `joinMap`. -/
private def toUndercategory : nerve (StructuredArrow d F) ⟶
    simplicialUndercategory (SSet.const (nerveVertex d) : Δ[0] ⟶ nerve D) :=
  (simplicialUndercategoryHomEquiv _ _).symm ⟨joinMap F d, inl_joinMap F d⟩

private theorem toUndercategory_projection :
    toUndercategory F d ≫ simplicialUndercategoryProjection _ =
      nerveMap (StructuredArrow.proj d F) ≫ nerveMap F := by
  rw [simplicialUndercategoryProjection_homEquiv, toUndercategory, Equiv.apply_symm_apply]
  exact inr_joinMap F d

/-- The chain of `[0] ⋆ (C ×_D D_{d/})` that starts at the cone point and continues
with a chain `s` of `C ×_D D_{d/}`. -/
private def coneChain {n : ℕ} (s : ComposableArrows (StructuredArrow d F) n) :
    ComposableArrows (Join Pt.{u} (StructuredArrow d F)) (n + 1) :=
  ComposableArrows.precomp (s ⋙ Join.inclRight _ _) (Join.edge pt (s.obj 0))

/-- On a simplex `x`, the join `Δ⁰ ⋆ Δⁿ ⟶ Δ⁰ ⋆ N(C ×_D D_{d/})` followed by the nerve
comparison is the chain that starts at the cone point and continues with `x`. The
arrow out of the cone point is unique, so the chain is determined by its restrictions
to the two factors. -/
private theorem joinPointChainEquiv_cone {n : ℕ}
    (x : (Δ[n] : SSet.{u}) ⟶ nerve (StructuredArrow d F)) :
    joinPointChainEquiv n (simplicialJoinBifunctor.map (SSet.const (nerveVertex pt) ×ₘ x) ≫
        (nerveJoinIso Pt.{u} (StructuredArrow d F)).inv) = coneChain F d (SSet.yonedaEquiv x) := by
  set f := simplicialJoinBifunctor.map (SSet.const (nerveVertex pt) ×ₘ x) ≫
    (nerveJoinIso Pt.{u} (StructuredArrow d F)).inv
  have h₀ : (joinPointChainEquiv n f).obj 0 = Join.left pt := by
    rw [← joinPointChainEquiv_point, ← Category.assoc, simplicialJoinInl_naturality,
      Category.assoc, nerveJoinIso_inl, SSet.const_comp]
    rfl
  have hδ : (joinPointChainEquiv n f).δ₀ = SSet.yonedaEquiv x ⋙ Join.inclRight _ _ := by
    rw [← joinPointChainEquiv_base, ← Category.assoc, simplicialJoinInr_naturality,
      Category.assoc, nerveJoinIso_inr, SSet.yonedaEquiv_comp]
    rfl
  refine ComposableArrows.ext_succ h₀ hδ ?_
  have h₁ : (joinPointChainEquiv n f).obj' 1 = Join.right ((SSet.yonedaEquiv x).obj 0) :=
    Functor.congr_obj hδ 0
  have hsub : ∀ {a b : Join Pt.{u} (StructuredArrow d F)} (_ : a = Join.left pt)
      (_ : b = Join.right ((SSet.yonedaEquiv x).obj 0)), Subsingleton (a ⟶ b) := by
    rintro _ _ rfl rfl
    infer_instance
  exact (hsub h₀ h₁).elim _ _

/-- The chain in `D` of the image of a simplex in `N(D)_{d/}`. -/
private theorem nerveUndercategoryHomEquiv_toUndercategory {n : ℕ}
    (x : (Δ[n] : SSet.{u}) ⟶ nerve (StructuredArrow d F)) :
    (nerveUndercategoryHomEquiv d n (x ≫ toUndercategory F d)).val =
      coneChain F d (SSet.yonedaEquiv x) ⋙ coneFunctor F d := by
  change joinPointChainEquiv n
    (simplicialUndercategoryHomEquiv _ _ (x ≫ toUndercategory F d)).val = _
  rw [simplicialUndercategoryHomEquiv_naturality, toUndercategory, Equiv.apply_symm_apply]
  change joinPointChainEquiv n (simplicialJoinBifunctor.map (𝟙 _ ×ₘ x) ≫
    simplicialJoinBifunctor.map (SSet.const (nerveVertex pt) ×ₘ 𝟙 _) ≫
      (nerveJoinIso Pt.{u} (StructuredArrow d F)).inv ≫ nerveMap (coneFunctor F d)) = _
  rw [← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp, Category.comp_id,
    ← Category.assoc, joinPointChainEquiv_comp, joinPointChainEquiv_cone]

/-- The chain of `C ×_D D_{d/}` with underlying chain `a` in `C` and first structure
arrow `f`. -/
private def rebuild {n : ℕ} (a : ComposableArrows C n) (f : d ⟶ F.obj (a.obj 0)) :
    ComposableArrows (StructuredArrow d F) n :=
  a.toStructuredArrow d F (fun j ↦ f ≫ F.map (a.map (homOfLE (Fin.zero_le j))))
    (fun g ↦ by rw [Category.assoc, ← F.map_comp, ← a.map_comp]; rfl)

/-- A chain of `C ×_D D_{d/}` is determined by its chain in `C` and its first structure
arrow. -/
private theorem rebuild_self {n : ℕ} (s : ComposableArrows (StructuredArrow d F) n) :
    rebuild F d (s ⋙ StructuredArrow.proj d F) (s.obj 0).hom = s := by
  refine CategoryTheory.Functor.ext (fun j ↦ StructuredArrow.obj_ext _ _ rfl ?_) ?_
  · change ((s.obj 0).hom ≫ F.map (s.map (homOfLE (Fin.zero_le j))).right) ≫ F.map (𝟙 _) = _
    rw [F.map_id, Category.comp_id, StructuredArrow.w]
  · intro j k g
    ext
    rw [StructuredArrow.comp_right, StructuredArrow.comp_right, StructuredArrow.eqToHom_right,
      StructuredArrow.eqToHom_right]
    change (s.map g).right = 𝟙 (s.obj j).right ≫ (s.map g).right ≫ 𝟙 (s.obj k).right
    simp

private theorem coneChain_rebuild {n : ℕ} (a : ComposableArrows C n) (f : d ⟶ F.obj (a.obj 0)) :
    coneChain F d (rebuild F d a f) ⋙ coneFunctor F d = ComposableArrows.precomp (a ⋙ F) f := by
  refine ComposableArrows.ext_succ rfl rfl ?_
  change f ≫ F.map (a.map (homOfLE _)) = 𝟙 _ ≫ f ≫ 𝟙 _
  rw [show (homOfLE (Fin.zero_le 0) : (0 : Fin (n + 1)) ⟶ 0) = 𝟙 _ from rfl]
  simp

private theorem rebuild_eq_rebuild {n : ℕ} {a b : ComposableArrows C n} (hab : a = b)
    {f : d ⟶ F.obj (a.obj 0)} {g : d ⟶ F.obj (b.obj 0)}
    (h : ComposableArrows.precomp (a ⋙ F) f = ComposableArrows.precomp (b ⋙ F) g) :
    rebuild F d a f = rebuild F d b g := by
  subst hab
  have hfg := Functor.hcongr_hom h
    (homOfLE (show (⟨0, by omega⟩ : Fin (n + 2)) ≤ ⟨1, by omega⟩ by simp))
  obtain rfl : f = g := eq_of_heq hfg
  rfl

private theorem eq_of_coneChain_eq {n : ℕ} {s t : ComposableArrows (StructuredArrow d F) n}
    (hp : s ⋙ StructuredArrow.proj d F = t ⋙ StructuredArrow.proj d F)
    (hc : coneChain F d s ⋙ coneFunctor F d = coneChain F d t ⋙ coneFunctor F d) : s = t := by
  rw [← rebuild_self F d s, ← rebuild_self F d t]
  refine rebuild_eq_rebuild F d hp ?_
  rw [← coneChain_rebuild, ← coneChain_rebuild, rebuild_self, rebuild_self]
  exact hc

private theorem yonedaEquiv_comp_nerveMap {A B : Type u} [Category.{u} A] [Category.{u} B]
    (G : A ⥤ B) {n : ℕ} (x : (Δ[n] : SSet.{u}) ⟶ nerve A) :
    SSet.yonedaEquiv (x ≫ nerveMap G) = SSet.yonedaEquiv x ⋙ G := by
  rw [SSet.yonedaEquiv_comp]
  rfl

end NerveStructuredArrow

open NerveStructuredArrow

variable {C D : Type u} [Category.{u} C] [Category.{u} D] (F : C ⥤ D) (d : D)

/-- The comparison `N(C ×_D D_{d/}) ⟶ N(C) ×_{N(D)} N(D)_{d/}` for a functor
`F : C ⥤ D` of ordinary categories. The fiber product category `C ×_D D_{d/}` is the
comma category `StructuredArrow d F`, and `N(D)_{d/}` is the Book undercategory of the
vertex `d`. The first component is the nerve of the projection to `C`. -/
def nerveStructuredArrowToPullback : nerve (StructuredArrow d F) ⟶ pullback (nerveMap F)
    (simplicialUndercategoryProjection (SSet.const (nerveVertex d) : Δ[0] ⟶ nerve D)) :=
  pullback.lift (nerveMap (StructuredArrow.proj d F)) (toUndercategory F d)
    (toUndercategory_projection F d).symm

@[reassoc (attr := simp)]
theorem nerveStructuredArrowToPullback_fst :
    nerveStructuredArrowToPullback F d ≫ pullback.fst _ _ =
      nerveMap (StructuredArrow.proj d F) :=
  pullback.lift_fst _ _ _

/-- The second component sends a chain `c₀ ⟶ ⋯ ⟶ cₙ` of `C` with an arrow `d ⟶ F c₀`
to the chain `d ⟶ F c₀ ⟶ ⋯ ⟶ F cₙ` of `D`, which starts at `d`. -/
theorem nerveUndercategoryHomEquiv_nerveStructuredArrowToPullback_snd {n : ℕ}
    (s : ComposableArrows (StructuredArrow d F) n) :
    (nerveUndercategoryHomEquiv d n
        (SSet.yonedaEquiv.symm s ≫ nerveStructuredArrowToPullback F d ≫ pullback.snd _ _)).val =
      ComposableArrows.precomp (s ⋙ StructuredArrow.proj d F ⋙ F) (s.obj 0).hom := by
  rw [nerveStructuredArrowToPullback, pullback.lift_snd, nerveUndercategoryHomEquiv_toUndercategory]
  have h := coneChain_rebuild F d (s ⋙ StructuredArrow.proj d F) (s.obj 0).hom
  rw [rebuild_self] at h
  exact h

/-- The nerve of the fiber product category `C ×_D D_{d/}` is the simplicial fiber
product `N(C) ×_{N(D)} N(D)_{d/}`. -/
instance isIso_nerveStructuredArrowToPullback : IsIso (nerveStructuredArrowToPullback F d) := by
  apply isIso_of_bijective_comp
  intro n
  constructor
  · intro x y hxy
    have h1 : x ≫ nerveMap (StructuredArrow.proj d F) =
        y ≫ nerveMap (StructuredArrow.proj d F) := by
      simpa using congrArg (· ≫ pullback.fst _ _) hxy
    have h2 : x ≫ toUndercategory F d = y ≫ toUndercategory F d := by
      simpa [nerveStructuredArrowToPullback] using congrArg (· ≫ pullback.snd _ _) hxy
    have hp : SSet.yonedaEquiv x ⋙ StructuredArrow.proj d F =
        SSet.yonedaEquiv y ⋙ StructuredArrow.proj d F := by
      rw [← yonedaEquiv_comp_nerveMap, ← yonedaEquiv_comp_nerveMap, h1]
    have hc : coneChain F d (SSet.yonedaEquiv x) ⋙ coneFunctor F d =
        coneChain F d (SSet.yonedaEquiv y) ⋙ coneFunctor F d := by
      rw [← nerveUndercategoryHomEquiv_toUndercategory,
        ← nerveUndercategoryHomEquiv_toUndercategory, h2]
    exact SSet.yonedaEquiv.injective (eq_of_coneChain_eq F d hp hc)
  · intro z
    have hδ : (nerveUndercategoryHomEquiv d n (z ≫ pullback.snd _ _)).val.δ₀ =
        SSet.yonedaEquiv (z ≫ pullback.fst _ _) ⋙ F := by
      rw [← nerveUndercategoryHomEquiv_projection, Category.assoc, ← pullback.condition,
        ← Category.assoc, yonedaEquiv_comp_nerveMap]
    generalize hB : nerveUndercategoryHomEquiv d n (z ≫ pullback.snd _ _) = B at hδ
    generalize ha : (SSet.yonedaEquiv (z ≫ pullback.fst _ _) : ComposableArrows C n) = a at hδ
    obtain ⟨B, hB₀⟩ := B
    obtain ⟨B', d', f, rfl⟩ := ComposableArrows.precomp_surjective B
    change d' = d at hB₀
    subst hB₀
    change B' = a ⋙ F at hδ
    subst hδ
    refine ⟨SSet.yonedaEquiv.symm (rebuild F d' a f), ?_⟩
    apply pullback.hom_ext
    · rw [Category.assoc, nerveStructuredArrowToPullback_fst]
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_comp_nerveMap, ha]
      rfl
    · rw [Category.assoc, nerveStructuredArrowToPullback, pullback.lift_snd]
      apply (nerveUndercategoryHomEquiv d' n).injective
      rw [hB]
      apply Subtype.ext
      rw [nerveUndercategoryHomEquiv_toUndercategory]
      exact coneChain_rebuild F d' a f

/-- The nerve of the fiber product category `C ×_D D_{d/}` is isomorphic to the
simplicial fiber product `N(C) ×_{N(D)} N(D)_{d/}`. -/
abbrev nerveStructuredArrowIso : nerve (StructuredArrow d F) ≅ pullback (nerveMap F)
    (simplicialUndercategoryProjection (SSet.const (nerveVertex d) : Δ[0] ⟶ nerve D)) :=
  asIso (nerveStructuredArrowToPullback F d)

/-- The nerve of a category with an initial object is weakly contractible. -/
theorem isWeaklyContractible_nerve_of_isInitial {A : Type v} [Category.{u} A] {c : A}
    (hc : IsInitial c) : IsWeaklyContractible (nerve A) := by
  have := isIso_simplicialUndercategoryProjection_nerve_of_isInitial hc
  exact (isWeaklyContractible_iff_of_iso (asIso (simplicialUndercategoryProjection _))).1
    (isWeaklyContractible_simplicialUndercategory_vertex (nerveVertex c))

/-- HTT Theorem 4.1.3.1 for the nerve of a functor `F : C ⥤ D` of ordinary categories:
`N(F)` is cofinal exactly when each comma category `StructuredArrow d F`, which stands
for `C ×_D D_{d/}`, has a weakly contractible nerve. -/
theorem isCofinal_nerveMap_iff :
    IsCofinal (nerveMap F) ↔ ∀ d : D, IsWeaklyContractible (nerve (StructuredArrow d F)) := by
  rw [isCofinal_iff_isWeaklyContractible_pullback]
  refine ⟨fun h d ↦ (isWeaklyContractible_iff_of_iso (nerveStructuredArrowIso F d)).2 (h _),
    fun h d ↦ ?_⟩
  obtain ⟨d, rfl⟩ := nerveVertex_surjective d
  exact (isWeaklyContractible_iff_of_iso (nerveStructuredArrowIso F d)).1 (h d)

/-- HTT Corollary 4.1.3.3 (Quillen's Theorem A). For a functor `F : C ⥤ D` of ordinary
categories, the nerve `N(F) : N(C) ⟶ N(D)` is a weak homotopy equivalence, that is, it lies
in `simplicialGeometricWeakEquivalences`, as soon as every comma category
`StructuredArrow d F`, which stands for `C ×_D D_{d/}`, has a weakly contractible nerve. -/
theorem simplicialGeometricWeakEquivalences_nerveMap_of_isWeaklyContractible_nerve_structuredArrow
    (h : ∀ d : D, IsWeaklyContractible (nerve (StructuredArrow d F))) :
    simplicialGeometricWeakEquivalences (nerveMap F) :=
  simplicialGeometricWeakEquivalences_nerveMap_of_isWeaklyContractible F fun d ↦ by
    obtain ⟨d, rfl⟩ := nerveVertex_surjective d
    exact (isWeaklyContractible_iff_of_iso (nerveStructuredArrowIso F d)).1 (h d)

end

end HigherToposTheory
