module

public import HigherToposTheory.Chapter1.SingularKanComplex
public import Mathlib.Topology.Category.TopCat.Opens

/-!
# The relative singular presheaf

[HTT §7.1.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=710),
April 2017, p. 692. A simplex of the relative singular set over an open
`U ⊆ X` is a continuous map `U × |Δⁿ| → Y` whose composite with `Y → X`
is the projection to `U` followed by inclusion in `X`.
-/

public section

open CategoryTheory Convexity Opposite TopologicalSpace

open scoped Simplicial

universe u

namespace HigherToposTheory

variable {X : TopCat.{u}}

/-- The singular simplices over an open set. The equality is the actual
commutativity condition for a morphism in `TopCat / X`. -/
abbrev RelativeSingularSimplex (p : Over X) (U : Opens X) (n : SimplexCategory) : Type u :=
  { f : C(U × StdSimplex ℝ (Fin (n.len + 1)), p.left) //
    ∀ z, p.hom (f z) = (z.1 : X) }

/-- The product of an open set and a topological simplex as an object over the base. -/
noncomputable def relativeSingularDomain (U : Opens X) (n : SimplexCategory) : Over X :=
  Over.mk (TopCat.ofHom ((Opens.inclusion' U).hom.comp
    (ContinuousMap.fst : C(U × StdSimplex ℝ (Fin (n.len + 1)), U))))

/-- The degreewise description identifies the simplices with the actual slice
morphisms used by the relative singular construction. -/
noncomputable def relativeSingularSimplexEquiv (p : Over X) (U : Opens X) (n : SimplexCategory) :
    RelativeSingularSimplex p U n ≃ (relativeSingularDomain U n ⟶ p) where
  toFun s := Over.homMk (TopCat.ofHom s.val) (by
    ext z
    exact s.property z)
  invFun f := ⟨f.left.hom, fun z ↦ ConcreteCategory.congr_hom (Over.w f) z⟩
  left_inv _ := rfl
  right_inv f := Over.OverMorphism.ext rfl

/-- The relative singular simplicial set over `U`. -/
@[expose, implicit_reducible]
noncomputable def relativeSingularSet (p : Over X) (U : Opens X) : SSet.{u} where
  obj n := RelativeSingularSimplex p U n.unop
  map f := ↾fun s ↦ ⟨s.val.comp ((ContinuousMap.id _).prodMap
    ⟨_, StdSimplex.continuous_map ℝ f.unop⟩), fun z ↦ s.property (z.1, z.2.map f.unop)⟩
  map_id n := by
    apply ConcreteCategory.hom_ext
    intro s
    apply Subtype.ext
    ext z
    change s.val (z.1, z.2.map id) = s.val z
    rw [StdSimplex.map_id]
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro s
    apply Subtype.ext
    ext z
    change s.val (z.1, z.2.map (g.unop ≫ f.unop)) =
      s.val (z.1, (z.2.map g.unop).map f.unop)
    rw [StdSimplex.map_map]
    rfl

/-- Simplex operators precompose the continuous map in its simplex coordinate. -/
theorem relativeSingularSet_map_apply (p : Over X) (U : Opens X)
    {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n) (s : RelativeSingularSimplex p U m.unop)
    (z : U × StdSimplex ℝ (Fin (n.unop.len + 1))) :
    ((relativeSingularSet p U).map f s).val z = s.val (z.1, z.2.map f.unop) :=
  rfl

/-- Restriction along the inclusion of one open set into another. -/
@[expose]
noncomputable def relativeSingularRestrict (p : Over X) {U V : Opens X} (f : U ⟶ V) :
    relativeSingularSet p V ⟶ relativeSingularSet p U where
  app n := ↾fun s ↦ ⟨s.val.comp (((Opens.toTopCat X).map f).hom.prodMap (ContinuousMap.id _)),
    fun z ↦ s.property (((Opens.toTopCat X).map f) z.1, z.2)⟩
  naturality m n g := by
    apply ConcreteCategory.hom_ext
    intro s
    apply Subtype.ext
    ext z
    rfl

/-- An open restriction precomposes in the open-set coordinate. -/
theorem relativeSingularRestrict_app (p : Over X) {U V : Opens X} (f : U ⟶ V)
    (n : SimplexCategoryᵒᵖ) (s : RelativeSingularSimplex p V n.unop)
    (z : U × StdSimplex ℝ (Fin (n.unop.len + 1))) :
    ((relativeSingularRestrict p f).app n s).val z = s.val (⟨z.1, f.le z.1.2⟩, z.2) :=
  rfl

/-- The presheaf of relative singular simplicial sets. -/
@[expose]
noncomputable def relativeSingularPresheaf (p : Over X) : (Opens X)ᵒᵖ ⥤ SSet.{u} where
  obj U := relativeSingularSet p U.unop
  map f := relativeSingularRestrict p f.unop
  map_id U := by
    ext n s
    apply Subtype.ext
    ext z
    rfl
  map_comp f g := by
    ext n s
    apply Subtype.ext
    ext z
    rfl

/-- A map over the base acts by postcomposition on relative singular sets. -/
@[expose]
noncomputable def relativeSingularPostcomp {p q : Over X} (f : p ⟶ q) (U : Opens X) :
    relativeSingularSet p U ⟶ relativeSingularSet q U where
  app n := ↾fun s ↦ ⟨f.left.hom.comp s.val, fun z ↦
    (ConcreteCategory.congr_hom (Over.w f) (s.val z)).trans (s.property z)⟩
  naturality m n g := by
    apply ConcreteCategory.hom_ext
    intro s
    apply Subtype.ext
    ext z
    rfl

/-- Postcomposition by a map over `X` is natural in the open set. -/
@[expose]
noncomputable def relativeSingularPresheafFunctor (X : TopCat.{u}) :
    Over X ⥤ ((Opens X)ᵒᵖ ⥤ SSet.{u}) where
  obj p := relativeSingularPresheaf p
  map f :=
    { app U := relativeSingularPostcomp f U.unop
      naturality U V g := by
        ext n s
        apply Subtype.ext
        ext z
        rfl }
  map_id p := by
    ext U n s
    apply Subtype.ext
    ext z
    rfl
  map_comp f g := by
    ext U n s
    apply Subtype.ext
    ext z
    rfl

private noncomputable def relativeSingularEvaluate (p : Over X) (U : Opens X) (a : U) :
    relativeSingularSet p U ⟶ TopCat.toSSet.obj p.left where
  app n := ↾fun s ↦ (p.left.toSSetObjEquiv n).symm
    (s.val.comp ((ContinuousMap.const _ a).prodMk (ContinuousMap.id _)))
  naturality m n f := by
    apply ConcreteCategory.hom_ext
    intro s
    apply (p.left.toSSetObjEquiv n).injective
    change (p.left.toSSetObjEquiv n) ((p.left.toSSetObjEquiv n).symm _) =
      (p.left.toSSetObjEquiv n) ((TopCat.toSSet.obj p.left).map f
        ((p.left.toSSetObjEquiv m).symm _))
    rw [Equiv.apply_symm_apply]
    rfl

private theorem singularSimplexEquiv_evaluate (p : Over X) (U : Opens X)
    (a : U) {n : ℕ} (f : (Δ[n] : SSet.{u}) ⟶ relativeSingularSet p U)
    (t : StdSimplex ℝ (Fin (n + 1))) :
    singularSimplexEquiv p.left n (f ≫ relativeSingularEvaluate p U a) t =
      (SSet.yonedaEquiv f).val (a, t) := by
  unfold singularSimplexEquiv
  dsimp only [Equiv.trans_apply]
  rw [SSet.yonedaEquiv_comp]
  change ((p.left.toSSetObjEquiv (op ⦋n⦌))
    ((p.left.toSSetObjEquiv (op ⦋n⦌)).symm _)) t = _
  rw [Equiv.apply_symm_apply]
  rfl

/-- The relative singular set over any open is a Kan complex for every map
`p : Y → X`. The filler preserves the map to `X` at each parameter. -/
theorem relativeSingularSet_kanComplex (p : Over X) (U : Opens X) :
    SSet.KanComplex (relativeSingularSet p U) := by
  apply SSet.KanComplex.iff.2
  intro n i f hf
  let g (a : U) (j : Fin (n + 2)) (hj : j ≠ i) := f j hj ≫ relativeSingularEvaluate p U a
  have hg (a : U) : SSet.horn.IsCompatible (g a) := by
    obtain ⟨h, hh⟩ := hf.exists_desc
    simpa only [g, ← Category.assoc, hh] using
      SSet.horn.IsCompatible.of_hom (h ≫ relativeSingularEvaluate p U a)
  obtain ⟨G, hG, hvalues⟩ := exists_parametrized_singular_hornFiller p.left g hg (by
    intro j hj
    exact (SSet.yonedaEquiv (f j hj)).val.continuous.congr
      (fun z ↦ (singularSimplexEquiv_evaluate p U z.1 (f j hj) z.2).symm))
  let s : (relativeSingularSet p U) _⦋n + 1⦌ := ⟨G, fun z ↦ by
    obtain ⟨j, hj, t, ht⟩ := hvalues z.1 z.2
    change p.hom (G (z.1, z.2)) = _
    rw [ht, singularSimplexEquiv_evaluate]
    exact (SSet.yonedaEquiv (f j hj)).property (z.1, t)⟩
  refine ⟨SSet.yonedaEquiv.symm s, fun j hj ↦ SSet.yonedaEquiv.injective ?_⟩
  apply Subtype.ext
  ext z
  change (SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ j) ≫
    (SSet.yonedaEquiv.symm s : (Δ[n + 1] : SSet.{u}) ⟶ relativeSingularSet p U))).val z = _
  rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
  change G (z.1, z.2.map j.succAbove) = _
  rw [hG, singularSimplexEquiv_evaluate]

end HigherToposTheory
