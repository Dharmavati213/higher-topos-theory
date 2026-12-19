module

public import HigherToposTheory.Chapter4.LastVertexMap

/-!
# Cofinality of the first-vertex functor

[HTT Variant 4.2.3.15, step (2)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=273)
uses the functor from the opposite category of simplices of an ordinary nerve to
the original category. A restriction of a chain gives the arrow from its first
vertex to the first vertex of the restricted chain. Over an object `a`, the
structured-arrow category is equivalent to the opposite simplex category of
the nerve of `Under a`. The Book's ordinary Quillen Theorem A and
last-vertex comparison then give cofinality. Taking the ordinary category
to be the category of simplices of `K` gives the map in step (2).

The ordinary category and its hom types both lie in universe `u`, so that
its nerve, the category of simplices and the structured-arrow categories used
in the Book's ordinary Quillen Theorem A all have the same universe.
-/

public section

open CategoryTheory Opposite
open scoped Simplicial

universe u

namespace HigherToposTheory

open CategoryOfSimplices

noncomputable section

variable {A : Type u} [SmallCategory A]

private abbrev simplexChain (x : CategoryOfSimplices (nerve A)) :
    ComposableArrows A x.dim :=
  SSet.yonedaEquiv x.simplex

private abbrev simplexRestriction {x y : CategoryOfSimplices (nerve A)} (f : x ⟶ y) :
    Fin (x.dim + 1) ⥤ Fin (y.dim + 1) :=
  (SimplexCategory.toCat.map (SSet.stdSimplex.fullyFaithful.preimage f.hom.left)).toFunctor

private theorem simplexChain_restriction {x y : CategoryOfSimplices (nerve A)} (f : x ⟶ y) :
    simplexRestriction f ⋙ simplexChain y = simplexChain x := by
  change (nerve A).map (SSet.stdSimplex.fullyFaithful.preimage f.hom.left).op
    (simplexChain y) = simplexChain x
  rw [SSet.yonedaEquiv_naturality, SSet.stdSimplex.fullyFaithful.map_preimage, CategoryOfSimplices.w]

private def chainFirstArrow {m n : ℕ} (c : ComposableArrows A n)
    {b : ComposableArrows A m} (ρ : Fin (m + 1) ⥤ Fin (n + 1)) (h : ρ ⋙ c = b) :
    c.obj 0 ⟶ b.obj 0 :=
  c.map (homOfLE (Fin.zero_le (ρ.obj 0))) ≫ eqToHom (Functor.congr_obj h 0)

private theorem chainFirstArrow_comp {l m n : ℕ} (c : ComposableArrows A n)
    {b : ComposableArrows A m} {a : ComposableArrows A l}
    (ρ : Fin (m + 1) ⥤ Fin (n + 1)) (τ : Fin (l + 1) ⥤ Fin (m + 1))
    (h : ρ ⋙ c = b) (k : τ ⋙ b = a) :
    chainFirstArrow c ρ h ≫ chainFirstArrow b τ k =
      chainFirstArrow c (τ ⋙ ρ) (by rw [Functor.assoc, h, k]) := by
  subst b a
  simp only [chainFirstArrow, Functor.comp_obj, Functor.comp_map, eqToHom_refl,
    Category.comp_id, ← Functor.map_comp]
  congr 1

private theorem simplexRestriction_id (x : CategoryOfSimplices (nerve A)) :
    simplexRestriction (𝟙 x) = 𝟭 (Fin (x.dim + 1)) := by
  unfold simplexRestriction
  rw [CategoryOfSimplices.id_hom_left, Functor.FullyFaithful.preimage_id]
  rfl

private theorem simplexRestriction_comp {x y z : CategoryOfSimplices (nerve A)}
    (f : x ⟶ y) (g : y ⟶ z) :
    simplexRestriction (f ≫ g) = simplexRestriction f ⋙ simplexRestriction g := by
  unfold simplexRestriction
  rw [CategoryOfSimplices.comp_hom_left, Functor.FullyFaithful.preimage_comp, Functor.map_comp]
  rfl

private theorem chainFirstArrow_id {n : ℕ} (c : ComposableArrows A n)
    {ρ : Fin (n + 1) ⥤ Fin (n + 1)} (hr : ρ = 𝟭 _) (h : ρ ⋙ c = c) :
    chainFirstArrow c ρ h = 𝟙 _ := by
  subst ρ
  simp [chainFirstArrow]

/-- The functor in step (2) of HTT Variant 4.2.3.15. A morphism represented
by a restriction along `ρ` gives the arrow from vertex `0` to vertex `ρ 0`. -/
def simplexCategoryFirstVertex (A : Type u) [SmallCategory A] :
    (CategoryOfSimplices (nerve A))ᵒᵖ ⥤ A where
  obj x := (simplexChain x.unop).obj 0
  map {x y} f := chainFirstArrow (simplexChain x.unop)
    (simplexRestriction f.unop) (simplexChain_restriction f.unop)
  map_id x := by
    change chainFirstArrow (simplexChain x.unop) (simplexRestriction (𝟙 _)) _ = 𝟙 _
    exact chainFirstArrow_id _ (simplexRestriction_id x.unop) _
  map_comp {x y z} f g := by
    change chainFirstArrow (simplexChain x.unop) (simplexRestriction (g.unop ≫ f.unop)) _ = _
    simp only [simplexRestriction_comp]
    symm
    apply chainFirstArrow_comp

/-- On objects the first-vertex functor evaluates the chain at zero. -/
theorem simplexCategoryFirstVertex_obj (x : CategoryOfSimplices (nerve A)) :
    (simplexCategoryFirstVertex A).obj (op x) =
      (SSet.yonedaEquiv x.simplex : ComposableArrows A x.dim).obj 0 := by
  unfold simplexCategoryFirstVertex
  rfl

/-- A restriction's first-vertex arrow is the corresponding arrow of the
original chain, after identifying the endpoints. -/
theorem simplexCategoryFirstVertex_map_homMk {x y : CategoryOfSimplices (nerve A)}
    (α : ⦋x.dim⦌ ⟶ ⦋y.dim⦌) (w : SSet.stdSimplex.map α ≫ y.simplex = x.simplex) :
    (simplexCategoryFirstVertex A).map (CategoryOfSimplices.homMk (SSet.stdSimplex.map α) w).op ≍
      (SSet.yonedaEquiv y.simplex : ComposableArrows A y.dim).map
        (homOfLE (Fin.zero_le (α.toOrderHom 0))) := by
  unfold simplexCategoryFirstVertex
  dsimp only
  unfold chainFirstArrow simplexRestriction
  simp only [Quiver.Hom.unop_op, CategoryOfSimplices.homMk_hom_left]
  exact comp_eqToHom_heq _ _

private abbrev underSimplexProjection (a : A) :=
  CategoryOfSimplices.map (nerveMap (Under.forget a))

private theorem underChainFirstArrow {a : A} {m n : ℕ} (c : ComposableArrows (Under a) n)
    {b : ComposableArrows (Under a) m} (ρ : Fin (m + 1) ⥤ Fin (n + 1)) (h : ρ ⋙ c = b) :
    (c.obj 0).hom ≫ chainFirstArrow (c ⋙ Under.forget a) ρ
      (congrArg (· ⋙ Under.forget a) h) = (b.obj 0).hom := by
  subst b
  simp [chainFirstArrow]

/-- Forgetting the structure maps of a chain in `Under a` retains an
arrow from `a` to the first vertex. -/
def firstVertexUnderComparison (a : A) :
    (CategoryOfSimplices (nerve (Under a)))ᵒᵖ ⥤
      StructuredArrow a (simplexCategoryFirstVertex A) where
  obj x := StructuredArrow.mk ((simplexChain x.unop).obj 0).hom
    (Y := op ((underSimplexProjection a).obj x.unop))
  map {x _y} f :=
    StructuredArrow.homMk ((underSimplexProjection a).op.map f)
      (underChainFirstArrow (simplexChain x.unop) (simplexRestriction f.unop)
        (simplexChain_restriction f.unop))
  map_id x := StructuredArrow.ext _ _ ((underSimplexProjection a).op.map_id x)
  map_comp f g := StructuredArrow.ext _ _ ((underSimplexProjection a).op.map_comp f g)

/-- The comparison forgets the ordinary undercategory data on the nose. -/
theorem firstVertexUnderComparison_projection (a : A) :
    firstVertexUnderComparison a ⋙ StructuredArrow.proj a (simplexCategoryFirstVertex A) =
      (CategoryOfSimplices.map (nerveMap (Under.forget a))).op := by
  unfold firstVertexUnderComparison
  rfl

/-- The projection keeps the actual map of standard simplices. -/
theorem firstVertexUnderComparison_map_hom_left {a : A}
    {x y : CategoryOfSimplices (nerve (Under a))} (f : x ⟶ y) :
    ((firstVertexUnderComparison a).map f.op).right.unop.hom.left ≍ f.hom.left := by
  unfold firstVertexUnderComparison
  rfl

/-- The structured arrow remembers the actual structure map of the first
vertex of the lifted chain. -/
theorem firstVertexUnderComparison_hom {a : A}
    (x : CategoryOfSimplices (nerve (Under a))) :
    ((firstVertexUnderComparison a).obj (op x)).hom ≍
      ((SSet.yonedaEquiv x.simplex : ComposableArrows (Under a) x.dim).obj 0).hom := by
  unfold firstVertexUnderComparison
  rfl

private theorem underChain_ext {a : A} {n : ℕ}
    {s t : ComposableArrows (Under a) n}
    (h : s ⋙ Under.forget a = t ⋙ Under.forget a)
    (h₀ : (s.obj 0).hom ≫ eqToHom (Functor.congr_obj h 0) = (t.obj 0).hom) :
    s = t := by
  have hm {i j : Fin (n + 1)} (f : i ⟶ j) :
      (s.map f).right ≫ eqToHom (Functor.congr_obj h j) =
        eqToHom (Functor.congr_obj h i) ≫ (t.map f).right := by
    have he := Functor.congr_hom h f
    change (s.map f).right = eqToHom (Functor.congr_obj h i) ≫
      (t.map f).right ≫ eqToHom (Functor.congr_obj h.symm j) at he
    rw [he]
    simp
  have ho (j : Fin (n + 1)) : s.obj j = t.obj j := by
    let f : 0 ⟶ j := homOfLE (Fin.zero_le j)
    refine StructuredArrow.obj_ext _ _ (Functor.congr_obj h j) ?_
    change (s.obj j).hom ≫ eqToHom (Functor.congr_obj h j) = (t.obj j).hom
    rw [← Under.w (s.map f), Category.assoc, hm f, ← Category.assoc, h₀, Under.w]
  refine CategoryTheory.Functor.ext ho ?_
  intro i j f
  apply Under.UnderMorphism.ext
  simp only [Under.comp_right, Under.eqToHom_right]
  exact Functor.congr_hom h f

private def liftUnderChain {n : ℕ} (s : ComposableArrows A n) {a : A}
    (f : a ⟶ s.obj 0) : ComposableArrows (Under a) n :=
  Under.lift s
    { app := fun j ↦ f ≫ s.map (homOfLE (Fin.zero_le j))
      naturality i j g := by
        change 𝟙 a ≫ f ≫ s.map (homOfLE (Fin.zero_le j)) =
          (f ≫ s.map (homOfLE (Fin.zero_le i))) ≫ s.map g
        rw [Category.id_comp, Category.assoc, ← s.map_comp]
        rfl }

private theorem liftUnderChain_forget {n : ℕ} (s : ComposableArrows A n) {a : A}
    (f : a ⟶ s.obj 0) : liftUnderChain s f ⋙ Under.forget a = s := rfl

private theorem liftUnderChain_first {n : ℕ} (s : ComposableArrows A n) {a : A}
    (f : a ⟶ s.obj 0) : ((liftUnderChain s f).obj 0).hom = f := by
  change f ≫ s.map (homOfLE (Fin.zero_le 0)) = f
  rw [show (homOfLE (Fin.zero_le 0) : (0 : Fin (n + 1)) ⟶ 0) = 𝟙 _ from rfl]
  simp

private instance firstVertexUnderComparison_faithful (a : A) :
    (firstVertexUnderComparison a).Faithful where
  map_injective {x y} f g h := by
    apply Quiver.Hom.unop_inj
    apply CategoryOfSimplices.hom_ext
    exact congrArg (fun p : (firstVertexUnderComparison a).obj x ⟶
      (firstVertexUnderComparison a).obj y ↦ p.right.unop.hom.left) h

private instance firstVertexUnderComparison_full (a : A) :
    (firstVertexUnderComparison a).Full where
  map_surjective {x y} f := by
    let g := f.right.unop
    let α : ⦋y.unop.dim⦌ ⟶ ⦋x.unop.dim⦌ := SSet.stdSimplex.fullyFaithful.preimage g.hom.left
    let ρ : Fin (y.unop.dim + 1) ⥤ Fin (x.unop.dim + 1) :=
      (SimplexCategory.toCat.map α).toFunctor
    have hg := simplexChain_restriction g
    have hf := StructuredArrow.w f
    have he : ρ ⋙ simplexChain x.unop = simplexChain y.unop :=
      underChain_ext hg (by
        change ((simplexChain x.unop).obj (ρ.obj 0)).hom ≫
          eqToHom (Functor.congr_obj hg 0) = ((simplexChain y.unop).obj 0).hom
        change ((simplexChain x.unop).obj 0).hom ≫
          chainFirstArrow (simplexChain x.unop ⋙ Under.forget a) ρ hg =
            ((simplexChain y.unop).obj 0).hom at hf
        rw [← hf]
        change ((simplexChain x.unop).obj (ρ.obj 0)).hom ≫
            eqToHom (Functor.congr_obj hg 0) =
          ((simplexChain x.unop).obj 0).hom ≫
            ((simplexChain x.unop).map (homOfLE (Fin.zero_le (ρ.obj 0)))).right ≫
            eqToHom (Functor.congr_obj hg 0)
        rw [← Category.assoc, Under.w])
    let k : y.unop ⟶ x.unop := CategoryOfSimplices.homMk g.hom.left (by
      apply SSet.yonedaEquiv.injective
      have ha : SSet.stdSimplex.map α = g.hom.left :=
        SSet.stdSimplex.fullyFaithful.map_preimage g.hom.left
      rw [← ha]
      exact (SSet.yonedaEquiv_naturality α x.unop.simplex).symm.trans he)
    refine ⟨k.op, StructuredArrow.ext _ _ (Quiver.Hom.unop_inj ?_)⟩
    apply CategoryOfSimplices.hom_ext
    rfl

private theorem underSimplexProjection_lift {a : A} (x : CategoryOfSimplices (nerve A))
    (f : a ⟶ (simplexChain x).obj 0) :
    (underSimplexProjection a).obj (CategoryOfSimplices.mk
      (SSet.yonedaEquiv.symm (liftUnderChain (simplexChain x) f))) = x := by
  obtain ⟨n, σ⟩ := x
  change CategoryOfSimplices.mk (_ ≫ nerveMap (Under.forget a)) = CategoryOfSimplices.mk σ
  apply congrArg (CategoryOfSimplices.mk (K := nerve A) (n := n))
  apply SSet.yonedaEquiv.injective
  let t : (nerve (Under a)) _⦋n⦌ := liftUnderChain (SSet.yonedaEquiv σ) f
  change SSet.yonedaEquiv (SSet.yonedaEquiv.symm t ≫ nerveMap (Under.forget a)) =
    SSet.yonedaEquiv σ
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  exact liftUnderChain_forget (SSet.yonedaEquiv σ) f

private instance firstVertexUnderComparison_essSurj (a : A) :
    (firstVertexUnderComparison a).EssSurj where
  mem_essImage s := by
    obtain ⟨x, f, rfl⟩ := StructuredArrow.mk_surjective s
    change a ⟶ (simplexChain x.unop).obj 0 at f
    let z : CategoryOfSimplices (nerve (Under a)) := CategoryOfSimplices.mk (n := x.unop.dim)
      (SSet.yonedaEquiv.symm (liftUnderChain (simplexChain x.unop) f))
    have h := congrArg op (underSimplexProjection_lift x.unop f)
    refine ⟨op z, ⟨eqToIso (StructuredArrow.obj_ext _ _ h ?_)⟩⟩
    refine (congrArg (((simplexChain z).obj 0).hom ≫ ·)
      (eqToHom_map (simplexCategoryFirstVertex A) h)).trans ?_
    have hz : simplexChain z = liftUnderChain (simplexChain x.unop) f :=
      Equiv.apply_symm_apply _ _
    have hh : ((simplexChain z).obj 0).hom ≫
        eqToHom (Functor.congr_obj (congrArg (· ⋙ Under.forget a) hz) 0) =
          ((liftUnderChain (simplexChain x.unop) f).obj 0).hom := by
      exact Under.w (eqToHom (Functor.congr_obj hz 0))
    exact hh.trans (liftUnderChain_first _ _)

/-- The structured-arrow category of the first-vertex functor over `a`
is the opposite simplex category of the nerve of the ordinary undercategory. -/
def firstVertexUnderEquivalence (a : A) :
    (CategoryOfSimplices (nerve (Under a)))ᵒᵖ ≌
      StructuredArrow a (simplexCategoryFirstVertex A) :=
  letI : (firstVertexUnderComparison a).IsEquivalence := ⟨inferInstance, inferInstance, inferInstance⟩
  (firstVertexUnderComparison a).asEquivalence

/-- The equivalence uses the comparison that retains the first structure
arrow and its projection to the opposite simplex category. -/
theorem firstVertexUnderEquivalence_functor (a : A) :
    (firstVertexUnderEquivalence a).functor = firstVertexUnderComparison a := by
  unfold firstVertexUnderEquivalence
  rfl

/-- Step (2) of HTT Variant 4.2.3.15. The actual nerve of the first-vertex
functor on the opposite simplex category is cofinal. -/
theorem isCofinal_nerveMap_simplexCategoryFirstVertex (A : Type u) [SmallCategory A] :
    IsCofinal (nerveMap (simplexCategoryFirstVertex A)) := by
  apply (isCofinal_nerveMap_iff _).2
  intro a
  apply (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
    (simplicialGeometricWeakEquivalences_nerveMap_of_isEquivalence
      (firstVertexUnderEquivalence a).functor)).1
  apply (isWeaklyContractible_nerve_op_iff _).2
  exact (isWeaklyContractible_nerve_categoryOfSimplices_iff _).2
    (isWeaklyContractible_nerve_of_isInitial Under.mkIdInitial)

end

end HigherToposTheory
