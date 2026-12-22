module

public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Elements

/-!
# The free diagram underlying the relative-nerve left adjoint

We construct the left functor of the adjunction of [HTT Remark 3.2.5.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=214)
on the slice over the
ordinary nerve. In degree `n` the value of the left adjoint at `c` is the type
of pairs of a simplex of `X` and an arrow from its last indexing vertex to
`c`. We keep the base chain as an explicit representative to make restriction
and the maps over the base act without transports.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

namespace RelativeNerve

variable {C : Type u} [SmallCategory C]

/-- The arrow of last vertices induced by a map of indexing simplices. -/
def lastVertexHom {d e : SimplexCategory} (a : d ⟶ e)
    {σ : ComposableArrows C d.len} (τ : ComposableArrows C e.len)
    (h : (nerve C).map a.op τ = σ) :
    σ.obj (Fin.last _) ⟶ τ.obj (Fin.last _) :=
  eqToHom (congrArg (fun σ : ComposableArrows C d.len ↦ σ.obj (Fin.last _)) h.symm) ≫
    τ.map (homOfLE (Fin.le_last (a.toOrderHom (Fin.last _))))

private theorem lastVertexHom_comp {d e r : SimplexCategory} (a : d ⟶ e) (b : e ⟶ r)
    {ρ : ComposableArrows C d.len} {σ : ComposableArrows C e.len}
    (τ : ComposableArrows C r.len) (ha : (nerve C).map a.op σ = ρ)
    (hb : (nerve C).map b.op τ = σ) :
    lastVertexHom (a ≫ b) τ (show (nerve C).map (a ≫ b).op τ = ρ from
      (congrArg (fun s ↦ (nerve C).map a.op s) hb).trans ha) =
        lastVertexHom a σ ha ≫ lastVertexHom b τ hb := by
  subst ρ
  subst σ
  change 𝟙 _ ≫ τ.map (homOfLE _) =
    (𝟙 _ ≫ τ.map (homOfLE _)) ≫ (𝟙 _ ≫ τ.map (homOfLE _))
  rw [Category.id_comp, Category.id_comp, Category.id_comp]
  exact τ.map_comp _ _

/-- The last vertex functor on the category of simplices of the ordinary nerve. -/
def lastVertex : (nerve C).Elementsᵒᵖ ⥤ C where
  obj s := s.unop.val.obj (Fin.last s.unop.obj.unop.len)
  map f := lastVertexHom f.unop.hom.unop _ f.unop.map_val
  map_id s := (Category.id_comp _).trans (s.unop.val.map_id _)
  map_comp f g := by exact lastVertexHom_comp _ _ _ f.unop.map_val g.unop.map_val

/-- A simplex of the free diagram at `c`. The chain `base` is fixed by
`over`, which identifies it with the image of `simplex` in the ordinary nerve. -/
structure LeftAdjointSimplex (X : Over (nerve C)) (c : C) (d : SimplexCategoryᵒᵖ) where
  simplex : X.left.obj d
  base : ComposableArrows C d.unop.len
  over : X.hom.app d simplex = base
  hom : base.obj (Fin.last d.unop.len) ⟶ c

namespace LeftAdjointSimplex

variable {X Y : Over (nerve C)} {c c' : C} {d e : SimplexCategoryᵒᵖ}

private theorem ext_data {s t : LeftAdjointSimplex X c d} (h : s.simplex = t.simplex)
    (hb : s.base = t.base) (hh : HEq s.hom t.hom) : s = t := by
  cases s
  cases t
  cases h
  cases hb
  cases hh
  rfl

/-- The degreewise representation by a simplex and an arrow out of its last vertex. -/
def equiv :
    LeftAdjointSimplex X c d ≃
      Σ x : X.left.obj d, (X.hom.app d x).obj (Fin.last d.unop.len) ⟶ c where
  toFun s := ⟨s.simplex, eqToHom (congrArg (fun σ : (nerve C).obj d ↦
    σ.obj (Fin.last _)) s.over) ≫ s.hom⟩
  invFun s := ⟨s.1, X.hom.app d s.1, rfl, s.2⟩
  left_inv := by
    rintro ⟨x, σ, h, f⟩
    subst σ
    simp
  right_inv := by
    rintro ⟨x, f⟩
    simp

/-- The arrow of last vertices induced by a simplicial operator on a base chain. -/
def lastMap (a : d ⟶ e) (σ : (nerve C).obj d) :
    ((nerve C).map a σ).obj (Fin.last e.unop.len) ⟶ σ.obj (Fin.last d.unop.len) :=
  (lastVertex (C := C)).map
    (show (nerve C).elementsMk d σ ⟶ (nerve C).elementsMk e ((nerve C).map a σ)
      from ⟨a, rfl⟩).op

theorem lastMap_eq (a : d ⟶ e) (σ : (nerve C).obj d) :
    lastMap a σ = σ.map (homOfLE (Fin.le_last (a.unop.toOrderHom (Fin.last _)))) :=
  Category.id_comp _

private theorem lastMap_id (σ : (nerve C).obj d) : lastMap (𝟙 d) σ = 𝟙 _ :=
  (lastVertex (C := C)).map_id (op ((nerve C).elementsMk d σ))

private theorem lastMap_comp {k : SimplexCategoryᵒᵖ} (a : d ⟶ e) (b : e ⟶ k)
    (σ : (nerve C).obj d) :
    lastMap (a ≫ b) σ = lastMap b ((nerve C).map a σ) ≫ lastMap a σ :=
  (lastVertex (C := C)).map_comp
    (show (nerve C).elementsMk e ((nerve C).map a σ) ⟶
      (nerve C).elementsMk k ((nerve C).map b ((nerve C).map a σ)) from ⟨b, rfl⟩).op
    (show (nerve C).elementsMk d σ ⟶ (nerve C).elementsMk e ((nerve C).map a σ)
      from ⟨a, rfl⟩).op

/-- Simplicial restriction precomposes the arrow with the arrow of last vertices. -/
def restrict (a : d ⟶ e) (s : LeftAdjointSimplex X c d) :
    LeftAdjointSimplex X c e where
  simplex := X.left.map a s.simplex
  base := (nerve C).map a s.base
  over := (X.hom.naturality_apply a s.simplex).trans
    (congrArg (fun σ ↦ (nerve C).map a σ) s.over)
  hom := lastMap a s.base ≫ s.hom

/-- In the pair representation, restriction transports along the last-vertex arrow
of the simplex map over the base. -/
theorem equiv_restrict (a : d ⟶ e) (x : X.left.obj d)
    (f : (X.hom.app d x).obj (Fin.last d.unop.len) ⟶ c) :
    equiv ((equiv.symm ⟨x, f⟩).restrict a) =
      ⟨X.left.map a x, lastVertexHom a.unop (X.hom.app d x)
        (X.hom.naturality_apply a x).symm ≫ f⟩ := by
  dsimp only [equiv, Equiv.coe_fn_mk, Equiv.symm_mk, restrict, lastVertexHom]
  rw [lastMap_eq]
  erw [Category.assoc]
  rfl

/-- The indexing category acts by postcomposition. -/
def postcomp (f : c ⟶ c') (s : LeftAdjointSimplex X c d) : LeftAdjointSimplex X c' d :=
  { s with hom := s.hom ≫ f }

/-- A slice morphism acts on the input simplex and preserves the base chain. -/
def map (f : X ⟶ Y) (s : LeftAdjointSimplex X c d) : LeftAdjointSimplex Y c d where
  simplex := f.left.app d s.simplex
  base := s.base
  over := (congrArg (fun g : X.left ⟶ nerve C ↦ g.app d s.simplex) (Over.w f)).trans s.over
  hom := s.hom

end LeftAdjointSimplex

open LeftAdjointSimplex in
/-- The free simplicial diagram on a simplicial set over `nerve C`. -/
def leftAdjointObj (X : Over (nerve C)) : C ⥤ SSet.{u} where
  obj c :=
    { obj d := LeftAdjointSimplex X c d
      map a := ↾restrict a
      map_id d := by
        apply ConcreteCategory.hom_ext
        intro s
        refine ext_data ?_ rfl (heq_of_eq ?_)
        · change X.left.map (𝟙 d) s.simplex = s.simplex
          simp
        · change lastMap (𝟙 d) s.base ≫ s.hom = _
          exact (congrArg (· ≫ s.hom) (lastMap_id s.base)).trans (Category.id_comp _)
      map_comp a b := by
        apply ConcreteCategory.hom_ext
        intro s
        refine ext_data ?_ rfl (heq_of_eq ?_)
        · change X.left.map (a ≫ b) s.simplex = X.left.map b (X.left.map a s.simplex)
          simp
        · change lastMap (a ≫ b) s.base ≫ s.hom =
            lastMap b ((nerve C).map a s.base) ≫ lastMap a s.base ≫ s.hom
          exact (congrArg (· ≫ s.hom) (lastMap_comp a b s.base)).trans (Category.assoc _ _ _) }
  map f :=
    { app _ := ↾postcomp f
      naturality a b g := by
        apply ConcreteCategory.hom_ext
        intro s
        exact ext_data rfl rfl (heq_of_eq (Category.assoc _ _ _)) }
  map_id c := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro s
    exact ext_data rfl rfl (heq_of_eq (Category.comp_id _))
  map_comp f g := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro s
    exact ext_data rfl rfl (heq_of_eq (Category.assoc _ _ _).symm)

open LeftAdjointSimplex in
/-- The left adjoint functor on the literal slice over the ordinary nerve. -/
def leftAdjointFunctor : Over (nerve C) ⥤ (C ⥤ SSet.{u}) where
  obj := leftAdjointObj
  map f :=
    { app c :=
        { app _ := ↾LeftAdjointSimplex.map f
          naturality a b g := by
            apply ConcreteCategory.hom_ext
            intro s
            refine ext_data ?_ rfl HEq.rfl
            exact f.left.naturality_apply g s.simplex }
      naturality _ _ _ := rfl }
  map_id X := rfl
  map_comp f g := rfl

end RelativeNerve

end

end HigherToposTheory
