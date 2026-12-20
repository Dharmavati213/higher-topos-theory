module

public import HigherToposTheory.Chapter4.CofinalFirstVertex
public import HigherToposTheory.Chapter4.FiniteNonsingularCofinalPoset
public import HigherToposTheory.Chapter4.InjectiveSimplexPullback
public import Mathlib.Order.Category.PartOrd
import HigherToposTheory.Chapter2.OneSidedFibrationDuality
import HigherToposTheory.Chapter4.CofinalComposition
import HigherToposTheory.Chapter6.SemiSimplexCofinality
import LeanFormalizations.Quasicategories.CofinalSmoothBaseChange

/-!
# Functorial cofinal poset approximation

[HTT Variant 4.2.3.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=273),
April 2017, pp. 255–256. The chosen poset is the poset of nondegenerate
simplices of the opposite nerve of the injective simplex category of the
nerve of the simplex category of the original simplicial set.

An arbitrary map of the original simplicial sets acts on the iterated
simplex categories by postcomposition. The maps of injective simplex
categories preserve the dimensions of the underlying simplices.
A nondegenerate chain has no adjacent equal ranks, so its image stays
nondegenerate even when the original simplicial map creates degeneracies.
-/

@[expose] public section

open CategoryTheory Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

namespace InjectiveSimplexCategory

variable {K L M : SSet.{u}}

/-- Postcomposition preserves injective maps of simplices. -/
def map (f : K ⟶ L) : InjectiveSimplexCategory K ⥤ InjectiveSimplexCategory L where
  obj x := ⟨(CategoryOfSimplices.map f).obj x.obj⟩
  map g := ⟨(CategoryOfSimplices.map f).map g.hom, g.property⟩
  map_id x := WideSubcategory.hom_ext _ ((CategoryOfSimplices.map f).map_id x.obj)
  map_comp g h := WideSubcategory.hom_ext _ ((CategoryOfSimplices.map f).map_comp g.hom h.hom)

@[simp]
theorem map_id : map (𝟙 K) = 𝟭 (InjectiveSimplexCategory K) :=
  rfl

@[simp]
theorem map_comp (f : K ⟶ L) (g : L ⟶ M) : map (f ≫ g) = map f ⋙ map g :=
  rfl

/-- Postcomposition commutes with the inclusion into the whole simplex category. -/
theorem map_comp_inclusion (f : K ⟶ L) :
    map f ⋙ wideSubcategoryInclusion (injectiveSimplexMaps L) =
      wideSubcategoryInclusion (injectiveSimplexMaps K) ⋙ CategoryOfSimplices.map f :=
  rfl

private theorem rank_injective_on_chain {n : ℕ}
    (c : ComposableArrows (InjectiveSimplexCategory K)ᵒᵖ n)
    (hc : c ∈ (nerve (InjectiveSimplexCategory K)ᵒᵖ).nonDegenerate n) :
    Function.Injective (fun i ↦ (c.obj i).unop.dim) := by
  intro i j h
  have hobj (a b : Fin (n + 1)) (hab : a ≤ b)
      (hrank : (c.obj a).unop.dim = (c.obj b).unop.dim) : c.obj a = c.obj b := by
    obtain ⟨h, _⟩ := eqToHom_of_dim_eq (c.map (homOfLE hab)).unop hrank.symm
    exact (congrArg op h).symm
  have hij : c.obj i = c.obj j := by
    rcases le_total i j with hij | hji
    · exact hobj i j hij h
    · exact (hobj j i hji h.symm).symm
  have e := SSet.Nonsingular.injective_map (X := nerve (InjectiveSimplexCategory K)ᵒᵖ)
    c hc (f := SimplexCategory.const ⦋0⦌ ⦋n⦌ i)
    (g := SimplexCategory.const ⦋0⦌ ⦋n⦌ j) (ComposableArrows.ext₀ hij)
  exact congrArg (fun a : ⦋0⦌ ⟶ ⦋n⦌ ↦ a.toOrderHom (0 : Fin 1)) e

/-- Maps of these opposite nerves preserve nondegenerate simplices. -/
theorem map_op_nonDegenerate (f : K ⟶ L) {n : ℕ}
    (c : ComposableArrows (InjectiveSimplexCategory K)ᵒᵖ n)
    (hc : c ∈ (nerve (InjectiveSimplexCategory K)ᵒᵖ).nonDegenerate n) :
    (nerveMap (map f).op).app (op ⦋n⦌) c ∈
      (nerve (InjectiveSimplexCategory L)ᵒᵖ).nonDegenerate n := by
  obtain _ | n := n
  · rw [SSet.nonDegenerate_zero]
    exact Set.mem_univ _
  rw [SSet.mem_nonDegenerate_iff_notMem_degenerate]
  intro hd
  rw [SSet.degenerate_eq_iUnion_range_σ] at hd
  obtain ⟨i, d, hd⟩ := Set.mem_iUnion.mp hd
  have h : ((nerveMap (map f).op).app (op ⦋n + 1⦌) c).obj i.castSucc =
      ((nerveMap (map f).op).app (op ⦋n + 1⦌) c).obj i.succ := by
    rw [← hd]
    let d' : ComposableArrows (InjectiveSimplexCategory L)ᵒᵖ n := d
    change d'.obj (i.predAbove i.castSucc) = d'.obj (i.predAbove i.succ)
    simp
  exact i.castSucc_lt_succ.ne
    (rank_injective_on_chain c hc (congrArg (fun x ↦ x.unop.dim) h))

/-- The map in step (3), obtained by pulling back the opposite semisimplex inclusion. -/
theorem isCofinal_nerveMap_op_inclusion (K : SSet.{u}) :
    IsCofinal (nerveMap (wideSubcategoryInclusion (injectiveSimplexMaps K)).op) := by
  apply (isCofinal_iff_isRightCofinal _).mpr
  exact LeanFormalizations.Quasicategories.IsRightCofinal.of_isPullback_leftFibration
    (oppositeNerve_isPullback K).flip
    ((isCofinal_iff_isRightCofinal _).mp isCofinal_nerveMap_asSmall_op_toSimplexCategory)
    ((isLeftFibration_iff_leftFibrations _).mp
      (CategoryOfSimplices.isLeftFibration_nerveMap_oppositeProjection K))

end InjectiveSimplexCategory

/-- The simplicial set in step (3), in the ordinary opposite-nerve model. -/
abbrev cofinalPosetShape (K : SSet.{u}) : SSet.{u} :=
  nerve (InjectiveSimplexCategory (nerve (CategoryOfSimplices K)))ᵒᵖ

/-- The poset underlying the approximation in HTT Variant 4.2.3.15. -/
abbrev cofinalPoset (K : SSet.{u}) : Type u := (cofinalPosetShape K).N

/-- The cofinal map of the Variant. The face-poset last-vertex map comprises
steps (5) and (4), followed by the maps of steps (3), (2) and (1). -/
def cofinalPosetToSSet (K : SSet.{u}) : nerve (cofinalPoset K) ⟶ K :=
  nonsingularFaceLastVertex (cofinalPosetShape K) ≫
    nerveMap (wideSubcategoryInclusion (injectiveSimplexMaps (nerve (CategoryOfSimplices K)))).op ≫
    nerveMap (simplexCategoryFirstVertex (CategoryOfSimplices K)) ≫
    categoryOfSimplicesLastVertex K

theorem isCofinal_cofinalPosetToSSet (K : SSet.{u}) : IsCofinal (cofinalPosetToSSet K) :=
  (isCofinal_nonsingularFaceLastVertex _).comp
    ((InjectiveSimplexCategory.isCofinal_nerveMap_op_inclusion _).comp
      ((isCofinal_nerveMap_simplexCategoryFirstVertex _).comp
        (isCofinal_categoryOfSimplicesLastVertex K)))

/-- A simplicial map that preserves nondegenerate simplices induces a monotone
map of the face posets. -/
def nonDegenerateFacePosetMap {X Y : SSet.{u}} (f : X ⟶ Y)
    (hf : ∀ {n : ℕ} (x : X _⦋n⦌), x ∈ X.nonDegenerate n →
      f.app (op ⦋n⦌) x ∈ Y.nonDegenerate n) : X.N →o Y.N where
  toFun x := SSet.N.mk (f.app (op ⦋x.dim⦌) x.simplex) (hf x.simplex x.nonDegenerate)
  monotone' := by
    intro x y h
    obtain ⟨a, hm, ha⟩ := SSet.N.le_iff_exists_mono.mp h
    exact SSet.N.le_iff_exists_mono.mpr
      ⟨a, hm, (f.naturality_apply a.op y.simplex).symm.trans (congrArg (f.app _) ha)⟩

/-- A change of the original simplicial set induces postcomposition on the
iterated opposite injective simplex shape. -/
def cofinalPosetShapeFunctor : SSet.{u} ⥤ SSet.{u} where
  obj := cofinalPosetShape
  map f := nerveMap (InjectiveSimplexCategory.map (categoryOfSimplicesNerve.map f)).op
  map_id K := by
    rw [categoryOfSimplicesNerve.map_id, InjectiveSimplexCategory.map_id]
    rfl
  map_comp f g := by
    rw [categoryOfSimplicesNerve.map_comp, InjectiveSimplexCategory.map_comp]
    rfl

/-- The choice of poset in the Variant is functorial for all simplicial maps. -/
def cofinalPosetFunctor : SSet.{u} ⥤ PartOrd.{u} where
  obj K := PartOrd.of (cofinalPoset K)
  map f := PartOrd.ofHom <| nonDegenerateFacePosetMap (cofinalPosetShapeFunctor.map f)
    (fun x hx ↦ InjectiveSimplexCategory.map_op_nonDegenerate _ x hx)
  map_id K := by
    apply PartOrd.ext
    intro x
    apply (SSet.N.ext_iff _ _).2
    change SSet.S.mk ((cofinalPosetShapeFunctor.map (𝟙 K)).app _ x.simplex) = x.toS
    rw [cofinalPosetShapeFunctor.map_id]
    rfl
  map_comp f g := by
    apply PartOrd.ext
    intro x
    apply (SSet.N.ext_iff _ _).2
    change SSet.S.mk ((cofinalPosetShapeFunctor.map (f ≫ g)).app _ x.simplex) =
      SSet.S.mk ((cofinalPosetShapeFunctor.map g).app _
        ((cofinalPosetShapeFunctor.map f).app _ x.simplex))
    rw [cofinalPosetShapeFunctor.map_comp]
    rfl

private theorem firstVertex_map_heq {A : Type u} [SmallCategory A]
    {x y : CategoryOfSimplices (nerve A)} (f : x ⟶ y) :
    (simplexCategoryFirstVertex A).map f.op ≍
      (SSet.yonedaEquiv y.simplex : ComposableArrows A y.dim).map
        (homOfLE (Fin.zero_le
          ((SSet.stdSimplex.fullyFaithful.preimage f.hom.left).toOrderHom 0))) := by
  let a := SSet.stdSimplex.fullyFaithful.preimage f.hom.left
  have ha : SSet.stdSimplex.map a = f.hom.left := SSet.stdSimplex.fullyFaithful.map_preimage _
  have hw : SSet.stdSimplex.map a ≫ y.simplex = x.simplex := by rw [ha, CategoryOfSimplices.w]
  have h : CategoryOfSimplices.homMk (SSet.stdSimplex.map a) hw = f :=
    CategoryOfSimplices.hom_ext ha
  exact (congrArg (fun t ↦ (simplexCategoryFirstVertex A).map t.op) h).symm.heq.trans
    (simplexCategoryFirstVertex_map_homMk a hw)

private theorem functor_map_heq {A B : Type u} [SmallCategory A] [SmallCategory B]
    (F : A ⥤ B) {x x' y y' : A} (hx : x = x') (hy : y = y')
    {f : x ⟶ y} {g : x' ⟶ y'} (h : f ≍ g) : F.map f ≍ F.map g := by
  subst hx hy
  exact (congrArg F.map (eq_of_heq h)).heq

/-- The first-vertex functor commutes with a change of the ordinary category. -/
theorem simplexCategoryFirstVertex_naturality {A B : Type u} [SmallCategory A]
    [SmallCategory B] (F : A ⥤ B) :
    (CategoryOfSimplices.map (nerveMap F)).op ⋙ simplexCategoryFirstVertex B =
      simplexCategoryFirstVertex A ⋙ F := by
  refine Functor.hext (fun x ↦ ?_) (fun x y f ↦ ?_)
  · change (simplexCategoryFirstVertex B).obj
        (op ((CategoryOfSimplices.map (nerveMap F)).obj x.unop)) =
      F.obj ((simplexCategoryFirstVertex A).obj (op x.unop))
    rw [simplexCategoryFirstVertex_obj, simplexCategoryFirstVertex_obj,
      CategoryOfSimplices.map_obj, CategoryOfSimplices.mk_simplex, SSet.yonedaEquiv_comp]
    rfl
  let a := SSet.stdSimplex.fullyFaithful.preimage f.unop.hom.left
  let c : ComposableArrows A x.unop.dim := SSet.yonedaEquiv x.unop.simplex
  have hy :
      (simplexCategoryFirstVertex A).obj y = c.obj (a.toOrderHom 0) := by
    have h : (nerve A).map a.op c = SSet.yonedaEquiv y.unop.simplex := by
      rw [SSet.yonedaEquiv_naturality, SSet.stdSimplex.fullyFaithful.map_preimage,
        CategoryOfSimplices.w]
    change (simplexCategoryFirstVertex A).obj (op y.unop) = _
    rw [simplexCategoryFirstVertex_obj]
    exact (Functor.congr_obj h 0).symm
  have hx : (simplexCategoryFirstVertex A).obj x = c.obj 0 :=
    simplexCategoryFirstVertex_obj x.unop
  exact (firstVertex_map_heq ((CategoryOfSimplices.map (nerveMap F)).map f.unop)).trans
    (functor_map_heq F hx hy (firstVertex_map_heq f.unop)).symm

private theorem faceFunctor_naturality {X Y : SSet.{u}} [X.Nonsingular] [Y.Nonsingular]
    (f : X ⟶ Y)
    (hf : ∀ {n : ℕ} (x : X _⦋n⦌), x ∈ X.nonDegenerate n →
      f.app (op ⦋n⦌) x ∈ Y.nonDegenerate n) :
    (nonDegenerateFacePosetMap f hf).monotone.functor ⋙ nonsingularFaceFunctor Y =
      nonsingularFaceFunctor X ⋙ CategoryOfSimplices.map f := by
  have hobj (x : X.N) :
      (nonsingularFaceFunctor Y).obj ((nonDegenerateFacePosetMap f hf) x) =
        (CategoryOfSimplices.map f).obj ((nonsingularFaceFunctor X).obj x) :=
    congrArg CategoryOfSimplices.mk (SSet.yonedaEquiv_symm_comp x.simplex f).symm
  refine Functor.hext hobj (fun x y a ↦ CategoryOfSimplices.hom_heq_of_hom_left_heq
    (hobj x) (hobj y) ?_)
  let h := (nonDegenerateFacePosetMap f hf).monotone (leOfHom a)
  have ha : Y.map (SSet.N.monoOfLE (leOfHom a)).op (f.app (op ⦋y.dim⦌) y.simplex) =
      f.app (op ⦋x.dim⦌) x.simplex :=
    (f.naturality_apply _ y.simplex).symm.trans
      (congrArg (f.app _) (SSet.N.map_monoOfLE (leOfHom a)))
  have ha' : Y.map (SSet.N.monoOfLE h).op (f.app (op ⦋y.dim⦌) y.simplex) =
      f.app (op ⦋x.dim⦌) x.simplex :=
    SSet.N.map_monoOfLE h
  exact (congrArg (fun t ↦ SSet.stdSimplex.{u}.map t)
    (SSet.Nonsingular.injective_map _ (hf y.simplex y.nonDegenerate)
      (ha'.trans ha.symm))).heq

private theorem nerveMap_comp_eq {A B C : Type u} [SmallCategory A] [SmallCategory B]
    [SmallCategory C] (F : A ⥤ B) (G : B ⥤ C) :
    nerveMap (F ⋙ G) = nerveMap F ≫ nerveMap G := rfl

private theorem faceLastVertex_naturality {X Y : SSet.{u}} [X.Nonsingular] [Y.Nonsingular]
    (f : X ⟶ Y)
    (hf : ∀ {n : ℕ} (x : X _⦋n⦌), x ∈ X.nonDegenerate n →
      f.app (op ⦋n⦌) x ∈ Y.nonDegenerate n) :
    nerveMap (nonDegenerateFacePosetMap f hf).monotone.functor ≫ nonsingularFaceLastVertex Y =
      nonsingularFaceLastVertex X ≫ f := by
  rw [nonsingularFaceLastVertex, ← Category.assoc, ← nerveMap_comp_eq, faceFunctor_naturality,
    nerveMap_comp_eq, Category.assoc, categoryOfSimplicesLastVertex_naturality,
    ← Category.assoc, ← nonsingularFaceLastVertex]

/-- The functor of poset nerves in the cofinal approximation. -/
def cofinalPosetNerveFunctor : SSet.{u} ⥤ SSet.{u} :=
  cofinalPosetFunctor ⋙ forget₂ PartOrd Preord ⋙ preordToCat.{u} ⋙ nerveFunctor.{u, u}

/-- The cofinal maps commute with every map of simplicial sets. -/
theorem cofinalPosetToSSet_naturality {K L : SSet.{u}} (f : K ⟶ L) :
    cofinalPosetNerveFunctor.map f ≫ cofinalPosetToSSet L = cofinalPosetToSSet K ≫ f := by
  let F := CategoryOfSimplices.map f
  let g := nerveMap F
  let bK := wideSubcategoryInclusion (injectiveSimplexMaps (nerve (CategoryOfSimplices K)))
  let bL := wideSubcategoryInclusion (injectiveSimplexMaps (nerve (CategoryOfSimplices L)))
  let pK := simplexCategoryFirstVertex (CategoryOfSimplices K)
  let pL := simplexCategoryFirstVertex (CategoryOfSimplices L)
  let G := InjectiveSimplexCategory.map g
  let h := nerveMap G.op
  have hf : ∀ {n : ℕ} (x : cofinalPosetShape K _⦋n⦌),
      x ∈ (cofinalPosetShape K).nonDegenerate n →
      h.app (op ⦋n⦌) x ∈ (cofinalPosetShape L).nonDegenerate n :=
    fun x hx ↦ InjectiveSimplexCategory.map_op_nonDegenerate _ x hx
  change nerveMap (nonDegenerateFacePosetMap h hf).monotone.functor ≫
      (nonsingularFaceLastVertex (cofinalPosetShape L) ≫ nerveMap bL.op ≫
        nerveMap pL ≫ categoryOfSimplicesLastVertex L) =
      (nonsingularFaceLastVertex (cofinalPosetShape K) ≫ nerveMap bK.op ≫
        nerveMap pK ≫ categoryOfSimplicesLastVertex K) ≫ f
  have hface := faceLastVertex_naturality h hf
  have hi : h ≫ nerveMap bL.op = nerveMap bK.op ≫ nerveMap (CategoryOfSimplices.map g).op := by
    change nerveMap G.op ≫ nerveMap bL.op = _
    rw [← nerveMap_comp_eq, ← nerveMap_comp_eq]
    exact congrArg (fun p ↦ nerveMap p.op)
      (InjectiveSimplexCategory.map_comp_inclusion g)
  have hp : nerveMap (CategoryOfSimplices.map g).op ≫ nerveMap pL =
      nerveMap pK ≫ g := by
    change nerveMap (CategoryOfSimplices.map g).op ≫ nerveMap pL = nerveMap pK ≫ nerveMap F
    rw [← nerveMap_comp_eq, ← nerveMap_comp_eq]
    exact congrArg nerveMap (simplexCategoryFirstVertex_naturality F)
  have hlast : g ≫ categoryOfSimplicesLastVertex L = categoryOfSimplicesLastVertex K ≫ f :=
    categoryOfSimplicesLastVertex_naturality f
  calc
    _ = (nonsingularFaceLastVertex (cofinalPosetShape K) ≫ h) ≫
        nerveMap bL.op ≫ nerveMap pL ≫ categoryOfSimplicesLastVertex L :=
      ((Category.assoc _ _ _).symm).trans (congrArg (· ≫ _) hface)
    _ = _ := by
      simp only [Category.assoc]
      rw [reassoc_of% hi, reassoc_of% hp]
      rw [hlast]

/-- The functorial cofinal approximation as a natural transformation. -/
def cofinalPosetToSSetNatTrans : cofinalPosetNerveFunctor ⟶ 𝟭 SSet.{u} where
  app := cofinalPosetToSSet
  naturality _ _ f := cofinalPosetToSSet_naturality f

end

end HigherToposTheory
