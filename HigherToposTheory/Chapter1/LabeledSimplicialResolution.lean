module

public import Mathlib.AlgebraicTopology.SimplicialSet.Basic
import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.Data.Finset.Sort

/-!
# Labeled resolution of a simplicial set

A simplex of the resolution carries a weakly increasing vector of natural
labels and a simplex of the original set on the distinct labels. This
resolution is used in the relative realization comparison behind
[HTT Remark 1.2.10.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=61).
-/

@[expose] public section

open CategoryTheory Limits Opposite
open scoped Simplicial

universe u w v

namespace HigherToposTheory.LabeledSimplicialResolution

noncomputable section

/-- A weakly increasing natural label at each vertex of an ordinal simplex. -/
abbrev Labeling (m : SimplexCategory) := Fin (m.len + 1) →o ℕ

namespace Labeling

/-- The label vector along a simplex operator. -/
def restrict {m n : SimplexCategory} (l : Labeling n) (f : m ⟶ n) : Labeling m :=
  l.comp f.toOrderHom

/-- The vector with a single label repeated at every vertex. -/
abbrev constant (m : SimplexCategory) (k : ℕ) : Labeling m :=
  OrderHom.const (Fin (m.len + 1)) k

/-- The finite set of distinct labels. -/
def labels {m : SimplexCategory} (l : Labeling m) : Finset ℕ :=
  Finset.univ.image l

@[simp]
theorem mem_labels {m : SimplexCategory} (l : Labeling m) (k : ℕ) :
    k ∈ l.labels ↔ ∃ i, l i = k := by
  simp [labels]

@[simp]
theorem labels_constant (m : SimplexCategory) (k : ℕ) : (constant m k).labels = {k} := by
  exact Finset.image_const ⟨0, Finset.mem_univ _⟩ k

/-- The ordinal of distinct labels, in increasing order. -/
def shape {m : SimplexCategory} (l : Labeling m) : SimplexCategory :=
  ⦋l.labels.card - 1⦌

@[simp]
theorem shape_constant (m : SimplexCategory) (k : ℕ) : (constant m k).shape = ⦋0⦌ := by
  simp [shape]

/-- A vector of distinct labels and its ordered image have the same ordinal. -/
theorem shape_of_injective {m : SimplexCategory} {l : Labeling m}
    (hl : Function.Injective l) : l.shape = m := by
  ext
  simp [shape, labels, Finset.card_image_of_injective _ hl]

theorem card_labels {m : SimplexCategory} (l : Labeling m) :
    l.labels.card = l.shape.len + 1 := by
  have h : 0 < l.labels.card := Finset.card_pos.mpr ⟨l 0, (l.mem_labels _).mpr ⟨0, rfl⟩⟩
  change l.labels.card = l.labels.card - 1 + 1
  omega

/-- The label at a position in the ordered image of a vector. -/
def ordered {m : SimplexCategory} (l : Labeling m) :
    Fin (l.shape.len + 1) ≃o l.labels :=
  l.labels.orderIsoOfFin (card_labels l)

/-- The quotient onto the ordered image of the vector. -/
def projection {m : SimplexCategory} (l : Labeling m) : m ⟶ l.shape :=
  SimplexCategory.Hom.mk
    ⟨fun i => l.ordered.symm ⟨l i, (l.mem_labels _).mpr ⟨i, rfl⟩⟩,
      fun _ _ h => l.ordered.symm.monotone (l.monotone h)⟩

@[simp]
theorem ordered_projection {m : SimplexCategory} (l : Labeling m) (i : Fin (m.len + 1)) :
    (l.ordered (l.projection.toOrderHom i)).val = l i := by
  change (l.ordered (l.ordered.symm ⟨l i, _⟩)).val = l i
  rw [OrderIso.apply_symm_apply]

instance {m : SimplexCategory} (l : Labeling m) : Epi l.projection := by
  rw [SimplexCategory.epi_iff_surjective]
  intro j
  obtain ⟨i, hi⟩ := (l.mem_labels _).mp (l.ordered j).prop
  exact ⟨i, l.ordered.injective (Subtype.ext ((ordered_projection l i).trans hi))⟩

theorem labels_restrict_subset {m n : SimplexCategory} (l : Labeling n) (f : m ⟶ n) :
    (l.restrict f).labels ⊆ l.labels := by
  intro k hk
  obtain ⟨i, hi⟩ := ((l.restrict f).mem_labels k).mp hk
  exact (l.mem_labels k).mpr ⟨f.toOrderHom i, hi⟩

/-- The inclusion of ordered images along a simplex operator. -/
def imageFace {m n : SimplexCategory} (l : Labeling n) (f : m ⟶ n) :
    (l.restrict f).shape ⟶ l.shape :=
  SimplexCategory.Hom.mk
    ⟨fun i => l.ordered.symm ⟨_, labels_restrict_subset l f ((l.restrict f).ordered i).prop⟩,
      fun _ _ h => l.ordered.symm.monotone ((l.restrict f).ordered.monotone h)⟩

@[simp]
theorem ordered_imageFace {m n : SimplexCategory} (l : Labeling n) (f : m ⟶ n)
    (i : Fin ((l.restrict f).shape.len + 1)) :
    (l.ordered ((l.imageFace f).toOrderHom i)).val = ((l.restrict f).ordered i).val := by
  change (l.ordered (l.ordered.symm ⟨_, _⟩)).val = _
  rw [OrderIso.apply_symm_apply]

instance {m n : SimplexCategory} (l : Labeling n) (f : m ⟶ n) : Mono (l.imageFace f) := by
  rw [SimplexCategory.mono_iff_injective]
  intro i j h
  apply (l.restrict f).ordered.injective
  apply Subtype.ext
  rw [← ordered_imageFace l f i, ← ordered_imageFace l f j, h]

@[simp]
theorem restrict_id {m : SimplexCategory} (l : Labeling m) : l.restrict (𝟙 m) = l := rfl

@[simp]
theorem restrict_comp {m n p : SimplexCategory} (l : Labeling p) (f : m ⟶ n) (g : n ⟶ p) :
    l.restrict (f ≫ g) = (l.restrict g).restrict f := rfl

@[simp]
theorem imageFace_id {m : SimplexCategory} (l : Labeling m) :
    l.imageFace (𝟙 m) = 𝟙 l.shape := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  apply l.ordered.injective
  exact Subtype.ext (ordered_imageFace l (𝟙 m) i)

@[simp]
theorem imageFace_comp {m n p : SimplexCategory} (l : Labeling p) (f : m ⟶ n) (g : n ⟶ p) :
    l.imageFace (f ≫ g) = (l.restrict g).imageFace f ≫ l.imageFace g := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  apply l.ordered.injective
  apply Subtype.ext
  change (l.ordered ((l.imageFace (f ≫ g)).toOrderHom i)).val =
    (l.ordered ((l.imageFace g).toOrderHom (((l.restrict g).imageFace f).toOrderHom i))).val
  exact (ordered_imageFace l (f ≫ g) i).trans
    ((ordered_imageFace (l.restrict g) f i).symm.trans
      (ordered_imageFace l g (((l.restrict g).imageFace f).toOrderHom i)).symm)

/-- Restricting a labeling and taking its ordered image commute by the canonical factorization. -/
theorem projection_naturality {m n : SimplexCategory} (l : Labeling n) (f : m ⟶ n) :
    f ≫ l.projection = (l.restrict f).projection ≫ l.imageFace f := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  apply l.ordered.injective
  apply Subtype.ext
  change (l.ordered (l.projection.toOrderHom (f.toOrderHom i))).val =
    (l.ordered ((l.imageFace f).toOrderHom ((l.restrict f).projection.toOrderHom i))).val
  rw [ordered_projection, ordered_imageFace, ordered_projection]
  rfl

end Labeling

/-- Labeled simplices with simplicial operators acting on the ordered image. -/
def simplicial (K : SSet.{u}) : SSet.{u} where
  obj m := Σ l : Labeling m.unop, K.obj (op l.shape)
  map f := ↾fun z => ⟨z.1.restrict f.unop, K.map (z.1.imageFace f.unop).op z.2⟩
  map_id m := by
    apply ConcreteCategory.hom_ext
    rintro ⟨l, x⟩
    change @Sigma.mk _ (fun l => K.obj (op l.shape)) l
      (K.map (l.imageFace (𝟙 m.unop)).op x) = ⟨l, x⟩
    refine congrArg (@Sigma.mk _ (fun l => K.obj (op l.shape)) l) ?_
    exact (congrArg (fun a : l.shape ⟶ l.shape => K.map a.op x) (Labeling.imageFace_id l)).trans
      (ConcreteCategory.congr_hom (K.map_id (op l.shape)) x)
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    rintro ⟨l, x⟩
    change @Sigma.mk _ (fun l => K.obj (op l.shape)) ((l.restrict f.unop).restrict g.unop)
        (K.map (l.imageFace (g.unop ≫ f.unop)).op x) =
      ⟨(l.restrict f.unop).restrict g.unop,
        K.map ((l.restrict f.unop).imageFace g.unop).op (K.map (l.imageFace f.unop).op x)⟩
    refine congrArg (@Sigma.mk _ (fun l => K.obj (op l.shape))
      ((l.restrict f.unop).restrict g.unop)) ?_
    exact (congrArg (fun a : ((l.restrict f.unop).restrict g.unop).shape ⟶ l.shape =>
      K.map a.op x) (Labeling.imageFace_comp l g.unop f.unop)).trans
      (ConcreteCategory.congr_hom (K.map_comp (l.imageFace f.unop).op
        ((l.restrict f.unop).imageFace g.unop).op) x)

/-- The labeled resolution as an endofunctor of simplicial sets. -/
def functor : SSet.{u} ⥤ SSet.{u} where
  obj K := simplicial K
  map {X Y} a :=
    { app m := ↾fun z => ⟨z.1, a.app (op z.1.shape) z.2⟩
      naturality m n f := by
        apply ConcreteCategory.hom_ext
        rintro ⟨l, x⟩
        exact congrArg (@Sigma.mk _ (fun l => Y.obj (op l.shape)) (l.restrict f.unop))
          (NatTrans.naturality_apply a (l.imageFace f.unop).op x) }
  map_id K := by rfl
  map_comp a b := by rfl

/-- Forget the labels by acting on the original simplex along the ordered quotient. -/
def counit : functor.{u} ⟶ 𝟭 SSet.{u} where
  app K :=
    { app m := ↾fun (z : Σ l : Labeling m.unop, K.obj (op l.shape)) => K.map z.1.projection.op z.2
      naturality m n f := by
        apply ConcreteCategory.hom_ext
        rintro ⟨l, x⟩
        change K.map (l.restrict f.unop).projection.op (K.map (l.imageFace f.unop).op x) =
          K.map f (K.map l.projection.op x)
        rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp]
        change K.map ((l.restrict f.unop).projection ≫ l.imageFace f.unop).op x =
          K.map (f.unop ≫ l.projection).op x
        rw [Labeling.projection_naturality] }
  naturality K L a := by
    apply NatTrans.ext
    funext m
    apply ConcreteCategory.hom_ext
    rintro ⟨l, x⟩
    exact (NatTrans.naturality_apply a l.projection.op x).symm


/-- The zero-labeled lift of a vertex of the original simplicial set. -/
def vertex {K : SSet.{u}} (x : K _⦋0⦌) : (functor.obj K) _⦋0⦌ :=
  ⟨Labeling.constant ⦋0⦌ 0, K.map (eqToHom (Labeling.shape_constant ⦋0⦌ 0)).op x⟩

@[simp]
theorem counit_vertex {K : SSet.{u}} (x : K _⦋0⦌) :
    (counit.app K).app (op ⦋0⦌) (vertex x) = x := by
  let l : Labeling ⦋0⦌ := Labeling.constant ⦋0⦌ 0
  let p : l.shape ⟶ ⦋0⦌ := eqToHom (Labeling.shape_constant ⦋0⦌ 0)
  have h : l.projection ≫ p = 𝟙 _ :=
    SimplexCategory.Hom.ext_zero_left _ _ ((show Subsingleton (Fin 1) from inferInstance).elim _ _)
  change K.map l.projection.op (K.map p.op x) = x
  rw [← Functor.map_comp_apply, ← op_comp, h, op_id, K.map_id]
  rfl

@[simp]
theorem map_vertex {K L : SSet.{u}} (f : K ⟶ L) (x : K _⦋0⦌) :
    (functor.map f).app (op ⦋0⦌) (vertex x) = vertex (f.app (op ⦋0⦌) x) := by
  exact congrArg (Sigma.mk (Labeling.constant ⦋0⦌ 0))
    (NatTrans.naturality_apply f (eqToHom (Labeling.shape_constant ⦋0⦌ 0)).op x)

instance : functor.{u}.PreservesMonomorphisms where
  preserves a ha := by
    let : Mono a := ha
    rw [NatTrans.mono_iff_mono_app]
    intro m
    rw [mono_iff_injective]
    rintro ⟨l, x⟩ ⟨l', x'⟩ h
    have hl : l = l' := congrArg Sigma.fst h
    subst l'
    have hxx : a.app (op l.shape) x = a.app (op l.shape) x' := eq_of_heq ((Sigma.mk.inj_iff.mp h).2)
    exact congrArg (Sigma.mk l)
      ((mono_iff_injective _).mp ((NatTrans.mono_iff_mono_app a).mp inferInstance _) hxx)

private def fiberCocone {J : Type v} [Category.{w} J] {F : J ⥤ SSet.{u}}
    {m : SimplexCategoryᵒᵖ} (l : Labeling m.unop)
    (s : Cocone (F ⋙ (functor ⋙ (evaluation _ (Type u)).obj m))) :
    Cocone (F ⋙ (evaluation _ (Type u)).obj (op l.shape)) where
  pt := s.pt
  ι :=
    { app j := ↾fun x => s.ι.app j ⟨l, x⟩
      naturality j k f := by
        apply ConcreteCategory.hom_ext
        intro x
        exact ConcreteCategory.congr_hom (s.ι.naturality f) ⟨l, x⟩ }

private theorem preservesColimit_evaluation {J : Type v} [Category.{w} J]
    (F : J ⥤ SSet.{u}) (m : SimplexCategoryᵒᵖ) :
    PreservesColimit F (functor ⋙ (evaluation _ (Type u)).obj m) where
  preserves {c} hc := by
    let h (l : Labeling m.unop) := isColimitOfPreserves ((evaluation _ (Type u)).obj (op l.shape)) hc
    refine ⟨
      { desc := fun s => ↾fun (z : Σ l : Labeling m.unop, c.pt.obj (op l.shape)) =>
          (h z.1).desc (fiberCocone z.1 s) z.2
        fac := ?_
        uniq := ?_ }⟩
    · intro s j
      apply ConcreteCategory.hom_ext
      rintro ⟨l, x⟩
      exact ConcreteCategory.congr_hom ((h l).fac (fiberCocone l s) j) x
    · intro s a ha
      apply ConcreteCategory.hom_ext
      rintro ⟨l, x⟩
      let a' : c.pt.obj (op l.shape) ⟶ s.pt := ↾fun y => a ⟨l, y⟩
      have h' := (h l).uniq (fiberCocone l s) a' (fun j => by
        apply ConcreteCategory.hom_ext
        intro y
        exact ConcreteCategory.congr_hom (ha j) ⟨l, y⟩)
      exact ConcreteCategory.congr_hom h' x

instance : PreservesColimitsOfSize.{w, v} functor.{u} :=
  preservesColimits_of_evaluation _ fun m => ⟨fun {_} _ => ⟨fun {F} => preservesColimit_evaluation F m⟩⟩

end

end HigherToposTheory.LabeledSimplicialResolution
