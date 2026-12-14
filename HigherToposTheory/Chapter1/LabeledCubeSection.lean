module

public import HigherToposTheory.Chapter1.LabeledSimplicialResolution
public import HigherToposTheory.Chapter1.CubicalBoundaryLifting

/-!
# Cardinality labels on Boolean cubes

A chain of subsets with a repeated cardinality repeats the corresponding
vertex. It therefore descends along the quotient to its ordered set of labels.
The section on a subcomplex uses the very same labels as the ambient cube.
-/

public section

open CategoryTheory SSet Opposite
open scoped Simplicial

universe u

namespace HigherToposTheory.LabeledSimplicialResolution

noncomputable section

variable {d : ℕ} {m : SimplexCategoryᵒᵖ} {K L : SSet.{u}}

/-- A Boolean vertex receives the number of its present coordinates. -/
def cubeLabels (x : (simplicialCube.{u} d).obj m) : Labeling m.unop :=
  ⟨fun j => (x.obj j).ncard, fun _ _ h => Set.ncard_le_ncard (leOfHom (x.map (homOfLE h)))⟩

theorem cubeLabels_apply (x : (simplicialCube.{u} d).obj m) (j : Fin (m.unop.len + 1)) :
    cubeLabels x j = (x.obj j).ncard := by rfl

private theorem projection_split {n : SimplexCategory} (l : Labeling n) :
    IsSplitEpi l.projection := by
  have : Epi l.projection := by
    rw [SimplexCategory.epi_iff_surjective]
    intro j
    obtain ⟨i, hi⟩ := (l.mem_labels _).mp (l.ordered j).prop
    refine ⟨i, l.ordered.injective (Subtype.ext ?_)⟩
    rw [Labeling.ordered_projection, hi]
  exact isSplitEpi_of_epi _

private def chooseIndex {n : SimplexCategory} (l : Labeling n) : l.shape ⟶ n :=
  @section_ _ _ _ _ l.projection (projection_split l)

private theorem chooseIndex_projection {n : SimplexCategory} (l : Labeling n) :
    chooseIndex l ≫ l.projection = 𝟙 _ :=
  @IsSplitEpi.id _ _ _ _ l.projection (projection_split l)

/-- The label and the projected simplex determine a labeled simplex. -/
theorem labeledSimplex_ext {x y : (functor.obj K).obj m}
    (labels : x.1 = y.1) (proj : (counit.app K).app m x = (counit.app K).app m y) :
    x = y := by
  obtain ⟨l, x⟩ := x
  obtain ⟨l', y⟩ := y
  change l = l' at labels
  subst l'
  change K.map l.projection.op x = K.map l.projection.op y at proj
  have h := congrArg (K.map (chooseIndex l).op) proj
  simp only [← K.map_comp_apply, ← op_comp, chooseIndex_projection, op_id, K.map_id] at h
  exact congrArg (@Sigma.mk _ (fun a : Labeling m.unop => K.obj (op a.shape)) l) h

private theorem chain_eq (x : (simplicialCube.{u} d).obj m) {i j : Fin (m.unop.len + 1)}
    (h : cubeLabels x i = cubeLabels x j) : x.obj i = x.obj j := by
  rcases le_total i j with e | e
  · exact Set.eq_of_subset_of_ncard_le (leOfHom (x.map (homOfLE e))) (le_of_eq h.symm)
  · exact (Set.eq_of_subset_of_ncard_le (leOfHom (x.map (homOfLE e))) (le_of_eq h)).symm

variable (i : K ⟶ simplicialCube d) [Mono i]

private def labelSimplex (x : K.obj m) : (functor.obj K).obj m :=
  let l := cubeLabels (i.app m x)
  ⟨l, K.map (chooseIndex l).op x⟩

private theorem project_labelSimplex (x : K.obj m) :
    (counit.app K).app m (labelSimplex i x) = x := by
  let y := i.app m x
  let l := cubeLabels y
  change K.map l.projection.op (K.map (chooseIndex l).op x) = x
  rw [← K.map_comp_apply, ← op_comp]
  apply (mono_iff_injective (i.app m)).mp inferInstance
  rw [NatTrans.naturality_apply]
  apply CategoryTheory.Functor.ext
  case h_map => intro _ _ _; apply Subsingleton.elim
  case h_obj =>
    intro j
    change y.obj ((chooseIndex l).toOrderHom (l.projection.toOrderHom j)) = y.obj j
    apply chain_eq
    change l ((chooseIndex l).toOrderHom (l.projection.toOrderHom j)) = l j
    have e := congrArg (fun f : l.shape ⟶ l.shape =>
      f.toOrderHom (l.projection.toOrderHom j)) (chooseIndex_projection l)
    rw [← l.ordered_projection ((chooseIndex l).toOrderHom (l.projection.toOrderHom j))]
    change (l.ordered ((chooseIndex l ≫ l.projection).toOrderHom (l.projection.toOrderHom j))).val = _
    rw [e]
    exact l.ordered_projection j

/-- Label any embedded simplicial subobject by the cardinalities in the cube. -/
def cubeSection : K ⟶ functor.obj K where
  app _ := ↾fun x => labelSimplex i x
  naturality m n f := by
    apply ConcreteCategory.hom_ext
    intro x
    apply labeledSimplex_ext
    · change cubeLabels (i.app n (K.map f x)) = (cubeLabels (i.app m x)).restrict f.unop
      rw [NatTrans.naturality_apply]
      rfl
    · change (counit.app K).app n (labelSimplex i (K.map f x)) =
        (counit.app K).app n ((functor.obj K).map f (labelSimplex i x))
      rw [NatTrans.naturality_apply, project_labelSimplex, project_labelSimplex]
      rfl

@[reassoc (attr := simp)]
theorem cubeSection_counit : cubeSection i ≫ counit.app K = 𝟙 K := by
  ext m x
  exact project_labelSimplex i x

theorem cubeSection_label (x : K.obj m) (j : Fin (m.unop.len + 1)) :
    ((cubeSection i).app m x).1 j = ((i.app m x).obj j).ncard := by rfl

/-- Nested subcomplexes, in particular faces of the boundary, use identical labels. -/
@[reassoc]
theorem cubeSection_naturality (j : L ⟶ simplicialCube d) [Mono j] (f : K ⟶ L)
    (h : f ≫ j = i) : cubeSection i ≫ functor.map f = f ≫ cubeSection j := by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro x
  apply labeledSimplex_ext
  · change cubeLabels (i.app m x) = cubeLabels (j.app m (f.app m x))
    rw [← h]
    rfl
  · have eq := ConcreteCategory.congr_hom
      (NatTrans.congr_app (counit.naturality f) m) (labelSimplex i x)
    change (counit.app L).app m ((functor.map f).app m (labelSimplex i x)) =
      f.app m ((counit.app K).app m (labelSimplex i x)) at eq
    change (counit.app L).app m ((functor.map f).app m (labelSimplex i x)) =
      (counit.app L).app m (labelSimplex j (f.app m x))
    rw [eq, project_labelSimplex, project_labelSimplex]

end

end HigherToposTheory.LabeledSimplicialResolution
