module

public import HigherToposTheory.Chapter2.ExtendibleSkeletalDiagrams
public import HigherToposTheory.Chapter2.SkeletalCellGluing
import HigherToposTheory.Chapter2.EquivalenceCylinderBoundaryReduction
import HigherToposTheory.Chapter2.MinimalModels
public import HigherToposTheory.Chapter2.NCategoryCharacterizations
import LeanFormalizations.Quasicategories.HomotopyPullbackConservativity

/-!
# The homotopy n-category

HTT Proposition 2.3.4.12, April 2017, printed pp. 110–111.
For a positive integer `n` and a quasicategory `C`, the simplices of the
representing simplicial set are the classes on the corresponding standard
simplices. Here Mathlib's `K.skeleton n` is generated in dimensions strictly
below `n`.

To reconstruct a diagram, use the unique lower-dimensional values and
choose representatives on the nondegenerate `n`-simplices. Glue these to the
lower skeleton. The resulting attaching diagram for each `(n + 1)`-simplex
is homotopic to an extendible one. Transferring the filling across this
homotopy proves extendibility on the next skeleton.

The representing simplicial set satisfies the unique higher inner horn
criterion for an `n`-category. The canonical map is an isomorphism on
`n`-categories, and precomposition with it induces an isomorphism of the
functor simplicial sets into any `n`-category.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst)
open MonoidalClosed
open LeanFormalizations.Quasicategories
open HigherToposTheory.EquivalenceCylinderBoundaryReduction
open scoped Simplicial

noncomputable section

universe u

namespace HigherToposTheory

private theorem simplexMap_comp (X : SSet.{u}) {p q r : SimplexCategory}
    (a : p ⟶ q) (b : q ⟶ r) (x : X.obj (op r)) :
    X.map (a ≫ b).op x = X.map a.op (X.map b.op x) := by
  rw [op_comp, Functor.map_comp]
  rfl

/-- Data on simplices below dimension `d`, natural for maps between those dimensions. -/
structure RestrictedSimplexAssignment (d : ℕ) (K C : SSet.{u}) where
  val : ∀ p : ℕ, p < d → K _⦋p⦌ → C _⦋p⦌
  naturality : ∀ {p q : ℕ} (hp : p < d) (hq : q < d) (a : ⦋p⦌ ⟶ ⦋q⦌)
      (y : K _⦋q⦌), val p hp (K.map a.op y) = C.map a.op (val q hq y)

namespace RestrictedSimplexAssignment

variable {d : ℕ} {K C : SSet.{u}} (D : RestrictedSimplexAssignment d K C)

private theorem presentation_value {p q r : ℕ} (hq : q < d) (hr : r < d)
    (e : ⦋p⦌ ⟶ ⦋q⦌) [Epi e] (z : K.nonDegenerate q)
    (a : ⦋p⦌ ⟶ ⦋r⦌) (y : K _⦋r⦌) (he : K.map e.op z.val = K.map a.op y) :
    C.map e.op (D.val q hq z.val) = C.map a.op (D.val r hr y) := by
  let j := image a
  let s : ⦋p⦌ ⟶ j := factorThruImage a
  let i : j ⟶ ⦋r⦌ := image.ι a
  have ha : s ≫ i = a := image.fac a
  have hj : j.len < d := (SimplexCategory.len_le_of_mono i).trans_lt hr
  induction j using SimplexCategory.rec with
  | _ m =>
    obtain ⟨k, t, ht, v, hv⟩ := K.exists_nonDegenerate (K.map i.op y)
    have hk : k < d := (SimplexCategory.len_le_of_epi t).trans_lt hj
    have hs : K.map (s ≫ t).op v.val = K.map a.op y := by
      rw [← ha, simplexMap_comp, simplexMap_comp, ← hv]
    have hdim := K.unique_nonDegenerate_dim _ e z rfl (s ≫ t) v (he.trans hs.symm)
    subst k
    have hmap := K.unique_nonDegenerate_map _ e z rfl (s ≫ t) v (he.trans hs.symm)
    have hz := K.unique_nonDegenerate_simplex _ e z rfl (s ≫ t) v (he.trans hs.symm)
    rw [hmap, simplexMap_comp, hz, ← D.naturality (q := q) (by exact hj) hq t, ← hv]
    have hiy := D.naturality (p := (image a).len) (q := r) hj hr i y
    exact (congrArg (fun c ↦ C.map s.op c) hiy).trans
      (by rw [← simplexMap_comp, ha])

private theorem exists_value {p : ℕ} (x : (K.skeleton d : SSet.{u}) _⦋p⦌) :
    ∃ c : C _⦋p⦌, ∀ {q : ℕ} (hq : q < d) (a : ⦋p⦌ ⟶ ⦋q⦌) (y : K _⦋q⦌),
      x.val = K.map a.op y → c = C.map a.op (D.val q hq y) := by
  obtain ⟨q, e, he, z, hz⟩ := (K.skeleton d : SSet.{u}).exists_nonDegenerate x
  let y : K.nonDegenerate q := ⟨z.val.val,
    ((K.skeleton d).mem_nonDegenerate_iff z.val).1 z.prop⟩
  have hq : q < d := (K.mem_skeleton_obj_iff_of_nonDegenerate y d).1 z.val.prop
  have hval : x.val = K.map e.op y.val := congrArg Subtype.val hz
  exact ⟨C.map e.op (D.val q hq y.val), fun {_} hq' a z' h ↦
    D.presentation_value hq hq' e y a z' (hval.symm.trans h)⟩

private def value {p : ℕ} (x : (K.skeleton d : SSet.{u}) _⦋p⦌) : C _⦋p⦌ :=
  (D.exists_value x).choose

private theorem value_eq {p q : ℕ} (x : (K.skeleton d : SSet.{u}) _⦋p⦌)
    (hq : q < d) (a : ⦋p⦌ ⟶ ⦋q⦌) (y : K _⦋q⦌) (h : x.val = K.map a.op y) :
    D.value x = C.map a.op (D.val q hq y) :=
  (D.exists_value x).choose_spec hq a y h

/-- Extend natural data on low-dimensional simplices uniquely to the skeleton they generate. -/
def desc : (K.skeleton d : SSet.{u}) ⟶ C where
  app p := by
    obtain ⟨p⟩ := p
    induction p using SimplexCategory.rec with
    | _ p => exact TypeCat.ofHom (D.value (p := p))
  naturality p q f := by
    obtain ⟨p⟩ := p
    obtain ⟨q⟩ := q
    induction p using SimplexCategory.rec with
    | _ p =>
      induction q using SimplexCategory.rec with
      | _ q =>
        ext x
        change D.value ((K.skeleton d : SSet.{u}).map f x) = C.map f (D.value x)
        obtain ⟨r, a, ha, y, hy⟩ := (K.skeleton d : SSet.{u}).exists_nonDegenerate x
        let z : K.nonDegenerate r :=
          ⟨y.val.val, ((K.skeleton d).mem_nonDegenerate_iff y.val).1 y.prop⟩
        have hr := (K.mem_skeleton_obj_iff_of_nonDegenerate z d).1 y.val.prop
        have h : x.val = K.map a.op z.val := congrArg Subtype.val hy
        have hf : ((K.skeleton d : SSet.{u}).map f x).val =
            K.map (f.unop ≫ a).op z.val := by
          change K.map f x.val = _
          rw [h, simplexMap_comp]
          rfl
        rw [D.value_eq _ hr _ _ hf, D.value_eq _ hr _ _ h, simplexMap_comp]
        rfl

@[simp]
theorem desc_app {p : ℕ} (hp : p < d) (x : K _⦋p⦌) :
    D.desc.app (op ⦋p⦌) ⟨x, K.mem_skeleton x hp⟩ = D.val p hp x := by
  change D.value _ = _
  have h : x = K.map (𝟙 ⦋p⦌).op x := by simp
  rw [D.value_eq _ hp _ _ h]
  simp

end RestrictedSimplexAssignment

/-- Low-dimensional simplices detect equality out of the simplicial set they generate. -/
private theorem hom_ext_below {d : ℕ} {K C : SSet.{u}} {f g : K ⟶ C}
    (hK : ∀ p : ℕ, K.nonDegenerate p → p < d)
    (h : ∀ (p : ℕ) (_ : p < d) (x : K _⦋p⦌),
      f.app (op ⦋p⦌) x = g.app (op ⦋p⦌) x) : f = g := by
  apply SSet.hom_ext
  rintro ⟨p⟩
  induction p using SimplexCategory.rec with
  | _ p =>
    ext x
    obtain ⟨q, a, _, y, rfl⟩ := K.exists_nonDegenerate x
    change f.app _ (K.map a.op y.val) = g.app _ (K.map a.op y.val)
    rw [f.naturality_apply, g.naturality_apply, h q (hK q y)]

/-- The simplicial set of extendible skeletal diagram classes on standard simplices. -/
def skeletalHomotopyCategory (n : ℕ) (C : SSet.{u}) [C.Quasicategory] : SSet.{u} where
  obj m := SkeletalDiagramClasses n (stdSimplex.obj m.unop) C
  map a := TypeCat.ofHom (restrictSkeletalDiagramClasses (stdSimplex.map a.unop))
  map_id m := by
    ext x
    change restrictSkeletalDiagramClasses (stdSimplex.map (𝟙 m.unop)) x = x
    exact (congrArg (fun a ↦ restrictSkeletalDiagramClasses a x)
      (stdSimplex.{u}.map_id m.unop)).trans (restrictSkeletalDiagramClasses_id x)
  map_comp a b := by
    ext x
    change restrictSkeletalDiagramClasses (stdSimplex.map (b.unop ≫ a.unop)) x =
      restrictSkeletalDiagramClasses (stdSimplex.map b.unop)
        (restrictSkeletalDiagramClasses (stdSimplex.map a.unop) x)
    rw [Functor.map_comp, restrictSkeletalDiagramClasses_comp]

private theorem simplex_yonedaEquiv_map {K : SSet.{u}} {p q : SimplexCategory}
    (a : p ⟶ q) (x : K.obj (op q)) :
    SSet.yonedaEquiv.symm (K.map a.op x) = stdSimplex.map a ≫ SSet.yonedaEquiv.symm x := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, ← yonedaEquiv_naturality, Equiv.apply_symm_apply]

/-- Restrict a global skeletal diagram class to every simplex of its source. -/
def skeletalClassMap {n : ℕ} {K C : SSet.{u}} [C.Quasicategory]
    (f : SkeletalDiagramClasses n K C) : K ⟶ skeletalHomotopyCategory n C where
  app m := TypeCat.ofHom fun x ↦ restrictSkeletalDiagramClasses (SSet.yonedaEquiv.symm x) f
  naturality p q a := by
    ext x
    change restrictSkeletalDiagramClasses (SSet.yonedaEquiv.symm (K.map a x)) f =
      restrictSkeletalDiagramClasses (stdSimplex.map a.unop)
        (restrictSkeletalDiagramClasses (SSet.yonedaEquiv.symm x) f)
    rw [← restrictSkeletalDiagramClasses_comp, ← simplex_yonedaEquiv_map]
    rfl

theorem skeletalClassMap_naturality {n : ℕ} {K L C : SSet.{u}} [C.Quasicategory]
    (a : K ⟶ L) (f : SkeletalDiagramClasses n L C) :
    skeletalClassMap (restrictSkeletalDiagramClasses a f) = a ≫ skeletalClassMap f := by
  ext p x
  change restrictSkeletalDiagramClasses (SSet.yonedaEquiv.symm x) (restrictSkeletalDiagramClasses a f) =
    restrictSkeletalDiagramClasses (SSet.yonedaEquiv.symm (a.app p x)) f
  rw [← restrictSkeletalDiagramClasses_comp, yonedaEquiv_symm_comp]

private def simplexTop (p : ℕ) : (Δ[p] : SSet.{u}) _⦋p⦌ := SSet.yonedaEquiv (𝟙 _)

private theorem simplexTop_map {p q : ℕ} (a : ⦋p⦌ ⟶ ⦋q⦌) :
    (stdSimplex.map a).app (op ⦋p⦌) (simplexTop p) =
      (Δ[q] : SSet.{u}).map a.op (simplexTop q) := by
  unfold simplexTop
  rw [← yonedaEquiv_comp, yonedaEquiv_naturality, Category.comp_id, Category.id_comp]

private def evalDiagram {n p : ℕ} {K C : SSet.{u}} (f : ExtendibleSkeletalDiagram n K C)
    (hp : p ≤ n) (x : K _⦋p⦌) : C _⦋p⦌ :=
  f.val.app (op ⦋p⦌) ⟨x, K.mem_skeleton x (Nat.lt_succ_of_le hp)⟩

private theorem evalDiagram_congr {n p : ℕ} {K C : SSet.{u}} [C.Quasicategory]
    {f g : ExtendibleSkeletalDiagram n K C} (h : f.classOf = g.classOf)
    (hp : p < n) (x : K _⦋p⦌) :
    evalDiagram f hp.le x = evalDiagram g hp.le x := by
  have hr := (IsHomotopicRelOver.restrict_tgt ((ExtendibleSkeletalDiagram.classOf_eq_iff f g).1 h)).symm
  exact congrArg (fun a : (K.skeleton n : SSet.{u}) ⟶ C ↦
    a.app (op ⦋p⦌) ⟨x, K.mem_skeleton x hp⟩) hr

private theorem evalDiagram_restrict {n p : ℕ} {K L C : SSet.{u}} (a : K ⟶ L)
    (f : ExtendibleSkeletalDiagram n L C) (hp : p ≤ n) (x : K _⦋p⦌) :
    evalDiagram (f.restrict a) hp x = evalDiagram f hp (a.app (op ⦋p⦌) x) := by
  unfold evalDiagram
  rw [ExtendibleSkeletalDiagram.restrict_val]
  change f.val.app _ ((mapSkeleton a (n + 1)).app _ _) = _
  exact congrArg (fun y ↦ f.val.app (op ⦋p⦌) y) (Subtype.ext (mapSkeleton_app a _ _ _))

private theorem evalDiagram_naturality {n p q : ℕ} {K C : SSet.{u}}
    (f : ExtendibleSkeletalDiagram n K C) (hp : p ≤ n) (hq : q ≤ n)
    (a : ⦋p⦌ ⟶ ⦋q⦌) (x : K _⦋q⦌) :
    evalDiagram f hp (K.map a.op x) = C.map a.op (evalDiagram f hq x) :=
  (f.val.naturality_apply a.op) ⟨x, K.mem_skeleton x (Nat.lt_succ_of_le hq)⟩

private def simplexRepresentative {n p : ℕ} {K C : SSet.{u}} [C.Quasicategory]
    (F : K ⟶ skeletalHomotopyCategory n C) (x : K _⦋p⦌) :
    ExtendibleSkeletalDiagram n (Δ[p] : SSet.{u}) C :=
  (F.app (op ⦋p⦌) x).out

private theorem simplexRepresentative_class {n p : ℕ} {K C : SSet.{u}} [C.Quasicategory]
    (F : K ⟶ skeletalHomotopyCategory n C) (x : K _⦋p⦌) :
    (simplexRepresentative F x).classOf = F.app (op ⦋p⦌) x := Quotient.out_eq _

private theorem simplexRepresentative_naturality {n p q : ℕ} {K C : SSet.{u}} [C.Quasicategory]
    (F : K ⟶ skeletalHomotopyCategory n C) (a : ⦋p⦌ ⟶ ⦋q⦌) (x : K _⦋q⦌) :
    (simplexRepresentative F (K.map a.op x)).classOf =
      ((simplexRepresentative F x).restrict (stdSimplex.map a)).classOf := by
  rw [simplexRepresentative_class]
  have h := F.naturality_apply a.op x
  change F.app _ (K.map a.op x) = restrictSkeletalDiagramClasses (stdSimplex.map a) (F.app _ x) at h
  rw [h, ← simplexRepresentative_class F x, restrictSkeletalDiagramClasses_classOf]

/-- Compatible simplex classes give a canonical diagram on the skeleton
in dimensions where the equivalence relation fixes all values. -/
private def lowerSkeletalDiagram {n : ℕ} {K C : SSet.{u}} [C.Quasicategory]
    (F : K ⟶ skeletalHomotopyCategory n C) : (K.skeleton n : SSet.{u}) ⟶ C :=
  RestrictedSimplexAssignment.desc
    { val := fun p hp x ↦ evalDiagram (simplexRepresentative F x) hp.le (simplexTop p)
      naturality := fun hp hq a x ↦ by
        rw [evalDiagram_congr (simplexRepresentative_naturality F a x) hp,
          evalDiagram_restrict, simplexTop_map, evalDiagram_naturality _ hp.le hq.le] }

private theorem skeleton_nonDegenerate_lt {K : SSet.{u}} {d p : ℕ}
    (x : (K.skeleton d : SSet.{u}).nonDegenerate p) : p < d :=
  (K.mem_skeleton_obj_iff_of_nonDegenerate
    ⟨x.val.val, ((K.skeleton d).mem_nonDegenerate_iff x.val).1 x.prop⟩ d).1 x.val.prop

private def standardTopCell (d : ℕ) : (Δ[d] : SSet.{u}).nonDegenerate d :=
  ⟨simplexTop d, stdSimplex.objEquiv_symm_id_mem_nonDegenerate d⟩

private theorem standardTopCell_map {d : ℕ} {K : SSet.{u}} (x : K.nonDegenerate d) :
    skeletalCell (standardTopCell d) ≫ mapSkeleton (SSet.yonedaEquiv.symm x.val) (d + 1) =
      skeletalCell x := by
  apply (cancel_mono (K.skeleton (d + 1)).ι).1
  rw [Category.assoc, mapSkeleton_ι, ← Category.assoc, skeletalCell_ι, skeletalCell_ι]
  change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (𝟙 (Δ[d] : SSet.{u}))) ≫ _ = _
  rw [Equiv.symm_apply_apply, Category.id_comp]

/-- A skeletal diagram class is determined by its restrictions to simplices
of dimension at most `n`. The proof glues relative homotopies on the attached
`n`-simplices to the constant cylinder on the lower skeleton. -/
theorem skeletalDiagramClasses_ext {n : ℕ} (hn : 0 < n) {K C : SSet.{u}} [C.Quasicategory]
    {f g : SkeletalDiagramClasses n K C}
    (h : ∀ (p : ℕ) (_ : p ≤ n) (x : K _⦋p⦌),
      restrictSkeletalDiagramClasses (SSet.yonedaEquiv.symm x) f =
        restrictSkeletalDiagramClasses (SSet.yonedaEquiv.symm x) g) : f = g := by
  induction f, g using Quotient.inductionOn₂ with
  | h f g =>
    change ∀ (p : ℕ) (_ : p ≤ n) (x : K _⦋p⦌),
      restrictSkeletalDiagramClasses (SSet.yonedaEquiv.symm x) f.classOf =
        restrictSkeletalDiagramClasses (SSet.yonedaEquiv.symm x) g.classOf at h
    apply (ExtendibleSkeletalDiagram.classOf_eq_iff f g).2
    apply (isHomotopicRelOver_skeletalStep_iff hn f.val g.val).2
    constructor
    · apply hom_ext_below (d := n) fun _ x ↦ skeleton_nonDegenerate_lt x
      intro p hp x
      have hfg : (f.restrict (SSet.yonedaEquiv.symm x.val)).classOf =
          (g.restrict (SSet.yonedaEquiv.symm x.val)).classOf := by
        simpa only [restrictSkeletalDiagramClasses_classOf] using h p hp.le x.val
      have he := evalDiagram_congr hfg hp (simplexTop p)
      rw [evalDiagram_restrict, evalDiagram_restrict, simplexTop, yonedaEquiv_symm_app_id] at he
      exact he
    · intro x
      have hfg : (f.restrict (SSet.yonedaEquiv.symm x.val)).classOf =
          (g.restrict (SSet.yonedaEquiv.symm x.val)).classOf := by
        simpa only [restrictSkeletalDiagramClasses_classOf] using h n le_rfl x.val
      have hr := (ExtendibleSkeletalDiagram.classOf_eq_iff _ _).1 hfg
      have hh := IsHomotopicRelOver.precomp hr (skeletalCell (standardTopCell n))
        (skeletalCellBoundary (standardTopCell n))
        (skeletalCell_boundary (standardTopCell n))
      rw [← Category.assoc, ← skeletalCell_boundary, Category.assoc] at hh
      simp only [ExtendibleSkeletalDiagram.restrict_val, ← Category.assoc
        (skeletalCell (standardTopCell n)), standardTopCell_map] at hh
      simpa only [Category.assoc] using hh

theorem skeletalClassMap_injective {n : ℕ} (hn : 0 < n) {K C : SSet.{u}} [C.Quasicategory] :
    Function.Injective (skeletalClassMap (n := n) (K := K) (C := C)) := by
  intro f g h
  apply skeletalDiagramClasses_ext hn
  intro p hp x
  exact congrArg (fun a : K ⟶ skeletalHomotopyCategory n C ↦ a.app (op ⦋p⦌) x) h

private theorem hom_ext_below_nondegenerate {d : ℕ} {K C : SSet.{u}} {f g : K ⟶ C}
    (hK : ∀ p : ℕ, K.nonDegenerate p → p < d)
    (h : ∀ (p : ℕ) (_ : p < d) (x : K.nonDegenerate p),
      f.app (op ⦋p⦌) x.val = g.app (op ⦋p⦌) x.val) : f = g := by
  apply hom_ext_below hK
  intro p hp x
  obtain ⟨q, a, _, y, rfl⟩ := K.exists_nonDegenerate x
  rw [f.naturality_apply, g.naturality_apply, h q (hK q y)]

private theorem yonedaEquiv_app_top {K : SSet.{u}} {p : ℕ} (s : (Δ[p] : SSet.{u}) ⟶ K) :
    s.app (op ⦋p⦌) (simplexTop p) = SSet.yonedaEquiv s := by
  rw [simplexTop, ← yonedaEquiv_comp, Category.id_comp]

private theorem compare_localClass {K C : SSet.{u}} [C.Quasicategory] {n m : ℕ}
    (F : K ⟶ skeletalHomotopyCategory n C) (x : K _⦋m⦌) :
    skeletalClassMap (simplexRepresentative F x).classOf = SSet.yonedaEquiv.symm x ≫ F := by
  apply SSet.yonedaEquiv.injective
  rw [← yonedaEquiv_app_top, yonedaEquiv_comp, Equiv.apply_symm_apply]
  change restrictSkeletalDiagramClasses (SSet.yonedaEquiv.symm (simplexTop m))
    (simplexRepresentative F x).classOf = _
  rw [simplexTop, Equiv.symm_apply_apply, restrictSkeletalDiagramClasses_id, simplexRepresentative_class]

private theorem lowerSkeletalDiagram_app {K C : SSet.{u}} [C.Quasicategory] {n p : ℕ}
    (F : K ⟶ skeletalHomotopyCategory n C) (hp : p < n)
    (x : (K.skeleton n : SSet.{u}) _⦋p⦌) :
    (lowerSkeletalDiagram F).app (op ⦋p⦌) x =
      evalDiagram (simplexRepresentative F x.val) hp.le (simplexTop p) :=
  RestrictedSimplexAssignment.desc_app _ hp x.val

private theorem lowerSkeletalDiagram_naturality {K L C : SSet.{u}} [C.Quasicategory] {n : ℕ}
    (a : K ⟶ L) (F : L ⟶ skeletalHomotopyCategory n C) :
    lowerSkeletalDiagram (a ≫ F) = mapSkeleton a n ≫ lowerSkeletalDiagram F := by
  apply hom_ext_below (d := n) fun _ x ↦ skeleton_nonDegenerate_lt x
  intro p hp x
  change (lowerSkeletalDiagram (a ≫ F)).app _ x =
    (lowerSkeletalDiagram F).app _ ((mapSkeleton a n).app _ x)
  rw [lowerSkeletalDiagram_app _ hp, lowerSkeletalDiagram_app _ hp, mapSkeleton_app]
  rfl

private theorem lowerSkeletalDiagram_classMap {K C : SSet.{u}} [C.Quasicategory] {n : ℕ}
    (f : ExtendibleSkeletalDiagram n K C) :
    lowerSkeletalDiagram (skeletalClassMap f.classOf) = skeletonInclusion K n ≫ f.val := by
  apply hom_ext_below (d := n) fun _ x ↦ skeleton_nonDegenerate_lt x
  intro p hp x
  rw [lowerSkeletalDiagram_app _ hp]
  have hc : (simplexRepresentative (skeletalClassMap f.classOf) x.val).classOf =
      (f.restrict (SSet.yonedaEquiv.symm x.val)).classOf := by
    rw [simplexRepresentative_class, ← restrictSkeletalDiagramClasses_classOf]
    rfl
  rw [evalDiagram_congr hc hp, evalDiagram_restrict, simplexTop, yonedaEquiv_symm_app_id]
  rfl

private theorem standardTopCell_boundary_map {d : ℕ} {K : SSet.{u}} (x : K.nonDegenerate d) :
    skeletalCellBoundary (standardTopCell d) ≫ mapSkeleton (SSet.yonedaEquiv.symm x.val) d =
      skeletalCellBoundary x := by
  apply (cancel_mono (skeletonInclusion K d)).1
  rw [Category.assoc, ← mapSkeleton_comm, ← Category.assoc, ← skeletalCell_boundary,
    Category.assoc, standardTopCell_map, skeletalCell_boundary]

private theorem exists_glue_skeletalClasses {K C : SSet.{u}} [C.Quasicategory] {n : ℕ}
    (F : K ⟶ skeletalHomotopyCategory n C) :
    ∃ f : (K.skeleton (n + 1) : SSet.{u}) ⟶ C,
      skeletonInclusion K n ≫ f = lowerSkeletalDiagram F ∧
      ∀ x : K.nonDegenerate n, skeletalCell x ≫ f =
        skeletalCell (standardTopCell n) ≫ (simplexRepresentative F x.val).val := by
  apply exists_skeletal_extension_with_cells
  intro x
  have h := lowerSkeletalDiagram_classMap (simplexRepresentative F x.val)
  rw [compare_localClass F x.val, lowerSkeletalDiagram_naturality] at h
  rw [← Category.assoc, skeletalCell_boundary, Category.assoc, ← h,
    ← Category.assoc, standardTopCell_boundary_map]

private def fullSkeletonSection {K : SSet.{u}} (d : ℕ) [K.HasDimensionLT d] :
    K ⟶ K.skeleton d :=
  Subcomplex.lift (𝟙 K) (by
    have h : K.skeleton d = ⊤ :=
      (Subcomplex.eq_top_iff_contains_nonDegenerate _).2
        fun _ x hx ↦ K.mem_skeleton x (K.dim_lt_of_nonDegenerate ⟨x, hx⟩ d)
    rw [h]
    exact le_top)

@[reassoc]
private theorem fullSkeletonSection_ι {K : SSet.{u}} (d : ℕ) [K.HasDimensionLT d] :
    fullSkeletonSection (K := K) d ≫ (K.skeleton d).ι = 𝟙 _ := Subcomplex.lift_ι _ _

@[reassoc]
private theorem ι_fullSkeletonSection {K : SSet.{u}} (d : ℕ) [K.HasDimensionLT d] :
    (K.skeleton d).ι ≫ fullSkeletonSection (K := K) d = 𝟙 _ := by
  apply (cancel_mono (K.skeleton d).ι).1
  rw [Category.assoc, fullSkeletonSection_ι, Category.id_comp, Category.comp_id]

/-- A full diagram determines an extendible skeletal diagram. -/
def extendibleSkeletalDiagramOfMap (n : ℕ) {K C : SSet.{u}} (f : K ⟶ C) :
    ExtendibleSkeletalDiagram n K C :=
  ⟨(K.skeleton (n + 1)).ι ≫ f,
    ⟨(K.skeleton (n + 2)).ι ≫ f, Subcomplex.homOfLE_ι_assoc _ _⟩⟩

private theorem ofMap_restrict {K L C : SSet.{u}} (n : ℕ) (a : K ⟶ L) (f : L ⟶ C) :
    (extendibleSkeletalDiagramOfMap n f).restrict a = extendibleSkeletalDiagramOfMap n (a ≫ f) := by
  apply Subtype.ext
  rw [ExtendibleSkeletalDiagram.restrict_val]
  change mapSkeleton a (n + 1) ≫ (L.skeleton (n + 1)).ι ≫ f = (K.skeleton (n + 1)).ι ≫ a ≫ f
  exact mapSkeleton_ι_assoc a _ _

/-- The map to the simplicial set of classes induced by a full diagram. -/
def skeletalDiagramUnit {n : ℕ} {K C : SSet.{u}} [C.Quasicategory] (f : K ⟶ C) :
    K ⟶ skeletalHomotopyCategory n C := skeletalClassMap (extendibleSkeletalDiagramOfMap n f).classOf

theorem skeletalDiagramUnit_eq {n : ℕ} {K C : SSet.{u}} [C.Quasicategory] (f : K ⟶ C) :
    skeletalDiagramUnit (n := n) f = skeletalClassMap (extendibleSkeletalDiagramOfMap n f).classOf := by
  rfl

theorem skeletalDiagramUnit_naturality {K L C : SSet.{u}} [C.Quasicategory] {n : ℕ}
    (a : K ⟶ L) (f : L ⟶ C) : skeletalDiagramUnit (n := n) (a ≫ f) = a ≫ skeletalDiagramUnit f := by
  unfold skeletalDiagramUnit
  rw [← skeletalClassMap_naturality, restrictSkeletalDiagramClasses_classOf]
  exact congrArg (fun g : ExtendibleSkeletalDiagram n K C ↦ skeletalClassMap g.classOf)
    (ofMap_restrict n a f).symm

private theorem class_eq_of_lower {K C : SSet.{u}} [C.Quasicategory] {n : ℕ}
    [K.HasDimensionLT n] {f g : SkeletalDiagramClasses n K C}
    (h : lowerSkeletalDiagram (skeletalClassMap f) = lowerSkeletalDiagram (skeletalClassMap g)) :
    f = g := by
  induction f, g using Quotient.inductionOn₂ with
  | h f g =>
    change lowerSkeletalDiagram (skeletalClassMap f.classOf) =
      lowerSkeletalDiagram (skeletalClassMap g.classOf) at h
    rw [lowerSkeletalDiagram_classMap, lowerSkeletalDiagram_classMap] at h
    have hh : Epi (skeletonInclusion K n) := by
      have hsec : ((K.skeleton (n + 1)).ι ≫ fullSkeletonSection (K := K) n) ≫ skeletonInclusion K n =
          𝟙 _ := by
        apply (cancel_mono (K.skeleton (n + 1)).ι).1
        simp only [Category.assoc, Subcomplex.homOfLE_ι, fullSkeletonSection_ι,
          Category.comp_id, Category.id_comp]
      exact epi_of_epi_fac hsec
    have he := (cancel_epi (skeletonInclusion K n)).1 h
    exact congrArg ExtendibleSkeletalDiagram.classOf (Subtype.ext he)

private theorem map_eq_on_low {K C : SSet.{u}} [C.Quasicategory] {n : ℕ}
    {F G : K ⟶ skeletalHomotopyCategory n C} (h : lowerSkeletalDiagram F = lowerSkeletalDiagram G)
    {p : ℕ} (hp : p < n) (x : K _⦋p⦌) : F.app (op ⦋p⦌) x = G.app (op ⦋p⦌) x := by
  let : (Δ[p] : SSet.{u}).HasDimensionLT n := SSet.hasDimensionLT_of_le Δ[p] (p + 1) n hp
  rw [← simplexRepresentative_class F x, ← simplexRepresentative_class G x]
  apply class_eq_of_lower
  rw [compare_localClass, compare_localClass, lowerSkeletalDiagram_naturality,
    lowerSkeletalDiagram_naturality, h]

private theorem standardTopCell_ι {n : ℕ} :
    skeletalCell (standardTopCell n) ≫ ((Δ[n] : SSet.{u}).skeleton (n + 1)).ι = 𝟙 _ :=
  (skeletalCell_ι (standardTopCell n)).trans (Equiv.symm_apply_apply _ _)

private theorem skeletalDiagramUnit_glue {K C : SSet.{u}} [C.Quasicategory] {n : ℕ}
    (F : K ⟶ skeletalHomotopyCategory n C) (f : (K.skeleton (n + 1) : SSet.{u}) ⟶ C)
    (hf : skeletonInclusion K n ≫ f = lowerSkeletalDiagram F)
    (hc : ∀ x : K.nonDegenerate n, skeletalCell x ≫ f =
      skeletalCell (standardTopCell n) ≫ (simplexRepresentative F x.val).val) :
    skeletalDiagramUnit f = (K.skeleton (n + 1)).ι ≫ F := by
  let A := (K.skeleton (n + 1) : SSet.{u})
  let j : A ⟶ K := (K.skeleton (n + 1)).ι
  have hj : mapSkeleton j n ≫ skeletonInclusion K n = (A.skeleton n).ι := by
    apply (cancel_mono j).1
    rw [Category.assoc, Subcomplex.homOfLE_ι, mapSkeleton_ι]
  have hl : lowerSkeletalDiagram (skeletalDiagramUnit f) = lowerSkeletalDiagram (j ≫ F) := by
    rw [skeletalDiagramUnit, lowerSkeletalDiagram_classMap, lowerSkeletalDiagram_naturality, ← hf,
      ← Category.assoc, hj]
    change (skeletonInclusion A n ≫ (A.skeleton (n + 1)).ι) ≫ f = _
    rw [Subcomplex.homOfLE_ι]
  apply hom_ext_below_nondegenerate (d := n + 1) fun _ x ↦ skeleton_nonDegenerate_lt x
  intro p hp x
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ hp) with h | he
  · exact map_eq_on_low hl h x.val
  · subst p
    let z : K.nonDegenerate n := ⟨x.val.val, ((K.skeleton (n + 1)).mem_nonDegenerate_iff x.val).1 x.prop⟩
    have hcell : SSet.yonedaEquiv.symm x.val = skeletalCell z := by
      apply (cancel_mono j).1
      rw [yonedaEquiv_symm_comp, skeletalCell_ι]
      rfl
    change restrictSkeletalDiagramClasses (SSet.yonedaEquiv.symm x.val)
      (extendibleSkeletalDiagramOfMap n f).classOf = F.app _ z.val
    rw [hcell, ← simplexRepresentative_class F z.val]
    rw [restrictSkeletalDiagramClasses_classOf, ofMap_restrict, hc]
    apply congrArg ExtendibleSkeletalDiagram.classOf
    apply Subtype.ext
    change (((Δ[n] : SSet.{u}).skeleton (n + 1)).ι ≫ skeletalCell (standardTopCell n)) ≫ _ = _
    have hsec : ((Δ[n] : SSet.{u}).skeleton (n + 1)).ι ≫ skeletalCell (standardTopCell n) = 𝟙 _ := by
      apply (cancel_mono ((Δ[n] : SSet.{u}).skeleton (n + 1)).ι).1
      rw [Category.assoc, standardTopCell_ι, Category.comp_id, Category.id_comp]
    rw [hsec, Category.id_comp]

private theorem skeletalCellBoundary_ι {d : ℕ} {K : SSet.{u}} (x : K.nonDegenerate d) :
    skeletalCellBoundary x ≫ (K.skeleton d).ι = (boundary d).ι ≫ SSet.yonedaEquiv.symm x.val := by
  rw [← skeletalCell_ι x, ← Category.assoc, skeletalCell_boundary, Category.assoc,
    Subcomplex.homOfLE_ι]

/-- A representative on a shape generated in degrees at most `n + 1`
is the restriction of an actual map on that shape. -/
theorem exists_map_of_extendibleSkeletalDiagram {n : ℕ} {K C : SSet.{u}}
    [K.HasDimensionLT (n + 2)] (f : ExtendibleSkeletalDiagram n K C) :
    ∃ g : K ⟶ C, extendibleSkeletalDiagramOfMap n g = f := by
  obtain ⟨g, hg⟩ := f.prop
  refine ⟨fullSkeletonSection (n + 2) ≫ g, Subtype.ext ?_⟩
  have hs : ((K.skeleton (n + 1)).ι) ≫ fullSkeletonSection (n + 2) =
      skeletonInclusion K (n + 1) := by
    apply (cancel_mono (K.skeleton (n + 2)).ι).1
    rw [Category.assoc, fullSkeletonSection_ι, Category.comp_id, Subcomplex.homOfLE_ι]
  change (K.skeleton (n + 1)).ι ≫ fullSkeletonSection (n + 2) ≫ g = _
  rw [← Category.assoc, hs, hg]

private theorem exists_cylinder_of_class_eq {A C : SSet.{u}} [C.Quasicategory] {n : ℕ}
    [A.HasDimensionLT (n + 1)] {u v : A ⟶ C}
    (h : (extendibleSkeletalDiagramOfMap n u).classOf =
      (extendibleSkeletalDiagramOfMap n v).classOf) :
    ∃ H : (A ⊗ Δ[1]) ⟶ C, IsEquivalenceCylinder H ∧ ι₀ ≫ H = u ∧ ι₁ ≫ H = v := by
  have hr := (ExtendibleSkeletalDiagram.classOf_eq_iff _ _).1 h
  obtain ⟨H, h₀, h₁, _, _, hV⟩ := hr
  let s : A ⟶ A.skeleton (n + 1) := fullSkeletonSection (n + 1)
  have h0 : ι₀ ≫ H = (A.skeleton (n + 1)).ι ≫ u := h₀
  have h1 : ι₁ ≫ H = (A.skeleton (n + 1)).ι ≫ v := h₁
  refine ⟨(s ▷ Δ[1]) ≫ H, ?_, ?_, ?_⟩
  · apply (isEquivalenceCylinder_iff _).2
    intro x
    rw [cylinderEdge_whiskerRight]
    exact (edge_mem_equivalenceCore_iff_isIso_homMk _).1 (edge_mem_equivalenceCore_iff.2
      ((hV (s.app _ x)).nonempty_invStruct))
  · rw [ι₀_comp_assoc, h0]
    exact fullSkeletonSection_ι_assoc _ _
  · rw [ι₁_comp_assoc, h1]
    exact fullSkeletonSection_ι_assoc _ _

private theorem extendible_of_glued {K C : SSet.{u}} [C.Quasicategory] {n : ℕ}
    (hn : 0 < n) (F : K ⟶ skeletalHomotopyCategory n C)
    (f : (K.skeleton (n + 1) : SSet.{u}) ⟶ C)
    (hf : skeletalDiagramUnit f = (K.skeleton (n + 1)).ι ≫ F) :
    ∃ g : (K.skeleton (n + 2) : SSet.{u}) ⟶ C, skeletonInclusion K (n + 1) ≫ g = f := by
  apply (exists_skeletal_extension_iff f).2
  intro x
  obtain ⟨g, hg⟩ := exists_map_of_extendibleSkeletalDiagram (simplexRepresentative F x.val)
  have hlocal : skeletalDiagramUnit (n := n) g = SSet.yonedaEquiv.symm x.val ≫ F := by
    unfold skeletalDiagramUnit
    rw [hg, compare_localClass]
  have hc : skeletalDiagramUnit (n := n) ((boundary (n + 1)).ι ≫ g) =
      skeletalDiagramUnit (skeletalCellBoundary x ≫ f) := by
    rw [skeletalDiagramUnit_naturality, skeletalDiagramUnit_naturality, hlocal, hf,
      ← Category.assoc (skeletalCellBoundary x), skeletalCellBoundary_ι, Category.assoc]
  obtain ⟨H, hH, h₀, h₁⟩ := exists_cylinder_of_class_eq (skeletalClassMap_injective hn hc)
  exact (exists_extension_iff_of_equivalenceCylinder (boundary (n + 1)).ι H hH).1
    ⟨g, h₀.symm⟩ |>.imp fun _ h ↦ h.trans h₁

private theorem hom_ext_skeletalHomotopyCategory {K C : SSet.{u}} [C.Quasicategory]
    {n : ℕ} (hn : 0 < n) {F G : K ⟶ skeletalHomotopyCategory n C}
    (h : (K.skeleton (n + 1)).ι ≫ F = (K.skeleton (n + 1)).ι ≫ G) : F = G := by
  apply SSet.hom_ext
  rintro ⟨p⟩
  induction p using SimplexCategory.rec with
  | _ p =>
    ext x
    change F.app _ x = G.app _ x
    rw [← simplexRepresentative_class F x, ← simplexRepresentative_class G x]
    apply skeletalDiagramClasses_ext hn
    intro q hq y
    have hF := congrArg (fun M : (Δ[p] : SSet.{u}) ⟶ skeletalHomotopyCategory n C ↦
      M.app (op ⦋q⦌) y) (compare_localClass F x)
    have hG := congrArg (fun M : (Δ[p] : SSet.{u}) ⟶ skeletalHomotopyCategory n C ↦
      M.app (op ⦋q⦌) y) (compare_localClass G x)
    exact hF.trans ((congrArg (fun M : (K.skeleton (n + 1) : SSet.{u}) ⟶ skeletalHomotopyCategory n C ↦
      M.app (op ⦋q⦌) ⟨_, K.mem_skeleton ((SSet.yonedaEquiv.symm x).app (op ⦋q⦌) y)
        (Nat.lt_succ_of_le hq)⟩) h).trans hG.symm)

theorem skeletalClassMap_surjective {K C : SSet.{u}} [C.Quasicategory]
    {n : ℕ} (hn : 0 < n) :
    Function.Surjective (skeletalClassMap (n := n) (K := K) (C := C)) := by
  intro F
  obtain ⟨f, hf, hc⟩ := exists_glue_skeletalClasses F
  have h := skeletalDiagramUnit_glue F f hf hc
  let g : ExtendibleSkeletalDiagram n K C := ⟨f, extendible_of_glued hn F f h⟩
  refine ⟨g.classOf, hom_ext_skeletalHomotopyCategory hn ?_⟩
  rw [← skeletalClassMap_naturality, ← h]
  unfold skeletalDiagramUnit
  rw [restrictSkeletalDiagramClasses_classOf]
  apply congrArg (fun G : ExtendibleSkeletalDiagram n (K.skeleton (n + 1) : SSet.{u}) C ↦
    skeletalClassMap G.classOf)
  apply Subtype.ext
  rw [ExtendibleSkeletalDiagram.restrict_val]
  let A := (K.skeleton (n + 1) : SSet.{u})
  have hm : mapSkeleton (K.skeleton (n + 1)).ι (n + 1) = (A.skeleton (n + 1)).ι :=
    (cancel_mono (K.skeleton (n + 1)).ι).1 (mapSkeleton_ι _ _)
  change mapSkeleton (K.skeleton (n + 1)).ι (n + 1) ≫ f = _
  rw [hm]
  rfl

/-- HTT Proposition 2.3.4.12(1), for positive `n`. The displayed bijection
is natural under restriction, as witnessed by `skeletalClassMap_naturality`. -/
def skeletalDiagramClassesEquiv {K C : SSet.{u}} [C.Quasicategory]
    {n : ℕ} (hn : 0 < n) : SkeletalDiagramClasses n K C ≃ (K ⟶ skeletalHomotopyCategory n C) :=
  Equiv.ofBijective skeletalClassMap ⟨skeletalClassMap_injective hn, skeletalClassMap_surjective hn⟩

@[simp]
theorem skeletalDiagramClassesEquiv_apply {K C : SSet.{u}} [C.Quasicategory] {n : ℕ}
    (hn : 0 < n) (x : SkeletalDiagramClasses n K C) :
    skeletalDiagramClassesEquiv hn x = skeletalClassMap x := by rfl

/-- The inverse bijection takes restriction of simplicial maps to restriction of diagram classes. -/
theorem skeletalDiagramClassesEquiv_symm_naturality {K L C : SSet.{u}}
    [C.Quasicategory] {n : ℕ} (hn : 0 < n)
    (a : K ⟶ L) (F : L ⟶ skeletalHomotopyCategory n C) :
    (skeletalDiagramClassesEquiv hn).symm (a ≫ F) =
      restrictSkeletalDiagramClasses a ((skeletalDiagramClassesEquiv hn).symm F) := by
  apply (skeletalDiagramClassesEquiv hn).injective
  rw [Equiv.apply_symm_apply, skeletalDiagramClassesEquiv_apply, skeletalClassMap_naturality,
    ← skeletalDiagramClassesEquiv_apply hn, Equiv.apply_symm_apply]


/-! ### Proposition 2.3.4.12(2) -/

private theorem skeleton_hasDimensionLT (K : SSet.{u}) (d : ℕ) :
    (K.skeleton d : SSet.{u}).HasDimensionLT d := by
  constructor
  intro p hp
  apply Set.eq_univ_of_forall
  intro x
  exact (mem_degenerate_iff_notMem_nonDegenerate _ _).2
    fun hx ↦ (not_lt_of_ge hp) (skeleton_nonDegenerate_lt ⟨x, hx⟩)

private def skeletonSubcomplexSection {K : SSet.{u}} {A : K.Subcomplex} {d : ℕ}
    (h : K.skeleton d ≤ A) : (K.skeleton d : SSet.{u}) ⟶ (A : SSet.{u}).skeleton d :=
  letI := skeleton_hasDimensionLT K d
  fullSkeletonSection d ≫ mapSkeleton (Subcomplex.homOfLE h) d

@[reassoc]
private theorem skeletonSubcomplexSection_ι_ι {K : SSet.{u}} {A : K.Subcomplex} {d : ℕ}
    (h : K.skeleton d ≤ A) :
    skeletonSubcomplexSection h ≫ ((A : SSet.{u}).skeleton d).ι ≫ A.ι = (K.skeleton d).ι := by
  simp only [skeletonSubcomplexSection, Category.assoc, mapSkeleton_ι_assoc,
    Subcomplex.homOfLE_ι, fullSkeletonSection_ι_assoc]

private theorem skeletonSubcomplexSection_left {K : SSet.{u}} {A : K.Subcomplex} {d : ℕ}
    (h : K.skeleton d ≤ A) :
    mapSkeleton A.ι d ≫ skeletonSubcomplexSection h = 𝟙 _ := by
  apply (cancel_mono (((A : SSet.{u}).skeleton d).ι ≫ A.ι)).1
  rw [Category.assoc, skeletonSubcomplexSection_ι_ι, mapSkeleton_ι, Category.id_comp]

private theorem skeletonSubcomplexSection_step {K : SSet.{u}} {A : K.Subcomplex} {d : ℕ}
    (h : K.skeleton d ≤ A) (h' : K.skeleton (d + 1) ≤ A) :
    skeletonInclusion K d ≫ skeletonSubcomplexSection h' =
      skeletonSubcomplexSection h ≫ skeletonInclusion (A : SSet.{u}) d := by
  apply (cancel_mono (((A : SSet.{u}).skeleton (d + 1)).ι ≫ A.ι)).1
  rw [Category.assoc, skeletonSubcomplexSection_ι_ι, Subcomplex.homOfLE_ι,
    Category.assoc, Subcomplex.homOfLE_ι_assoc, skeletonSubcomplexSection_ι_ι]

private theorem restrictSkeletalDiagramClasses_surjective {n : ℕ} {K C : SSet.{u}} [C.Quasicategory]
    {A : K.Subcomplex} (hA : K.skeleton (n + 2) ≤ A) :
    Function.Surjective (restrictSkeletalDiagramClasses (n := n) (C := C) A.ι) := by
  intro x
  let r : ExtendibleSkeletalDiagram n (A : SSet.{u}) C := x.out
  let h : K.skeleton (n + 1) ≤ A := (K.skeleton.monotone (Nat.le_succ (n + 1))).trans hA
  obtain ⟨g, hg⟩ := r.prop
  let f : ExtendibleSkeletalDiagram n K C :=
    ⟨skeletonSubcomplexSection h ≫ r.val, ⟨skeletonSubcomplexSection hA ≫ g, by
      rw [← Category.assoc, skeletonSubcomplexSection_step h hA, Category.assoc, hg]⟩⟩
  refine ⟨f.classOf, ?_⟩
  rw [restrictSkeletalDiagramClasses_classOf, ← Quotient.out_eq x]
  apply congrArg ExtendibleSkeletalDiagram.classOf
  apply Subtype.ext
  rw [ExtendibleSkeletalDiagram.restrict_val]
  change mapSkeleton A.ι (n + 1) ≫ skeletonSubcomplexSection h ≫ r.val = _
  rw [← Category.assoc, skeletonSubcomplexSection_left h, Category.id_comp]

private theorem homotopyCategory_hornFilling {n : ℕ} (hn : 0 < n) {C : SSet.{u}} [C.Quasicategory]
    {m : ℕ} {i : Fin (m + 1)} (h₀ : 0 < i) (hₘ : i < Fin.last m)
    (a : (Λ[m, i] : SSet.{u}) ⟶ skeletalHomotopyCategory n C) :
    ∃ f : (Δ[m] : SSet.{u}) ⟶ skeletalHomotopyCategory n C, a = (horn m i).ι ≫ f := by
  by_cases hm : m ≤ n + 2
  · let : (Λ[m, i] : SSet.{u}).HasDimensionLT (n + 2) :=
      (Λ[m, i] : SSet.{u}).hasDimensionLT_of_le m (n + 2) hm
    let r : SkeletalDiagramClasses n (Λ[m, i] : SSet.{u}) C := (skeletalDiagramClassesEquiv hn).symm a
    obtain ⟨g, hg⟩ := exists_map_of_extendibleSkeletalDiagram r.out
    obtain ⟨f, hf⟩ := Quasicategory.hornFilling h₀ hₘ g
    refine ⟨skeletalDiagramUnit f, ?_⟩
    rw [← skeletalDiagramUnit_naturality, ← hf, skeletalDiagramUnit_eq, hg]
    change a = skeletalClassMap (Quotient.mk _ r.out)
    rw [Quotient.out_eq, ← skeletalDiagramClassesEquiv_apply hn]
    exact (Equiv.apply_symm_apply _ _).symm
  · obtain ⟨r, hr⟩ := restrictSkeletalDiagramClasses_surjective
      (skeleton_le_horn (by omega : n + 2 < m) i) ((skeletalDiagramClassesEquiv hn).symm a)
    refine ⟨skeletalClassMap r, ?_⟩
    rw [← skeletalClassMap_naturality, hr, ← skeletalDiagramClassesEquiv_apply hn,
      Equiv.apply_symm_apply]

/-- For positive `n`, the representing simplicial set has fillers for all inner horns. -/
theorem quasicategory_skeletalHomotopyCategory {n : ℕ} (hn : 0 < n)
    (C : SSet.{u}) [C.Quasicategory] : (skeletalHomotopyCategory n C).Quasicategory where
  hornFilling' _ _ a h₀ hₘ := homotopyCategory_hornFilling hn h₀ hₘ a

private theorem isHomotopicRelOver_of_skeletalClass_eq {n : ℕ} {K C : SSet.{u}} [C.Quasicategory]
    [K.HasDimensionLT (n + 1)] {f g : K ⟶ C}
    (h : (extendibleSkeletalDiagramOfMap n f).classOf = (extendibleSkeletalDiagramOfMap n g).classOf) :
    IsHomotopicRelOver (terminal.from C) (K.skeleton n).ι ((K.skeleton n).ι ≫ f)
      (f ≫ terminal.from C) f g := by
  have hr := (ExtendibleSkeletalDiagram.classOf_eq_iff _ _).1 h
  let s : K ⟶ K.skeleton (n + 1) := fullSkeletonSection (n + 1)
  have hs : (K.skeleton n).ι ≫ s = 𝟙 _ ≫ skeletonInclusion K n := by
    apply (cancel_mono (K.skeleton (n + 1)).ι).1
    rw [Category.assoc, fullSkeletonSection_ι, Category.comp_id, Category.id_comp,
      Subcomplex.homOfLE_ι]
  have hK := IsHomotopicRelOver.precomp hr s (𝟙 _) hs
  change IsHomotopicRelOver _ _
    (𝟙 _ ≫ skeletonInclusion K n ≫ (K.skeleton (n + 1)).ι ≫ f)
    (s ≫ (K.skeleton (n + 1)).ι ≫ f ≫ terminal.from C)
    (s ≫ (K.skeleton (n + 1)).ι ≫ f) (s ≫ (K.skeleton (n + 1)).ι ≫ g) at hK
  dsimp only [s] at hK
  simpa only [Category.id_comp, Subcomplex.homOfLE_ι_assoc, fullSkeletonSection_ι_assoc] using hK

private theorem class_eq_of_isHomotopicRelOver {n : ℕ} {K C : SSet.{u}} [C.Quasicategory]
    {f g : K ⟶ C}
    (h : IsHomotopicRelOver (terminal.from C) (K.skeleton n).ι ((K.skeleton n).ι ≫ f)
      (f ≫ terminal.from C) f g) :
    (extendibleSkeletalDiagramOfMap n f).classOf = (extendibleSkeletalDiagramOfMap n g).classOf := by
  apply (ExtendibleSkeletalDiagram.classOf_eq_iff _ _).2
  have hh := h.precomp (i' := skeletonInclusion K n) (K.skeleton (n + 1)).ι (𝟙 _)
    (by rw [Subcomplex.homOfLE_ι, Category.id_comp])
  simpa only [Category.id_comp, ExtendibleSkeletalDiagram.Rel, extendibleSkeletalDiagramOfMap,
    Subcomplex.homOfLE_ι_assoc, Category.assoc] using hh

private theorem homotopyCategory_horn_unique_succ {n : ℕ} (hn : 0 < n) {C : SSet.{u}}
    [C.Quasicategory] (i : Fin (n + 2)) (h₀ : 0 < i) (hₘ : i < Fin.last (n + 1))
    {a b : (Δ[n + 1] : SSet.{u}) ⟶ skeletalHomotopyCategory n C}
    (hab : (horn (n + 1) i).ι ≫ a = (horn (n + 1) i).ι ≫ b) : a = b := by
  let B := (Δ[n + 1] : SSet.{u})
  let A : B.Subcomplex := Λ[n + 1, i]
  let x := (skeletalDiagramClassesEquiv hn).symm a
  let y := (skeletalDiagramClassesEquiv hn).symm b
  obtain ⟨f, hf⟩ := exists_map_of_extendibleSkeletalDiagram x.out
  obtain ⟨g, hg⟩ := exists_map_of_extendibleSkeletalDiagram y.out
  have ha : skeletalDiagramUnit f = a := by
    rw [skeletalDiagramUnit_eq, hf]
    change skeletalClassMap (Quotient.mk _ x.out) = a
    rw [Quotient.out_eq, ← skeletalDiagramClassesEquiv_apply hn, Equiv.apply_symm_apply]
  have hb : skeletalDiagramUnit g = b := by
    rw [skeletalDiagramUnit_eq, hg]
    change skeletalClassMap (Quotient.mk _ y.out) = b
    rw [Quotient.out_eq, ← skeletalDiagramClassesEquiv_apply hn, Equiv.apply_symm_apply]
  have hu : skeletalDiagramUnit (n := n) (A.ι ≫ f) = skeletalDiagramUnit (A.ι ≫ g) := by
    rw [skeletalDiagramUnit_naturality, skeletalDiagramUnit_naturality, ha, hb]
    exact hab
  have hr := isHomotopicRelOver_of_skeletalClass_eq (skeletalClassMap_injective hn hu)
  obtain ⟨H, hH₀, hH₁, _, hH, _⟩ := hr
  obtain ⟨K, hK, hK₀, hK₁⟩ :=
    exists_cylinderExtension_of_innerAnodyne A.ι (innerAnodyneExtensions.horn_ι h₀ hₘ) f g H hH₀ hH₁
  have hle : B.skeleton n ≤ A := skeleton_le_horn (Nat.lt_succ_self n) i
  let j := skeletonSubcomplexSection hle
  have hj : j ≫ ((A : SSet.{u}).skeleton n).ι ≫ A.ι = (B.skeleton n).ι :=
    skeletonSubcomplexSection_ι_ι hle
  have hc : ((B.skeleton n).ι ▷ Δ[1]) ≫ K = fst _ _ ≫ (B.skeleton n).ι ≫ f := by
    rw [← hj, comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc, hK, hH,
      CartesianMonoidalCategory.whiskerRight_fst_assoc]
    simp only [Category.assoc]
  have hrel : IsHomotopicRelOver (terminal.from C) (B.skeleton n).ι ((B.skeleton n).ι ≫ f)
      (f ≫ terminal.from C) f g := by
    refine ⟨K, hK₀, hK₁, terminal.hom_ext _ _, hc, fun v ↦ ?_⟩
    let v' : (B.skeleton n : SSet.{u}) _⦋0⦌ := ⟨v, B.mem_skeleton v hn⟩
    have hv : (B.skeleton n).ι.app _ v' = v := rfl
    rw [← hv, ← cylinderEdge_whiskerRight, hc, cylinderEdge_fst]
    exact isFiberEquivalence_σ _ _
  rw [← ha, ← hb, skeletalDiagramUnit_eq, skeletalDiagramUnit_eq, class_eq_of_isHomotopicRelOver hrel]

/-- HTT Proposition 2.3.4.12(2), proved by the unique higher inner horn criterion. -/
theorem isNCategory_skeletalHomotopyCategory {n : ℕ} (hn : 0 < n)
    (C : SSet.{u}) [C.Quasicategory] : IsNCategory (n : ℤ) (skeletalHomotopyCategory n C) := by
  let : (skeletalHomotopyCategory n C).Quasicategory := quasicategory_skeletalHomotopyCategory hn C
  apply (isNCategory_iff_existsUnique_innerHornFiller (by exact_mod_cast hn)).2
  intro m hm i h₀ hₘ f₀
  obtain ⟨f, hf⟩ := Quasicategory.hornFilling h₀ hₘ f₀
  refine ⟨f, hf.symm, fun g hg ↦ ?_⟩
  have he := hg.trans hf
  rcases eq_or_lt_of_le (show n + 1 ≤ m by omega) with e | hm'
  · subst m
    exact homotopyCategory_horn_unique_succ hn i h₀ hₘ he
  · apply hom_ext_skeletalHomotopyCategory hn
    rw [← Subcomplex.homOfLE_ι (skeleton_le_horn hm' i), Category.assoc, Category.assoc, he]


/-! ### Proposition 2.3.4.12(3) -/

/-- The canonical map from a quasicategory to the simplicial set of its skeletal diagram classes. -/
def skeletalHomotopyUnit (n : ℕ) (C : SSet.{u}) [C.Quasicategory] :
    C ⟶ skeletalHomotopyCategory n C := skeletalDiagramUnit (𝟙 C)

theorem comp_skeletalHomotopyUnit {n : ℕ} {K C : SSet.{u}} [C.Quasicategory] (f : K ⟶ C) :
    f ≫ skeletalHomotopyUnit n C = skeletalDiagramUnit f := by
  rw [skeletalHomotopyUnit, ← skeletalDiagramUnit_naturality, Category.comp_id]

/-- In degrees at most `n + 1`, each simplex of the representing simplicial set
comes from an actual simplex of the original quasicategory. -/
theorem skeletalHomotopyUnit_surj_below {n p : ℕ} (hn : 0 < n) (hp : p ≤ n + 1)
    (C : SSet.{u}) [C.Quasicategory] :
    Function.Surjective ((skeletalHomotopyUnit n C).app (op ⦋p⦌)) := by
  intro x
  let F : (Δ[p] : SSet.{u}) ⟶ skeletalHomotopyCategory n C := SSet.yonedaEquiv.symm x
  let : (Δ[p] : SSet.{u}).HasDimensionLT (n + 2) :=
    (Δ[p] : SSet.{u}).hasDimensionLT_of_le (p + 1) (n + 2) (by omega)
  let r := (skeletalDiagramClassesEquiv hn).symm F
  obtain ⟨f, hf⟩ := exists_map_of_extendibleSkeletalDiagram r.out
  have h : f ≫ skeletalHomotopyUnit n C = F := by
    rw [comp_skeletalHomotopyUnit, skeletalDiagramUnit_eq, hf]
    change skeletalClassMap (Quotient.mk _ r.out) = F
    rw [Quotient.out_eq, ← skeletalDiagramClassesEquiv_apply hn, Equiv.apply_symm_apply]
  exact ⟨SSet.yonedaEquiv f, by rw [← yonedaEquiv_comp, h]; exact Equiv.apply_symm_apply _ _⟩

private theorem eq_of_skeletalDiagramUnit_eq {n : ℕ} {K C : SSet.{u}} [C.Quasicategory]
    (hC : IsNCategory (n : ℤ) C) {f g : K ⟶ C}
    (h : skeletalDiagramUnit (n := n) f = skeletalDiagramUnit g) (hn : 0 < n) :
    f = g := by
  apply hC.eq_of_isHomotopicRelSkeleton
  have hh := (ExtendibleSkeletalDiagram.classOf_eq_iff _ _).1 (skeletalClassMap_injective hn h)
  change IsHomotopicRelOver (terminal.from C) (skeletonInclusion K n)
    (skeletonInclusion K n ≫ (K.skeleton (n + 1)).ι ≫ f)
    ((K.skeleton (n + 1)).ι ≫ f ≫ terminal.from C)
    ((K.skeleton (n + 1)).ι ≫ f) ((K.skeleton (n + 1)).ι ≫ g)
  simpa only [ExtendibleSkeletalDiagram.Rel, extendibleSkeletalDiagramOfMap,
    Subcomplex.homOfLE_ι_assoc, Category.assoc] using hh

private theorem mono_skeletalHomotopyUnit {n : ℕ} (hn : 0 < n) {C : SSet.{u}} [C.Quasicategory]
    (hC : IsNCategory (n : ℤ) C) : Mono (skeletalHomotopyUnit n C) := by
  constructor
  intro K f g h
  rw [comp_skeletalHomotopyUnit, comp_skeletalHomotopyUnit] at h
  exact eq_of_skeletalDiagramUnit_eq hC h hn

private theorem exists_lift_of_nondegenerate_in_range {A C D : SSet.{u}} (a : A ⟶ D)
    (b : C ⟶ D) [Mono b]
    (h : ∀ p : ℕ, ∀ x : A.nonDegenerate p, a.app (op ⦋p⦌) x.val ∈ (Subcomplex.range b).obj _) :
    ∃ g : A ⟶ C, g ≫ b = a := by
  have hle : (⊤ : A.Subcomplex) ≤ (Subcomplex.range b).preimage a := by
    rw [Subcomplex.le_iff_contains_nonDegenerate]
    exact fun p x _ ↦ h p x
  have hr : Subcomplex.range a ≤ Subcomplex.range b := by
    rintro p y ⟨x, rfl⟩
    exact hle p (show x ∈ (⊤ : A.Subcomplex).obj p from trivial)
  refine ⟨Subcomplex.lift a hr ≫ inv (Subcomplex.toRange b), ?_⟩
  calc
    _ = Subcomplex.lift a hr ≫ inv (Subcomplex.toRange b) ≫
        Subcomplex.toRange b ≫ (Subcomplex.range b).ι := by
      rw [Subcomplex.toRange_ι, Category.assoc]
    _ = a := by rw [IsIso.inv_hom_id_assoc, Subcomplex.lift_ι]

/-- HTT Proposition 2.3.4.12(3). For a positive `n`, the canonical map is an
isomorphism when the original quasicategory is already an `n`-category. -/
theorem isIso_skeletalHomotopyUnit {n : ℕ} (hn : 0 < n) {C : SSet.{u}} [C.Quasicategory]
    (hC : IsNCategory (n : ℤ) C) : IsIso (skeletalHomotopyUnit n C) := by
  let D := skeletalHomotopyCategory n C
  let θ := skeletalHomotopyUnit n C
  have hD : IsNCategory (n : ℤ) D := isNCategory_skeletalHomotopyCategory hn C
  let : Mono θ := mono_skeletalHomotopyUnit hn hC
  have surj (m : ℕ) : Function.Surjective (θ.app (op ⦋m⦌)) := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      by_cases hm : m ≤ n + 1
      · exact skeletalHomotopyUnit_surj_below hn hm C
      intro x
      let f : (Δ[m] : SSet.{u}) ⟶ D := SSet.yonedaEquiv.symm x
      obtain ⟨b, hb⟩ := exists_lift_of_nondegenerate_in_range ((boundary m).ι ≫ f) θ (by
        intro p z
        exact ih p ((boundary m : SSet.{u}).dim_lt_of_nonDegenerate z m) _)
      obtain ⟨g, hg⟩ := (hC.bijective_boundary_ι_comp (m := m) (by omega)).2 b
      change (boundary m).ι ≫ g = b at hg
      have hf : g ≫ θ = f := hD.eq_of_boundary_eq m (by omega) _ _ (by
        rw [← Category.assoc, hg, hb])
      exact ⟨SSet.yonedaEquiv g, by
        rw [← yonedaEquiv_comp, hf]
        exact Equiv.apply_symm_apply _ _⟩
  have : Epi θ := (NatTrans.epi_iff_epi_app θ).2 fun p ↦ by
    obtain ⟨p⟩ := p
    induction p using SimplexCategory.rec with
    | _ p => exact (epi_iff_surjective _).2 (surj p)
  exact isIso_of_mono_of_epi θ


/-! ### Proposition 2.3.4.12(4) -/

/-- Postcomposition preserves extendibility of a skeletal diagram. -/
def ExtendibleSkeletalDiagram.postcomp {n : ℕ} {K C D : SSet.{u}}
    (f : ExtendibleSkeletalDiagram n K C) (a : C ⟶ D) : ExtendibleSkeletalDiagram n K D :=
  ⟨f.val ≫ a, by
    obtain ⟨g, hg⟩ := f.prop
    exact ⟨g ≫ a, by rw [← Category.assoc, hg]⟩⟩

private theorem ExtendibleSkeletalDiagram.postcomp_restrict {n : ℕ} {K L C D : SSet.{u}}
    (f : ExtendibleSkeletalDiagram n L C) (a : C ⟶ D) (b : K ⟶ L) :
    (f.restrict b).postcomp a = (f.postcomp a).restrict b := by
  apply Subtype.ext
  change (f.restrict b).val ≫ a = ((f.postcomp a).restrict b).val
  rw [ExtendibleSkeletalDiagram.restrict_val, ExtendibleSkeletalDiagram.restrict_val]
  exact Category.assoc _ _ _

/-- Postcomposition of classes of extendible skeletal diagrams. -/
def postcompSkeletalDiagramClasses {n : ℕ} {K C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (a : C ⟶ D) : SkeletalDiagramClasses n K C → SkeletalDiagramClasses n K D :=
  Quotient.lift (fun z : ExtendibleSkeletalDiagram n K C ↦ (z.postcomp a).classOf) fun f g h ↦ by
    have hf : f.classOf = g.classOf := Quotient.sound h
    have hh := isHomotopicRelOver_map ((ExtendibleSkeletalDiagram.classOf_eq_iff f g).1 hf) a
    apply (ExtendibleSkeletalDiagram.classOf_eq_iff _ _).2
    simpa only [ExtendibleSkeletalDiagram.Rel, ExtendibleSkeletalDiagram.postcomp, Category.assoc] using hh

@[simp]
theorem postcompSkeletalDiagramClasses_classOf {n : ℕ} {K C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] (a : C ⟶ D) (f : ExtendibleSkeletalDiagram n K C) :
    postcompSkeletalDiagramClasses a f.classOf = (f.postcomp a).classOf := by rfl

private theorem postcompSkeletalDiagramClasses_restrict {n : ℕ} {K L C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] (a : C ⟶ D) (b : K ⟶ L)
    (x : SkeletalDiagramClasses n L C) :
    postcompSkeletalDiagramClasses a (restrictSkeletalDiagramClasses b x) =
      restrictSkeletalDiagramClasses b (postcompSkeletalDiagramClasses a x) := by
  induction x using Quotient.inductionOn with
  | h f =>
    change postcompSkeletalDiagramClasses a (restrictSkeletalDiagramClasses b f.classOf) =
      restrictSkeletalDiagramClasses b (postcompSkeletalDiagramClasses a f.classOf)
    simp only [postcompSkeletalDiagramClasses_classOf, restrictSkeletalDiagramClasses_classOf,
      f.postcomp_restrict a b]

/-- A map of quasicategories induces a map of their representing simplicial sets. -/
def skeletalHomotopyMap {n : ℕ} {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (a : C ⟶ D) : skeletalHomotopyCategory n C ⟶ skeletalHomotopyCategory n D where
  app _ := TypeCat.ofHom (postcompSkeletalDiagramClasses a)
  naturality _ _ b := by
    ext x
    exact postcompSkeletalDiagramClasses_restrict a (stdSimplex.map b.unop) x

private theorem skeletalClassMap_postcomp {n : ℕ} {K C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] (a : C ⟶ D) (x : SkeletalDiagramClasses n K C) :
    skeletalClassMap (postcompSkeletalDiagramClasses a x) = skeletalClassMap x ≫ skeletalHomotopyMap a := by
  ext p z
  change restrictSkeletalDiagramClasses (SSet.yonedaEquiv.symm z) (postcompSkeletalDiagramClasses a x) =
    postcompSkeletalDiagramClasses a (restrictSkeletalDiagramClasses (SSet.yonedaEquiv.symm z) x)
  exact (postcompSkeletalDiagramClasses_restrict a _ x).symm

theorem skeletalHomotopyUnit_naturality {n : ℕ} {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (a : C ⟶ D) :
    skeletalHomotopyUnit n C ≫ skeletalHomotopyMap a = a ≫ skeletalHomotopyUnit n D := by
  rw [comp_skeletalHomotopyUnit, skeletalHomotopyUnit, skeletalDiagramUnit_eq, skeletalDiagramUnit_eq,
    ← skeletalClassMap_postcomp, postcompSkeletalDiagramClasses_classOf]
  apply congrArg skeletalClassMap
  apply congrArg ExtendibleSkeletalDiagram.classOf
  apply Subtype.ext
  change ((C.skeleton (n + 1)).ι ≫ 𝟙 C) ≫ a = (C.skeleton (n + 1)).ι ≫ a
  rw [Category.comp_id]

/-- Precomposition with the canonical map is bijective on maps to an `n`-category. -/
theorem bijective_comp_skeletalHomotopyUnit {n : ℕ} (hn : 0 < n) {C D : SSet.{u}}
    [C.Quasicategory] (hD : IsNCategory (n : ℤ) D) :
    Function.Bijective (fun f : skeletalHomotopyCategory n C ⟶ D ↦ skeletalHomotopyUnit n C ≫ f) := by
  let : D.Quasicategory := hD.quasicategory
  refine ⟨fun f g h ↦ hD.hom_ext_of_le fun p hp y ↦ ?_, fun a ↦ ?_⟩
  · change skeletalHomotopyUnit n C ≫ f = skeletalHomotopyUnit n C ≫ g at h
    obtain ⟨x, rfl⟩ := skeletalHomotopyUnit_surj_below hn (p := p) (by omega) C y
    rw [← yonedaEquiv_symm_comp, Category.assoc, Category.assoc, h]
  · let θ := skeletalHomotopyUnit n D
    let : IsIso θ := isIso_skeletalHomotopyUnit hn hD
    refine ⟨skeletalHomotopyMap a ≫ inv θ, ?_⟩
    change skeletalHomotopyUnit n C ≫ skeletalHomotopyMap a ≫ inv θ = a
    rw [← Category.assoc, skeletalHomotopyUnit_naturality, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

private def functorSimplexCurry (A D : SSet.{u}) (p : ℕ) :
    ((ihom A).obj D) _⦋p⦌ ≃ (A ⟶ (ihom (Δ[p] : SSet.{u})).obj D) where
  toFun x := curry ((β_ _ _).hom ≫ uncurry (SSet.yonedaEquiv.symm x))
  invFun f := SSet.yonedaEquiv (curry ((β_ _ _).hom ≫ uncurry f))
  left_inv x := by
    simp only [uncurry_curry, SymmetricCategory.symmetry_assoc, curry_uncurry,
      Equiv.apply_symm_apply]
  right_inv f := by
    simp only [Equiv.symm_apply_apply, uncurry_curry, SymmetricCategory.symmetry_assoc, curry_uncurry]

private theorem functorSimplexCurry_naturality {A B D : SSet.{u}} (a : A ⟶ B) (p : ℕ)
    (x : ((ihom B).obj D) _⦋p⦌) :
    functorSimplexCurry A D p (((pre a).app D).app (op ⦋p⦌) x) = a ≫ functorSimplexCurry B D p x := by
  apply uncurry_injective
  change uncurry (curry ((β_ _ _).hom ≫ uncurry (SSet.yonedaEquiv.symm (((pre a).app D).app _ x)))) =
    uncurry (a ≫ curry ((β_ _ _).hom ≫ uncurry (SSet.yonedaEquiv.symm x)))
  rw [← yonedaEquiv_symm_comp, uncurry_curry, uncurry_pre_app, uncurry_natural_left, uncurry_curry,
    BraidedCategory.braiding_naturality_right_assoc]

/-- HTT Proposition 2.3.4.12(4). Precomposition with the canonical map induces
an isomorphism of functor simplicial sets into every `n`-category. -/
theorem isIso_pre_skeletalHomotopyUnit {n : ℕ} (hn : 0 < n) {C D : SSet.{u}}
    [C.Quasicategory] (hD : IsNCategory (n : ℤ) D) :
    IsIso ((pre (skeletalHomotopyUnit n C)).app D) := by
  rw [NatTrans.isIso_iff_isIso_app]
  rintro ⟨p⟩
  induction p using SimplexCategory.rec with
  | _ p =>
    apply (isIso_iff_bijective _).2
    let A := skeletalHomotopyCategory n C
    let θ := skeletalHomotopyUnit n C
    let m := ((pre θ).app D).app (op ⦋p⦌)
    let e := functorSimplexCurry A D p
    let e' := functorSimplexCurry C D p
    have h := bijective_comp_skeletalHomotopyUnit (C := C) hn (isNCategory_functorSimplicialSet hD Δ[p])
    change Function.Bijective (fun f : A ⟶ (ihom (Δ[p] : SSet.{u})).obj D ↦ θ ≫ f) at h
    change Function.Bijective m
    constructor
    · intro x y he
      apply e.injective
      apply h.1
      change θ ≫ functorSimplexCurry A D p x = θ ≫ functorSimplexCurry A D p y
      rw [← functorSimplexCurry_naturality, ← functorSimplexCurry_naturality]
      exact congrArg e' he
    · intro y
      obtain ⟨f, hf⟩ := h.2 (e' y)
      refine ⟨e.symm f, e'.injective ?_⟩
      change functorSimplexCurry C D p (m (e.symm f)) = e' y
      rw [functorSimplexCurry_naturality]
      change θ ≫ e (e.symm f) = e' y
      exact (congrArg (θ ≫ ·) (e.apply_symm_apply f)).trans hf

end HigherToposTheory
