module

public import HigherToposTheory.Chapter5.ProductJoinPushout
import all HigherToposTheory.Chapter5.ProductJoinPushout
public import LeanFormalizations.Quasicategories.RightMappingSpaces
public import LeanFormalizations.Quasicategories.KanFiberEquivalence
public import HigherToposTheory.Chapter1.SimplicialOvercategories
import HigherToposTheory.Chapter2.OvercategoryRightFibration
import HigherToposTheory.Chapter2.UndercategoryLeftFibration
import LeanFormalizations.Quasicategories.CylinderMappingFiberKan
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import LeanFormalizations.Quasicategories.BoundaryFactorization
import LeanFormalizations.Quasicategories.CategoricalAnodyneRestriction
import all LeanFormalizations.Quasicategories.CofinalRestriction
import LeanFormalizations.InfinityCosmos.LeibnizCotensor
public import LeanFormalizations.Quasicategories.SimplicialSquareGluing
import LeanFormalizations.Quasicategories.InternalHomPushout
import LeanFormalizations.Quasicategories.FunctionSpaceRestrictionIsomorphisms
import LeanFormalizations.Quasicategories.EquivalenceCorePullbacks
import LeanFormalizations.Quasicategories.EquivalenceCoreKan
import LeanFormalizations.Quasicategories.HomotopyGroupoidCriterion
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import all HigherToposTheory.Chapter4.ConcreteJoin
import HigherToposTheory.Chapter4.FatJoinGeneral
import LeanFormalizations.Quasicategories.SimplicialJoinOpposite
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import LeanFormalizations.Quasicategories.SimplicialJoinAssociativity
import LeanFormalizations.Quasicategories.SimplicialJoinMonomorphisms
import LeanFormalizations.Quasicategories.SimplicialJoinPushouts
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms
import LeanFormalizations.Quasicategories.OrdinalJoinCofaces

/-!
# The strict extension fiber of a coherent square

[HTT Lemma 5.2.8.22, April 2017, printed p. 376](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=394).
The two triangular faces of the square are attached along the edge from
vertex 0 to vertex 3. The fixed diagram is a map out of this subcomplex.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory MorphismProperty
open Opposite SimplexCategory SSet LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

/-- The subcomplex of `Δ[3]` whose simplices omit at least one of the vertices 1 and 2. -/
@[expose] def squareExtensionBoundary : (Δ[3] : SSet.{u}).Subcomplex :=
  stdSimplex.face ({1} : Finset (Fin 4))ᶜ ⊔ stdSimplex.face ({2} : Finset (Fin 4))ᶜ

/-- A simplex of the actual tetrahedron lies in the square precisely when its
vertex image omits 1 or omits 2. -/
theorem mem_squareExtensionBoundary {n : ℕ} (x : (Δ[3] : SSet.{u}) _⦋n⦌) :
    x ∈ squareExtensionBoundary.obj (op ⦋n⦌) ↔
      (∀ i : Fin (n + 1), x i ≠ 1) ∨ (∀ i : Fin (n + 1), x i ≠ 2) := by
  change x ∈ (stdSimplex.face ({1} : Finset (Fin 4))ᶜ).obj (op ⦋n⦌) ∪
    (stdSimplex.face ({2} : Finset (Fin 4))ᶜ).obj (op ⦋n⦌) ↔ _
  simp only [Set.mem_union, stdSimplex.mem_face_iff, Finset.mem_compl, Finset.mem_singleton]

/-- The actual square contains all four vertices of the tetrahedron. -/
theorem squareExtensionBoundary_surjective_vertices :
    Function.Surjective (squareExtensionBoundary.{u}.ι.app (op ⦋0⦌)) := by
  intro x
  refine ⟨⟨x, (mem_squareExtensionBoundary x).2 ?_⟩, rfl⟩
  have singleton (i : Fin 1) : i = 0 := Subsingleton.elim _ _
  by_cases h : x 0 = 1
  · exact Or.inr (fun i ↦ by rw [singleton i, h]; decide)
  · exact Or.inl (fun i ↦ singleton i ▸ h)

private def squareTriangle (i : Fin 4)
    (hi : i = 1 ∨ i = 2) : (Δ[2] : SSet.{u}) ⟶ squareExtensionBoundary :=
  squareExtensionBoundary.lift (stdSimplex.δ i) (by
    rw [stdSimplex.range_δ]
    rcases hi with rfl | rfl
    · exact le_sup_left
    · exact le_sup_right)

@[reassoc]
private theorem squareTriangle_ι (i : Fin 4) (hi : i = 1 ∨ i = 2) :
    squareTriangle.{u} i hi ≫ squareExtensionBoundary.ι = stdSimplex.δ i :=
  Subcomplex.lift_ι _ _

private theorem isPushout_squareExtensionBoundary :
    IsPushout (stdSimplex.{u}.δ (1 : Fin 3)) (stdSimplex.δ (1 : Fin 3))
      (squareTriangle 2 (Or.inr rfl)) (squareTriangle 1 (Or.inl rfl)) := by
  let i : Fin 4 := 1
  let j : Fin 4 := 2
  let e := stdSimplex.facePairComplIso.{u} i j (by decide)
  have he₁ : e.hom ≫ (stdSimplex.face {i, j}ᶜ).ι = stdSimplex.δ 1 ≫ stdSimplex.δ j :=
    stdSimplex.facePairComplIso_hom_ι i j (by decide)
  have he₂ : e.hom ≫ (stdSimplex.face {i, j}ᶜ).ι = stdSimplex.δ 1 ≫ stdSimplex.δ i :=
    stdSimplex.facePairComplIso_hom_ι' i j (by decide)
  have eq : stdSimplex.δ 1 ≫ stdSimplex.δ j = stdSimplex.δ 1 ≫ stdSimplex.δ i :=
    he₁.symm.trans he₂
  have sq : CommSq (stdSimplex.δ 1) (stdSimplex.δ 1) (stdSimplex.δ j) (stdSimplex.δ i) :=
    ⟨eq⟩
  let : Mono (stdSimplex.δ.{u} 1 ≫ stdSimplex.δ j) := by rw [← he₁]; infer_instance
  have hs : Subcomplex.range (stdSimplex.δ.{u} j) ⊔ Subcomplex.range (stdSimplex.δ i) =
      squareExtensionBoundary := by rw [stdSimplex.range_δ, stdSimplex.range_δ, sup_comm]; rfl
  have ht : Subcomplex.range (stdSimplex.δ.{u} j) ⊓ Subcomplex.range (stdSimplex.δ i) =
      Subcomplex.range (stdSimplex.δ 1 ≫ stdSimplex.δ j) := by
    rw [stdSimplex.range_δ, stdSimplex.range_δ, ← he₁, Subcomplex.range_comp,
      Subcomplex.range_eq_top, Subcomplex.image_top,
      stdSimplex.face_inter_face]
    rw [show Subcomplex.range (stdSimplex.face {i, j}ᶜ).ι = _ from by
      ext d x
      exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ a.property, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩]
    congr 1
  exact Subcomplex.isPushout_of_range_sup_inf sq hs ht

/-- The actual square is the tensor square. The first triangle goes through vertex 1
and the second through vertex 2. -/
def squareExtensionBoundaryIso : (Δ[1] : SSet.{u}) ⊗ Δ[1] ≅ squareExtensionBoundary :=
  SimplicialSquareGluing.isPushout.isoIsPushout _ _ isPushout_squareExtensionBoundary

/-- The first triangle of the product square lands on the face omitting vertex 2. -/
@[reassoc]
theorem triangle10_squareExtensionBoundaryIso :
    SimplicialSquareGluing.triangle10.{u} ≫ squareExtensionBoundaryIso.hom ≫
      squareExtensionBoundary.ι = stdSimplex.δ (2 : Fin 4) := by
  rw [← Category.assoc, squareExtensionBoundaryIso, IsPushout.inl_isoIsPushout_hom,
    squareTriangle_ι]

/-- The second triangle of the product square lands on the face omitting vertex 1. -/
@[reassoc]
theorem triangle01_squareExtensionBoundaryIso :
    SimplicialSquareGluing.triangle01.{u} ≫ squareExtensionBoundaryIso.hom ≫
      squareExtensionBoundary.ι = stdSimplex.δ (1 : Fin 4) := by
  rw [← Category.assoc, squareExtensionBoundaryIso, IsPushout.inr_isoIsPushout_hom,
    squareTriangle_ι]

/-- The strict fiber of the restriction from the tetrahedron to the original square. -/
abbrev squareExtensionFiber {C : SSet.{u}} (σ : (squareExtensionBoundary : SSet.{u}) ⟶ C) :=
  pullback ((pre squareExtensionBoundary.ι).app C)
    (curry (fst (squareExtensionBoundary : SSet.{u}) Δ[0] ≫ σ))

/-- A test map to the strict fiber is a family of extensions of the original square. -/
def squareExtensionFiberHomEquiv {C K : SSet.{u}} (σ : (squareExtensionBoundary : SSet.{u}) ⟶ C) :
    (K ⟶ squareExtensionFiber σ) ≃
      { f : (Δ[3] : SSet.{u}) ⊗ K ⟶ C //
        (squareExtensionBoundary.ι ▷ K) ≫ f = fst (squareExtensionBoundary : SSet.{u}) K ≫ σ } where
  toFun f := ⟨uncurry (f ≫ pullback.fst _ _), by
    rw [← uncurry_pre_app, Category.assoc, pullback.condition, ← Category.assoc,
      uncurry_natural_left, uncurry_curry, whiskerLeft_fst_assoc]⟩
  invFun f := pullback.lift (curry f.val) (stdSimplex.isTerminalObj₀.from K) (by
    apply uncurry_injective
    rw [uncurry_pre_app, uncurry_curry, uncurry_natural_left, uncurry_curry, whiskerLeft_fst_assoc]
    exact f.property)
  left_inv f := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, curry_uncurry]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  right_inv f := by
    apply Subtype.ext
    change uncurry (pullback.lift _ _ _ ≫ pullback.fst _ _) = _
    rw [pullback.lift_fst, uncurry_curry]

/-- Changing the test parameter restricts the same family of square extensions. -/
theorem squareExtensionFiberHomEquiv_naturality {C K L : SSet.{u}}
    (σ : (squareExtensionBoundary : SSet.{u}) ⟶ C)
    (k : K ⟶ L) (f : L ⟶ squareExtensionFiber σ) :
    (squareExtensionFiberHomEquiv σ (k ≫ f)).val =
      (Δ[3] ◁ k) ≫ (squareExtensionFiberHomEquiv σ f).val := by
  change uncurry ((k ≫ f) ≫ pullback.fst _ _) = _
  rw [Category.assoc, uncurry_natural_left]
  rfl

open HomotopicalAlgebra MorphismProperty in
open scoped SSet.modelCategoryQuillen in
private theorem kanComplex_strictRestrictionFiber {A B C : SSet.{u}} [C.Quasicategory]
    (i : A ⟶ B) [Mono i] (hi : Function.Surjective (i.app (op ⦋0⦌)))
    (v : (Δ[0] : SSet.{u}) ⟶ (ihom A).obj C) :
    (pullback ((pre i).app C) v).KanComplex := by
  let p := (pre i).app C
  let X := (ihom B).obj C
  let Y := (ihom A).obj C
  let P := (Δ[0] : SSet.{u})
  let F := pullback p v
  let a := pullback.fst p v
  let b := pullback.snd p v
  let : P.KanComplex := kanComplex_standardPoint
  let : IsGroupoid P.HomotopyCategory :=
    ((kanComplex_iff_quasicategory_and_isGroupoid P).1 inferInstance).2
  let : (mapHomotopyCategory p).ReflectsIsomorphisms :=
    PointwiseIsomorphisms.reflectsIsomorphisms_mapHomotopyCategory_pre_of_surjective_vertices i hi
  have ha : Subcomplex.range a ≤ equivalenceCore X := by
    rintro d _ ⟨s, rfl⟩ θ
    let e := Edge.mk' (F.map θ.op s)
    have he : IsIso (HomotopyCategory.homMk ((e.map a).map p)) := by
      change IsIso (HomotopyCategory.homMk (e.map (a ≫ p)))
      rw [show a ≫ p = b ≫ v from pullback.condition]
      change IsIso ((mapHomotopyCategory v).map (HomotopyCategory.homMk (e.map b)))
      infer_instance
    let : IsIso ((mapHomotopyCategory p).map (HomotopyCategory.homMk (e.map a))) := he
    let : IsIso (HomotopyCategory.homMk (e.map a)) :=
      isIso_of_reflects_iso _ (mapHomotopyCategory p)
    let T := toEdgeHomotopyCategory X
    have ht : IsIso (T.map (HomotopyCategory.homMk (e.map a))) := inferInstance
    have h : T.map (HomotopyCategory.homMk (e.map a)) =
        Truncated.HomotopyCategory₂.homMk (e.map a).toTruncated := by
      exact Truncated.HomotopyCategory.lift_map_homMk _ _
        (fun x ↦ Truncated.HomotopyCategory₂.homMk_id (.mk x))
        (fun t ↦ t.homotopyCategory₂_fac) (e.map a).toTruncated
    rw [h] at ht
    obtain ⟨inv⟩ := (edge_invStruct_iff_isIso₂ (e.map a)).2 ht
    exact ⟨inv.ofEq (NatTrans.naturality_apply a θ.op s)⟩
  let ac : F ⟶ (equivalenceCore X : SSet.{u}) := Subcomplex.lift a ha
  let vc := (equivalenceCoreLiftEquiv P Y).symm v
  have hv : vc ≫ (equivalenceCore Y).ι = v := (equivalenceCoreLiftEquiv P Y).apply_symm_apply v
  have hac : ac ≫ (equivalenceCore X).ι = a := Subcomplex.lift_ι _ _
  let pc := equivalenceCoreMap p
  let G := pullback pc vc
  have hp : Fibration pc :=
    fibration_equivalenceCoreMap_of_quasicategoryIsofibrations p
      (quasicategoryIsofibrations_pre_of_mono i C)
  let J := SSet.modelCategoryQuillen.J.{u}
  let : Fibration (pullback.snd pc vc) := (SSet.modelCategoryQuillen.fibration_iff _).2
    (J.rlp.of_isPullback (IsPullback.of_hasPullback pc vc)
      ((SSet.modelCategoryQuillen.fibration_iff _).1 hp))
  let : G.KanComplex := isFibrant_of_fibration (pullback.snd pc vc)
  let l : F ⟶ G := pullback.lift ac b (by
    apply (cancel_mono (equivalenceCore Y).ι).1
    rw [Category.assoc, Category.assoc, show pc = equivalenceCoreMap p from rfl,
      equivalenceCoreMap_ι, ← Category.assoc ac, hac, hv]
    exact pullback.condition)
  let r : G ⟶ F := pullback.lift (pullback.fst pc vc ≫ (equivalenceCore X).ι)
    (pullback.snd pc vc) (by rw [Category.assoc, ← equivalenceCoreMap_ι, ← Category.assoc,
      show equivalenceCoreMap p = pc from rfl, pullback.condition, Category.assoc, hv])
  have hret : l ≫ r = 𝟙 F := by
    apply pullback.hom_ext
    · simp only [r, l, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
        hac, Category.id_comp]
      rfl
    · simp only [r, l, Category.assoc, pullback.lift_snd, Category.id_comp]
      rfl
  apply (kanComplex_iff_hornFilling F).2
  intro n j t
  obtain ⟨fill, hfill⟩ := (kanComplex_iff_hornFilling G).1 inferInstance n j (t ≫ l)
  exact ⟨fill ≫ r, by rw [← Category.assoc, hfill, Category.assoc, hret, Category.comp_id]⟩

/-- The actual strict extension fiber of an arbitrary square in a quasicategory is Kan. -/
theorem squareExtensionFiber_kanComplex {C : SSet.{u}} [C.Quasicategory]
    (σ : (squareExtensionBoundary : SSet.{u}) ⟶ C) :
    (squareExtensionFiber σ).KanComplex :=
  kanComplex_strictRestrictionFiber squareExtensionBoundary.ι
    squareExtensionBoundary_surjective_vertices _

section Collapse

open DiagramDecomposition
open DiagramDecompositionRetraction.Assembly (Shape BlockOperator)

-- The left-coordinate map of the concrete join, used to compute naturality
-- of the product–join collapse on the retained block.
private def concreteLeft {A A' B : SSet.{u}} (f : A ⟶ A') :
    concreteJoin A B ⟶ concreteJoin A' B :=
  CutFamily.Hom.toSSetHom (D := joinFamily A B) (E := joinFamily A' B)
    { app s := match s with
        | .leftOnly _ => fun x ↦ f.app _ x
        | .rightOnly _ => fun y ↦ y
        | .mixed _ _ => fun x ↦ (f.app _ x.1, x.2)
      comm {s t} g x := by
        cases s <;> cases t
        all_goals
          first
          | exact Fin.elim0 (g.front 0)
          | exact Fin.elim0 (g.back 0)
          | rfl
          | exact NatTrans.naturality_apply f _ _
          | exact Prod.ext (NatTrans.naturality_apply f _ _) rfl }

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
private theorem concreteLeft_naturality {A A' B : SSet.{u}} (f : A ⟶ A') :
    HigherToposTheory.simplicialJoinBifunctor.map (f ×ₘ 𝟙 B) ≫ concreteJoinComparison A' B =
      concreteJoinComparison A B ≫ concreteLeft f := by
  have h : UniqueMixedSimplices (f ≫ concreteJoinInl (L := A') (Y := B))
      (concreteJoinInr (L := A') (Y := B)) := fun _ _ x y ↦ by
    simpa only [Category.assoc] using uniqueMixedSimplices_concreteJoin (x ≫ f) y
  apply h.existsUnique.unique
  · constructor
    · change HigherToposTheory.simplicialJoinInl A B ≫
        HigherToposTheory.simplicialJoinBifunctor.map (f ×ₘ 𝟙 B) ≫
        concreteJoinComparison A' B = _
      rw [← Category.assoc, HigherToposTheory.simplicialJoinInl_naturality, Category.assoc,
        simplicialJoinInl_concreteJoinComparison]
    · change HigherToposTheory.simplicialJoinInr A B ≫
        HigherToposTheory.simplicialJoinBifunctor.map (f ×ₘ 𝟙 B) ≫
        concreteJoinComparison A' B = _
      rw [← Category.assoc, HigherToposTheory.simplicialJoinInr_naturality, Category.id_comp,
        simplicialJoinInr_concreteJoinComparison]
  · constructor
    · change HigherToposTheory.simplicialJoinInl A B ≫ concreteJoinComparison A B ≫
        concreteLeft f = _
      rw [← Category.assoc, simplicialJoinInl_concreteJoinComparison]
      rfl
    · change HigherToposTheory.simplicialJoinInr A B ≫ concreteJoinComparison A B ≫
        concreteLeft f = _
      rw [← Category.assoc, simplicialJoinInr_concreteJoinComparison]
      rfl

private theorem productJoinCollapse_parameter {K L A B : SSet.{u}} (k : K ⟶ L) :
    (k ▷ HigherToposTheory.simplicialJoin A B) ≫ productJoinCollapse L A B =
      productJoinCollapse K A B ≫
        HigherToposTheory.simplicialJoinBifunctor.map ((k ▷ A) ×ₘ 𝟙 B) := by
  apply (cancel_mono (concreteJoinComparison (L ⊗ A) B)).1
  unfold productJoinCollapse
  simp only [Category.assoc, concreteLeft_naturality, IsIso.inv_hom_id_assoc,
    IsIso.inv_hom_id, Category.comp_id]
  rw [← whisker_exchange_assoc]
  apply congrArg ((K ◁ concreteJoinComparison A B) ≫ ·)
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨x, ⟨s, hs, y⟩⟩
  cases s with
  | leftOnly n =>
    let v := (prefixFace (.leftOnly n) rfl hs).op
    change (⟨.leftOnly n, hs, (L.map v (k.app d x), y)⟩ :
      (joinFamily (L ⊗ A) B).Simplex _) =
        ⟨.leftOnly n, hs, (k.app _ (K.map v x), y)⟩
    rw [← NatTrans.naturality_apply]
  | rightOnly n => rfl
  | mixed m n =>
    let v := (prefixFace (.mixed m n) rfl hs).op
    change (⟨.mixed m n, hs, ((L.map v (k.app d x), y.1), y.2)⟩ :
      (joinFamily (L ⊗ A) B).Simplex _) =
        ⟨.mixed m n, hs, ((k.app _ (K.map v x), y.1), y.2)⟩
    rw [← NatTrans.naturality_apply]

private theorem productJoinCollapse_left {K A A' B : SSet.{u}} (f : A ⟶ A') :
    (K ◁ HigherToposTheory.simplicialJoinBifunctor.map (f ×ₘ 𝟙 B)) ≫
      productJoinCollapse K A' B =
    productJoinCollapse K A B ≫
      HigherToposTheory.simplicialJoinBifunctor.map ((K ◁ f) ×ₘ 𝟙 B) := by
  apply (cancel_mono (concreteJoinComparison (K ⊗ A') B)).1
  unfold productJoinCollapse
  simp only [Category.assoc, concreteLeft_naturality, IsIso.inv_hom_id_assoc,
    IsIso.inv_hom_id, Category.comp_id, ← whiskerLeft_comp_assoc]
  rw [whiskerLeft_comp_assoc]
  apply congrArg ((K ◁ concreteJoinComparison A B) ≫ ·)
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨x, ⟨s, hs, y⟩⟩
  cases s <;> rfl

private theorem productJoinCollapse_right {K A B B' : SSet.{u}} (g : B ⟶ B') :
    (K ◁ HigherToposTheory.simplicialJoinBifunctor.map (𝟙 A ×ₘ g)) ≫
      productJoinCollapse K A B' =
    productJoinCollapse K A B ≫
      HigherToposTheory.simplicialJoinBifunctor.map (𝟙 (K ⊗ A) ×ₘ g) := by
  apply (cancel_mono (concreteJoinComparison (K ⊗ A) B')).1
  unfold productJoinCollapse
  simp only [Category.assoc, concreteJoinComparison_naturality,
    IsIso.inv_hom_id_assoc, IsIso.inv_hom_id, Category.comp_id, ← whiskerLeft_comp_assoc]
  rw [whiskerLeft_comp_assoc]
  apply congrArg ((K ◁ concreteJoinComparison A B) ≫ ·)
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨x, ⟨s, hs, y⟩⟩
  cases s <;> rfl

private theorem productJoinCollapse_projection (K A B : SSet.{u}) :
    productJoinCollapse K A B ≫
      HigherToposTheory.simplicialJoinBifunctor.map (snd K A ×ₘ 𝟙 B) =
    snd K (simplicialJoin A B) := by
  apply (cancel_mono (concreteJoinComparison A B)).1
  unfold productJoinCollapse
  simp only [Category.assoc, concreteLeft_naturality, IsIso.inv_hom_id_assoc]
  rw [← whiskerLeft_snd]
  apply congrArg ((K ◁ concreteJoinComparison A B) ≫ ·)
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨x, ⟨s, hs, y⟩⟩
  cases s <;> rfl

section OppositeCollapse

set_option backward.isDefEq.respectTransparency false

-- Opposite commutes definitionally with the chosen degreewise tensor.
set_option allowUnsafeReducibility true in
attribute [local reducible] SSet.opFunctor

private local instance : SSet.opFunctor.{u}.IsEquivalence :=
  inferInstanceAs SSet.opEquivalence.{u}.functor.IsEquivalence

private abbrev jmap {A B A' B' : SSet.{u}} (f : A ⟶ A') (g : B ⟶ B') :=
  HigherToposTheory.simplicialJoinBifunctor.map (f ×ₘ g)

private def joinOp (A B : SSet.{u}) :
    (simplicialJoin A B).op ≅ simplicialJoin B.op A.op :=
  simplicialJoinOpIso A B

private theorem joinOp_inl (A B : SSet.{u}) :
    SSet.opFunctor.map (simplicialJoinInl A B) ≫ (joinOp A B).hom =
      simplicialJoinInr B.op A.op :=
  simplicialJoinOpIso_inl A B

private theorem joinOp_inr (A B : SSet.{u}) :
    SSet.opFunctor.map (simplicialJoinInr A B) ≫ (joinOp A B).hom =
      simplicialJoinInl B.op A.op :=
  simplicialJoinOpIso_inr A B

private theorem joinOp_naturality {A B A' B' : SSet.{u}} (f : A ⟶ A') (g : B ⟶ B') :
    SSet.opFunctor.map (jmap f g) ≫ (joinOp A' B').hom =
      (joinOp A B).hom ≫ jmap (SSet.opFunctor.map g) (SSet.opFunctor.map f) :=
  simplicialJoinOpIso_naturality f g

private def prefixCollapse (K A B : SSet.{u}) :
    K ⊗ simplicialJoin A B ⟶ simplicialJoin A (K ⊗ B) :=
  SSet.opFunctor.preimage
    ((K.op ◁ (joinOp A B).hom) ≫
      productJoinCollapse K.op B.op A.op ≫ (joinOp A (K ⊗ B)).inv)

@[reassoc]
private theorem op_prefixCollapse (K A B : SSet.{u}) :
    SSet.opFunctor.map (prefixCollapse K A B) ≫ (joinOp A (K ⊗ B)).hom =
      (K.op ◁ (joinOp A B).hom) ≫ productJoinCollapse K.op B.op A.op := by
  rw [prefixCollapse, Functor.map_preimage]
  change (((K.op ◁ (joinOp A B).hom) ≫
    productJoinCollapse K.op B.op A.op ≫ (joinOp A (K ⊗ B)).inv) ≫
      (joinOp A (K ⊗ B)).hom) = _
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem prefixCollapse_inl (K A B : SSet.{u}) :
    (K ◁ simplicialJoinInl A B) ≫ prefixCollapse K A B =
      snd K A ≫ simplicialJoinInl A (K ⊗ B) := by
  apply SSet.opFunctor.map_injective
  apply (cancel_mono (joinOp A (K ⊗ B)).hom).1
  simp only [Functor.map_comp, Category.assoc, op_prefixCollapse]
  change (K.op ◁ SSet.opFunctor.map (simplicialJoinInl A B)) ≫
      (K.op ◁ (joinOp A B).hom) ≫ productJoinCollapse K.op B.op A.op =
    snd K.op A.op ≫ SSet.opFunctor.map (simplicialJoinInl A (K ⊗ B)) ≫
      (joinOp A (K ⊗ B)).hom
  rw [← whiskerLeft_comp_assoc, joinOp_inl, joinOp_inl]
  exact productJoinCollapse_inr K.op B.op A.op

private theorem prefixCollapse_inr (K A B : SSet.{u}) :
    (K ◁ simplicialJoinInr A B) ≫ prefixCollapse K A B =
      simplicialJoinInr A (K ⊗ B) := by
  apply SSet.opFunctor.map_injective
  apply (cancel_mono (joinOp A (K ⊗ B)).hom).1
  simp only [Functor.map_comp, Category.assoc, op_prefixCollapse]
  change (K.op ◁ SSet.opFunctor.map (simplicialJoinInr A B)) ≫
      (K.op ◁ (joinOp A B).hom) ≫ productJoinCollapse K.op B.op A.op =
    SSet.opFunctor.map (simplicialJoinInr A (K ⊗ B)) ≫ (joinOp A (K ⊗ B)).hom
  rw [← whiskerLeft_comp_assoc, joinOp_inr, joinOp_inr]
  exact productJoinCollapse_inl K.op B.op A.op

private theorem prefixCollapse_parameter {K L A B : SSet.{u}} (k : K ⟶ L) :
    (k ▷ simplicialJoin A B) ≫ prefixCollapse L A B =
      prefixCollapse K A B ≫ jmap (𝟙 A) (k ▷ B) := by
  let O := SSet.opFunctor.{u}
  apply O.map_injective
  apply (cancel_mono (joinOp A (L ⊗ B)).hom).1
  simp only [Functor.map_comp, Category.assoc]
  change (O.map k ▷ (simplicialJoin A B).op) ≫
      O.map (prefixCollapse L A B) ≫ (joinOp A (L ⊗ B)).hom =
    O.map (prefixCollapse K A B) ≫ O.map (jmap (𝟙 A) (k ▷ B)) ≫
      (joinOp A (L ⊗ B)).hom
  rw [joinOp_naturality, O.map_id, op_prefixCollapse, op_prefixCollapse_assoc,
    ← whisker_exchange_assoc, productJoinCollapse_parameter]
  rfl

private theorem prefixCollapse_right {K A B B' : SSet.{u}} (g : B ⟶ B') :
    (K ◁ jmap (𝟙 A) g) ≫ prefixCollapse K A B' =
      prefixCollapse K A B ≫ jmap (𝟙 A) (K ◁ g) := by
  let O := SSet.opFunctor.{u}
  apply O.map_injective
  apply (cancel_mono (joinOp A (K ⊗ B')).hom).1
  simp only [Functor.map_comp, Category.assoc]
  change (K.op ◁ O.map (jmap (𝟙 A) g)) ≫ O.map (prefixCollapse K A B') ≫
      (joinOp A (K ⊗ B')).hom =
    O.map (prefixCollapse K A B) ≫ O.map (jmap (𝟙 A) (K ◁ g)) ≫
      (joinOp A (K ⊗ B')).hom
  rw [op_prefixCollapse, ← whiskerLeft_comp_assoc, joinOp_naturality, O.map_id,
    whiskerLeft_comp_assoc, productJoinCollapse_left, joinOp_naturality,
    O.map_id, op_prefixCollapse_assoc]
  rfl

private theorem prefixCollapse_projection (K A B : SSet.{u}) :
    prefixCollapse K A B ≫ jmap (𝟙 A) (snd K B) = snd K (simplicialJoin A B) := by
  apply SSet.opFunctor.map_injective
  apply (cancel_mono (joinOp A B).hom).1
  rw [Functor.map_comp, Category.assoc, joinOp_naturality, SSet.opFunctor.map_id, op_prefixCollapse_assoc]
  change (K.op ◁ (joinOp A B).hom) ≫ productJoinCollapse K.op B.op A.op ≫
      jmap (snd K.op B.op) (𝟙 A.op) = _
  rw [productJoinCollapse_projection, whiskerLeft_snd]
  rfl

private theorem mono_simplicialJoinInl (A B : SSet.{u}) : Mono (simplicialJoinInl A B) :=
  (isPullback_simplicialJoinInl_color A B).mono_fst_of_mono

private theorem mono_simplicialJoinInr (A B : SSet.{u}) : Mono (simplicialJoinInr A B) :=
  (isPullback_simplicialJoinInr_color A B).mono_fst_of_mono

private def prefixPushoutComparison (K A B : SSet.{u}) :
    pushout (K ◁ simplicialJoinInl A B) (snd K A) ⟶ simplicialJoin A (K ⊗ B) :=
  pushout.desc (prefixCollapse K A B) (simplicialJoinInl A (K ⊗ B)) (prefixCollapse_inl K A B)

private theorem categoricalEquivalences_prefixPushoutComparison (K A B : SSet.{u}) :
    categoricalEquivalences (prefixPushoutComparison K A B) := by
  let O := SSet.opFunctor.{u}
  let f := K ◁ simplicialJoinInl A B
  let g := snd K A
  let eB := joinOp A B
  let eT := joinOp A (K ⊗ B)
  let f' := K.op ◁ simplicialJoinInr B.op A.op
  let g' := snd K.op A.op
  have q : IsPushout f' g'
      ((K.op ◁ eB.inv) ≫ O.map (pushout.inl f g)) (O.map (pushout.inr f g)) := by
    refine ((IsPushout.of_hasPushout f g).map O).of_iso (Iso.refl _)
      (Functor.mapIso (tensorLeft K.op) eB) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · change (K.op ◁ O.map (simplicialJoinInl A B)) ≫ (K.op ◁ eB.hom) = 𝟙 _ ≫ f'
      rw [← whiskerLeft_comp, Category.id_comp, joinOp_inl]
    · simp [g, g', O]
      rfl
    · change _ ≫ 𝟙 _ = (K.op ◁ eB.hom) ≫ (K.op ◁ eB.inv) ≫ _
      rw [Category.comp_id, ← whiskerLeft_comp_assoc, Iso.hom_inv_id, whiskerLeft_id,
        Category.id_comp]
    · simp
  have hc : O.map (prefixPushoutComparison K A B) ≫ eT.hom =
      q.isoPushout.hom ≫ productJoinPushoutComparison K.op B.op A.op := by
    apply q.hom_ext
    · rw [IsPushout.inl_isoPushout_hom_assoc, inl_productJoinPushoutComparison]
      change (K.op ◁ eB.inv) ≫ (O.map (pushout.inl f g) ≫
        O.map (prefixPushoutComparison K A B)) ≫ eT.hom = _
      rw [← Functor.map_comp,
        show pushout.inl f g ≫ prefixPushoutComparison K A B = prefixCollapse K A B from
          pushout.inl_desc _ _ _]
      change (K.op ◁ eB.inv) ≫ SSet.opFunctor.map (prefixCollapse K A B) ≫
        (joinOp A (K ⊗ B)).hom = _
      rw [op_prefixCollapse, ← whiskerLeft_comp_assoc,
        Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]
    · rw [← Category.assoc, ← Functor.map_comp,
        show pushout.inr f g ≫ prefixPushoutComparison K A B =
          simplicialJoinInl A (K ⊗ B) from pushout.inr_desc _ _ _, joinOp_inl,
        IsPushout.inr_isoPushout_hom_assoc, inr_productJoinPushoutComparison]
      rfl
  apply (categoricalEquivalences_op_iff _).1
  apply categoricalEquivalences.of_postcomp _ eT.hom (categoricalEquivalences.of_isIso _)
  change categoricalEquivalences (O.map (prefixPushoutComparison K A B) ≫ eT.hom)
  rw [hc]
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
    (categoricalEquivalences_productJoinPushoutComparison K.op B.op A.op)

end OppositeCollapse

-- The two endpoint collapses can be applied separately. At each stage the
-- same attachment is made to the boundary and to the full parameter shape.
private theorem categoricalEquivalences_relativeCollapse
    {V W X Y X' Y' Z : SSet.{u}}
    (a : V ⟶ X) (b : V ⟶ W) (f : X ⟶ Y) [Mono f] (g : X ⟶ Z)
    (f' : X' ⟶ Y') [Mono f'] (g' : X' ⟶ Z)
    (c : X ⟶ X') (d : Y ⟶ Y') (e : W ⟶ X') (e' : W ⟶ Y')
    (hw : a ≫ c = b ≫ e) (hw' : (a ≫ f) ≫ d = b ≫ e')
    (hf : f ≫ d = c ≫ f') (hg : g = c ≫ g') (he : e ≫ f' = e')
    (hc : categoricalEquivalences (pushout.desc c e hw))
    (hd : categoricalEquivalences (pushout.desc d e' hw')) :
    categoricalEquivalences
      (pushout.map f g f' g' d (𝟙 Z) c hf (by simpa only [Category.comp_id] using hg)) := by
  let i := pushout.inl a b
  let i' := pushout.inl (a ≫ f) b
  let F := pushout.desc (f ≫ i') (pushout.inr (a ≫ f) b) (by
    rw [← Category.assoc, pushout.condition] :
      a ≫ f ≫ i' = b ≫ pushout.inr (a ≫ f) b)
  have hF : f ≫ i' = i ≫ F := (pushout.inl_desc _ _ _).symm
  have hp : IsPushout f i i' F := by
    have hh : pushout.inr a b ≫ F = pushout.inr (a ≫ f) b := pushout.inr_desc _ _ _
    apply IsPushout.of_left (p := hF) (t := IsPushout.of_hasPushout a b)
    rw [hh]
    exact IsPushout.of_hasPushout (a ≫ f) b
  let : Mono F := (monomorphisms SSet.{u}).of_isPushout hp.flip (inferInstance : Mono f)
  let C := pushout.desc c e hw
  let D := pushout.desc d e' hw'
  let G := C ≫ g'
  have hD : F ≫ D = C ≫ f' := by
    apply pushout.hom_ext
    · rw [← Category.assoc (pushout.inl a b) F, show pushout.inl a b ≫ F = f ≫ i' from
        pushout.inl_desc _ _ _, Category.assoc, show i' ≫ D = d from pushout.inl_desc _ _ _,
        show pushout.inl a b ≫ C ≫ f' = c ≫ f' from pushout.inl_desc_assoc _ _ _ _]
      exact hf
    · simp only [F, C, D, pushout.inr_desc_assoc, pushout.inr_desc]
      exact he.symm
  let t := pushout.map F G f' g' D (𝟙 Z) C hD (Category.comp_id _)
  have ht : categoricalEquivalences t :=
    categoricalEquivalences_pushout_map_of_mono_left F G f' g' C D (𝟙 Z)
      hD (Category.comp_id _) hc hd (categoricalEquivalences.id_mem _)
  have hG : i ≫ G = g := by
    change pushout.inl a b ≫ pushout.desc c e hw ≫ g' = g
    rw [pushout.inl_desc_assoc, ← hg]
  have hP : IsPushout f g (i' ≫ pushout.inl F G) (pushout.inr F G) :=
    hG ▸ hp.paste_vert (IsPushout.of_hasPushout F G)
  let s := hP.isoPushout.inv
  have hs : s ≫ t =
      pushout.map f g f' g' d (𝟙 Z) c hf (by simpa only [Category.comp_id] using hg) := by
    apply pushout.hom_ext
    · rw [← Category.assoc, IsPushout.inl_isoPushout_inv, Category.assoc]
      simp only [t, pushout.map, pushout.inl_desc]
      rw [pushout.inl_desc_assoc]
    · rw [← Category.assoc, IsPushout.inr_isoPushout_inv]
      simp only [t, pushout.map, pushout.inr_desc]
  rw [← hs]
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _) ht

section Frame

private abbrev P : SSet.{u} := Δ[0]
private abbrev middleBoundary : SSet.{u} := ∂Δ[1]
private abbrev middleEdge : SSet.{u} := Δ[1]
private abbrev middleInclusion : middleBoundary.{u} ⟶ middleEdge := (boundary 1).ι

private abbrev frame : SSet.{u} ⥤ SSet.{u} :=
  simplicialJoinFixedLeft P.{u} ⋙ simplicialJoinFixedRight P.{u}

private abbrev frameMap {A B : SSet.{u}} (f : A ⟶ B) :
    frame.obj A ⟶ frame.obj B :=
  jmap (jmap (𝟙 P.{u}) f) (𝟙 P.{u})

@[reassoc]
private theorem frameMap_comp {A B C : SSet.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    frameMap f ≫ frameMap g = frameMap (f ≫ g) :=
  (frame.map_comp f g).symm

private theorem frameMap_id (A : SSet.{u}) : frameMap (𝟙 A) = 𝟙 (frame.obj A) :=
  frame.map_id A

@[reassoc]
private theorem jmap_comp {A B A' B' A'' B'' : SSet.{u}}
    (f : A ⟶ A') (g : B ⟶ B') (h : A' ⟶ A'') (i : B' ⟶ B'') :
    jmap f g ≫ jmap h i = jmap (f ≫ h) (g ≫ i) :=
  (Functor.map_comp HigherToposTheory.simplicialJoinBifunctor _ _).symm

private theorem mono_frameMap {A B : SSet.{u}} (f : A ⟶ B) [Mono f] :
    Mono (frameMap f) := by
  let : Mono (jmap (𝟙 P.{u}) f) := simplicialJoin_map_mono _ _
  let : Mono (𝟙 P.{u}) := inferInstance
  exact simplicialJoin_map_mono (jmap (𝟙 P.{u}) f) (𝟙 P.{u})

private def frameStd (n : ℕ) : frame.obj (Δ[n] : SSet.{u}) ≅ Δ[0 + n + 1 + 0 + 1] :=
  (simplicialJoinFixedRight P.{u}).mapIso (simplicialJoinStdIso 0 n) ≪≫ simplicialJoinStdIso (0 + n + 1) 0

private def frameEmpty : (Δ[1] : SSet.{u}) ≅ frame.obj (⊥_ SSet.{u}) :=
  (simplicialJoinStdIso 0 0).symm ≪≫
    (simplicialJoinFixedRight P.{u}).mapIso (simplicialJoinRightUnitIso (initialIsInitial (C := SSet.{u})) P.{u})

private theorem frameStd_map {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    frameMap (stdSimplex.{u}.map f) ≫ (frameStd n).hom =
      (frameStd m).hom ≫ stdSimplex.map
        (AugmentedSimplexCategory.tensorHomOf (x₁ := ⦋0 + m + 1⦌) (y₁ := ⦋0 + n + 1⦌)
          (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) f) (𝟙 ⦋0⦌)) := by

  let g := AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) f
  have h₀ : jmap (𝟙 P.{u}) (stdSimplex.{u}.map f) ≫ (simplicialJoinStdIso 0 n).hom =
      (simplicialJoinStdIso 0 m).hom ≫ stdSimplex.map g := by
    have h := HigherToposTheory.simplicialJoinStdIso_naturality.{u} (𝟙 ⦋0⦌) f
    rwa [show stdSimplex.{u}.map (𝟙 ⦋0⦌) = 𝟙 P.{u} from CategoryTheory.Functor.map_id _ _] at h
  have h₁ : jmap (stdSimplex.{u}.map g) (𝟙 P.{u}) ≫ (simplicialJoinStdIso (0 + n + 1) 0).hom =
      (simplicialJoinStdIso (0 + m + 1) 0).hom ≫ stdSimplex.map
        (AugmentedSimplexCategory.tensorHomOf (x₁ := ⦋0 + m + 1⦌) (y₁ := ⦋0 + n + 1⦌)
          g (𝟙 ⦋0⦌)) := by
    have h := HigherToposTheory.simplicialJoinStdIso_naturality.{u} g (𝟙 ⦋0⦌)
    rwa [show stdSimplex.{u}.map (𝟙 ⦋0⦌) = 𝟙 P.{u} from CategoryTheory.Functor.map_id _ _] at h
  have h (k : ℕ) : (frameStd k).hom =
      jmap (simplicialJoinStdIso 0 k).hom (𝟙 P.{u}) ≫
        (simplicialJoinStdIso (0 + k + 1) 0).hom := rfl
  rw [h n, h m, ← Category.assoc, jmap_comp, h₀]
  change jmap ((simplicialJoinStdIso 0 m).hom ≫ stdSimplex.map g) (𝟙 P.{u} ≫ 𝟙 P.{u}) ≫ _ = _
  rw [← jmap_comp, Category.assoc, h₁, Category.assoc]

private theorem frameStd_δ (i : Fin 2) :
    frameMap (stdSimplex.{u}.δ i) ≫ (frameStd 1).hom =
      (frameStd 0).hom ≫ stdSimplex.δ (if i = 0 then (1 : Fin 4) else 2) := by
  change frameMap (stdSimplex.{u}.map (SimplexCategory.δ i)) ≫ (frameStd 1).hom = _
  rw [frameStd_map (SimplexCategory.δ i)]
  congr 2
  ext x
  fin_cases i <;> fin_cases x <;> rfl

private theorem frameEmpty_to :
    frameEmpty.{u}.hom ≫ frameMap (initial.to P.{u}) ≫ (frameStd 0).hom = stdSimplex.δ (1 : Fin 3) := by
  change (simplicialJoinStdIso 0 0).inv ≫
      jmap (simplicialJoinInl P.{u} (⊥_ SSet.{u})) (𝟙 P.{u}) ≫ jmap (jmap (𝟙 P.{u}) (initial.to P.{u})) (𝟙 P.{u}) ≫
        jmap (simplicialJoinStdIso 0 0).hom (𝟙 P.{u}) ≫ (simplicialJoinStdIso 1 0).hom = _
  rw [← Functor.map_comp_assoc]
  change (simplicialJoinStdIso 0 0).inv ≫
      jmap (simplicialJoinInl P.{u} (⊥_ SSet.{u}) ≫ jmap (𝟙 P.{u}) (initial.to P.{u})) (𝟙 P.{u} ≫ 𝟙 P.{u}) ≫
        jmap (simplicialJoinStdIso 0 0).hom (𝟙 P.{u}) ≫ (simplicialJoinStdIso 1 0).hom = _
  rw [HigherToposTheory.simplicialJoinInl_naturality, Category.id_comp, Category.id_comp,
    ← Functor.map_comp_assoc]
  change (simplicialJoinStdIso 0 0).inv ≫
      jmap (simplicialJoinInl P.{u} P.{u} ≫ (simplicialJoinStdIso 0 0).hom) (𝟙 P.{u} ≫ 𝟙 P.{u}) ≫
        (simplicialJoinStdIso 1 0).hom = _
  rw [HigherToposTheory.simplicialJoinStdIso_inl, Category.id_comp]
  have h : jmap (stdSimplex.{u}.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌)) (𝟙 P.{u}) ≫
      (simplicialJoinStdIso 1 0).hom = (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.map
        (AugmentedSimplexCategory.tensorHomOf (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌) (𝟙 ⦋0⦌)) := by
    have h := HigherToposTheory.simplicialJoinStdIso_naturality.{u}
      (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌) (𝟙 ⦋0⦌)
    rwa [show stdSimplex.{u}.map (𝟙 ⦋0⦌) = 𝟙 P.{u} from CategoryTheory.Functor.map_id _ _] at h
  rw [h, Iso.inv_hom_id_assoc]
  congr 1
  ext i
  fin_cases i <;> rfl

private theorem isPushout_middleBoundary :
    IsPushout (initial.to P.{u}) (initial.to P.{u})
      (boundary.ι (0 : Fin 2)) (boundary.ι (1 : Fin 2)) := by
  let E := (⊥ : (Δ[1] : SSet.{u}).Subcomplex)

  let e := (initialIsInitial (C := SSet.{u})).uniqueUpToIso
    (Subcomplex.isInitialBot (X := (Δ[1] : SSet.{u})))
  have hr : Subcomplex.range (stdSimplex.δ.{u} (0 : Fin 2)) ⊔
      Subcomplex.range (stdSimplex.δ (1 : Fin 2)) = boundary 1 := by
    rw [boundary_eq_iSup, stdSimplex.range_δ, stdSimplex.range_δ]
    apply le_antisymm
    · apply sup_le
      · exact le_iSup (fun i : Fin 2 ↦ stdSimplex.face.{u} {i}ᶜ) 0
      · exact le_iSup (fun i : Fin 2 ↦ stdSimplex.face.{u} {i}ᶜ) 1
    apply iSup_le
    intro i
    fin_cases i
    · exact le_sup_left
    · exact le_sup_right
  let i₀ := e.hom ≫ Subcomplex.homOfLE (bot_le : E ≤ stdSimplex.face {0}ᶜ) ≫
    (stdSimplex.faceSingletonComplIso (0 : Fin 2)).inv
  let i₁ := e.hom ≫ Subcomplex.homOfLE (bot_le : E ≤ stdSimplex.face {1}ᶜ) ≫
    (stdSimplex.faceSingletonComplIso (1 : Fin 2)).inv
  have hi₀ : i₀ ≫ stdSimplex.δ 0 = e.hom ≫ E.ι := by
    simp only [i₀, Category.assoc, ← stdSimplex.faceSingletonComplIso_hom_ι (0 : Fin 2),
      Iso.inv_hom_id_assoc, Subcomplex.homOfLE_ι]
    rfl
  have hi₁ : i₁ ≫ stdSimplex.δ 1 = e.hom ≫ E.ι := by
    simp only [i₁, Category.assoc, ← stdSimplex.faceSingletonComplIso_hom_ι (1 : Fin 2),
      Iso.inv_hom_id_assoc, Subcomplex.homOfLE_ι]
    rfl
  let : Mono (i₀ ≫ stdSimplex.δ 0) := by rw [hi₀]; infer_instance
  have hi : Subcomplex.range (stdSimplex.δ.{u} (0 : Fin 2)) ⊓
      Subcomplex.range (stdSimplex.δ (1 : Fin 2)) = Subcomplex.range (i₀ ≫ stdSimplex.δ 0) := by
    have he : Subcomplex.range e.hom = ⊤ := Subcomplex.range_eq_top e.hom
    rw [hi₀, Subcomplex.range_comp, he, Subcomplex.image_top,
      stdSimplex.range_δ, stdSimplex.range_δ, stdSimplex.face_inter_face]
    rw [show ({0}ᶜ ∩ {1}ᶜ : Finset (Fin 2)) = ∅ by decide, stdSimplex.face_empty]
    ext d x
    exact ⟨fun hx ↦ False.elim hx, fun ⟨a, _⟩ ↦ a.property⟩
  have h := Subcomplex.isPushout_of_range_sup_inf
    (show CommSq i₀ i₁ (stdSimplex.δ 0) (stdSimplex.δ 1) from ⟨hi₀.trans hi₁.symm⟩) hr hi
  have h₀ : (boundary 1).lift (stdSimplex.δ.{u} (0 : Fin 2)) (hr ▸ le_sup_left) =
      boundary.ι (0 : Fin 2) := by
    apply (cancel_mono (boundary 1).ι).1
    rw [Subcomplex.lift_ι, boundary.ι_ι]
  have h₁ : (boundary 1).lift (stdSimplex.δ.{u} (1 : Fin 2)) (hr ▸ le_sup_right) =
      boundary.ι (1 : Fin 2) := by
    apply (cancel_mono (boundary 1).ι).1
    rw [Subcomplex.lift_ι, boundary.ι_ι]
  rw [h₀, h₁, initialIsInitial.hom_ext i₀ (initial.to P.{u}),
    initialIsInitial.hom_ext i₁ (initial.to P.{u})] at h
  exact h

private theorem frameBoundary_isPushout :
    IsPushout (stdSimplex.{u}.δ (1 : Fin 3)) (stdSimplex.δ (1 : Fin 3))
      ((frameStd 0).inv ≫ frameMap (boundary.ι (0 : Fin 2)))
      ((frameStd 0).inv ≫ frameMap (boundary.ι (1 : Fin 2))) := by
  let : PreservesColimitsOfShape WalkingSpan (simplicialJoinFixedLeft P.{u}) :=
    simplicialJoinLeft_preservesPushouts P.{u}
  let : PreservesColimitsOfShape WalkingSpan (simplicialJoinFixedRight P.{u}) :=
    simplicialJoinRight_preservesPushouts P.{u}
  let h := isPushout_middleBoundary.{u}.map frame
  refine h.of_iso frameEmpty.symm (frameStd 0) (frameStd 0) (Iso.refl _)
    (by
      apply (cancel_epi frameEmpty.hom).1
      rw [Iso.symm_hom, Iso.hom_inv_id_assoc]
      exact frameEmpty_to)
    (by
      apply (cancel_epi frameEmpty.hom).1
      rw [Iso.symm_hom, Iso.hom_inv_id_assoc]
      exact frameEmpty_to)
    (by simp only [Iso.refl_hom, Category.comp_id, Iso.hom_inv_id_assoc]; rfl)
    (by simp only [Iso.refl_hom, Category.comp_id, Iso.hom_inv_id_assoc]; rfl)

private def frameBoundaryIso : frame.obj middleBoundary.{u} ≅ squareExtensionBoundary :=
  frameBoundary_isPushout.isoIsPushout _ _ isPushout_squareExtensionBoundary.flip

private theorem frameBoundaryIso_coface (i : Fin 2) :
    (frameStd.{u} 0).inv ≫ frameMap (boundary.ι i) ≫ frameBoundaryIso.hom ≫
      squareExtensionBoundary.ι = stdSimplex.δ (if i = 0 then (1 : Fin 4) else 2) := by
  fin_cases i
  · exact (IsPushout.inl_isoIsPushout_hom_assoc _ _ frameBoundary_isPushout
      isPushout_squareExtensionBoundary.flip _).trans (squareTriangle_ι 1 _)
  · exact (IsPushout.inr_isoIsPushout_hom_assoc _ _ frameBoundary_isPushout
      isPushout_squareExtensionBoundary.flip _).trans (squareTriangle_ι 2 _)

set_option maxHeartbeats 500000 in
private theorem frameBoundaryIso_inclusion :
    frameBoundaryIso.{u}.hom ≫ squareExtensionBoundary.ι =
      frameMap middleInclusion ≫ (frameStd 1).hom := by
  have h (i : Fin 2) :
      ((frameStd.{u} 0).inv ≫ frameMap (boundary.ι i)) ≫
        frameMap middleInclusion ≫ (frameStd 1).hom =
        stdSimplex.δ (if i = 0 then (1 : Fin 4) else 2) := by
    rw [Category.assoc, frameMap_comp_assoc, boundary.ι_ι, frameStd_δ,
      Iso.inv_hom_id_assoc]
  apply frameBoundary_isPushout.hom_ext
  · exact (Category.assoc _ _ _).trans ((frameBoundaryIso_coface 0).trans (h 0).symm)
  · exact (Category.assoc _ _ _).trans ((frameBoundaryIso_coface 1).trans (h 1).symm)

private def collapseFrame (K T : SSet.{u}) :
    K ⊗ frame.obj T ⟶ frame.obj (K ⊗ T) :=
  productJoinCollapse K (simplicialJoin P.{u} T) P.{u} ≫ jmap (prefixCollapse K P.{u} T) (𝟙 P.{u})

@[reassoc]
private theorem collapseFrame_parameter {K L : SSet.{u}} (k : K ⟶ L) (T : SSet.{u}) :
    (k ▷ frame.obj T) ≫ collapseFrame L T = collapseFrame K T ≫ frameMap (k ▷ T) := by
  change (k ▷ simplicialJoin (simplicialJoin P.{u} T) P.{u}) ≫
    (productJoinCollapse L (simplicialJoin P.{u} T) P.{u} ≫ _) =
      (productJoinCollapse K (simplicialJoin P.{u} T) P.{u} ≫ _) ≫ _
  rw [← Category.assoc, productJoinCollapse_parameter]
  rw [Category.assoc, ← Functor.map_comp]
  change _ ≫ jmap ((k ▷ simplicialJoin P.{u} T) ≫ prefixCollapse L P.{u} T) (𝟙 P.{u} ≫ 𝟙 P.{u}) = _
  rw [prefixCollapse_parameter]
  simp only [frameMap, Category.assoc, ← Functor.map_comp, Category.id_comp]
  rfl

@[reassoc]
private theorem collapseFrame_middle (K : SSet.{u}) {S T : SSet.{u}} (f : S ⟶ T) :
    (K ◁ frameMap f) ≫ collapseFrame K T = collapseFrame K S ≫ frameMap (K ◁ f) := by
  change (K ◁ jmap (jmap (𝟙 P.{u}) f) (𝟙 P.{u})) ≫
    (productJoinCollapse K (simplicialJoin P.{u} T) P.{u} ≫ _) =
      (productJoinCollapse K (simplicialJoin P.{u} S) P.{u} ≫ _) ≫ _
  rw [← Category.assoc, productJoinCollapse_left]
  rw [Category.assoc, ← Functor.map_comp]
  change _ ≫ jmap ((K ◁ jmap (𝟙 P.{u}) f) ≫ prefixCollapse K P.{u} T) (𝟙 P.{u} ≫ 𝟙 P.{u}) = _
  rw [prefixCollapse_right]
  simp only [frameMap, Category.assoc, ← Functor.map_comp, Category.id_comp]
  rfl

@[reassoc]
private theorem collapseFrame_projection (K T : SSet.{u}) :
    collapseFrame K T ≫ frameMap (snd K T) = snd K (frame.obj T) := by
  rw [collapseFrame, Category.assoc, ← Functor.map_comp]
  change _ ≫ jmap (prefixCollapse K P.{u} T ≫ jmap (𝟙 P.{u}) (snd K T)) (𝟙 P.{u} ≫ 𝟙 P.{u}) = _
  rw [prefixCollapse_projection, Category.id_comp, productJoinCollapse_projection]
  rfl

private abbrev rightFrame (K T : SSet.{u}) := simplicialJoin (K ⊗ simplicialJoin P.{u} T) P.{u}

private abbrev rightFrameMap (K : SSet.{u}) {S T : SSet.{u}} (i : S ⟶ T) :
    rightFrame K S ⟶ rightFrame K T :=
  jmap (K ◁ jmap (𝟙 P.{u}) i) (𝟙 P.{u})

private abbrev afterRightProjection (K S : SSet.{u}) :
    rightFrame K S ⟶ frame.obj S :=
  jmap (snd K (simplicialJoin P.{u} S)) (𝟙 P.{u})

private theorem afterRightProjection_compat (K S : SSet.{u}) :
    productJoinCollapse K (simplicialJoin P.{u} S) P.{u} ≫ afterRightProjection K S =
      snd K (frame.obj S) :=
  productJoinCollapse_projection K _ P.{u}

private theorem categoricalEquivalences_pushoutDesc_congr
    {V W X Y : SSet.{u}} {a a' : V ⟶ X} {b : V ⟶ W} (h : a = a')
    {c : X ⟶ Y} {d : W ⟶ Y} (w : a ≫ c = b ≫ d) (w' : a' ≫ c = b ≫ d)
    (hc : categoricalEquivalences (pushout.desc c d w')) :
    categoricalEquivalences (pushout.desc c d w) := by
  subst a'
  exact hc

private theorem categoricalEquivalences_relativeRightFrame (K : SSet.{u})
    {S T : SSet.{u}} (i : S ⟶ T) [Mono i] :
    categoricalEquivalences
      (pushout.map (K ◁ frameMap i) (snd K (frame.obj S))
        (rightFrameMap K i) (afterRightProjection K S)
        (productJoinCollapse K (simplicialJoin P.{u} T) P.{u}) (𝟙 (frame.obj S))
        (productJoinCollapse K (simplicialJoin P.{u} S) P.{u})
        (productJoinCollapse_left (jmap (𝟙 P.{u}) i))
        (by rw [afterRightProjection_compat, Category.comp_id])) := by
  let : Mono (frameMap i) := mono_frameMap i
  let : Mono (jmap (𝟙 P.{u}) i) := simplicialJoin_map_mono _ _
  let : Mono (K ◁ jmap (𝟙 P.{u}) i) :=
    inferInstanceAs (Mono ((tensorLeft K).map (jmap (𝟙 P.{u}) i)))
  let : Mono (rightFrameMap K i) := simplicialJoin_map_mono _ _
  let a := K ◁ simplicialJoinInr (simplicialJoin P.{u} S) P.{u}
  let b := snd K P.{u}
  let f := K ◁ frameMap i
  let : Mono f := inferInstanceAs (Mono ((tensorLeft K).map (frameMap i)))
  let f' := rightFrameMap K i
  let e := simplicialJoinInr (K ⊗ simplicialJoin P.{u} S) P.{u}
  let e' := simplicialJoinInr (K ⊗ simplicialJoin P.{u} T) P.{u}
  have ha : a ≫ f = K ◁ simplicialJoinInr (simplicialJoin P.{u} T) P.{u} := by
    simp only [a, f, ← whiskerLeft_comp, frameMap, jmap, HigherToposTheory.simplicialJoinInr_naturality,
      Category.id_comp]
    rfl
  have he : e ≫ f' = e' := by
    simp only [e, f', e', rightFrameMap, jmap, HigherToposTheory.simplicialJoinInr_naturality,
      Category.id_comp]
  have hc := categoricalEquivalences_productJoinPushoutComparison K (simplicialJoin P.{u} S) P.{u}
  have hd' := categoricalEquivalences_productJoinPushoutComparison K (simplicialJoin P.{u} T) P.{u}
  have hd : categoricalEquivalences
      (pushout.desc (productJoinCollapse K (simplicialJoin P.{u} T) P.{u}) e'
        (f := a ≫ f) (g := b) (by rw [ha]; exact productJoinCollapse_inr K _ P.{u})) := by
    exact categoricalEquivalences_pushoutDesc_congr ha _ _ hd'
  exact categoricalEquivalences_relativeCollapse a b f (snd K (frame.obj S))
    f' (afterRightProjection K S) (productJoinCollapse K (simplicialJoin P.{u} S) P.{u})
    (productJoinCollapse K (simplicialJoin P.{u} T) P.{u}) e e'
    (productJoinCollapse_inr K _ P.{u}) (by rw [ha]; exact productJoinCollapse_inr K _ P.{u})
    (productJoinCollapse_left (jmap (𝟙 P.{u}) i)) (afterRightProjection_compat K S).symm he hc hd

private theorem categoricalEquivalences_joinedPrefix (K S : SSet.{u}) :
    categoricalEquivalences
      (pushout.desc (jmap (prefixCollapse K P.{u} S) (𝟙 P.{u}))
        (jmap (simplicialJoinInl P.{u} (K ⊗ S)) (𝟙 P.{u}))
        (f := jmap (K ◁ simplicialJoinInl P.{u} S) (𝟙 P.{u}))
        (g := jmap (snd K P.{u}) (𝟙 P.{u}))
        (by rw [← Functor.map_comp, ← Functor.map_comp]
            congr 1
            exact Prod.ext (prefixCollapse_inl K P.{u} S) rfl)) := by
  let c := jmap (prefixCollapse K P.{u} S) (𝟙 P.{u})
  let e := jmap (simplicialJoinInl P.{u} (K ⊗ S)) (𝟙 P.{u})
  let F := simplicialJoinFixedRight P.{u}
  let : PreservesColimitsOfShape WalkingSpan F := simplicialJoinRight_preservesPushouts P.{u}
  let a := K ◁ simplicialJoinInl P.{u} S
  let b := snd K P.{u}
  let q := (IsPushout.of_hasPushout a b).map F
  have hc : q.isoPushout.inv ≫ F.map (prefixPushoutComparison K P.{u} S) =
      pushout.desc c e (by
        change F.map a ≫ F.map (prefixCollapse K P.{u} S) =
          F.map b ≫ F.map (simplicialJoinInl P.{u} (K ⊗ S))
        rw [← F.map_comp, ← F.map_comp, prefixCollapse_inl]) := by
    apply pushout.hom_ext
    · rw [IsPushout.inl_isoPushout_inv_assoc, ← F.map_comp]
      rw [show pushout.inl a b ≫ prefixPushoutComparison K P.{u} S =
        prefixCollapse K P S from pushout.inl_desc _ _ _, pushout.inl_desc]
      rfl
    · rw [IsPushout.inr_isoPushout_inv_assoc, ← F.map_comp]
      rw [show pushout.inr a b ≫ prefixPushoutComparison K P.{u} S =
        simplicialJoinInl P (K ⊗ S) from pushout.inr_desc _ _ _, pushout.inr_desc]
      rfl
  have h := categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso q.isoPushout.inv)
    (categoricalEquivalences_simplicialJoin_map
      (categoricalEquivalences_prefixPushoutComparison K P.{u} S) (categoricalEquivalences.id_mem P.{u}))
  change categoricalEquivalences (q.isoPushout.inv ≫ F.map (prefixPushoutComparison K P.{u} S)) at h
  rwa [hc] at h

private abbrev leftFrameMap (K T : SSet.{u}) : rightFrame K T ⟶ frame.obj (K ⊗ T) :=
  jmap (prefixCollapse K P.{u} T) (𝟙 P.{u})

private theorem leftFrameMap_middle (K : SSet.{u}) {S T : SSet.{u}} (i : S ⟶ T) :
    rightFrameMap K i ≫ leftFrameMap K T = leftFrameMap K S ≫ frameMap (K ◁ i) := by
  change jmap (K ◁ jmap (𝟙 P) i) (𝟙 P) ≫ jmap (prefixCollapse K P T) (𝟙 P) =
    jmap (prefixCollapse K P S) (𝟙 P) ≫ jmap (jmap (𝟙 P) (K ◁ i)) (𝟙 P)
  rw [jmap_comp, jmap_comp, prefixCollapse_right]

private theorem leftFrameMap_projection (K S : SSet.{u}) :
    leftFrameMap K S ≫ frameMap (snd K S) = afterRightProjection K S := by
  change jmap (prefixCollapse K P S) (𝟙 P) ≫ jmap (jmap (𝟙 P) (snd K S)) (𝟙 P) = _
  rw [jmap_comp, prefixCollapse_projection, Category.id_comp]

private def relativeLeftFrame (K : SSet.{u}) {S T : SSet.{u}} (i : S ⟶ T) :
    pushout (rightFrameMap K i) (afterRightProjection K S) ⟶
      pushout (frameMap (K ◁ i)) (frameMap (snd K S)) :=
  pushout.map _ _ _ _ (leftFrameMap K T) (𝟙 _) (leftFrameMap K S)
    (leftFrameMap_middle K i) ((Category.comp_id _).trans (leftFrameMap_projection K S).symm)

private theorem categoricalEquivalences_relativeLeftFrame (K : SSet.{u})
    {S T : SSet.{u}} (i : S ⟶ T) [Mono i] :
    categoricalEquivalences (relativeLeftFrame K i) := by
  let : Mono (jmap (𝟙 P.{u}) i) := simplicialJoin_map_mono _ _
  let : Mono (K ◁ jmap (𝟙 P.{u}) i) :=
    inferInstanceAs (Mono ((tensorLeft K).map (jmap (𝟙 P.{u}) i)))
  let : Mono (rightFrameMap K i) := simplicialJoin_map_mono _ _
  let : Mono (K ◁ i) := inferInstanceAs (Mono ((tensorLeft K).map i))
  let : Mono (frameMap (K ◁ i)) := mono_frameMap (K ◁ i)
  let a := jmap (K ◁ simplicialJoinInl P.{u} S) (𝟙 P.{u})
  let b := jmap (snd K P.{u}) (𝟙 P.{u})
  let f := rightFrameMap K i
  let f' := frameMap (K ◁ i)
  let e := jmap (simplicialJoinInl P.{u} (K ⊗ S)) (𝟙 P.{u})
  let e' := jmap (simplicialJoinInl P.{u} (K ⊗ T)) (𝟙 P.{u})
  have ha : a ≫ f = jmap (K ◁ simplicialJoinInl P.{u} T) (𝟙 P.{u}) := by
    change jmap (K ◁ simplicialJoinInl P S) (𝟙 P) ≫ jmap (K ◁ jmap (𝟙 P) i) (𝟙 P) = _
    rw [jmap_comp, ← whiskerLeft_comp, HigherToposTheory.simplicialJoinInl_naturality,
      Category.id_comp, Category.id_comp]
  have he : e ≫ f' = e' := by
    change jmap (simplicialJoinInl P (K ⊗ S)) (𝟙 P) ≫ jmap (jmap (𝟙 P) (K ◁ i)) (𝟙 P) = _
    rw [jmap_comp, HigherToposTheory.simplicialJoinInl_naturality, Category.id_comp, Category.id_comp]
  have hw : a ≫ leftFrameMap K S = b ≫ e := by
    change jmap (K ◁ simplicialJoinInl P S) (𝟙 P) ≫ jmap (prefixCollapse K P S) (𝟙 P) =
      jmap (snd K P) (𝟙 P) ≫ jmap (simplicialJoinInl P (K ⊗ S)) (𝟙 P)
    rw [jmap_comp, jmap_comp, prefixCollapse_inl]
  have hw' : (a ≫ f) ≫ leftFrameMap K T = b ≫ e' := by
    rw [ha]
    change jmap (K ◁ simplicialJoinInl P T) (𝟙 P) ≫ jmap (prefixCollapse K P T) (𝟙 P) =
      jmap (snd K P) (𝟙 P) ≫ jmap (simplicialJoinInl P (K ⊗ T)) (𝟙 P)
    rw [jmap_comp, jmap_comp, prefixCollapse_inl]
  exact categoricalEquivalences_relativeCollapse a b f (afterRightProjection K S)
    f' (frameMap (snd K S)) (leftFrameMap K S) (leftFrameMap K T) e e' hw hw'
    (leftFrameMap_middle K i) (leftFrameMap_projection K S).symm he
    (categoricalEquivalences_joinedPrefix K S)
    (categoricalEquivalences_pushoutDesc_congr ha _ _ (categoricalEquivalences_joinedPrefix K T))

private abbrev extensionTest (K : SSet.{u}) : SSet.{u} :=
  pushout (K ◁ frameMap middleInclusion) (snd K (frame.obj middleBoundary))

private abbrev mappingTest (K : SSet.{u}) : SSet.{u} :=
  pushout (frameMap (K ◁ middleInclusion)) (frameMap (snd K middleBoundary))

private def squareTestComparison (K : SSet.{u}) : extensionTest K ⟶ mappingTest K :=
  pushout.map (K ◁ frameMap middleInclusion) (snd K (frame.obj middleBoundary))
    (frameMap (K ◁ middleInclusion)) (frameMap (snd K middleBoundary))
    (collapseFrame K middleEdge) (𝟙 _) (collapseFrame K middleBoundary)
    (collapseFrame_middle K middleInclusion) (by rw [collapseFrame_projection, Category.comp_id])

private def extensionTestMap {K L : SSet.{u}} (k : K ⟶ L) :
    extensionTest K ⟶ extensionTest L :=
  pushout.map (K ◁ frameMap middleInclusion) (snd K (frame.obj middleBoundary))
    (L ◁ frameMap middleInclusion) (snd L (frame.obj middleBoundary))
    (k ▷ frame.obj middleEdge) (𝟙 _) (k ▷ frame.obj middleBoundary)
    (whisker_exchange _ _) (by rw [whiskerRight_snd, Category.comp_id])

private def mappingTestMap {K L : SSet.{u}} (k : K ⟶ L) :
    mappingTest K ⟶ mappingTest L :=
  pushout.map (frameMap (K ◁ middleInclusion)) (frameMap (snd K middleBoundary))
    (frameMap (L ◁ middleInclusion)) (frameMap (snd L middleBoundary))
    (frameMap (k ▷ middleEdge)) (𝟙 _) (frameMap (k ▷ middleBoundary))
    (by rw [frameMap_comp, frameMap_comp, whisker_exchange])
    (by rw [Category.comp_id, frameMap_comp, whiskerRight_snd])

private theorem squareTestComparison_naturality {K L : SSet.{u}} (k : K ⟶ L) :
    extensionTestMap k ≫ squareTestComparison L =
      squareTestComparison K ≫ mappingTestMap k := by
  apply pushout.hom_ext
  · simp only [extensionTestMap, mappingTestMap, squareTestComparison, pushout.map,
      Category.assoc, pushout.inl_desc_assoc, pushout.inl_desc]
    exact collapseFrame_parameter_assoc k middleEdge _
  · simp only [extensionTestMap, mappingTestMap, squareTestComparison, pushout.map,
      pushout.inr_desc_assoc, pushout.inr_desc, Category.id_comp]

-- If a parameter inclusion meets the old boundary in the prescribed
-- pushout product, the comparison of the two attached test shapes is monic.
private theorem mono_relativeTestMap {A B A' B' Q Z : SSet.{u}}
    {i : A ⟶ B} {j : A ⟶ Q} {u : A ⟶ A'} {v : B ⟶ B'} {i' : A' ⟶ B'}
    {j' : A' ⟶ Q} {a : A' ⟶ Z} {b : B ⟶ Z} (h : IsPushout i u b a)
    (w : Z ⟶ B') [Mono w] (ha : a ≫ w = i') (hb : b ≫ w = v)
    (hj : j = u ≫ j') :
    Mono (pushout.map i j i' j' v (𝟙 Q) u (by rw [← ha, ← hb, h.w_assoc])
      (by rw [Category.comp_id, hj])) := by
  let d := h.desc (pushout.inl i j) (j' ≫ pushout.inr i j) (by
    rw [← Category.assoc, ← hj, pushout.condition])
  have hd : IsPushout a j' d (pushout.inr i j) := by
    have hout : IsPushout i (u ≫ j') (b ≫ d) (pushout.inr i j) := by
      rw [← hj, h.inl_desc]
      exact IsPushout.of_hasPushout i j
    refine hout.of_top ?_ h
    exact h.inr_desc _ _ _
  let t := pushout.map i j i' j' v (𝟙 Q) u (by rw [← ha, ← hb, h.w_assoc])
    (by rw [Category.comp_id, hj])
  have ht : w ≫ pushout.inl i' j' = d ≫ t := by
    apply h.hom_ext
    · rw [← Category.assoc, hb, ← Category.assoc, h.inl_desc]
      exact (pushout.inl_desc _ _ _).symm
    · rw [← Category.assoc, ha, pushout.condition, ← Category.assoc, h.inr_desc]
      simp only [t, pushout.map, Category.assoc, pushout.inr_desc, Category.id_comp]
  have ht' : pushout.inr i' j' = pushout.inr i j ≫ t := by
    simp only [t, pushout.map, pushout.inr_desc, Category.id_comp]
  have hp : IsPushout w d (pushout.inl i' j') t := by
    refine (show IsPushout (a ≫ w) j' (pushout.inl i' j') (pushout.inr i j ≫ t) by
      rw [ha, ← ht']; exact IsPushout.of_hasPushout i' j').of_left ht hd
  exact (monomorphisms SSet.{u}).of_isPushout hp.flip (inferInstance : Mono w)

private theorem mono_extensionTestMap {K L : SSet.{u}} (k : K ⟶ L) [Mono k] :
    Mono (extensionTestMap k) := by
  let : Mono (frameMap middleInclusion.{u}) := mono_frameMap middleInclusion
  let p := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) k (frameMap middleInclusion)
  let : Mono p.ι := mono_pushoutProduct p
  exact mono_relativeTestMap p.isPushout.flip p.ι p.inl_ι p.inr_ι (whiskerRight_snd _ _).symm

private theorem mono_mappingTestMap {K L : SSet.{u}} (k : K ⟶ L) [Mono k] :
    Mono (mappingTestMap k) := by
  let : PreservesColimitsOfShape WalkingSpan (simplicialJoinFixedLeft P.{u}) :=
    simplicialJoinLeft_preservesPushouts P
  let : PreservesColimitsOfShape WalkingSpan (simplicialJoinFixedRight P.{u}) :=
    simplicialJoinRight_preservesPushouts P
  let p := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) k middleInclusion
  let : Mono p.ι := mono_pushoutProduct p
  let : Mono (frameMap p.ι) := mono_frameMap p.ι
  exact mono_relativeTestMap (p.isPushout.flip.map frame) (frameMap p.ι)
    ((frameMap_comp _ _).trans (congrArg frame.map p.inl_ι))
    ((frameMap_comp _ _).trans (congrArg frame.map p.inr_ι))
    (((frameMap_comp _ _).trans (congrArg frame.map (whiskerRight_snd _ _))).symm)

private theorem categoricalEquivalences_squareTestComparison (K : SSet.{u}) :
    categoricalEquivalences (squareTestComparison K) := by
  let r := pushout.map (K ◁ frameMap middleInclusion) (snd K (frame.obj middleBoundary))
    (rightFrameMap K middleInclusion) (afterRightProjection K middleBoundary)
    (productJoinCollapse K (simplicialJoin P middleEdge) P) (𝟙 _)
    (productJoinCollapse K (simplicialJoin P middleBoundary) P)
    (productJoinCollapse_left (jmap (𝟙 P) middleInclusion))
    (by rw [afterRightProjection_compat, Category.comp_id])
  let l := relativeLeftFrame K middleInclusion
  have he : squareTestComparison K = r ≫ l := by
    apply pushout.hom_ext
    · simp only [squareTestComparison, collapseFrame, r, l, relativeLeftFrame, leftFrameMap, pushout.map, pushout.inl_desc,
        pushout.inl_desc_assoc, Category.assoc]
    · simp only [squareTestComparison, r, l, relativeLeftFrame, pushout.map, pushout.inr_desc, pushout.inr_desc_assoc,
        Category.id_comp]
  rw [he]
  exact categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences_relativeRightFrame K middleInclusion)
    (categoricalEquivalences_relativeLeftFrame K middleInclusion)

private theorem isPushout_parameterBoundary (K : SSet.{u}) :
    IsPushout (K ◁ initial.to P.{u}) (K ◁ initial.to P.{u})
      (K ◁ boundary.ι (0 : Fin 2)) (K ◁ boundary.ι (1 : Fin 2)) :=
  isPushout_middleBoundary.map (tensorLeft K)

-- The absolute fibrant mapping test gives a relative approximation after
-- factoring the test comparison into a monomorphism and a trivial fibration.
private theorem relativeCategoricalApproximation
    {Q X Y C : SSet.{u}} [C.Quasicategory]
    (q : Q ⟶ X) [Mono q] (f : X ⟶ Y) [Mono (q ≫ f)]
    (hf : categoricalEquivalences f) (a : X ⟶ C) :
    ∃ b : Y ⟶ C, ∃ H : X ⊗ Δ[1] ⟶ C,
      (q ≫ f) ≫ b = q ≫ a ∧ SSet.ι₀ ≫ H = a ∧ SSet.ι₁ ≫ H = f ≫ b ∧
        (q ▷ Δ[1]) ≫ H = fst Q Δ[1] ≫ q ≫ a := by
  let F := factorizationData (monomorphisms SSet.{u}) (monomorphisms SSet.{u}).rlp f
  let : Mono F.i := F.hi
  have hi : categoricalEquivalences F.i :=
    categoricalEquivalences.of_postcomp _ F.p (categoricalEquivalence_of_rlp_monomorphisms F.hp)
      (by rw [F.fac]; exact hf)
  obtain ⟨e, he⟩ := extends_of_mono_categoricalEquivalence F.i hi a
  have sq : CommSq (q ≫ F.i) (q ≫ f) F.p (𝟙 Y) :=
    ⟨by rw [Category.assoc, F.fac, Category.comp_id]⟩
  have hl := (F.hp _ (show Mono (q ≫ f) from inferInstance)).sq_hasLift sq
  let s := sq.lift
  have hs₀ : (q ≫ f) ≫ s = q ≫ F.i := sq.fac_left
  have hs₁ : s ≫ F.p = 𝟙 Y := sq.fac_right
  let b := s ≫ e
  have hb : (q ≫ f) ≫ b = q ≫ a := by rw [← Category.assoc, hs₀, Category.assoc, he]

  obtain ⟨H, H₀, H₁, Hrel⟩ := LeanFormalizations.Quasicategories.relativeCylinder F.hp s hs₁
  refine ⟨b, (F.i ▷ Δ[1]) ≫ H ≫ e, hb, ?_, ?_, ?_⟩
  · rw [SSet.ι₀_comp_assoc, reassoc_of% H₀, he]
  · rw [SSet.ι₁_comp_assoc, reassoc_of% H₁, ← Category.assoc F.i, F.fac]
  · rw [← comp_whiskerRight_assoc, ← hs₀, comp_whiskerRight_assoc,
      reassoc_of% Hrel, whiskerRight_fst_assoc, ← Category.assoc (q ≫ f), hs₀,
      Category.assoc, he]

section Slice

private abbrev frameLeft (T : SSet.{u}) : simplicialJoin P.{u} P ⟶ frame.obj T :=
  jmap (simplicialJoinInl P T) (𝟙 P)

@[reassoc]
private theorem frameLeft_naturality {T U : SSet.{u}} (k : T ⟶ U) :
    frameLeft T ≫ frameMap k = frameLeft U := by
  rw [show frameLeft T ≫ frameMap k =
    jmap (simplicialJoinInl P T ≫ jmap (𝟙 P) k) (𝟙 P ≫ 𝟙 P) from (Functor.map_comp _ _ _).symm,
    HigherToposTheory.simplicialJoinInl_naturality, Category.id_comp, Category.id_comp]

private def frameBoundaryDiagram {C : SSet.{u}}
    (σ : (squareExtensionBoundary : SSet.{u}) ⟶ C) :
    frame.obj middleBoundary ⟶ C :=
  frameBoundaryIso.hom ≫ σ

/-- The long edge as the original square's map on the join of its two outer vertices. -/
def squareExtensionDiagonal {C : SSet.{u}}
    (σ : (squareExtensionBoundary : SSet.{u}) ⟶ C) :
    simplicialJoin (Δ[0] : SSet.{u}) Δ[0] ⟶ C :=
  frameLeft middleBoundary ≫ frameBoundaryDiagram σ

private abbrev frameTarget {C : SSet.{u}} (α : simplicialJoin P.{u} P ⟶ C) : P.{u} ⟶ C :=
  simplicialJoinInr P P ≫ α

private def frameSliceVertex {C : SSet.{u}} (α : simplicialJoin P.{u} P ⟶ C) :
    P.{u} ⟶ simplicialOvercategory (frameTarget α) :=
  (simplicialOvercategoryHomEquiv (frameTarget α) P).symm ⟨α, rfl⟩

/-- The iterated slice at the terminal vertex and the given diagonal of the square. -/
def squareExtensionSlice {C : SSet.{u}}
    (σ : (squareExtensionBoundary : SSet.{u}) ⟶ C) : SSet.{u} :=
  simplicialUndercategory (frameSliceVertex (squareExtensionDiagonal σ))

set_option allowUnsafeReducibility true in
attribute [local reducible] squareExtensionSlice

private def frameSliceEquiv {C T : SSet.{u}} (α : simplicialJoin P.{u} P ⟶ C) :
    (T ⟶ simplicialUndercategory (frameSliceVertex α)) ≃
      { d : frame.obj T ⟶ C // frameLeft T ≫ d = α } := by
  let y := frameTarget α
  let a := frameSliceVertex α
  let V := simplicialOvercategory y
  let E := simplicialOvercategoryHomEquiv y (simplicialJoin P T)
  let E₀ := simplicialOvercategoryHomEquiv y P
  have ha : (E₀ a).val = α :=
    congrArg Subtype.val (E₀.apply_symm_apply ⟨α, rfl⟩)
  have hval (f : simplicialJoin P T ⟶ V) :
      (E₀ (simplicialJoinInl P T ≫ f)).val = frameLeft T ≫ (E f).val :=
    simplicialOvercategoryHomEquiv_naturality y (simplicialJoinInl P T) f
  refine (simplicialUndercategoryHomEquiv a T).trans
    { toFun := fun f ↦ ⟨(E f.val).val, ?_⟩
      invFun := fun d ↦ ⟨E.symm ⟨d.val, ?_⟩, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · rw [← hval, f.property, ha]
  · have h := congrArg (simplicialJoinInr P P ≫ ·) d.property
    dsimp only [frameLeft, jmap] at h
    rw [← Category.assoc, HigherToposTheory.simplicialJoinInr_naturality,
      Category.id_comp] at h
    exact h
  · apply E₀.injective
    apply Subtype.ext
    rw [hval, E.apply_symm_apply, d.property, ha]
  · intro f
    apply Subtype.ext
    exact E.symm_apply_apply f.val
  · intro d
    apply Subtype.ext
    exact congrArg (fun f : { f : simplicialJoin (simplicialJoin P T) P ⟶ C //
      simplicialJoinInr (simplicialJoin P T) P ≫ f = y } ↦ f.val) (E.apply_symm_apply _)

private theorem frameSliceEquiv_naturality {C T U : SSet.{u}}
    (α : simplicialJoin P.{u} P ⟶ C) (k : T ⟶ U)
    (f : U ⟶ simplicialUndercategory (frameSliceVertex α)) :
    (frameSliceEquiv α (k ≫ f)).val =
      frameMap k ≫ (frameSliceEquiv α f).val := by
  change (simplicialOvercategoryHomEquiv _ _ ((simplicialUndercategoryHomEquiv _ _ (k ≫ f)).val)).val =
    _ ≫ (simplicialOvercategoryHomEquiv _ _ ((simplicialUndercategoryHomEquiv _ _ f).val)).val
  rw [simplicialUndercategoryHomEquiv_naturality, simplicialOvercategoryHomEquiv_naturality]

set_option maxHeartbeats 600000 in
private def squareEndpointMap {C : SSet.{u}} (σ : (squareExtensionBoundary : SSet.{u}) ⟶ C)
    (i : Fin 2) : P.{u} ⟶ squareExtensionSlice σ :=
  (frameSliceEquiv (squareExtensionDiagonal σ)).symm
    ⟨frameMap (boundary.ι i.rev) ≫ frameBoundaryDiagram σ, by
      exact frameLeft_naturality_assoc (boundary.ι i.rev) _⟩

/-- The two vertices in the original iterated slice, read from the triangular
faces of the square. Index 0 omits vertex 2 and index 1 omits vertex 1. -/
def squareExtensionSliceVertex {C : SSet.{u}} (σ : (squareExtensionBoundary : SSet.{u}) ⟶ C)
    (i : Fin 2) : (squareExtensionSlice σ) _⦋0⦌ :=
  SSet.yonedaEquiv (squareEndpointMap σ i)

/-- The original left mapping space from the vertex on face 013 to the vertex on face 023. -/
abbrev squareExtensionMappingSpace {C : SSet.{u}}
    (σ : (squareExtensionBoundary : SSet.{u}) ⟶ C) :=
  LeanFormalizations.Quasicategories.leftMappingSpace
    (squareExtensionSliceVertex σ 0) (squareExtensionSliceVertex σ 1)

private abbrev squareCylinder {C : SSet.{u}} (σ : (squareExtensionBoundary : SSet.{u}) ⟶ C) :=
  cylinderMappingFiber (squareExtensionSliceVertex σ 0) (squareExtensionSliceVertex σ 1)

private theorem squareExtensionSlice_quasicategory {C : SSet.{u}} [C.Quasicategory]
    (σ : (squareExtensionBoundary : SSet.{u}) ⟶ C) : (squareExtensionSlice σ).Quasicategory := by
  let : (simplicialOvercategory (frameTarget (squareExtensionDiagonal σ))).Quasicategory :=
    quasicategory_simplicialOvercategory _
  exact quasicategory_simplicialUndercategory _

private theorem frameBoundaryParameter_isPushout (K : SSet.{u}) :
    IsPushout (frameMap (K ◁ initial.to P.{u})) (frameMap (K ◁ initial.to P.{u}))
      (frameMap (K ◁ boundary.ι (0 : Fin 2))) (frameMap (K ◁ boundary.ι (1 : Fin 2))) := by
  let : PreservesColimitsOfShape WalkingSpan (simplicialJoinFixedLeft P.{u}) :=
    simplicialJoinLeft_preservesPushouts P
  let : PreservesColimitsOfShape WalkingSpan (simplicialJoinFixedRight P.{u}) :=
    simplicialJoinRight_preservesPushouts P
  exact (isPushout_middleBoundary.map (tensorLeft K)).map frame

private theorem cylinderEndpoint_factor (K : SSet.{u}) (i : Fin 2) :
    leftCylinderEndpoint i K ≫ (β_ middleEdge K).hom =
      lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm i)) := by
  rw [leftCylinderEndpoint, lift_braiding_hom]

private theorem cylinderEndpoint_join {C K : SSet.{u}}
    (σ : (squareExtensionBoundary : SSet.{u}) ⟶ C) (i : Fin 2) :
    (frameSliceEquiv (squareExtensionDiagonal σ)
      (SSet.const (squareExtensionSliceVertex σ i) : K ⟶ squareExtensionSlice σ)).val =
      frameMap (stdSimplex.isTerminalObj₀.from K) ≫
        frameMap (boundary.ι i.rev) ≫ frameBoundaryDiagram σ := by
  have h : (SSet.const (squareExtensionSliceVertex σ i) : P.{u} ⟶ _) = squareEndpointMap σ i := by
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_const]
    rfl
  rw [← SSet.comp_const (stdSimplex.isTerminalObj₀.from K), h, frameSliceEquiv_naturality,
    squareEndpointMap, Equiv.apply_symm_apply]

private theorem endpoint_chart (K : SSet.{u}) (i : Fin 2) :
    (K ◁ boundary.ι (n := 0) i.rev) ≫ (K ◁ middleInclusion) =
      fst K P.{u} ≫ leftCylinderEndpoint i K ≫ (β_ middleEdge K).hom := by
  rw [← whiskerLeft_comp, boundary.ι_ι, cylinderEndpoint_factor]
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · simp only [whiskerLeft_snd, Category.assoc, lift_snd, SSet.comp_const]
    have hi : stdSimplex.δ i.rev = (SSet.const (stdSimplex.obj₀Equiv.symm i) : P.{u} ⟶ middleEdge) := by
      fin_cases i
      · exact stdSimplex.δ_one_eq_const
      · exact stdSimplex.δ_zero_eq_const
    rw [hi, SSet.comp_const]

private theorem terminal_fst_comp (K : SSet.{u}) :
    fst K P.{u} ≫ stdSimplex.isTerminalObj₀.from K = snd K P.{u} :=
  stdSimplex.isTerminalObj₀.hom_ext _ _

private instance epi_frameMap_fst (K : SSet.{u}) : Epi (frameMap (fst K P.{u})) := by
  let l := lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K)
  have h : frameMap l ≫ frameMap (fst K P.{u}) = 𝟙 _ := by
    rw [frameMap_comp, lift_fst, frameMap_id]
  exact (show IsSplitEpi (frameMap (fst K P.{u})) from ⟨⟨frameMap l, h⟩⟩).epi

private theorem cylinderEnds_restrict {C K : SSet.{u}}
    (σ : (squareExtensionBoundary : SSet.{u}) ⟶ C)
    (f : (Δ[1] : SSet.{u}) ⊗ K ⟶ squareExtensionSlice σ) (i : Fin 2)
    (hf : leftCylinderEndpoint i K ≫ f = SSet.const (squareExtensionSliceVertex σ i)) :
    frameMap (K ◁ boundary.ι i.rev) ≫ frameMap (K ◁ middleInclusion) ≫
      frameMap (β_ middleEdge K).inv ≫ (frameSliceEquiv (squareExtensionDiagonal σ) f).val =
        frameMap (K ◁ boundary.ι i.rev) ≫ frameMap (snd K middleBoundary) ≫
          frameBoundaryDiagram σ := by
  calc
    _ = frameMap (fst K P.{u}) ≫ frameMap (leftCylinderEndpoint i K) ≫
        (frameSliceEquiv (squareExtensionDiagonal σ) f).val := by
      have he : (K ◁ boundary.ι i.rev) ≫ (K ◁ middleInclusion) ≫ (β_ middleEdge K).inv =
          fst K P.{u} ≫ leftCylinderEndpoint i K := by
        rw [← Category.assoc, endpoint_chart]
        simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rw [frameMap_comp_assoc, frameMap_comp_assoc, Category.assoc, he, ← frameMap_comp_assoc]
    _ = frameMap (fst K P.{u}) ≫
        (frameSliceEquiv (squareExtensionDiagonal σ) (leftCylinderEndpoint i K ≫ f)).val := by
      rw [frameSliceEquiv_naturality]
    _ = _ := by
      rw [hf, cylinderEndpoint_join]
      simp only [frameMap_comp_assoc, whiskerLeft_snd]
      rw [← Category.assoc, terminal_fst_comp]

set_option maxHeartbeats 800000 in
private def squareCylinderHomEquiv {C K : SSet.{u}}
    (σ : (squareExtensionBoundary : SSet.{u}) ⟶ C) :
    (K ⟶ squareCylinder σ) ≃
      { d : frame.obj (K ⊗ middleEdge) ⟶ C //
        frameMap (K ◁ middleInclusion) ≫ d = frameMap (snd K middleBoundary) ≫ frameBoundaryDiagram σ } := by
  let E := cylinderMappingFiberHomEquiv (T := K)
    (squareExtensionSliceVertex σ 0) (squareExtensionSliceVertex σ 1)
  let α := squareExtensionDiagonal σ
  let S := frameSliceEquiv (T := middleEdge ⊗ K) α
  let b := β_ middleEdge K
  refine E.trans
    { toFun := fun f ↦ ⟨frameMap b.inv ≫ (S f.val).val, ?_⟩
      invFun := fun d ↦ ⟨S.symm ⟨frameMap b.hom ≫ d.val, ?_⟩, ?_, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · apply (frameBoundaryParameter_isPushout K).hom_ext
    · exact cylinderEnds_restrict σ f.val 1 f.property.2
    · exact cylinderEnds_restrict σ f.val 0 f.property.1
  · rw [frameLeft_naturality_assoc]
    have h := congrArg (frameLeft (K ⊗ middleBoundary) ≫ ·) d.property
    simpa only [frameLeft_naturality_assoc, α, squareExtensionDiagonal] using h
  · apply (frameSliceEquiv α).injective
    apply Subtype.ext
    rw [frameSliceEquiv_naturality, S.apply_symm_apply, cylinderEndpoint_join]
    apply (cancel_epi (frameMap (fst K P.{u}))).1
    dsimp only [b]
    rw [frameMap_comp_assoc, frameMap_comp_assoc, Category.assoc (fst K P), ← endpoint_chart,
      ← frameMap_comp_assoc, d.property, frameMap_comp_assoc, frameMap_comp_assoc,
      whiskerLeft_snd, ← Category.assoc, terminal_fst_comp, frameMap_comp]
  · apply (frameSliceEquiv α).injective
    apply Subtype.ext
    rw [frameSliceEquiv_naturality, S.apply_symm_apply, cylinderEndpoint_join]
    apply (cancel_epi (frameMap (fst K P.{u}))).1
    dsimp only [b]
    rw [frameMap_comp_assoc, frameMap_comp_assoc, Category.assoc (fst K P), ← endpoint_chart,
      ← frameMap_comp_assoc, d.property, frameMap_comp_assoc, frameMap_comp_assoc,
      whiskerLeft_snd, ← Category.assoc, terminal_fst_comp, frameMap_comp]
  · intro f
    apply Subtype.ext
    apply S.injective
    apply Subtype.ext
    rw [S.apply_symm_apply]
    exact (frameMap_comp_assoc b.hom b.inv _).trans (by
      rw [Iso.hom_inv_id, frameMap_id]
      exact Category.id_comp _)
  · intro d
    apply Subtype.ext
    change frameMap b.inv ≫ (S (S.symm _)).val = d.val
    rw [S.apply_symm_apply]
    exact (frameMap_comp_assoc b.inv b.hom _).trans (by
      rw [Iso.inv_hom_id, frameMap_id]
      exact Category.id_comp _)

private theorem squareCylinderHomEquiv_naturality {C K L : SSet.{u}}
    (σ : (squareExtensionBoundary : SSet.{u}) ⟶ C) (k : K ⟶ L) (f : L ⟶ squareCylinder σ) :
    (squareCylinderHomEquiv σ (k ≫ f)).val = frameMap (k ▷ middleEdge) ≫
      (squareCylinderHomEquiv σ f).val := by
  change frameMap (β_ middleEdge K).inv ≫ (frameSliceEquiv (squareExtensionDiagonal σ)
    (cylinderMappingFiberHomEquiv _ _ (k ≫ f)).val).val =
      _ ≫ frameMap (β_ middleEdge L).inv ≫ _
  have h := cylinderMappingFiberHomEquiv_naturality
    (squareExtensionSliceVertex σ 0) (squareExtensionSliceVertex σ 1) k f
  rw [h, frameSliceEquiv_naturality, frameMap_comp_assoc, frameMap_comp_assoc,
    ← BraidedCategory.braiding_inv_naturality_left]

private def tetrahedronCollapse (K : SSet.{u}) :
    (Δ[3] : SSet.{u}) ⊗ K ⟶ frame.obj (K ⊗ middleEdge) :=
  (β_ (Δ[3] : SSet.{u}) K).hom ≫ (K ◁ (frameStd 1).inv) ≫ collapseFrame K middleEdge

private theorem tetrahedronCollapse_boundary {C K : SSet.{u}}
    (σ : (squareExtensionBoundary : SSet.{u}) ⟶ C) (f : K ⟶ squareCylinder σ) :
    (squareExtensionBoundary.ι ▷ K) ≫ tetrahedronCollapse K ≫
      (squareCylinderHomEquiv σ f).val = fst (squareExtensionBoundary : SSet.{u}) K ≫ σ := by
  have hι : squareExtensionBoundary.{u}.ι ≫ (frameStd 1).inv =
      frameBoundaryIso.inv ≫ frameMap middleInclusion := by
    apply (cancel_mono (frameStd 1).hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc,
      ← frameBoundaryIso_inclusion, Iso.inv_hom_id_assoc]

  have h₁ : (squareExtensionBoundary.ι ▷ K) ≫ tetrahedronCollapse K =
      (β_ squareExtensionBoundary.toSSet K).hom ≫
        (K ◁ frameBoundaryIso.inv) ≫ (K ◁ frameMap middleInclusion) ≫
          collapseFrame K middleEdge := by
    unfold tetrahedronCollapse
    rw [← Category.assoc, BraidedCategory.braiding_naturality_left, Category.assoc,
      ← whiskerLeft_comp_assoc, hι, whiskerLeft_comp_assoc]
  rw [← Category.assoc, h₁]
  simp only [Category.assoc, collapseFrame_middle_assoc]
  rw [(squareCylinderHomEquiv σ f).property, collapseFrame_projection_assoc]
  change (β_ squareExtensionBoundary.toSSet K).hom ≫
    (K ◁ frameBoundaryIso.inv) ≫ snd K (frame.obj middleBoundary) ≫
      frameBoundaryDiagram σ = _
  rw [whiskerLeft_snd_assoc, frameBoundaryDiagram, Iso.inv_hom_id_assoc,
    braiding_hom_snd_assoc]

private def squareCylinderToExtension {C : SSet.{u}}
    (σ : (squareExtensionBoundary : SSet.{u}) ⟶ C) :
    squareCylinder σ ⟶ squareExtensionFiber σ :=
  (squareExtensionFiberHomEquiv σ).symm
    ⟨tetrahedronCollapse (squareCylinder σ) ≫ (squareCylinderHomEquiv σ (𝟙 _)).val,
      by rw [← Category.assoc]; exact tetrahedronCollapse_boundary σ (𝟙 _)⟩

/-- Precomposition by the product–join collapse sends the left mapping model
to the strict fiber over the original square. -/
def squareMappingSpaceToExtensionFiber {C : SSet.{u}}
    (σ : (squareExtensionBoundary : SSet.{u}) ⟶ C) :
    squareExtensionMappingSpace σ ⟶ squareExtensionFiber σ :=
  leftMappingSpaceToCylinderFiber (squareExtensionSliceVertex σ 0) (squareExtensionSliceVertex σ 1) ≫
    squareCylinderToExtension σ

@[reassoc]
private theorem frameBoundaryInclusion :
    frameMap middleInclusion.{u} ≫ (frameStd 1).hom =
      frameBoundaryIso.hom ≫ squareExtensionBoundary.ι :=
  frameBoundaryIso_inclusion.symm

private theorem tetrahedronCollapse_parameter {K L : SSet.{u}} (k : K ⟶ L) :
    ((Δ[3] : SSet.{u}) ◁ k) ≫ tetrahedronCollapse L =
      tetrahedronCollapse K ≫ frameMap (k ▷ middleEdge) := by
  unfold tetrahedronCollapse
  simp only [Category.assoc]
  rw [BraidedCategory.braiding_naturality_right_assoc, ← whisker_exchange_assoc,
    collapseFrame_parameter]

private theorem squareCylinderToExtension_computation {C K : SSet.{u}}
    (σ : (squareExtensionBoundary : SSet.{u}) ⟶ C) (f : K ⟶ squareCylinder σ) :
    (squareExtensionFiberHomEquiv σ (f ≫ squareCylinderToExtension σ)).val =
      tetrahedronCollapse K ≫ (squareCylinderHomEquiv σ f).val := by
  rw [squareExtensionFiberHomEquiv_naturality, squareCylinderToExtension,
    Equiv.apply_symm_apply, ← Category.assoc, tetrahedronCollapse_parameter, Category.assoc]
  congr 1
  exact (squareCylinderHomEquiv_naturality σ f (𝟙 _)).symm.trans (by rw [Category.comp_id])

private def extensionFrameEquiv {C K : SSet.{u}}
    (σ : (squareExtensionBoundary : SSet.{u}) ⟶ C) :
    (K ⟶ squareExtensionFiber σ) ≃
      { d : K ⊗ frame.obj middleEdge ⟶ C //
        (K ◁ frameMap middleInclusion) ≫ d = snd K (frame.obj middleBoundary) ≫ frameBoundaryDiagram σ } := by
  let e := (β_ (Δ[3] : SSet.{u}) K) ≪≫ (tensorLeft K).mapIso (frameStd 1).symm
  let b := frameBoundaryIso.{u}
  refine (squareExtensionFiberHomEquiv σ).trans
    { toFun := fun d ↦ ⟨e.inv ≫ d.val, ?_⟩
      invFun := fun d ↦ ⟨e.hom ≫ d.val, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · have h : (K ◁ frameMap middleInclusion) ≫ e.inv =
        (K ◁ b.hom) ≫ (β_ squareExtensionBoundary.toSSet K).inv ≫ (squareExtensionBoundary.ι ▷ K) := by
      change _ ≫ (K ◁ (frameStd 1).hom) ≫ (β_ (Δ[3] : SSet.{u}) K).inv = _
      rw [← whiskerLeft_comp_assoc, frameBoundaryInclusion, whiskerLeft_comp_assoc,
        BraidedCategory.braiding_inv_naturality_right]
    rw [← Category.assoc, h, Category.assoc, Category.assoc, d.property,
      ← Category.assoc (β_ _ _).inv, braiding_inv_fst, whiskerLeft_snd_assoc]
    rfl
  · have hι : squareExtensionBoundary.ι ≫ (frameStd 1).inv =
        b.inv ≫ frameMap middleInclusion := by
      apply (cancel_mono (frameStd 1).hom).1
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc,
        frameBoundaryInclusion]
      exact (Iso.inv_hom_id_assoc b _).symm
    have h : (squareExtensionBoundary.ι ▷ K) ≫ e.hom =
        (β_ squareExtensionBoundary.toSSet K).hom ≫ (K ◁ b.inv) ≫ (K ◁ frameMap middleInclusion) := by
      change _ ≫ (β_ (Δ[3] : SSet.{u}) K).hom ≫ K ◁ (frameStd 1).inv = _
      rw [BraidedCategory.braiding_naturality_left_assoc]
      congr 1
      rw [← whiskerLeft_comp, hι, whiskerLeft_comp]
    rw [← Category.assoc, h, Category.assoc, Category.assoc, d.property,
      whiskerLeft_snd_assoc, frameBoundaryDiagram, Iso.inv_hom_id_assoc,
      ← Category.assoc, braiding_hom_snd]
  · intro d
    exact Subtype.ext (Iso.hom_inv_id_assoc e d.val)
  · intro d
    exact Subtype.ext (Iso.inv_hom_id_assoc e d.val)

private def pushoutExtensionEquiv {V X Q C : SSet.{u}} (i : V ⟶ X) (j : V ⟶ Q) (σ : Q ⟶ C) :
    { f : X ⟶ C // i ≫ f = j ≫ σ } ≃
      { f : pushout i j ⟶ C // pushout.inr i j ≫ f = σ } where
  toFun f := ⟨pushout.desc f.val σ f.property, pushout.inr_desc _ _ _⟩
  invFun f := ⟨pushout.inl _ _ ≫ f.val, by
    rw [← Category.assoc, pushout.condition, Category.assoc, f.property]⟩
  left_inv f := Subtype.ext (pushout.inl_desc _ _ _)
  right_inv f := by
    apply Subtype.ext
    apply pushout.hom_ext
    · exact pushout.inl_desc _ _ _
    · exact (pushout.inr_desc _ _ _).trans f.property.symm

private def extensionTestEquiv {C K : SSet.{u}}
    (σ : (squareExtensionBoundary : SSet.{u}) ⟶ C) :=
  (extensionFrameEquiv (K := K) σ).trans
    (pushoutExtensionEquiv (K ◁ frameMap middleInclusion) (snd K (frame.obj middleBoundary))
      (frameBoundaryDiagram σ))

private def mappingTestEquiv {C K : SSet.{u}}
    (σ : (squareExtensionBoundary : SSet.{u}) ⟶ C) :=
  (squareCylinderHomEquiv (K := K) σ).trans
    (pushoutExtensionEquiv (frameMap (K ◁ middleInclusion)) (frameMap (snd K middleBoundary))
      (frameBoundaryDiagram σ))

private theorem squareComparison_test {C K : SSet.{u}}
    (σ : (squareExtensionBoundary : SSet.{u}) ⟶ C) (f : K ⟶ squareCylinder σ) :
    (extensionTestEquiv σ (f ≫ squareCylinderToExtension σ)).val =
      squareTestComparison K ≫ (mappingTestEquiv σ f).val := by
  apply pushout.hom_ext
  · change _ ≫ pushout.desc _ _ _ = _ ≫ squareTestComparison K ≫ pushout.desc _ _ _
    rw [pushout.inl_desc, squareTestComparison, pushout.inl_desc_assoc, Category.assoc, pushout.inl_desc]
    change ((K ◁ (frameStd 1).hom) ≫ (β_ (Δ[3] : SSet.{u}) K).inv) ≫
      (squareExtensionFiberHomEquiv σ (f ≫ squareCylinderToExtension σ)).val =
        collapseFrame K middleEdge ≫ (squareCylinderHomEquiv σ f).val
    rw [squareCylinderToExtension_computation, tetrahedronCollapse]
    simp only [Category.assoc]
    rw [Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc, Iso.hom_inv_id, whiskerLeft_id,
      Category.id_comp]
  · exact (extensionTestEquiv σ (f ≫ squareCylinderToExtension σ)).property.trans (by
      change frameBoundaryDiagram σ = pushout.inr _ _ ≫ squareTestComparison K ≫
        (mappingTestEquiv σ f).val
      rw [squareTestComparison, pushout.inr_desc_assoc, Category.id_comp]
      exact (mappingTestEquiv σ f).property.symm)

private theorem extensionFrameEquiv_naturality {C K L : SSet.{u}}
    (σ : (squareExtensionBoundary : SSet.{u}) ⟶ C) (k : K ⟶ L) (f : L ⟶ squareExtensionFiber σ) :
    (extensionFrameEquiv σ (k ≫ f)).val =
      (k ▷ frame.obj middleEdge) ≫ (extensionFrameEquiv σ f).val := by
  change (K ◁ (frameStd 1).hom) ≫ (β_ (Δ[3] : SSet.{u}) K).inv ≫
      (squareExtensionFiberHomEquiv σ (k ≫ f)).val =
    _ ≫ (L ◁ (frameStd 1).hom) ≫ (β_ (Δ[3] : SSet.{u}) L).inv ≫
      (squareExtensionFiberHomEquiv σ f).val
  rw [squareExtensionFiberHomEquiv_naturality, ← BraidedCategory.braiding_inv_naturality_left_assoc,
    whisker_exchange_assoc]

private def swapParameter (K X : SSet.{u}) :
    (K ⊗ (Δ[1] : SSet.{u})) ⊗ X ≅ (K ⊗ X) ⊗ Δ[1] :=
  (α_ K Δ[1] X) ≪≫ (tensorLeft K).mapIso (β_ Δ[1] X) ≪≫ (α_ K X Δ[1]).symm

@[reassoc]
private theorem swapParameter_naturality (K : SSet.{u}) {X Y : SSet.{u}} (i : X ⟶ Y) :
    ((K ⊗ (Δ[1] : SSet.{u})) ◁ i) ≫ (swapParameter K Y).hom =
      (swapParameter K X).hom ≫ ((K ◁ i) ▷ Δ[1]) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨⟨k, t⟩, x⟩
  rfl

@[reassoc]
private theorem swapParameter_fst (K X : SSet.{u}) :
    (swapParameter K X).hom ≫ (snd K X ▷ (Δ[1] : SSet.{u})) ≫ fst X Δ[1] =
      snd (K ⊗ Δ[1]) X := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨⟨k, t⟩, x⟩
  rfl

@[reassoc]
private theorem swapParameter_endpoint₀ (K X : SSet.{u}) :
    (SSet.ι₀ ▷ X) ≫ (swapParameter K X).hom = SSet.ι₀ := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨k, x⟩
  rfl

@[reassoc]
private theorem swapParameter_endpoint₁ (K X : SSet.{u}) :
    (SSet.ι₁ ▷ X) ≫ (swapParameter K X).hom = SSet.ι₁ := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨k, x⟩
  rfl

private theorem squareComparison_approximation {C K : SSet.{u}} [C.Quasicategory]
    (σ : (squareExtensionBoundary : SSet.{u}) ⟶ C) (a : K ⟶ squareExtensionFiber σ) :
    ∃ b : K ⟶ squareCylinder σ, Nonempty (SSet.Homotopy a (b ≫ squareCylinderToExtension σ)) := by
  let i := K ◁ frameMap middleInclusion
  let j := snd K (frame.obj middleBoundary)
  let u := frameMap (K ◁ middleInclusion)
  let v := frameMap (snd K middleBoundary)
  let : Mono (frameMap middleInclusion.{u}) := mono_frameMap middleInclusion
  let : Mono i := inferInstanceAs (Mono ((tensorLeft K).map (frameMap middleInclusion)))
  let : Mono (K ◁ middleInclusion.{u}) := inferInstanceAs (Mono ((tensorLeft K).map middleInclusion))
  let : Mono u := mono_frameMap (K ◁ middleInclusion)
  let e := pushout.inr i j
  let q := squareTestComparison K
  have he : e ≫ q = pushout.inr u v := by
    unfold e q squareTestComparison
    rw [pushout.inr_desc, Category.id_comp]
  let : Mono e := (monomorphisms SSet.{u}).of_isPushout (IsPushout.of_hasPushout i j).flip (inferInstance : Mono i)
  let : Mono (e ≫ q) := by
    rw [he]
    exact (monomorphisms SSet.{u}).of_isPushout (IsPushout.of_hasPushout u v).flip (inferInstance : Mono u)
  let aa := extensionTestEquiv σ a
  obtain ⟨d, H, hd, H₀, H₁, Hfixed⟩ :=
    relativeCategoricalApproximation e q (categoricalEquivalences_squareTestComparison K) aa.val
  let b := (mappingTestEquiv σ).symm ⟨d, by rw [← he, hd]; exact aa.property⟩
  let h := (swapParameter K (frame.obj middleEdge)).hom ≫
    (pushout.inl i j ▷ (Δ[1] : SSet.{u})) ≫ H
  have hh : ((K ⊗ (Δ[1] : SSet.{u})) ◁ frameMap middleInclusion) ≫ h =
      snd (K ⊗ Δ[1]) (frame.obj middleBoundary) ≫ frameBoundaryDiagram σ := by
    unfold h
    rw [swapParameter_naturality_assoc]
    change _ ≫ (i ▷ Δ[1]) ≫ (pushout.inl i j ▷ Δ[1]) ≫ H = _
    rw [← comp_whiskerRight_assoc, pushout.condition, comp_whiskerRight_assoc, Hfixed,
      swapParameter_fst_assoc]
    change _ ≫ pushout.inr i j ≫ aa.val = _
    rw [aa.property]
  let t := (extensionFrameEquiv σ).symm ⟨h, hh⟩
  refine ⟨b, ⟨{ h := t, h₀ := ?_, h₁ := ?_, rel := ?_ }⟩⟩
  · change SSet.ι₀ ≫ t = a
    apply (extensionFrameEquiv σ).injective
    apply Subtype.ext
    rw [extensionFrameEquiv_naturality]
    unfold t
    rw [Equiv.apply_symm_apply]
    change (SSet.ι₀ ▷ frame.obj middleEdge) ≫ h = _
    unfold h
    rw [swapParameter_endpoint₀_assoc, ι₀_comp_assoc, H₀]
    exact pushout.inl_desc _ _ _
  · change SSet.ι₁ ≫ t = b ≫ squareCylinderToExtension σ
    apply (extensionFrameEquiv σ).injective
    apply Subtype.ext
    rw [extensionFrameEquiv_naturality]
    unfold t
    rw [Equiv.apply_symm_apply]
    change (SSet.ι₁ ▷ frame.obj middleEdge) ≫ h = _
    unfold h
    rw [swapParameter_endpoint₁_assoc, ι₁_comp_assoc, H₁]
    have hcomp := squareComparison_test σ b
    have hd' : (mappingTestEquiv σ b).val = d :=
      congrArg Subtype.val ((mappingTestEquiv σ).apply_symm_apply _)
    rw [hd'] at hcomp
    exact (congrArg (pushout.inl i j ≫ ·) hcomp).symm.trans (pushout.inl_desc _ _ _)
  · apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨x, hx⟩, t⟩
    exact False.elim hx

private theorem extensionTestEquiv_naturality {C K L : SSet.{u}}
    (σ : (squareExtensionBoundary : SSet.{u}) ⟶ C) (k : K ⟶ L) (f : L ⟶ squareExtensionFiber σ) :
    (extensionTestEquiv σ (k ≫ f)).val =
      extensionTestMap k ≫ (extensionTestEquiv σ f).val := by
  apply pushout.hom_ext
  · change _ ≫ pushout.desc _ _ _ = _ ≫ extensionTestMap k ≫ pushout.desc _ _ _
    rw [extensionTestMap, pushout.inl_desc, pushout.inl_desc_assoc, Category.assoc, pushout.inl_desc,
      extensionFrameEquiv_naturality]
  · exact (extensionTestEquiv σ (k ≫ f)).property.trans (by
      change frameBoundaryDiagram σ = pushout.inr _ _ ≫ extensionTestMap k ≫
        (extensionTestEquiv σ f).val
      rw [extensionTestMap, pushout.inr_desc_assoc, Category.id_comp]
      exact (extensionTestEquiv σ f).property.symm)

private theorem mappingTestEquiv_naturality {C K L : SSet.{u}}
    (σ : (squareExtensionBoundary : SSet.{u}) ⟶ C) (k : K ⟶ L) (f : L ⟶ squareCylinder σ) :
    (mappingTestEquiv σ (k ≫ f)).val =
      mappingTestMap k ≫ (mappingTestEquiv σ f).val := by
  apply pushout.hom_ext
  · change _ ≫ pushout.desc _ _ _ = _ ≫ mappingTestMap k ≫ pushout.desc _ _ _
    rw [mappingTestMap, pushout.inl_desc, pushout.inl_desc_assoc, Category.assoc, pushout.inl_desc,
      squareCylinderHomEquiv_naturality]
  · exact (mappingTestEquiv σ (k ≫ f)).property.trans (by
      change frameBoundaryDiagram σ = pushout.inr _ _ ≫ mappingTestMap k ≫
        (mappingTestEquiv σ f).val
      rw [mappingTestMap, pushout.inr_desc_assoc, Category.id_comp]
      exact (mappingTestEquiv σ f).property.symm)

private theorem squareComparison_relativeLift {C K L : SSet.{u}} [C.Quasicategory]
    (σ : (squareExtensionBoundary : SSet.{u}) ⟶ C)
    (k : K ⟶ L) [Mono k] (a : K ⟶ squareCylinder σ) (b : L ⟶ squareExtensionFiber σ)
    (h : k ≫ b = a ≫ squareCylinderToExtension σ) :
    ∃ c : L ⟶ squareCylinder σ, k ≫ c = a := by
  let i := extensionTestMap k
  let j := squareTestComparison K
  let i' := mappingTestMap k
  let j' := squareTestComparison L
  let : Mono i := mono_extensionTestMap k
  let : Mono i' := mono_mappingTestMap k
  let g := pushout.desc j' i' (squareTestComparison_naturality k)
  let a' := (mappingTestEquiv σ a).val
  let b' := (extensionTestEquiv σ b).val
  have h' : i ≫ b' = j ≫ a' := by
    rw [← extensionTestEquiv_naturality, h, squareComparison_test]
  let w := pushout.desc b' a' h'
  have hi : categoricalEquivalences (pushout.inl i j) :=
    categoricalEquivalences_of_isPushout_of_mono (IsPushout.of_hasPushout i j).flip
      (categoricalEquivalences_squareTestComparison K)
  have hg : categoricalEquivalences g := by
    apply categoricalEquivalences.of_precomp (pushout.inl i j) _ hi
    rw [pushout.inl_desc]
    exact categoricalEquivalences_squareTestComparison L
  let p := pushout.inr i j
  let : Mono p := (monomorphisms SSet.{u}).of_isPushout (IsPushout.of_hasPushout i j).flip
    (inferInstance : Mono i)
  have hp : p ≫ g = i' := pushout.inr_desc _ _ _
  let : Mono (p ≫ g) := hp.symm ▸ (inferInstance : Mono i')
  obtain ⟨d, _, hd, _, _, _⟩ := relativeCategoricalApproximation p g hg w
  have hda : i' ≫ d = a' := by
    rwa [hp, show p ≫ w = a' from pushout.inr_desc _ _ _] at hd
  have hdb : pushout.inr (frameMap (L ◁ middleInclusion)) (frameMap (snd L middleBoundary)) ≫ d =
      frameBoundaryDiagram σ := by
    have hq : pushout.inr (frameMap (K ◁ middleInclusion)) (frameMap (snd K middleBoundary)) ≫
        i' = pushout.inr (frameMap (L ◁ middleInclusion)) (frameMap (snd L middleBoundary)) := by
      unfold i' mappingTestMap
      rw [pushout.inr_desc, Category.id_comp]
    rw [← hq, Category.assoc, hda]
    exact (mappingTestEquiv σ a).property
  let c := (mappingTestEquiv σ).symm ⟨d, hdb⟩
  refine ⟨c, (mappingTestEquiv σ).injective (Subtype.ext ?_)⟩
  rw [mappingTestEquiv_naturality]
  unfold c
  rw [Equiv.apply_symm_apply]
  exact hda

private theorem squareComparison_homotopyLift {C K : SSet.{u}} [C.Quasicategory]
    (σ : (squareExtensionBoundary : SSet.{u}) ⟶ C)
    (a b : K ⟶ squareCylinder σ)
    (H : SSet.Homotopy (a ≫ squareCylinderToExtension σ) (b ≫ squareCylinderToExtension σ)) :
    Nonempty (SSet.Homotopy a b) := by
  let q := squareCylinderToExtension σ
  let e₀ := K ◁ boundary.ι (1 : Fin 2)
  let e₁ := K ◁ boundary.ι (0 : Fin 2)
  let k := K ◁ middleInclusion
  let v := isPushout_parameterBoundary K
  let z : K ⊗ middleBoundary ⟶ squareCylinder σ :=
    v.desc (fst K P ≫ b) (fst K P ≫ a) (by
      exact ((initialIsInitial (C := SSet.{u})).isInitialObj (tensorLeft K)).hom_ext _ _)
  have hz₀ : e₀ ≫ z = fst K P ≫ a := v.inr_desc _ _ _
  have hz₁ : e₁ ≫ z = fst K P ≫ b := v.inl_desc _ _ _
  have hk₀ : e₀ ≫ k = fst K P ≫ SSet.ι₀ := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [e₀, k, ← whiskerLeft_comp, boundary.ι_ι, stdSimplex.δ_one_eq_const, SSet.comp_const]
  have hk₁ : e₁ ≫ k = fst K P ≫ SSet.ι₁ := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [e₁, k, ← whiskerLeft_comp, boundary.ι_ι, stdSimplex.δ_zero_eq_const, SSet.comp_const]
  have h : k ≫ H.h = z ≫ q := by
    apply v.hom_ext
    · change e₁ ≫ k ≫ H.h = e₁ ≫ z ≫ q
      rw [← Category.assoc, hk₁, Category.assoc, H.h₁, ← Category.assoc e₁, hz₁]
      exact (Category.assoc _ _ _).symm
    · change e₀ ≫ k ≫ H.h = e₀ ≫ z ≫ q
      rw [← Category.assoc, hk₀, Category.assoc, H.h₀, ← Category.assoc e₀, hz₀]
      exact (Category.assoc _ _ _).symm
  let : Mono k := inferInstanceAs (Mono ((tensorLeft K).map middleInclusion))
  obtain ⟨L, hL⟩ := squareComparison_relativeLift σ k z H.h h
  have hepi : Epi (fst K P.{u}) := by
    let l := lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K)
    exact (show IsSplitEpi (fst K P) from ⟨⟨l, lift_fst _ _⟩⟩).epi
  refine ⟨{ h := L, h₀ := ?_, h₁ := ?_, rel := ?_ }⟩
  · change SSet.ι₀ ≫ L = a
    apply (cancel_epi (fst K P.{u})).1
    rw [← Category.assoc, ← hk₀, Category.assoc, hL, hz₀]
  · change SSet.ι₁ ≫ L = b
    apply (cancel_epi (fst K P.{u})).1
    rw [← Category.assoc, ← hk₁, Category.assoc, hL, hz₁]
  · apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨x, hx⟩, t⟩
    exact False.elim hx

private theorem categoricalEquivalences_squareCylinderToExtension {C : SSet.{u}} [C.Quasicategory]
    (σ : (squareExtensionBoundary : SSet.{u}) ⟶ C) :
    categoricalEquivalences (squareCylinderToExtension σ) := by
  let : (squareExtensionSlice σ).Quasicategory := squareExtensionSlice_quasicategory σ
  let : (squareCylinder σ).KanComplex := cylinderMappingFiber_kanComplex _ _
  let : (squareExtensionFiber σ).KanComplex := squareExtensionFiber_kanComplex σ
  let q := squareCylinderToExtension σ
  apply (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan q).2
  obtain ⟨r, ⟨H⟩⟩ := squareComparison_approximation σ (𝟙 (squareExtensionFiber σ))
  have H' : Nonempty (SSet.Homotopy (r ≫ q) (𝟙 (squareExtensionFiber σ))) :=
    (functionSpaceIsoClass_eq_iff_homotopy_of_kan _ _).1
      ((functionSpaceIsoClass_eq_iff_homotopy_of_kan _ _).2 ⟨H⟩).symm
  obtain ⟨H'⟩ := H'
  refine ⟨r, ?_, ⟨H'⟩⟩
  exact squareComparison_homotopyLift σ (q ≫ r) (𝟙 _) (by
    refine { h := (q ▷ Δ[1]) ≫ H'.h, h₀ := ?_, h₁ := ?_, rel := ?_ }
    · change SSet.ι₀ ≫ _ = (q ≫ r) ≫ q
      rw [ι₀_comp_assoc, H'.h₀, Category.assoc]
    · change SSet.ι₁ ≫ _ = 𝟙 _ ≫ q
      rw [ι₁_comp_assoc, H'.h₁, Category.comp_id, Category.id_comp]
    · apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      rintro ⟨⟨x, hx⟩, t⟩
      exact False.elim hx)

/-- The comparison induced by the printed shape map is a categorical equivalence. -/
theorem categoricalEquivalences_squareMappingSpaceToExtensionFiber {C : SSet.{u}} [C.Quasicategory]
    (σ : (squareExtensionBoundary : SSet.{u}) ⟶ C) :
    categoricalEquivalences (squareMappingSpaceToExtensionFiber σ) := by
  let : (squareExtensionSlice σ).Quasicategory := squareExtensionSlice_quasicategory σ
  let : (squareExtensionMappingSpace σ).KanComplex := leftMappingSpace_kanComplex _ _
  let : (squareCylinder σ).KanComplex := cylinderMappingFiber_kanComplex _ _
  exact categoricalEquivalences.comp_mem _ _
    ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).2
      (hasSimplicialHomotopyInverse_leftMappingSpaceToCylinderFiber _ _))
    (categoricalEquivalences_squareCylinderToExtension σ)

/-- The comparison in the direction stated in HTT Lemma 5.2.8.22, chosen as
a simplicial homotopy inverse of the map induced by the printed shape map. -/
def squareExtensionFiberToMappingSpace {C : SSet.{u}} [C.Quasicategory]
    (σ : (squareExtensionBoundary : SSet.{u}) ⟶ C) :
    squareExtensionFiber σ ⟶ squareExtensionMappingSpace σ := by
  let : (squareExtensionSlice σ).Quasicategory := squareExtensionSlice_quasicategory σ
  let : (squareExtensionMappingSpace σ).KanComplex := leftMappingSpace_kanComplex _ _
  let : (squareExtensionFiber σ).KanComplex := squareExtensionFiber_kanComplex σ
  exact ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).1
    (categoricalEquivalences_squareMappingSpaceToExtensionFiber σ)).choose

/-- The two comparisons are mutually inverse up to simplicial homotopy over the
given original square. -/
theorem squareExtensionComparison_homotopyInverse {C : SSet.{u}} [C.Quasicategory]
    (σ : (squareExtensionBoundary : SSet.{u}) ⟶ C) :
    Nonempty (SSet.Homotopy
      (squareMappingSpaceToExtensionFiber σ ≫ squareExtensionFiberToMappingSpace σ) (𝟙 _)) ∧
    Nonempty (SSet.Homotopy
      (squareExtensionFiberToMappingSpace σ ≫ squareMappingSpaceToExtensionFiber σ) (𝟙 _)) := by
  let : (squareExtensionSlice σ).Quasicategory := squareExtensionSlice_quasicategory σ
  let : (squareExtensionMappingSpace σ).KanComplex := leftMappingSpace_kanComplex _ _
  let : (squareExtensionFiber σ).KanComplex := squareExtensionFiber_kanComplex σ
  exact ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).1
    (categoricalEquivalences_squareMappingSpaceToExtensionFiber σ)).choose_spec

/-- HTT Lemma 5.2.8.22. The comparison into the original iterated-slice mapping
space is a categorical equivalence, and the original extension fiber is Kan. -/
theorem squareExtensionFiber_comparison {C : SSet.{u}} [C.Quasicategory]
    (σ : (squareExtensionBoundary : SSet.{u}) ⟶ C) :
    categoricalEquivalences (squareExtensionFiberToMappingSpace σ) ∧
      (squareExtensionFiber σ).KanComplex := by
  let : (squareExtensionSlice σ).Quasicategory := squareExtensionSlice_quasicategory σ
  let : (squareExtensionMappingSpace σ).KanComplex := leftMappingSpace_kanComplex _ _
  let : (squareExtensionFiber σ).KanComplex := squareExtensionFiber_kanComplex σ
  have h := squareExtensionComparison_homotopyInverse σ
  exact ⟨(categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).2
    ⟨squareMappingSpaceToExtensionFiber σ, h.2, h.1⟩, inferInstance⟩

end Slice

end Frame

end Collapse

end

end HigherToposTheory
