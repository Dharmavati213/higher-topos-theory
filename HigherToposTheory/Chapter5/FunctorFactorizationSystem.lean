module

public import HigherToposTheory.Chapter5.FactorizationSystemUniverseLift
import all HigherToposTheory.Chapter5.FullFactorizationSystem
import HigherToposTheory.Chapter1.FullSubcategory
import LeanFormalizations.Quasicategories.FunctionSpaceVertices
public import LeanFormalizations.Quasicategories.PointwiseIsomorphisms

/-!
# Pointwise factorization systems

[HTT Corollary 5.2.8.18](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=392),
April 2017, printed p. 374.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open Opposite SimplexCategory SSet LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

set_option quotPrecheck false
local notation "I" => (Δ[1] : SSet)
local notation "T" => (Δ[2] : SSet)
local notation:arg "FunSpace" A:arg C:arg => (ihom A).obj C
local notation:arg "Edges" C:arg => Set (I ⟶ C)
local notation "evalVertex" => PointwiseIsomorphisms.evaluation

/-- The edges of the literal functor simplicial set whose evaluations at all original
vertices of the shape belong to the given class. -/
@[expose] def pointwiseEdgeClass (K : SSet.{u}) {C : SSet.{u}} (S : Edges C) :
    Edges (FunSpace K C) :=
  { f | ∀ v : K _⦋0⦌, f ≫ evalVertex K C v ∈ S }

private theorem restrict_uncurry {K X C : SSet.{u}} (f : X ⟶ FunSpace K C)
    (v : K _⦋0⦌) :
    lift (SSet.const v) (𝟙 X) ≫ uncurry f = f ≫ evalVertex K C v := by
  simp [uncurry_eq, PointwiseIsomorphisms.evaluation, ← Category.assoc,
    lift_whiskerLeft, comp_lift, SSet.comp_const]

private theorem arrowVertex_post {A C : SSet.{u}} (f : I ⟶ A) (g : A ⟶ C) :
    ((ihom I).map g).app (op ⦋0⦌) (arrowVertex f) = arrowVertex (f ≫ g) := by
  unfold arrowVertex
  rw [← SSet.yonedaEquiv_comp]
  congr 1

/-- Evaluation sends arrow-category equivalences to arrow-category equivalences. -/
theorem EdgeClassStableUnderEquivalence.pointwise {K C : SSet.{u}} {S : Edges C}
    (hS : EdgeClassStableUnderEquivalence S) :
    EdgeClassStableUnderEquivalence (pointwiseEdgeClass K S) := by
  rintro f g ⟨e⟩ hf v
  have j := (mapHomotopyCategory ((ihom I).map (evalVertex K C v))).mapIso e
  change HomotopyCategory.mk (((ihom I).map _).app (op ⦋0⦌) (arrowVertex f)) ≅
    HomotopyCategory.mk (((ihom I).map _).app (op ⦋0⦌) (arrowVertex g)) at j
  rw [arrowVertex_post, arrowVertex_post] at j
  exact hS ⟨j⟩ (hf v)

private theorem isEquivalenceEdge_iff_evalVertex {K C : SSet.{u}} [C.Quasicategory]
    (f : I ⟶ FunSpace K C) :
    IsEquivalenceEdge f ↔ ∀ v : K _⦋0⦌, IsEquivalenceEdge (f ≫ evalVertex K C v) := by
  simpa only [restrict_uncurry] using isEquivalenceEdge_iff_pointwise f

private theorem trivialKanFibrations_ihom_map {K X Y : SSet.{u}} {p : X ⟶ Y}
    (hp : trivialKanFibrations p) : trivialKanFibrations ((ihom K).map p) := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hp ⊢
  intro U V i hi
  let : Mono i := hi
  exact (Adjunction.hasLiftingProperty_iff (ihom.adjunction K) i p).1
    (hp ((tensorLeft K).map i) (inferInstance : Mono ((tensorLeft K).map i)))

/-- Exchange the two indexing coordinates while keeping the simplex parameter fixed. -/
private def exchangeParameter (K A X : SSet.{u}) : A ⊗ (K ⊗ X) ⟶ K ⊗ (A ⊗ X) :=
  lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _))

@[reassoc]
private theorem exchangeParameter_naturality {K A X Y : SSet.{u}} (g : X ⟶ Y) :
    A ◁ K ◁ g ≫ exchangeParameter K A Y =
      exchangeParameter K A X ≫ K ◁ A ◁ g := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [exchangeParameter]
  · apply CartesianMonoidalCategory.hom_ext <;> simp [exchangeParameter]

private theorem exchangeParameter_involutive (K A X : SSet.{u}) :
    exchangeParameter A K X ≫ exchangeParameter K A X = 𝟙 _ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [exchangeParameter]
  · apply CartesianMonoidalCategory.hom_ext <;> simp [exchangeParameter]

private def exchangeMap (K A C : SSet.{u}) : FunSpace A (FunSpace K C) ⟶
    FunSpace K (FunSpace A C) :=
  curry (curry (exchangeParameter K A _ ≫ uncurry (uncurry (𝟙 _))))

private theorem exchangeMap_uncurry_uncurry {K A X C : SSet.{u}}
    (f : X ⟶ FunSpace A (FunSpace K C)) :
    uncurry (uncurry (f ≫ exchangeMap K A C)) =
      exchangeParameter K A X ≫ uncurry (uncurry f) := by
  rw [uncurry_natural_left, exchangeMap, uncurry_curry, uncurry_natural_left, uncurry_curry,
    exchangeParameter_naturality_assoc]
  simp only [← uncurry_natural_left, Category.comp_id]

/-- The parameter swap for the two literal iterated internal homs. -/
def functorParameterExchange (K A C : SSet.{u}) :
    FunSpace A (FunSpace K C) ≅ FunSpace K (FunSpace A C) where
  hom := exchangeMap K A C
  inv := exchangeMap A K C
  hom_inv_id := by
    apply uncurry_injective
    apply uncurry_injective
    rw [exchangeMap_uncurry_uncurry, ← Category.id_comp (exchangeMap K A C),
      exchangeMap_uncurry_uncurry, ← Category.assoc, exchangeParameter_involutive, Category.id_comp]
  inv_hom_id := by
    apply uncurry_injective
    apply uncurry_injective
    rw [exchangeMap_uncurry_uncurry, ← Category.id_comp (exchangeMap A K C),
      exchangeMap_uncurry_uncurry, ← Category.assoc, exchangeParameter_involutive, Category.id_comp]

private theorem exchange_eval {K A X C : SSet.{u}} (f : X ⟶ FunSpace A (FunSpace K C))
    (v : K _⦋0⦌) :
    lift (SSet.const v) (𝟙 X) ≫ uncurry (f ≫ (functorParameterExchange K A C).hom) =
      f ≫ (ihom A).map (evalVertex K C v) := by
  apply uncurry_injective
  rw [uncurry_natural_left]
  change _ ≫ uncurry (uncurry (f ≫ exchangeMap K A C)) = _
  rw [exchangeMap_uncurry_uncurry, uncurry_natural_right, ← restrict_uncurry, ← Category.assoc]
  congr 1

private theorem exchange_pre {K A B C : SSet.{u}} (i : A ⟶ B) :
    (pre i).app (FunSpace K C) ≫ (functorParameterExchange K A C).hom =
      (functorParameterExchange K B C).hom ≫ (ihom K).map ((pre i).app C) := by
  apply uncurry_injective
  apply uncurry_injective
  change uncurry (uncurry (_ ≫ exchangeMap K A C)) =
    uncurry (uncurry (exchangeMap K B C ≫ _))
  rw [exchangeMap_uncurry_uncurry, uncurry_pre, uncurry_natural_left,
    uncurry_natural_right, uncurry_pre_app,
    ← Category.id_comp (exchangeMap K B C), exchangeMap_uncurry_uncurry, ← uncurry_id_eq_ev]
  simp only [← Category.assoc]
  congr 1

private theorem exchange_eval_vertex {K A X C : SSet.{u}}
    (f : X ⟶ FunSpace A (FunSpace K C)) (x : X _⦋0⦌) (v : K _⦋0⦌) :
    (uncurry (f ≫ (functorParameterExchange K A C).hom)).app (op ⦋0⦌) (v, x) =
      ((ihom A).map (evalVertex K C v)).app (op ⦋0⦌) (f.app (op ⦋0⦌) x) := by
  have eq := ConcreteCategory.congr_hom (congr_app (exchange_eval f v) (op ⦋0⦌)) x
  change (uncurry (f ≫ (functorParameterExchange K A C).hom)).app (op ⦋0⦌)
    (K.map (⦋0⦌.const ⦋0⦌ 0).op v, x) = _ at eq
  rw [show ⦋0⦌.const ⦋0⦌ 0 = 𝟙 ⦋0⦌ from Subsingleton.elim _ _, op_id,
    K.map_id] at eq
  exact eq

private theorem triangleObjects_eval_iff {K C : SSet.{u}} (SL SR : Edges C)
    (x : (FunSpace T (FunSpace K C)) _⦋0⦌) :
    factorizationTriangleObjects (pointwiseEdgeClass K SL) (pointwiseEdgeClass K SR)
        (HomotopyCategory.mk x) ↔
      ∀ v : K _⦋0⦌, factorizationTriangleObjects SL SR
        (HomotopyCategory.mk (((ihom T).map (evalVertex K C v)).app (op ⦋0⦌) x)) := by
  obtain ⟨σ, rfl⟩ := (functionSpaceVertexEquiv _ _).surjective x
  simp only [functionSpaceVertexEquiv_post, factorizationTriangleObjects_mk]
  change ((∀ v : K _⦋0⦌, (stdSimplex.δ (2 : Fin 3) ≫ σ) ≫ evalVertex K C v ∈ SL) ∧
      (∀ v : K _⦋0⦌, (stdSimplex.δ (0 : Fin 3) ≫ σ) ≫ evalVertex K C v ∈ SR)) ↔ _
  simp only [Category.assoc, forall_and]

private theorem range_le_fullSubcategory_iff {X Y : SSet.{u}}
    (P : ObjectProperty Y.HomotopyCategory) (f : X ⟶ Y) :
    Subcomplex.range f ≤ fullSubcategory Y P ↔
      ∀ x : X _⦋0⦌, P (HomotopyCategory.mk (f.app (op ⦋0⦌) x)) :=
  ⟨fun h x ↦ (mem_fullSubcategory_obj_zero P _).1 (h _ ⟨x, rfl⟩),
    range_le_fullSubcategory_of_vertices P f⟩

private theorem exchange_factors_iff {K X C : SSet.{u}} (SL SR : Edges C)
    (f : X ⟶ FunSpace T (FunSpace K C)) :
    Subcomplex.range (uncurry (f ≫ (functorParameterExchange K T C).hom)) ≤
        factorizationTriangles SL SR ↔
      Subcomplex.range f ≤ factorizationTriangles
        (pointwiseEdgeClass K SL) (pointwiseEdgeClass K SR) := by
  rw [range_le_fullSubcategory_iff, range_le_fullSubcategory_iff]
  exact ⟨fun h x ↦ (triangleObjects_eval_iff SL SR _).2 fun v ↦
    exchange_eval_vertex f x v ▸ h (v, x),
    fun h ⟨v, x⟩ ↦ (exchange_eval_vertex f x v).symm ▸
      (triangleObjects_eval_iff SL SR _).1 (h x) v⟩

/-- The pointwise factorization triangles are the internal hom into the original
factorization triangles. The isomorphism factors the actual parameter exchange. -/
def pointwiseFactorizationTrianglesIso (K : SSet.{u}) {C : SSet.{u}} (SL SR : Edges C) :
    (factorizationTriangles (pointwiseEdgeClass K SL) (pointwiseEdgeClass K SR) : SSet.{u}) ≅
      FunSpace K (factorizationTriangles SL SR) := by
  let P := factorizationTriangles (pointwiseEdgeClass K SL) (pointwiseEdgeClass K SR)
  let Q := factorizationTriangles SL SR
  let e := functorParameterExchange K T C
  let j := (ihom K).map Q.ι
  let f := curry (Subcomplex.lift (uncurry (P.ι ≫ e.hom))
    ((exchange_factors_iff SL SR P.ι).2 (by
      rintro d _ ⟨x, rfl⟩
      exact x.property)))
  have hf : f ≫ j = P.ι ≫ e.hom := by
    apply uncurry_injective
    rw [uncurry_natural_right, uncurry_curry, Subcomplex.lift_ι]
  let k := j ≫ e.inv
  have hk : k ≫ e.hom = j := by simp [k]
  have hr : Subcomplex.range k ≤ P := by
    apply (exchange_factors_iff SL SR k).1
    rw [hk, uncurry_ihom_map]
    rintro d _ ⟨x, rfl⟩
    exact ((ihom.ev K).app (Q : SSet.{u})).app d x |>.property
  let g := Subcomplex.lift k hr
  have hg : g ≫ P.ι = j ≫ e.inv := Subcomplex.lift_ι _ _
  refine ⟨f, g, (cancel_mono P.ι).1 ?_, (cancel_mono j).1 ?_⟩
  · rw [Category.id_comp, Category.assoc, hg, ← Category.assoc, hf, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  · rw [Category.id_comp, Category.assoc, hf, ← Category.assoc, hg, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]

/-- Forgetting the factorization conditions gives exactly the parameter exchange
on the original simplicial sets of triangles. -/
@[reassoc]
theorem pointwiseFactorizationTrianglesIso_hom_comp (K : SSet.{u}) {C : SSet.{u}}
    (SL SR : Edges C) :
    (pointwiseFactorizationTrianglesIso K SL SR).hom ≫
        (ihom K).map (factorizationTriangles SL SR).ι =
      (factorizationTriangles (pointwiseEdgeClass K SL) (pointwiseEdgeClass K SR)).ι ≫
        (functorParameterExchange K T C).hom := by
  apply uncurry_injective
  rw [uncurry_natural_right]
  change uncurry (curry (Subcomplex.lift _ _)) ≫ _ = _
  rw [uncurry_curry, Subcomplex.lift_ι]

/-- The two long-edge maps agree under the source and target isomorphisms. -/
theorem pointwiseFactorizationLongEdge_exchange (K : SSet.{u}) {C : SSet.{u}}
    (SL SR : Edges C) :
    factorizationLongEdge (pointwiseEdgeClass K SL) (pointwiseEdgeClass K SR) ≫
        (functorParameterExchange K I C).hom =
      (pointwiseFactorizationTrianglesIso K SL SR).hom ≫
        (ihom K).map (factorizationLongEdge SL SR) := by
  simp only [factorizationLongEdge, Functor.map_comp, Category.assoc,
    pointwiseFactorizationTrianglesIso_hom_comp_assoc, exchange_pre]

/-- **HTT Corollary 5.2.8.18.** A factorization system on a quasicategory induces
a factorization system on its functor quasicategory with any simplicial shape
in the common ambient universe. Both classes are defined by evaluation at every
vertex of the original shape. -/
theorem IsFactorizationSystem.pointwise {C : SSet.{u}} [C.Quasicategory] {SL SR : Edges C}
    (F : IsFactorizationSystem SL SR) (K : SSet.{u}) :
    IsFactorizationSystem (pointwiseEdgeClass K SL) (pointwiseEdgeClass K SR) := by
  have sL : EdgeClassStableUnderEquivalence SL := by
    rintro f g ⟨e⟩ hf
    exact F.left_retract ⟨Retract.ofIso e.symm⟩ hf
  have sR : EdgeClassStableUnderEquivalence SR := by
    rintro f g ⟨e⟩ hf
    exact F.right_retract ⟨Retract.ofIso e.symm⟩ hf
  have hL (f : I ⟶ FunSpace K C) (hf : IsEquivalenceEdge f) : f ∈ pointwiseEdgeClass K SL :=
    fun v ↦ F.left_of_isEquivalenceEdge ((isEquivalenceEdge_iff_evalVertex f).1 hf v)
  have hR (f : I ⟶ FunSpace K C) (hf : IsEquivalenceEdge f) : f ∈ pointwiseEdgeClass K SR :=
    fun v ↦ F.right_of_isEquivalenceEdge ((isEquivalenceEdge_iff_evalVertex f).1 hf v)
  apply (isFactorizationSystem_iff_trivialKanFibrations_factorizationLongEdge
    sL.pointwise sR.pointwise hL hR).2
  have hp := trivialKanFibrations_ihom_map (K := K)
    (F.trivialKanFibrations_factorizationLongEdge sL sR)
  rw [← trivialKanFibrations.cancel_right_of_respectsIso _
    (functorParameterExchange K I C).hom, pointwiseFactorizationLongEdge_exchange,
    trivialKanFibrations.cancel_left_of_respectsIso]
  exact hp

/-- The pointwise edge class for independent universes. At each original vertex
of the shape, the actual evaluation edge descends to the original target class. -/
@[expose] def splitPointwiseEdgeClass (K : SSet.{v}) {C : SSet.{u}} (S : Edges C) :
    Edges (FunSpace ((SSet.uliftFunctor.{u, v}).obj K) ((SSet.uliftFunctor.{v, u}).obj C)) :=
  { f | ∀ a : K _⦋0⦌, (uliftStdMapEquiv.{u, v} ⦋1⦌ C).symm
      (f ≫ evalVertex ((SSet.uliftFunctor.{u, v}).obj K) ((SSet.uliftFunctor.{v, u}).obj C)
        (ULift.up a)) ∈ S }

/-- The split-universe class is the pointwise class of the lifted system. -/
theorem splitPointwiseEdgeClass_eq_pointwiseEdgeClass (K : SSet.{v}) {C : SSet.{u}} (S : Edges C) :
    splitPointwiseEdgeClass K S =
      pointwiseEdgeClass ((SSet.uliftFunctor.{u, v}).obj K) (uliftEdgeClass.{u, v} S) := by
  ext f
  constructor
  · rintro h ⟨a⟩
    let g := f ≫ evalVertex ((SSet.uliftFunctor.{u, v}).obj K)
      ((SSet.uliftFunctor.{v, u}).obj C) (ULift.up a)
    have hg := (uliftStdMapEquiv_mem_edgeClass_iff.{u, v} S
      ((uliftStdMapEquiv.{u, v} ⦋1⦌ C).symm g)).2 (h a)
    rwa [Equiv.apply_symm_apply] at hg
  · intro h a
    let g := f ≫ evalVertex ((SSet.uliftFunctor.{u, v}).obj K)
      ((SSet.uliftFunctor.{v, u}).obj C) (ULift.up a)
    apply (uliftStdMapEquiv_mem_edgeClass_iff.{u, v} S
      ((uliftStdMapEquiv.{u, v} ⦋1⦌ C).symm g)).1
    rw [Equiv.apply_symm_apply]
    exact h (ULift.up a)

/-- **HTT Corollary 5.2.8.18.** A factorization system on the original
quasicategory induces pointwise factorization for any simplicial set in an
independent universe. The functor quasicategory is formed in the common ambient
universe, and membership tests the evaluations against the original classes. -/
theorem IsFactorizationSystem.pointwise_in_ambient {C : SSet.{u}} [C.Quasicategory]
    {SL SR : Edges C} (F : IsFactorizationSystem SL SR) (K : SSet.{v}) :
    IsFactorizationSystem (splitPointwiseEdgeClass K SL) (splitPointwiseEdgeClass K SR) := by
  let : ((SSet.uliftFunctor.{v, u}).obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  rw [splitPointwiseEdgeClass_eq_pointwiseEdgeClass, splitPointwiseEdgeClass_eq_pointwiseEdgeClass]
  exact (F.ulift.{u, v}).pointwise ((SSet.uliftFunctor.{u, v}).obj K)

end

end HigherToposTheory
