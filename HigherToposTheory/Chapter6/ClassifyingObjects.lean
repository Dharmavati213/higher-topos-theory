module

public import HigherToposTheory.Chapter1.EnrichedFinality
public import HigherToposTheory.Chapter4.RepresentableRightFibrations
public import HigherToposTheory.Chapter5.TruncatedMorphisms
public import HigherToposTheory.Chapter6.PullbackStableArrowClasses
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import all HigherToposTheory.Chapter6.UniversalColimits
import LeanFormalizations.Quasicategories.CartesianInverseEdges

/-!
# Classifying objects

[HTT Definition 6.1.6.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=584),
April 9, 2017, printed p. 566. The subcategory `O_X^(S)` of Notation 6.1.3.4 is
`arrowClassPullbackSubcategory S`: arrows in `S`, with pullback squares as edges. An arrow
classifies `S` when its vertex there is final in the sense of Definition 1.2.12.1
(`ClassifiesArrowClass`). An object classifies `S` when some arrow into it does
(`IsClassifyingObject`), and a subobject classifier classifies the monomorphisms of
Example 5.5.6.13 (`IsSubobjectClassifier`).

The predicates make sense for every simplicial set and every class of arrows. The source
assumes pullbacks in `X` and a pullback-stable class. Under these assumptions the edges of
`O_X^(S)` are exactly the pullback squares (`mem_arrowClassPullbackSubcategory_iff`), and
`O_X^(S) → X` is a right fibration. Proposition 4.4.4.5 then identifies a classifying arrow with
a representing object for any spaces-valued presheaf that classifies this right fibration
(`classifiesArrowClass_tfae`). Monomorphisms form a pullback-stable class by Remark 5.5.6.12
(`isPullbackStableArrowClass_monomorphismArrows`).

Example 6.1.6.2, the subobject classifier of spaces, is not formalized here.
-/

@[expose] public section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

section Vertex

variable {X : SSet.{u}} [X.Quasicategory] {S : Set ((Δ[1] : SSet.{u}) ⟶ X)}

private theorem innerFibration_arrowClassTarget' (S : Set ((Δ[1] : SSet.{u}) ⟶ X)) :
    InnerFibration (arrowClassTarget S) :=
  (innerFibration_iff _).2 (SSet.innerFibrations.comp_mem _ _
    ((innerFibration_iff _).1 (innerFibration_fullSubcategory_ι _))
    ((innerFibration_iff _).1 arrowTarget_innerFibration))

/-- Constant edges are Cartesian for an inner fibration over a quasicategory. -/
private theorem isCartesianEdge_const_of_innerFibration {E B : SSet.{u}} [B.Quasicategory]
    (p : E ⟶ B) [InnerFibration p] (y : E _⦋0⦌) :
    IsCartesianEdge p (SSet.const y : (Δ[1] : SSet.{u}) ⟶ E) := by
  have hEdge : (SSet.Edge.id y).edge = SSet.yonedaEquiv (SSet.const y : (Δ[1] : SSet.{u}) ⟶ E) := by
    change E.map (SimplexCategory.σ (0 : Fin 1)).op y = _
    have hσ : SimplexCategory.σ (0 : Fin 1) = SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 := by decide
    rw [hσ]
    rfl
  exact (isCartesianEdge_iff_shared p _).2
    (LeanFormalizations.Quasicategories.isCartesianEdge_of_invStruct p (SSet.const y)
      ⟨(SSet.Edge.InvStruct.invStructId y).ofEq hEdge⟩)

/-- The object of `O_X^(S)` given by an arrow in the class. Its degenerate edges are
Cartesian, since `X` is a quasicategory. -/
def arrowClassPullbackVertex {f : (Δ[1] : SSet.{u}) ⟶ X} (hf : f ∈ S) :
    (arrowClassPullbackSubcategory S : SSet.{u}) _⦋0⦌ :=
  ⟨⟨(arrowVertexEquiv X).symm f, (mem_fullSubcategory_obj_zero _ _).2 (by
      change arrowVertexEquiv X ((arrowVertexEquiv X).symm f) ∈ S
      rwa [Equiv.apply_symm_apply])⟩, by
    have := innerFibration_arrowClassTarget' S
    intro a
    rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
    exact isCartesianEdge_const_of_innerFibration _ _⟩

@[simp]
theorem arrowVertexEquiv_arrowClassPullbackVertex {f : (Δ[1] : SSet.{u}) ⟶ X} (hf : f ∈ S) :
    arrowVertexEquiv X (arrowClassPullbackVertex hf).1.1 = f :=
  Equiv.apply_symm_apply _ _

/-- Every object of `O_X^(S)` is the vertex of its own arrow. -/
theorem eq_arrowClassPullbackVertex (v : (arrowClassPullbackSubcategory S : SSet.{u}) _⦋0⦌)
    {f : (Δ[1] : SSet.{u}) ⟶ X} (hf : f ∈ S) (hv : arrowVertexEquiv X v.1.1 = f) :
    v = arrowClassPullbackVertex hf :=
  Subtype.ext (Subtype.ext ((arrowVertexEquiv X).injective
    (hv.trans (arrowVertexEquiv_arrowClassPullbackVertex hf).symm)))

end Vertex

/-- The arrow of an object of `O_X^(S)` lies in the class. -/
theorem arrowVertexEquiv_mem_of_arrowClassPullback {X : SSet.{u}}
    {S : Set ((Δ[1] : SSet.{u}) ⟶ X)}
    (v : (arrowClassPullbackSubcategory S : SSet.{u}) _⦋0⦌) : arrowVertexEquiv X v.1.1 ∈ S :=
  (mem_fullSubcategory_obj_zero _ _).1 v.1.2

/-- The target projection of `O_X^(S)` sends an object to the target of its arrow. -/
theorem arrowClassPullbackTarget_app_zero {X : SSet.{u}} {S : Set ((Δ[1] : SSet.{u}) ⟶ X)}
    (v : (arrowClassPullbackSubcategory S : SSet.{u}) _⦋0⦌) :
    (arrowClassPullbackTarget S).app (op ⦋0⦌) v =
      SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ arrowVertexEquiv X v.1.1) := by
  have h := congrArg SSet.yonedaEquiv
    (arrowEndpoint_of_point (SSet.yonedaEquiv.symm v.1.1) (1 : Fin 2))
  rw [Equiv.apply_symm_apply, edgeEndpointPoint_one, SSet.yonedaEquiv_comp,
    Equiv.apply_symm_apply] at h
  exact h

/-! ### Definition 6.1.6.1 -/

/-- **HTT Definition 6.1.6.1.** An arrow `f` of `X` classifies the class `S` when it is a
final object of `O_X^(S)`, the subcategory on the arrows in `S` whose edges are pullback
squares. The condition includes `f ∈ S` (`ClassifiesArrowClass.mem`). -/
def ClassifiesArrowClass {X : SSet.{u}} (S : Set ((Δ[1] : SSet.{u}) ⟶ X))
    (f : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
  ∃ v : (arrowClassPullbackSubcategory S : SSet.{u}) _⦋0⦌,
    arrowVertexEquiv X v.1.1 = f ∧ SimplicialMap.IsHFinal v

/-- **HTT Definition 6.1.6.1.** An object `y` of `X` classifies `S` when some arrow with
target `y` classifies `S`. -/
def IsClassifyingObject {X : SSet.{u}} (S : Set ((Δ[1] : SSet.{u}) ⟶ X)) (y : X _⦋0⦌) : Prop :=
  ∃ f : (Δ[1] : SSet.{u}) ⟶ X,
    SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ f) = y ∧ ClassifiesArrowClass S f

/-- The monomorphisms of a quasicategory (HTT Example 5.5.6.13), as a class of arrows. -/
def monomorphismArrows (X : SSet.{u}) [X.Quasicategory] : Set ((Δ[1] : SSet.{u}) ⟶ X) :=
  { f | IsMonomorphism (Edge.mk' (SSet.yonedaEquiv f)) }

/-- Monomorphy depends only on the underlying edge. -/
private theorem isMonomorphism_congr_edge {C : SSet.{u}} [C.Quasicategory] {a b a' b' : C _⦋0⦌}
    (e : Edge a b) (e' : Edge a' b') (h : e.edge = e'.edge) :
    IsMonomorphism e ↔ IsMonomorphism e' := by
  obtain rfl : a = a' := e.src_eq.symm.trans (h ▸ e'.src_eq)
  obtain rfl : b = b' := e.tgt_eq.symm.trans (h ▸ e'.tgt_eq)
  obtain rfl : e = e' := Edge.ext h
  rfl

/-- The edge of a vertex of the arrow simplicial set is the arrow it represents. -/
private theorem arrowVertexEdge_edge {X : SSet.{u}} (w : ((ihom (Δ[1] : SSet.{u})).obj X) _⦋0⦌) :
    (arrowVertexEdge w).edge = SSet.yonedaEquiv (arrowVertexEquiv X w) := by
  have h := uncurry_arrowVertexEquiv_symm (arrowVertexEquiv X w)
  rw [Equiv.symm_apply_apply, ← SSet.yonedaEquiv_symm_zero] at h
  change SSet.yonedaEquiv (CartesianMonoidalCategory.lift (𝟙 _)
    (stdSimplex.isTerminalObj₀.from Δ[1]) ≫ MonoidalClosed.uncurry (SSet.yonedaEquiv.symm w)) = _
  rw [h, CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]

private theorem yonedaEquiv_δ_comp_eq_app {Y : SSet.{u}} (F : (Δ[1] : SSet.{u}) ⟶ Y) (i : Fin 2) :
    SSet.yonedaEquiv (stdSimplex.δ i ≫ F) =
      F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (Fin.rev i)) := by
  rw [SSet.yonedaEquiv_comp]
  congr 1
  apply stdSimplex.obj₀Equiv.injective
  fin_cases i <;> rfl

/-- **HTT Remark 5.5.6.12** for `k = -1`. Monomorphisms are stable under pullback. -/
theorem isPullbackStableArrowClass_monomorphismArrows (X : SSet.{u}) [X.Quasicategory] :
    IsPullbackStableArrowClass (monomorphismArrows X) := by
  intro F hF h0
  have key (i : Fin 2) : IsMonomorphism (Edge.mk' (SSet.yonedaEquiv
      (arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ i ≫ F))))) ↔
      IsTruncatedMorphism (-1)
        (arrowVertexEdge (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (Fin.rev i)))) := by
    rw [yonedaEquiv_δ_comp_eq_app]
    exact isMonomorphism_congr_edge _ _ (arrowVertexEdge_edge _).symm
  exact (key 1).2 (IsLimitDiagram.isTruncatedMorphism_of_pullback hF ((key 0).1 h0))

/-- **HTT Definition 6.1.6.1.** A subobject classifier is an object that classifies the class
of all monomorphisms. -/
def IsSubobjectClassifier {X : SSet.{u}} [X.Quasicategory] (y : X _⦋0⦌) : Prop :=
  IsClassifyingObject (monomorphismArrows X) y

/-- A classifying arrow lies in the class. -/
theorem ClassifiesArrowClass.mem {X : SSet.{u}} {S : Set ((Δ[1] : SSet.{u}) ⟶ X)}
    {f : (Δ[1] : SSet.{u}) ⟶ X} (h : ClassifiesArrowClass S f) : f ∈ S := by
  obtain ⟨v, rfl, -⟩ := h
  exact arrowVertexEquiv_mem_of_arrowClassPullback v

/-- An arrow of the class classifies it exactly when its object of `O_X^(S)` is final. -/
theorem classifiesArrowClass_iff {X : SSet.{u}} [X.Quasicategory]
    {S : Set ((Δ[1] : SSet.{u}) ⟶ X)} {f : (Δ[1] : SSet.{u}) ⟶ X} (hf : f ∈ S) :
    ClassifiesArrowClass S f ↔ SimplicialMap.IsHFinal (arrowClassPullbackVertex hf) := by
  constructor
  · rintro ⟨v, hv, hfin⟩
    rwa [← eq_arrowClassPullbackVertex v hf hv]
  · exact fun h ↦ ⟨_, arrowVertexEquiv_arrowClassPullbackVertex hf, h⟩

/-- An object classifies `S` exactly when a final object of `O_X^(S)` lies over it. -/
theorem isClassifyingObject_iff {X : SSet.{u}} {S : Set ((Δ[1] : SSet.{u}) ⟶ X)}
    (y : X _⦋0⦌) :
    IsClassifyingObject S y ↔ ∃ v : (arrowClassPullbackSubcategory S : SSet.{u}) _⦋0⦌,
      (arrowClassPullbackTarget S).app (op ⦋0⦌) v = y ∧ SimplicialMap.IsHFinal v := by
  constructor
  · rintro ⟨f, rfl, v, rfl, hv⟩
    exact ⟨v, arrowClassPullbackTarget_app_zero v, hv⟩
  · rintro ⟨v, rfl, hv⟩
    exact ⟨_, (arrowClassPullbackTarget_app_zero v).symm, v, rfl, hv⟩

/-! ### Classifying arrows as representing objects -/

/-- **HTT Definition 6.1.6.1 through Proposition 4.4.4.5.** Suppose `X` has pullbacks, `S` is
stable under pullback, and the opposite spaces-valued presheaf `b` classifies the right
fibration `O_X^(S) → X` through the contravariant equivalence `c`. For an arrow `f` in `S`
the following are equivalent. The arrow `f` classifies `S`. The target of `f`, with the
component that `f` selects, represents `b`. The inclusion of the vertex of `f` into `O_X^(S)`
is a contravariant equivalence over `X`.

The base lives in `SSet.{u + 1}` and `b` takes values in `spaces.{u}`, as in
`representableRightFibration_tfae`. -/
theorem classifiesArrowClass_tfae {X : SSet.{u + 1}} [X.Quasicategory]
    {S : Set ((Δ[1] : SSet.{u + 1}) ⟶ X)} (hS : IsPullbackStableArrowClass S)
    (hX : ∀ p : (Λ[2, 2] : SSet.{u + 1}) ⟶ X, ∃ c, IsInfinityLimit p c)
    {f : (Δ[1] : SSet.{u + 1}) ⟶ X} (hf : f ∈ S) (b : X ⟶ spaces.{u}.op)
    (c : Over.mk (arrowClassPullbackTarget S) ⟶ rightFibrationClassifierPullback b)
    (hc : contravariantHEquivalences X c) :
    List.TFAE [ClassifiesArrowClass S f,
      ∀ s : X _⦋0⦌, IsIso (LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
        (rightFibrationClassifierRepresentingMap (arrowClassPullbackVertex hf) c s)),
      contravariantHEquivalences X (rightFibrationPointInclusion (arrowClassPullbackTarget S)
        (arrowClassPullbackVertex hf))] := by
  have h := representableRightFibration_tfae (arrowClassPullbackTarget S)
    ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_arrowClassPullbackTarget hS hX))
    (arrowClassPullbackVertex hf) b c hc
  tfae_have 1 ↔ 2 := (classifiesArrowClass_iff hf).trans (h.out 2 1)
  tfae_have 1 ↔ 3 := (classifiesArrowClass_iff hf).trans (h.out 2 3)
  tfae_finish

end

end HigherToposTheory
