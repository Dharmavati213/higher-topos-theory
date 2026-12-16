import HigherToposTheory

/-!
Root-import regressions for the description of the strict fibres of the necklace cocone by
flagged necklaces (Dugger and Spivak, *Rigidification of quasi-categories*, Corollary 4.4 and
Lemma 4.5). Run with `lake env lean -DwarningAsError=true tests/NecklaceStrictFibers.lean` after
building the Book.

* The canonical cocone of the strict-fibre premise is unit D2's `necklaceHomCocone`, by `rfl`.
* The functor from flagged necklaces over `P` to the strict fibre sends `(T, S, p)` to the
  necklace `p` with the simplex represented by `S`, and it is an equivalence.
* Strict fibres of colimit cocones are connected, so the strict fibres of the necklace cocone
  are.
* The flanked part is coreflective, with counit the inclusion of the flankification.
* **Control.** On the necklace `Δ[2]` over itself, the flag of length zero with the single level
  `{0, 1, 2}` represents a vertex of `C[Δ[2]](0, 2)`. Its flankification over `Δ[2]` is the spine
  `Δ[1] ∨ Δ[1]` (beads `[1, 1]`) with the restriction of the identity, which represents the same
  vertex.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open DoublyPointedSSet (realizedHomFunctor)
open scoped Simplicial

universe u

namespace NecklaceStrictFibersTests
noncomputable section

variable (P : DoublyPointedSSet.{u}) {r : ℕ}

/-! ### The canonical cocone -/

example : shapedOverHom necklaceShape P = necklaceHomDiagram P.toSSet P.src P.tgt :=
  rfl

example : Cocone.mk _ (shapedOverCocone necklaceShape P) =
    necklaceHomCocone P.toSSet P.src P.tgt :=
  rfl

example : IsColimit (Cocone.mk _ (shapedOverCocone necklaceShape P)) :=
  isColimitShapedOverCocone P

/-! ### The strict fibre as flagged necklaces -/

section Fibre

variable (z : (Δ[r] : SSet.{u}) ⟶ realizedHomFunctor.obj P)

-- The functor sends a flagged necklace over `P` to its necklace and represented simplex.
example (X : FlaggedOver P r (yonedaEquiv z)) :
    ((FlaggedOver.toComparisonFiber P r z).obj X).obj = ShapedOver.mk X.flagged.shape X.arrow :=
  rfl

example (X : FlaggedOver P r (yonedaEquiv z)) :
    ((FlaggedOver.toComparisonFiber P r z).obj X).val.1 =
      yonedaEquiv.symm X.flagged.realizedSimplex :=
  rfl

example : (FlaggedOver.toComparisonFiber P r z).IsEquivalence :=
  inferInstance

example : IsWeaklyContractible (nerve (ComparisonFiber (shapedOverCocone necklaceShape P) z)) ↔
    IsWeaklyContractible (nerve (FlaggedOver P r (yonedaEquiv z))) :=
  FlaggedOver.isWeaklyContractible_nerve_comparisonFiber_iff z

-- Every simplex of a coherent hom of a necklace is represented by a flag.
example {T : NecklaceShape.{u}} (s : (realizedHomFunctor.obj (necklaceShape T)) _⦋r⦌) :
    (FlaggedNecklace.ofRealizedSimplex s).realizedSimplex = s :=
  FlaggedNecklace.realizedSimplex_ofRealizedSimplex s

/-! ### Connectedness -/

example : IsConnected (ComparisonFiber (shapedOverCocone necklaceShape P) z) :=
  isConnected_comparisonFiber_shapedOverCocone P z

example (z : (realizedHomFunctor.obj P) _⦋r⦌) : IsConnected (FlaggedOver P r z) :=
  FlaggedOver.isConnected P z

-- The connectedness holds for the strict fibres of every colimit cocone.
example {𝒜 : Type u} [Category.{u} 𝒜] {F : 𝒜 ⥤ SSet.{u}} {Z : SSet.{u}}
    (ι : F ⟶ (Functor.const 𝒜).obj Z) (hι : IsColimit (Cocone.mk Z ι)) {n : ℕ}
    (z : (Δ[n] : SSet.{u}) ⟶ Z) : IsConnected (ComparisonFiber ι z) :=
  isConnected_comparisonFiber_of_isColimit ι z hι

end Fibre

/-! ### The flanked part -/

section Flanked

variable (z : (realizedHomFunctor.obj P) _⦋r⦌)

example : Coreflective (FlaggedOver.flanked P r z).ι :=
  inferInstance

example (X : FlaggedOver P r z) :
    (FlaggedOver.flankificationAdjunction P r z).counit.app X = X.flankificationι :=
  FlaggedOver.flankificationAdjunction_counit_app X

example (X : FlaggedOver P r z) : X.flankification.flagged.IsFlanked :=
  X.isFlanked_flankification

example (h : IsWeaklyContractible (nerve (FlaggedOver.flanked P r z).FullSubcategory)) :
    IsWeaklyContractible (nerve (FlaggedOver P r z)) :=
  FlaggedOver.isWeaklyContractible_nerve_of_flanked h

end Flanked

/-! ### Control: the flag `{0, 1, 2}` on `Δ[2]` -/

/-- The necklace `Δ[2]` with a single bead. -/
abbrev simplex : NecklaceShape.{u} :=
  NecklaceShape.bead 2 two_pos

/-- The flag of length zero whose only level is the set of all vertices. -/
abbrev topFlag (T : NecklaceShape.{u}) : FlaggedNecklace.{u} 0 :=
  ⟨T, ⟨fun _ ↦ ⊤, fun _ _ _ ↦ le_rfl⟩⟩

/-- The vertex of `C[Δ[2]](0, 2)` represented by the flag `{0, 1, 2}`. -/
abbrev zTop : (realizedHomFunctor.obj (necklaceShape simplex.{u})) _⦋0⦌ :=
  (topFlag simplex).realizedSimplex

/-- `Δ[2]` with the flag `{0, 1, 2}`, over itself. -/
abbrev topRep : FlaggedOver (necklaceShape simplex.{u}) 0 zTop where
  flagged := topFlag simplex
  arrow := 𝟙 _
  realizes := (ConcreteCategory.congr_hom
    (congrArg (fun f ↦ f.app (op ⦋0⦌)) (realizedHomFunctor.map_id (necklaceShape simplex))) _).trans
      rfl

-- The flag is not flanked, but its flankification over `Δ[2]` is, and maps to it.
example : ¬ topRep.{u}.flagged.IsFlanked := by
  rintro ⟨h, -⟩
  have h₁ : (1 : Fin 3) ∈ (topRep.{u}.flagged.flag 0).carrier := Set.mem_univ _
  rw [h] at h₁
  change IsNecklaceJoint [2] 1 at h₁
  rw [isNecklaceJoint_singleton_iff] at h₁
  omega

example : topRep.{u}.flankification.flagged.IsFlanked :=
  topRep.isFlanked_flankification

example : topRep.{u}.flankification ⟶ topRep.{u} :=
  topRep.flankificationι

-- The flankification keeps the three vertices and makes each of them a joint: it is the spine.
example : topRep.{u}.flankification.flagged.shape.beads = [1, 1] := by
  change (topFlag simplex.{u}).flankification.shape.beads = [1, 1]
  have hdim : (topFlag simplex.{u}).flankification.shape.dim = 2 :=
    (dim_subnecklace _ _).trans JointSets.subdim_top
  refine congrArg NecklaceShape.beads (NecklaceShape.ext_of_isNecklaceJoint
    (T' := NecklaceShape.cons 1 one_pos (NecklaceShape.bead 1 one_pos)) hdim fun p ↦ ?_)
  change _ ↔ IsNecklaceJoint [1, 1] p
  simp only [isNecklaceJoint_cons, isNecklaceJoint_nil]
  by_cases hp : p < 3
  · exact iff_of_true (((topFlag simplex.{u}).isNecklaceJoint_flankification_iff
      ⟨p, by omega⟩).2 (Set.mem_univ _)) (by omega)
  · refine iff_of_false (fun h ↦ hp ?_) (by omega)
    have : p ≤ (topFlag simplex.{u}).flankification.shape.dim := h.le_sum
    omega

end

end NecklaceStrictFibersTests
