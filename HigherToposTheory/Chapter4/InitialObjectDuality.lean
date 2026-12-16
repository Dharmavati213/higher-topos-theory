/-
The proof of the private `innerAnodyneExtensions_op` in this file follows the proof of the private
`LeanFormalizations.Quasicategories.innerAnodyneExtensions_op` in
LeanFormalizations/Quasicategories/OvercategoryBoundaryRestriction.lean at
196e5d653bad65d020346d2adf1568ccaca0bd6b.
Copyright (c) 2026 The lean-formalizations contributors.
Used under Apache-2.0, see LICENSES/lean-formalizations-Apache-2.0.txt.
-/
module

public import HigherToposTheory.Chapter2.InitialFinalObjects
public import HigherToposTheory.Chapter4.RightMappingComparisonConsequences
import LeanFormalizations.Quasicategories.CoherentInnerAnodyneHoms
import LeanFormalizations.Quasicategories.FibrationDuality
import LeanFormalizations.Quasicategories.InnerAnodyneVertices
import LeanFormalizations.Quasicategories.MappingSpacesKan
import LeanFormalizations.Quasicategories.QuasicategoryReplacement
import LeanFormalizations.Quasicategories.RightExactInitialVertices

/-!
# Initial objects: the dual of Corollary 1.2.12.5

[HTT Remark 1.2.12.6, printed p. 45](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=63)
(April 9, 2017) says that the discussion of final objects in §1.2.12 dualizes and yields a notion
of initial object. The dual of Definition 1.2.12.1 (`SimplicialMap.IsHInitial`), the dual of
Definition 1.2.12.3 (the shared `IsInitial`) and the dual of Proposition 1.2.12.4 are in
`HigherToposTheory.Chapter2.InitialFinalObjects`. This module proves the dual of
Corollary 1.2.12.5 at both printed scopes and the comparison with the simplicial opposite.

* `SimplicialMap.isHInitial_iff_isInitial`: in a quasicategory a vertex is H-initial exactly
  when it is strongly initial. One direction is `SimplicialMap.isHInitial_of_isInitial`. For the
  other, Proposition 2.2.2.7 and Proposition 2.2.4.1 make the shared right mapping spaces out of
  an H-initial vertex weakly contractible. These are Kan complexes, so their terminal maps are
  trivial Kan fibrations, and the shared criterion
  `LeanFormalizations.Quasicategories.isInitial_iff_rlp_monomorphisms_rightMappingSpace`
  concludes.
* `SimplicialMap.isHInitial_iff_isHFinal_op`: for every simplicial set `X`, a vertex is
  H-initial in `X` exactly when it is H-final in the simplicial opposite. We do not compare the
  coherent realization of `X.op` with the opposite of the coherent realization of `X`. Instead
  we pass to the inner anodyne quasicategory replacement `X ⟶ Q`. An inner anodyne map is
  bijective on vertices and induces anodyne maps of coherent Homs, so it preserves and
  reflects both H-finality and H-initiality. Its opposite `X.op ⟶ Q.op` is again inner
  anodyne. In the quasicategory `Q`, H-initiality is strong initiality, strong initiality is
  by definition strong finality in `Q.op`, and Corollary 1.2.12.5 identifies strong finality
  in `Q.op` with H-finality there.
* `SimplicialMap.IsHInitial.of_isInitial`: a strongly initial vertex of an arbitrary simplicial
  set is H-initial. This generalizes `SimplicialMap.isHInitial_of_isInitial`, which assumes a
  quasicategory. A strongly initial vertex of `X` is strongly final in `X.op`, hence H-final
  there by the first assertion of Corollary 1.2.12.5, hence H-initial in `X` by the comparison
  above.

All of these depend on Proposition 2.2.4.1, which the Book proves by a non-source route (see
`HigherToposTheory.Chapter4.RightMappingComparisonConsequences`).
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet LeanFormalizations
open LeanFormalizations.Quasicategories (IsFinal IsInitial)
open LeanFormalizations.Quasicategories.RightMappingComparison (realizedHom realizedHomMap homMap)
open scoped Simplicial

universe u v

namespace HigherToposTheory

/-- Weak contractibility is invariant under geometric weak equivalences. -/
private theorem toPoint_iff_of_weakEquivalence {A B : SSet.{u}} {w : A ⟶ B}
    (hw : simplicialGeometricWeakEquivalences w) :
    simplicialGeometricWeakEquivalences (stdSimplex.isTerminalObj₀.from A) ↔
      simplicialGeometricWeakEquivalences (stdSimplex.isTerminalObj₀.from B) := by
  rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map] at hw
  rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map,
    simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map,
    show stdSimplex.isTerminalObj₀.from A = w ≫ stdSimplex.isTerminalObj₀.from B from
      stdSimplex.isTerminalObj₀.hom_ext _ _, Functor.map_comp]
  exact isIso_comp_left_iff _ _

/-- **The dual of Definition 1.2.12.1**, reformulated for a simplicial category. An object is
H-initial exactly when every hom object out of it is weakly contractible. -/
theorem isHInitial_iff_weakEquivalence {C : Type v} [EnrichedCategory SSet.{u} C] (x : C) :
    IsHInitial x ↔ ∀ d : C,
      simplicialGeometricWeakEquivalences (stdSimplex.isTerminalObj₀.from (x ⟶[SSet.{u}] d)) := by
  rw [isHInitial_iff toSimplicialGeometricHomotopyCategory]
  exact forall_congr' fun d ↦ nonempty_isTerminal_toSimplicialGeometricHomotopyCategory_obj_iff _

namespace SimplicialMap

/-- **The dual of Definition 1.2.12.1**, reformulated for a simplicial set. A vertex `x` is
H-initial exactly when the actual coherent Hom from `x` to every vertex is weakly
contractible. -/
theorem isHInitial_iff_weakEquivalence {X : SSet.{u}} (x : X _⦋0⦌) :
    SimplicialMap.IsHInitial x ↔ ∀ y : X _⦋0⦌, simplicialGeometricWeakEquivalences
      (stdSimplex.isTerminalObj₀.from
        (realizedHom coherentRealization coherentRealizationObjectsIso x y)) := by
  rw [SimplicialMap.isHInitial_iff toSimplicialGeometricHomotopyCategory]
  exact forall_congr' fun y ↦ nonempty_isTerminal_toSimplicialGeometricHomotopyCategory_obj_iff _

/-- An inner anodyne map induces geometric weak equivalences of coherent Homs. -/
private theorem weakEquivalence_realizedHomMap {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : innerAnodyneExtensions f) (x y : X _⦋0⦌) :
    simplicialGeometricWeakEquivalences (realizedHomMap coherentRealization
      coherentRealizationObjectsIso f (x := x) (y := y) rfl rfl) := by
  apply simplicialGeometricWeakEquivalences_of_anodyneExtensions
  unfold realizedHomMap homMap
  exact anodyneExtensions.comp_mem _ _
    (Quasicategories.CoherentWeight.anodyneExtensions_realizedInnerAnodyneHom
      coherentRealizationStdSimplexIso coherentRealizationObjectsIso hf _ _)
    (anodyneExtensions.of_isIso _)

/-- An inner anodyne map preserves and reflects H-finality of a vertex. It is bijective on
vertices and induces anodyne maps of coherent Homs. -/
theorem isHFinal_iff_of_innerAnodyneExtensions {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : innerAnodyneExtensions f) (y : X _⦋0⦌) :
    SimplicialMap.IsHFinal (f.app (op ⦋0⦌) y) ↔ SimplicialMap.IsHFinal y := by
  rw [SimplicialMap.isHFinal_iff_weakEquivalence, SimplicialMap.isHFinal_iff_weakEquivalence]
  constructor
  · intro h x
    exact (toPoint_iff_of_weakEquivalence (weakEquivalence_realizedHomMap hf x y)).2 (h _)
  · intro h x'
    obtain ⟨x, rfl⟩ := hf.bijective_app_zero.2 x'
    exact (toPoint_iff_of_weakEquivalence (weakEquivalence_realizedHomMap hf x y)).1 (h x)

/-- An inner anodyne map preserves and reflects H-initiality of a vertex. -/
theorem isHInitial_iff_of_innerAnodyneExtensions {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : innerAnodyneExtensions f) (x : X _⦋0⦌) :
    SimplicialMap.IsHInitial (f.app (op ⦋0⦌) x) ↔ SimplicialMap.IsHInitial x := by
  rw [isHInitial_iff_weakEquivalence, isHInitial_iff_weakEquivalence]
  constructor
  · intro h y
    exact (toPoint_iff_of_weakEquivalence (weakEquivalence_realizedHomMap hf x y)).2 (h _)
  · intro h y'
    obtain ⟨y, rfl⟩ := hf.bijective_app_zero.2 y'
    exact (toPoint_iff_of_weakEquivalence (weakEquivalence_realizedHomMap hf x y)).1 (h y)

/-- **The dual of HTT Corollary 1.2.12.5, the converse (Remark 1.2.12.6).** An H-initial vertex
of a quasicategory is strongly initial. Proposition 2.2.2.7 and Proposition 2.2.4.1 make each
shared right mapping space out of it a weakly contractible Kan complex, and these detect strong
initiality. -/
theorem isInitial_of_isHInitial {S : SSet.{u}} [S.Quasicategory] {x : S _⦋0⦌}
    (hx : SimplicialMap.IsHInitial x) : IsInitial S x := by
  rw [Quasicategories.isInitial_iff_rlp_monomorphisms_rightMappingSpace]
  intro y
  have := Quasicategories.rightMappingSpace_kanComplex x y
  have h := (isHInitial_iff_weakEquivalence x).1 hx y
  rw [simplicialGeometricWeakEquivalences_realizedHom_toPoint_iff
    (simplicialGeometricWeakEquivalences_rightMappingComparison x y),
    toPoint_iff_of_weakEquivalence (w := (rightMappingSpaceIso x y).hom)
      (MorphismProperty.of_isIso _ _),
    simplicialGeometricWeakEquivalences_toPoint_iff_trivialKanFibrations] at h
  rwa [SSet.rlp_monomorphisms]

/-- **The dual of HTT Corollary 1.2.12.5 for a quasicategory (Remark 1.2.12.6).** A vertex of a
quasicategory is H-initial exactly when it is strongly initial. -/
theorem isHInitial_iff_isInitial {S : SSet.{u}} [S.Quasicategory] (x : S _⦋0⦌) :
    SimplicialMap.IsHInitial x ↔ IsInitial S x :=
  ⟨isInitial_of_isHInitial, isHInitial_of_isInitial⟩

/-- The simplicial opposite of an inner anodyne map is inner anodyne. -/
private theorem innerAnodyneExtensions_op {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : innerAnodyneExtensions f) : innerAnodyneExtensions (opFunctor.map f) := by
  intro A B p hp
  have hp' : innerFibrations (opFunctor.map p) :=
    (Quasicategories.innerFibrations_iff_op_innerFibrations p).1 hp
  have h := (opEquivalence.functor.hasLiftingProperty_iff_of_isEquivalence _
    (opFunctor.map p)).2 (hf _ hp')
  let e : Arrow.mk (opFunctor.map (opFunctor.map p)) ≅ Arrow.mk p :=
    Arrow.isoMk (opFunctorCompOpFunctorIso.app A) (opFunctorCompOpFunctorIso.app B)
      (opFunctorCompOpFunctorIso.hom.naturality p).symm
  exact (HasLiftingProperty.iff_of_arrow_iso_right _ e).1 h

/-- **HTT Remark 1.2.12.6 for Definition 1.2.12.1 and a simplicial set.** A vertex of any
simplicial set is H-initial exactly when it is H-final in the simplicial opposite. The proof
passes to the inner anodyne quasicategory replacement and uses Corollary 1.2.12.5 and its dual
there. -/
theorem isHInitial_iff_isHFinal_op {X : SSet.{u}} (x : X _⦋0⦌) :
    SimplicialMap.IsHInitial x ↔ SimplicialMap.IsHFinal (X := X.op) (opObjEquiv.symm x) := by
  let j := quasicategoryReplacementUnit.app X
  have hj : innerAnodyneExtensions j := innerAnodyneExtensions_quasicategoryReplacementUnit X
  have : (quasicategoryReplacement.obj X).op.Quasicategory := Quasicategories.quasicategory_op
  rw [← isHInitial_iff_of_innerAnodyneExtensions hj,
    ← isHFinal_iff_of_innerAnodyneExtensions (innerAnodyneExtensions_op hj),
    isHInitial_iff_isInitial, isHFinal_iff_isFinal]
  exact Iff.rfl

/-- **The dual of HTT Corollary 1.2.12.5, the first assertion (Remark 1.2.12.6).** A strongly
initial vertex of an arbitrary simplicial set is H-initial. It is strongly final in the
simplicial opposite, hence H-final there. This generalizes
`SimplicialMap.isHInitial_of_isInitial`, which assumes a quasicategory. -/
theorem IsHInitial.of_isInitial {C : SSet.{u}} {x : C _⦋0⦌} (hx : IsInitial C x) :
    SimplicialMap.IsHInitial x :=
  (isHInitial_iff_isHFinal_op x).2 (isHFinal_of_isFinal (C := C.op) hx)

end SimplicialMap

end HigherToposTheory
