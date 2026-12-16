module

public import HigherToposTheory.Chapter4.NecklaceNormalForm
public import HigherToposTheory.Chapter4.RightMappingComparisonSquare
import LeanFormalizations.Quasicategories.MappingSpacesKan
import LeanFormalizations.Quasicategories.RightMappingSpaceFinal

/-!
# Consequences of HTT Proposition 2.2.4.1

`HigherToposTheory.simplicialGeometricWeakEquivalences_rightMappingComparison` proves
[HTT Proposition 2.2.4.1, printed p. 88](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=106)
for every quasicategory, with the printed map `rightMappingComparison x y`. Several Book results
were stated with that proposition as a hypothesis. They are collected in
`HigherToposTheory.Chapter4.RightMappingComparisonSquare`, in the namespace
`NecklaceStrictFibersContractible`. This module states each of them without the hypothesis, by
applying it to `necklaceStrictFibersContractible`. It is unit U6 of the plan on hub issue #1871
(hub issue #1942).

The proof of Proposition 2.2.4.1 is a **non-source route**: Hebestreit, Heuts and Ruit,
*A short proof of the straightening theorem* (arXiv:2111.00069), §6.2 and their Theorem 6.5,
with the necklaces of Dugger and Spivak, *Rigidification of quasi-categories* (arXiv:0910.0814),
§4. HTT's proof via Proposition 2.2.3.15 (resting on Proposition 2.2.3.11 and
Corollary 2.2.3.12) is not formalized.

## What is proved, and the scope of each statement

* `forall_simplicialGeometricWeakEquivalences_rightMappingComparison`: Proposition 2.2.4.1 in the
  form "for every quasicategory and every pair of vertices", which several earlier hypotheses
  take. It is written `H` in Book PR #247.
* `simplicialGeometricWeakEquivalences_fiberToStraightening_sliceProjection`: the first factor
  `f′`, for a quasicategory `S` with vertices `s` and `t`. The printed map
  `rightMappingComparison s t` is the Q-realization of the isomorphism `rightMappingSpaceIso s t`
  followed by the shared composite `f″ ∘ f′`. Here `f′` is the shared form of the map `φ` of
  Proposition 2.2.3.15 (`Straightening.fiberToStraightening`) for the shared slice projection
  `S_{/t} → S` at `s`. The statement is deduced from Proposition 2.2.4.1, the reverse of the
  order in HTT. It covers **one** right fibration only, and only the *shared* form of `φ`, which
  has not yet been compared with the Book's `coherentFirstFiberComparison`. So the 2.2.3.15
  ledger row stays `planned`. Proposition 2.2.3.15 for an arbitrary right fibration over an
  arbitrary simplicial set is not proved here (hub issue #1791).
* HTT Corollary 1.2.12.5 at both printed scopes. `SimplicialMap.isHFinal_of_isFinal`: a strongly
  final vertex of an arbitrary simplicial set is final in the sense of Definition 1.2.12.1.
  `SimplicialMap.isHFinal_iff_isFinal`: for a quasicategory the converse holds as well.
* `SimplicialMap.isHInitial_of_isInitial`: a strongly initial vertex of a quasicategory is
  initial in the sense dual to Definition 1.2.12.1 (Remark 1.2.12.6). The shared library shows
  that the right mapping spaces out of such a vertex lift against all boundary inclusions
  (`LeanFormalizations.Quasicategories.rightMappingSpace_terminal_rlp_of_isInitial`).
  Proposition 2.2.2.7 and Proposition 2.2.4.1 then carry the contractibility to the coherent
  Homs. This is the dual of the *first* assertion of Corollary 1.2.12.5, for quasicategories.
  `HigherToposTheory.Chapter4.InitialObjectDuality` proves that dual for an arbitrary
  simplicial set and the dual of the converse.
* HTT Example 1.2.12.7 for every small category, final and initial halves:
  `SimplicialMap.isHFinal_nerve_iff_nonempty_isTerminal'` and
  `SimplicialMap.isHInitial_nerve_iff_nonempty_isInitial'`. The unprimed names are the earlier
  statements for partial orders, which do not use Proposition 2.2.4.1. In both halves the
  implication from the Definition 1.2.12.1 notion to the ordinary one goes through the homotopy
  category of the nerve. For the converse, a terminal (initial) object is strongly final
  (strongly initial) in the nerve, which is a quasicategory.
* `SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences`: every map in the shared
  `SSet.categoricalEquivalences` is a categorical equivalence in the sense of HTT Definition
  1.1.5.14. This is one direction of HTT Proposition 2.2.5.8. The other direction is open.
* `SimplicialMap.IsCategoricalEquivalence.of_rlp_monomorphisms`: step (3) of the proof of HTT
  Theorem 2.2.5.1, for maps with the right lifting property against all monomorphisms. The
  theorem itself is not proved here.

The conditional forms stay in place, with their hypotheses on Proposition 2.2.4.1 or on `f′`.
-/

public section

open CategoryTheory Limits Opposite SSet LeanFormalizations
open LeanFormalizations.Quasicategories (IsFinal toKanHomotopyCategory)
open LeanFormalizations.Quasicategories.RightMappingComparison (realizedHom)
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- **HTT Proposition 2.2.4.1 for every quasicategory.** For every quasicategory `S` and all
vertices `a` and `b`, the printed map `rightMappingComparison a b` is a weak homotopy
equivalence. This is the form of the proposition assumed by the conditional consequences, which
quantify over all quasicategories of one universe. -/
theorem forall_simplicialGeometricWeakEquivalences_rightMappingComparison :
    ∀ (S : SSet.{u}) [S.Quasicategory] (a b : S _⦋0⦌),
      simplicialGeometricWeakEquivalences (rightMappingComparison a b) :=
  necklaceStrictFibersContractible.forall_simplicialGeometricWeakEquivalences_rightMappingComparison

/-- **The first factor `f′` of HTT Proposition 2.2.4.1 is a weak homotopy equivalence.** For a
quasicategory `S` with vertices `s` and `t`, the shared comparison
`Straightening.fiberToStraightening` for the shared slice projection `S_{/t} → S` at `s` is a weak
homotopy equivalence. The printed map `f` of Proposition 2.2.4.1 is the Q-realization of
`rightMappingSpaceIso s t` followed by `f″ ∘ f′`, and the second factor `f″` is a weak homotopy
equivalence, so this follows from Proposition 2.2.4.1
(`simplicialGeometricWeakEquivalences_rightMappingComparison_iff`). It is HTT
Proposition 2.2.3.15 for that right fibration only, and for the shared form of the map `φ`. That
form has not yet been compared with the Book's `coherentFirstFiberComparison`, so the 2.2.3.15
ledger row stays `planned`. -/
theorem simplicialGeometricWeakEquivalences_fiberToStraightening_sliceProjection {S : SSet.{u}}
    [S.Quasicategory] (s t : S _⦋0⦌) :
    simplicialGeometricWeakEquivalences (Quasicategories.Straightening.fiberToStraightening
      coherentRealization coherentRealizationObjectsIso
      (Quasicategories.Straightening.sliceProjection t) s) :=
  necklaceStrictFibersContractible.simplicialGeometricWeakEquivalences_fiberToStraightening s t

namespace SimplicialMap

/-- **HTT Corollary 1.2.12.5, the converse for a quasicategory.** A vertex of a quasicategory is
final in the sense of Definition 1.2.12.1 exactly when it is strongly final in the sense of
Definition 1.2.12.3. -/
theorem isHFinal_iff_isFinal {S : SSet.{u}} [S.Quasicategory] (y : S _⦋0⦌) :
    SimplicialMap.IsHFinal y ↔ IsFinal S y :=
  necklaceStrictFibersContractible.isHFinal_iff_isFinal y

/-- **HTT Corollary 1.2.12.5, the first assertion.** A strongly final vertex of an arbitrary
simplicial set is final in the sense of Definition 1.2.12.1. -/
theorem isHFinal_of_isFinal {C : SSet.{u}} {y : C _⦋0⦌} (hy : IsFinal C y) :
    SimplicialMap.IsHFinal y :=
  necklaceStrictFibersContractible.isHFinal_of_isFinal hy

/-- **A strongly initial vertex of a quasicategory is H-initial.** This is the dual of the *first*
assertion of HTT Corollary 1.2.12.5 (Remark 1.2.12.6), for quasicategories. The shared right
mapping spaces out of a strongly initial vertex have terminal maps that lift against all boundary
inclusions. By Proposition 2.2.2.7 and Proposition 2.2.4.1 the coherent Homs out of the vertex
are then weakly contractible. -/
theorem isHInitial_of_isInitial {S : SSet.{u}} [S.Quasicategory] {x : S _⦋0⦌}
    (hx : Quasicategories.IsInitial S x) : SimplicialMap.IsHInitial x := by
  refine isHInitial_of_weakEquivalence fun y ↦ ⟨stdSimplex.isTerminalObj₀.from _, ?_⟩
  rw [simplicialGeometricWeakEquivalences_realizedHom_toPoint_iff
    (simplicialGeometricWeakEquivalences_rightMappingComparison x y)]
  have hshared : simplicialGeometricWeakEquivalences
      (stdSimplex.isTerminalObj₀.from (Quasicategories.rightMappingSpace x y)) := by
    have := Quasicategories.rightMappingSpace_kanComplex x y
    rw [simplicialGeometricWeakEquivalences_toPoint_iff_trivialKanFibrations]
    exact Quasicategories.rightMappingSpace_terminal_rlp_of_isInitial x y hx
  have e : stdSimplex.isTerminalObj₀.from (rightMappingSpace x y) =
      (rightMappingSpaceIso x y).hom ≫ stdSimplex.isTerminalObj₀.from _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map] at hshared ⊢
  rw [e, Functor.map_comp]
  infer_instance

section Nerve

variable {C : Type u} [Category.{u} C]

/-- **HTT Example 1.2.12.7, final objects.** An object of a small category is final in its
nerve in the sense of Definition 1.2.12.1 exactly when it is terminal. For partial orders this
is `SimplicialMap.isHFinal_nerve_iff_nonempty_isTerminal`, proved without Proposition 2.2.4.1. -/
theorem isHFinal_nerve_iff_nonempty_isTerminal' (X : C) :
    SimplicialMap.IsHFinal (X := nerve C) (nerveEquiv.symm X) ↔ Nonempty (IsTerminal X) :=
  necklaceStrictFibersContractible.isHFinal_nerve_iff_nonempty_isTerminal X

/-- **HTT Example 1.2.12.7, initial objects.** An object of a small category is initial in its
nerve in the sense dual to Definition 1.2.12.1 exactly when it is initial. An initial object is
strongly initial in the nerve, hence H-initial by `isHInitial_of_isInitial`. For partial orders
this is `SimplicialMap.isHInitial_nerve_iff_nonempty_isInitial`, proved without
Proposition 2.2.4.1. -/
theorem isHInitial_nerve_iff_nonempty_isInitial' (X : C) :
    SimplicialMap.IsHInitial (X := nerve C) (nerveEquiv.symm X) ↔ Nonempty (IsInitial X) :=
  ⟨IsHInitial.nonempty_isInitial_nerve,
    fun h ↦ isHInitial_of_isInitial ((isInitial_nerve_iff_nonempty_isInitial X).2 h)⟩

end Nerve

namespace IsCategoricalEquivalence

/-- **One direction of HTT Proposition 2.2.5.8.** Every map in the shared
`SSet.categoricalEquivalences`, Joyal's weak categorical equivalences tested on quasicategories
of the same universe, is a categorical equivalence in the sense of HTT Definition 1.1.5.14. -/
theorem of_categoricalEquivalences {X Y : SSet.{u}} (f : X ⟶ Y)
    (hf : categoricalEquivalences f) : IsCategoricalEquivalence f :=
  necklaceStrictFibersContractible.isCategoricalEquivalence_of_categoricalEquivalences f hf

/-- **Step (3) of the proof of HTT Theorem 2.2.5.1.** A map with the right lifting property
against all monomorphisms is a categorical equivalence in the sense of HTT Definition
1.1.5.14. -/
theorem of_rlp_monomorphisms {X Y : SSet.{u}} {p : X ⟶ Y}
    (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p) : IsCategoricalEquivalence p :=
  necklaceStrictFibersContractible.isCategoricalEquivalence_of_rlp_monomorphisms hp

end IsCategoricalEquivalence

end SimplicialMap

end HigherToposTheory
