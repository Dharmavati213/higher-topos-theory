/-
The proof of `hasSimplicialHomotopyInverse_terminal_from_pullback_of_trivialKanFibrations`
follows the private `weak_fiber_of_trivial` in
LeanFormalizations/Quasicategories/QuillenTheoremA.lean
at 8ee304188d38b22d3972836a7a7f75c9c4a04c41.
Copyright (c) 2026 The lean-formalizations contributors.
Used under Apache-2.0, see LICENSES/lean-formalizations-Apache-2.0.txt.
-/
module

public import HigherToposTheory.Chapter2.CartesianEdges
public import HigherToposTheory.Chapter2.RelativeOvercategoryRightFibration
public import HigherToposTheory.Chapter2.RightFibrationPointwiseEquivalences
import LeanFormalizations.Quasicategories.KanHomotopyInverse
import LeanFormalizations.Quasicategories.OneSidedFibrationKanFibers
import LeanFormalizations.Quasicategories.TrivialVertexFiberCriterion

/-!
# Contractible fibers and Cartesian edges

[HTT Lemma 2.1.3.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=84)
(April 9, 2017, printed p. 66, PDF p. 84) says that a left fibration whose
fibers over all vertices are contractible is a trivial Kan fibration. The
strict fiber `pullback p t` of a left or right fibration over a vertex `t` is a
Kan complex. HTT calls such a Kan complex contractible if it is homotopy
equivalent to a point. We express this by a simplicial homotopy inverse of its
map to the terminal simplicial set. For a Kan complex this holds exactly when
that map is a trivial Kan fibration. The proof then reuses the shared
criterion by trivial vertex fibers. We also prove the dual statement for right
fibrations.

[HTT Proposition 2.4.4.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=149)
(printed pp. 131–132, PDF pp. 149–150) characterizes `p`-Cartesian edges
`f : Y → Z` of an inner fibration `p : C → D` of quasicategories by the maps
`φ_X : C_{/f} ×_C {X} → (C_{/Z} ×_{D_{/p(Z)}} D_{/p(f)}) ×_C {X}` of strict
fibers over the vertices `X` of `C`. Here
`φ : C_{/f} → C_{/Z} ×_{D_{/p(Z)}} D_{/p(f)}` is the comparison of
Definition 2.4.1.1, and both sides project to `C` through their overcategory
factor. As in the source proof, `φ` is a right fibration over `C`
(Proposition 2.1.2.1). Each `φ_X` is a right fibration between Kan complexes,
hence a Kan fibration. A vertex fiber of `φ` is a vertex fiber of some `φ_X`.

HTT states condition (2) as a homotopy Cartesian square of mapping spaces.
The proof makes it precise as a square of strict fibers
`C_{/f} ×_C {X} → C_{/Z} ×_C {X}` over `D_{/p(f)} ×_D {p(X)} → D_{/p(Z)} ×_D {p(X)}`.
Its right vertical map is a Kan fibration (Lemma 2.4.4.1), so the square is
homotopy Cartesian exactly when `φ_X` is a homotopy equivalence. Here we state (2)
in this last form. The square form is proved in
`HigherToposTheory.Chapter2.HomotopyCartesianSquares`.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Contractible vertex fibers -/

/-- Trivial Kan fibrations are the maps with the right lifting property against all
monomorphisms (`SSet.rlp_monomorphisms`). -/
theorem trivialKanFibrations_eq_rlp_monomorphisms :
    trivialKanFibrations.{u} = (monomorphisms SSet.{u}).rlp :=
  SSet.rlp_monomorphisms.symm

/-- A Kan complex is contractible, i.e. homotopy equivalent to a point, exactly
when its map to the terminal simplicial set is a trivial Kan fibration. -/
theorem trivialKanFibrations_terminal_from_iff_hasSimplicialHomotopyInverse
    (K : SSet.{u}) [K.KanComplex] :
    trivialKanFibrations (terminal.from K) ↔ HasSimplicialHomotopyInverse (terminal.from K) := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  refine ⟨hasSimplicialHomotopyInverse_of_rlp_monomorphisms _, fun h ↦ ?_⟩
  have : Fibration (terminal.from K) :=
    (isFibrant_iff_of_isTerminal _ terminalIsTerminal).1 inferInstance
  obtain ⟨t, ⟨H⟩, ⟨H'⟩⟩ := h
  exact rlp_monomorphisms_of_fibration_of_homotopyInverse _ t H H'

/-- The strict fiber of a trivial Kan fibration over any vertex is contractible.
This converse of HTT Lemma 2.1.3.4 holds for every map. -/
theorem hasSimplicialHomotopyInverse_terminal_from_pullback_of_trivialKanFibrations
    {S T : SSet.{u}} {p : S ⟶ T} (hp : trivialKanFibrations p) (t : (Δ[0] : SSet.{u}) ⟶ T) :
    HasSimplicialHomotopyInverse (terminal.from (pullback p t)) := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hp
  apply hasSimplicialHomotopyInverse_of_rlp_monomorphisms
  have hPointIso : IsIso (terminal.from (Δ[0] : SSet.{u})) :=
    isIso_of_isTerminal SSet.stdSimplex.isTerminalObj₀ terminalIsTerminal _
  rw [show terminal.from (pullback p t) = pullback.snd p t ≫ terminal.from _ from
    terminalIsTerminal.hom_ext _ _]
  exact (monomorphisms SSet.{u}).rlp.comp_mem _ _
    ((monomorphisms SSet.{u}).rlp.of_isPullback (IsPullback.of_hasPullback p t) hp)
    (MorphismProperty.of_isIso _ _)

/-- HTT Lemma 2.1.3.4. A left fibration whose strict fibers over all vertices
are contractible Kan complexes is a trivial Kan fibration. -/
theorem trivialKanFibrations_of_isLeftFibration_of_contractibleFibers {S T : SSet.{u}}
    (p : S ⟶ T) (hp : IsLeftFibration p)
    (h : ∀ t : (Δ[0] : SSet.{u}) ⟶ T, HasSimplicialHomotopyInverse (terminal.from (pullback p t))) :
    trivialKanFibrations p := by
  have hp' := (isLeftFibration_iff_leftFibrations p).1 hp
  have hΔ : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  refine rlp_monomorphisms_of_leftFibrations_of_trivial_vertexFibers p hp' fun t ↦ ?_
  have : (pullback p t).KanComplex := kanComplex_pullback_of_leftFibrations p hp' t
  rw [← trivialKanFibrations_eq_rlp_monomorphisms]
  exact (trivialKanFibrations_terminal_from_iff_hasSimplicialHomotopyInverse _).2 (h t)

/-- The dual of HTT Lemma 2.1.3.4. A right fibration whose strict fibers over all
vertices are contractible Kan complexes is a trivial Kan fibration. -/
theorem trivialKanFibrations_of_isRightFibration_of_contractibleFibers {S T : SSet.{u}}
    (p : S ⟶ T) (hp : IsRightFibration p)
    (h : ∀ t : (Δ[0] : SSet.{u}) ⟶ T, HasSimplicialHomotopyInverse (terminal.from (pullback p t))) :
    trivialKanFibrations p := by
  have hp' := (isRightFibration_iff_rightFibrations p).1 hp
  have hΔ : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  refine rlp_monomorphisms_of_rightFibrations_of_trivial_vertexFibers p hp' fun t ↦ ?_
  have : (pullback p t).KanComplex := kanComplex_pullback_of_rightFibrations p hp' t
  rw [← trivialKanFibrations_eq_rlp_monomorphisms]
  exact (trivialKanFibrations_terminal_from_iff_hasSimplicialHomotopyInverse _).2 (h t)

/-! ### Fibers of the relative overcategory comparison -/

/-- The projection of the target `X_{/k ≫ p} ×_{S_{/k ≫ p ≫ q}} S_{/p ≫ q}` of
the relative overcategory comparison to `X`. It forgets the second factor and
then retains the free left factor of a join extension into `X`. -/
@[expose]
def relativeSimplicialOvercategoryProjection {A B X S : SSet.{u}}
    (k : A ⟶ B) (p : B ⟶ X) (q : X ⟶ S) : relativeSimplicialOvercategory k p q ⟶ X :=
  pullback.fst _ _ ≫ simplicialOvercategoryProjection (k ≫ p)

/-- The relative overcategory comparison is a map over `X`. -/
@[reassoc (attr := simp)]
theorem simplicialOvercategoryRelativeComparison_projection {A B X S : SSet.{u}}
    (k : A ⟶ B) (p : B ⟶ X) (q : X ⟶ S) :
    simplicialOvercategoryRelativeComparison k p q ≫
        relativeSimplicialOvercategoryProjection k p q =
      simplicialOvercategoryProjection p := by
  rw [relativeSimplicialOvercategoryProjection, simplicialOvercategoryRelativeComparison_fst_assoc,
    simplicialOvercategoryRestrict_projection]

/-- If `X` and `S` are quasicategories and the diagram restriction is monic, the
target of the relative overcategory comparison projects to `X` by a right
fibration. It is a base change of the restriction `S_{/p ≫ q} → S_{/k ≫ p ≫ q}`
followed by the overcategory projection of `X_{/k ≫ p}`. -/
theorem isRightFibration_relativeSimplicialOvercategoryProjection {A B X S : SSet.{u}}
    [X.Quasicategory] [S.Quasicategory] (k : A ⟶ B) [Mono k] (p : B ⟶ X) (q : X ⟶ S) :
    IsRightFibration (relativeSimplicialOvercategoryProjection k p q) := by
  rw [isRightFibration_iff_rightFibrations, relativeSimplicialOvercategoryProjection]
  refine rightFibrations.comp_mem _ _ (rightFibrations.pullback_fst _ _ ?_)
    ((isRightFibration_iff_rightFibrations _).1
      (isRightFibration_simplicialOvercategoryProjection (k ≫ p)))
  exact (isRightFibration_iff_rightFibrations _).1
    (isRightFibration_simplicialOvercategoryRestrict k rfl)

/-- The strict fiber `(X_{/k ≫ p} ×_{S_{/k ≫ p ≫ q}} S_{/p ≫ q}) ×_X {x}` of the
target of the relative overcategory comparison over a vertex `x` of `X`. -/
abbrev relativeSimplicialOvercategoryFiber {A B X S : SSet.{u}}
    (k : A ⟶ B) (p : B ⟶ X) (q : X ⟶ S) (x : (Δ[0] : SSet.{u}) ⟶ X) : SSet.{u} :=
  pullback (relativeSimplicialOvercategoryProjection k p q) x

/-- The relative overcategory comparison on strict fibers over a vertex `x` of `X`:
`X_{/p} ×_X {x} → (X_{/k ≫ p} ×_{S_{/k ≫ p ≫ q}} S_{/p ≫ q}) ×_X {x}`. -/
@[expose]
def simplicialOvercategoryFiberRelativeComparison {A B X S : SSet.{u}}
    (k : A ⟶ B) (p : B ⟶ X) (q : X ⟶ S) (x : (Δ[0] : SSet.{u}) ⟶ X) :
    simplicialOvercategoryFiber p x ⟶ relativeSimplicialOvercategoryFiber k p q x :=
  vertexFiberMap (simplicialOvercategoryProjection p)
    (relativeSimplicialOvercategoryProjection k p q)
    (simplicialOvercategoryRelativeComparison k p q)
    (simplicialOvercategoryRelativeComparison_projection k p q) x

/-- On the overcategory legs, the map of fibers acts by the relative comparison. -/
@[reassoc (attr := simp)]
theorem simplicialOvercategoryFiberRelativeComparison_fst {A B X S : SSet.{u}}
    (k : A ⟶ B) (p : B ⟶ X) (q : X ⟶ S) (x : (Δ[0] : SSet.{u}) ⟶ X) :
    simplicialOvercategoryFiberRelativeComparison k p q x ≫
        pullback.fst (relativeSimplicialOvercategoryProjection k p q) x =
      pullback.fst (simplicialOvercategoryProjection p) x ≫
        simplicialOvercategoryRelativeComparison k p q :=
  pullback.lift_fst _ _ _

/-- The map of fibers preserves the point leg. -/
@[reassoc (attr := simp)]
theorem simplicialOvercategoryFiberRelativeComparison_snd {A B X S : SSet.{u}}
    (k : A ⟶ B) (p : B ⟶ X) (q : X ⟶ S) (x : (Δ[0] : SSet.{u}) ⟶ X) :
    simplicialOvercategoryFiberRelativeComparison k p q x ≫
        pullback.snd (relativeSimplicialOvercategoryProjection k p q) x =
      pullback.snd (simplicialOvercategoryProjection p) x :=
  pullback.lift_snd _ _ _

/-- The map of fibers over `x` is the base change of the relative comparison along
the inclusion of the fiber of its target. -/
theorem isPullback_simplicialOvercategoryFiberRelativeComparison {A B X S : SSet.{u}}
    (k : A ⟶ B) (p : B ⟶ X) (q : X ⟶ S) (x : (Δ[0] : SSet.{u}) ⟶ X) :
    IsPullback (pullback.fst (simplicialOvercategoryProjection p) x)
      (simplicialOvercategoryFiberRelativeComparison k p q x)
      (simplicialOvercategoryRelativeComparison k p q)
      (pullback.fst (relativeSimplicialOvercategoryProjection k p q) x) :=
  isPullback_vertexFiberMap _ _ _ _ x

/-- If the relative overcategory comparison is a trivial Kan fibration, then so
is its map of strict fibers over every vertex. -/
theorem trivialKanFibrations_simplicialOvercategoryFiberRelativeComparison
    {A B X S : SSet.{u}} (k : A ⟶ B) (p : B ⟶ X) (q : X ⟶ S)
    (h : trivialKanFibrations (simplicialOvercategoryRelativeComparison k p q))
    (x : (Δ[0] : SSet.{u}) ⟶ X) :
    trivialKanFibrations (simplicialOvercategoryFiberRelativeComparison k p q x) :=
  trivialKanFibrations.of_isPullback
    (isPullback_simplicialOvercategoryFiberRelativeComparison k p q x) h

/-- The relative overcategory comparison over an inner fibration into a
quasicategory is a trivial Kan fibration exactly when its maps of strict fibers
over all vertices are homotopy equivalences. This is the argument of HTT
Proposition 2.4.4.3 for an arbitrary monic diagram restriction. -/
theorem trivialKanFibrations_simplicialOvercategoryRelativeComparison_iff
    {A B X S : SSet.{u}} [S.Quasicategory] (k : A ⟶ B) [Mono k] (p : B ⟶ X) (q : X ⟶ S)
    [SSet.InnerFibration q] :
    trivialKanFibrations (simplicialOvercategoryRelativeComparison k p q) ↔
      ∀ x : (Δ[0] : SSet.{u}) ⟶ X,
        HasSimplicialHomotopyInverse (simplicialOvercategoryFiberRelativeComparison k p q x) := by
  refine ⟨fun h x ↦ ?_, fun h ↦ ?_⟩
  · have hx := trivialKanFibrations_simplicialOvercategoryFiberRelativeComparison k p q h x
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at hx
    exact hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ hx
  · have : X.Quasicategory := SSet.quasicategory_of_innerFibration q
    have hφ := (isRightFibration_iff_rightFibrations _).1
      (isRightFibration_simplicialOvercategoryRelativeComparison k p q)
    have hT := (isRightFibration_iff_rightFibrations _).1
      (isRightFibration_relativeSimplicialOvercategoryProjection k p q)
    have hΔ : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
    rw [trivialKanFibrations_eq_rlp_monomorphisms]
    refine rlp_monomorphisms_of_rightFibrations_of_rlp_vertexFiberMap _ _ _
      (simplicialOvercategoryRelativeComparison_projection k p q) hφ fun x ↦ ?_
    have : (relativeSimplicialOvercategoryFiber k p q x).KanComplex :=
      kanComplex_pullback_of_rightFibrations _ hT x
    exact rlp_monomorphisms_of_rightFibrations_of_hasSimplicialHomotopyInverse _
      (rightFibrations.of_isPullback
        (isPullback_simplicialOvercategoryFiberRelativeComparison k p q x) hφ) (h x)

/-! ### Cartesian edges -/

/-- HTT's map `φ_X : C_{/f} ×_C {X} → (C_{/Z} ×_{D_{/p(Z)}} D_{/p(f)}) ×_C {X}`
for an edge `f : Y → Z` of `C`, a map `p : C ⟶ D` and a vertex `x` of `C`.
It is the comparison `φ` of Definition 2.4.1.1 on strict fibers over `x`. The
source fiber is that of the overcategory projection `C_{/f} → C`, and the target
fiber is that of the projection of `C_{/Z} ×_{D_{/p(Z)}} D_{/p(f)}` to `C`
through `C_{/Z}`. The target vertex `Z` of `f` is its restriction along
`δ 0 : Δ[0] ⟶ Δ[1]`. -/
abbrev cartesianEdgeFiberComparison {C D : SSet.{u}} (p : C ⟶ D)
    (f : (Δ[1] : SSet.{u}) ⟶ C) (x : (Δ[0] : SSet.{u}) ⟶ C) :
    simplicialOvercategoryFiber f x ⟶
      relativeSimplicialOvercategoryFiber (SSet.stdSimplex.δ (0 : Fin 2)) f p x :=
  simplicialOvercategoryFiberRelativeComparison (SSet.stdSimplex.δ (0 : Fin 2)) f p x

/-- If `f` satisfies the Cartesian condition for any map `p`, then `φ_X` is a
trivial Kan fibration for every vertex `X`. This direction of HTT Proposition
2.4.4.3 needs no hypothesis on `p`. -/
theorem trivialKanFibrations_cartesianEdgeFiberComparison {C D : SSet.{u}} {p : C ⟶ D}
    {f : (Δ[1] : SSet.{u}) ⟶ C} (hf : IsCartesianEdge p f) (x : (Δ[0] : SSet.{u}) ⟶ C) :
    trivialKanFibrations (cartesianEdgeFiberComparison p f x) :=
  trivialKanFibrations_simplicialOvercategoryFiberRelativeComparison _ f p hf x

/-- HTT Proposition 2.4.4.3 in the reduced form reached in the source proof:
condition (1) is equivalent to `φ_X` being a homotopy equivalence for every `X`.
The printed condition (2) is not stated here, see below. Let `p : C ⟶ D` be an
inner fibration of quasicategories and `f : Y → Z` an edge of `C`. Then `f` is `p`-Cartesian if and
only if for every vertex `X` of `C` the map `φ_X : C_{/f} ×_C {X} →
(C_{/Z} ×_{D_{/p(Z)}} D_{/p(f)}) ×_C {X}` of strict fibers is a homotopy
equivalence, i.e. has a simplicial homotopy inverse. Both fibers are Kan complexes.

The source states condition (2) as a homotopy Cartesian square of mapping spaces
and makes it precise as the square of strict fibers
`C_{/f} ×_C {X} → C_{/Z} ×_C {X}` over `D_{/p(f)} ×_D {p(X)} → D_{/p(Z)} ×_D {p(X)}`.
Because the right vertical map is a Kan fibration (Lemma 2.4.4.1), the homotopy
pullback of its cospan is the strict pullback `(C_{/Z} ×_{D_{/p(Z)}} D_{/p(f)}) ×_C {X}`,
and (2) becomes the condition stated here. That reduction and the square form are proved in
`isPCartesianEdge_iff_isHomotopyCartesian_cartesianEdgeFiberSquare`. The
source of `p` is a quasicategory because `p` is an inner fibration into a
quasicategory, so we only assume that `D` is one. -/
theorem isPCartesianEdge_iff_hasSimplicialHomotopyInverse_cartesianEdgeFiberComparison
    {C D : SSet.{u}} [D.Quasicategory] (p : C ⟶ D) [SSet.InnerFibration p]
    (f : (Δ[1] : SSet.{u}) ⟶ C) :
    IsPCartesianEdge p f ↔
      ∀ x : (Δ[0] : SSet.{u}) ⟶ C,
        HasSimplicialHomotopyInverse (cartesianEdgeFiberComparison p f x) :=
  trivialKanFibrations_simplicialOvercategoryRelativeComparison_iff _ f p

end

end HigherToposTheory
