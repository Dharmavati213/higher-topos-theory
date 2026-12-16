module

public import HigherToposTheory.Chapter1.GeometricKanComparison
public import HigherToposTheory.Chapter2.OvercategoryRightFibration
public import HigherToposTheory.Chapter2.UndercategoryLeftFibration
public import HigherToposTheory.Chapter4.Cofinality
public import LeanFormalizations.Quasicategories.QuillenTheoremA
import HigherToposTheory.Chapter2.UndercategoryFiberPushouts
import LeanFormalizations.Quasicategories.KanAndOneSidedFibrations
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence

/-!
# Quillen's Theorem A for ∞-categories

HTT Theorem 4.1.3.1 (April 9, 2017, printed p. 236,
[PDF p. 254](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=254)) and
assertion (3) of Proposition 4.1.1.3 (printed p. 223, PDF p. 241).

A map of simplicial sets is a weak homotopy equivalence if its geometric
realization is a weak homotopy equivalence of topological spaces (HTT p. 19 and
Definition 1.1.3.4). A simplicial set is weakly contractible if its map to the
point is a weak homotopy equivalence.

For a vertex `d` of a simplicial set `D` the undercategory `D_{d/}` is the Book
undercategory of the diagram `Δ[0] ⟶ D` at `d` (HTT Remark 1.2.9.5). Its
`n`-simplices are the maps `Δ[0] ⋆ Δ[n] ⟶ D` sending the left join factor to `d`,
so `d` sits at the initial end of each join. The projection `D_{d/} ⟶ D` restricts
to the right factor `Δ[n]`. The comma object `C ×_D D_{d/}` is the pullback of
`f : C ⟶ D` along this projection.

The equivalence is the shared theorem
`LeanFormalizations.Quasicategories.isRightCofinal_iff_weaklyContractible`. That
theorem measures weak contractibility through Kan replacement. The Book
identifies Kan-invertible maps with geometric weak homotopy equivalences, and the
Book undercategory of a diagram is the shared simplicial set of join extensions,
with the same projection. Together these give the theorem in the form stated by HTT.

Assertion (3) of Proposition 4.1.1.3 follows from Corollary 4.1.1.12. A cofinal map
factors as a right anodyne map followed by a trivial Kan fibration. Right anodyne
maps are anodyne, so they realize to weak homotopy equivalences. Trivial Kan
fibrations have simplicial homotopy inverses, which realize to homotopy inverses.
-/

public section

open CategoryTheory Limits MorphismProperty
open LeanFormalizations.Quasicategories
  (HasSimplicialHomotopyInverse IsLeftCofinal toKanHomotopyCategory
   isRightCofinal_iff_weaklyContractible isLeftCofinal_iff_weaklyContractible
   rightAnodyneExtensions_le_anodyneExtensions hasSimplicialHomotopyInverse_of_rlp_monomorphisms)
open scoped Simplicial

universe u

namespace HigherToposTheory

open SSet

noncomputable section

/-- A simplicial set `X` is weakly contractible if the map `X ⟶ Δ[0]` is a weak
homotopy equivalence, that is, if its geometric realization is a weak homotopy
equivalence of topological spaces (HTT p. 19). -/
@[expose] def IsWeaklyContractible (X : SSet.{u}) : Prop :=
  simplicialGeometricWeakEquivalences (stdSimplex.isTerminalObj₀.from X)

/-- A map is a geometric weak homotopy equivalence exactly when Kan replacement
inverts it, so weak contractibility can be tested in the simplicial homotopy
category of Kan complexes. -/
theorem isWeaklyContractible_iff_isIso_toKanHomotopyCategory_map (X : SSet.{u}) :
    IsWeaklyContractible X ↔
      IsIso (toKanHomotopyCategory.map (stdSimplex.isTerminalObj₀.from X)) :=
  simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _

/-- Weak contractibility agrees with the shared notion, which uses Kan
replacement and the terminal object of the category of simplicial sets. -/
theorem isWeaklyContractible_iff_shared (X : SSet.{u}) :
    IsWeaklyContractible X ↔ LeanFormalizations.Quasicategories.IsWeaklyContractible X := by
  let e : (Δ[0] : SSet.{u}) ≅ ⊤_ SSet.{u} :=
    stdSimplex.isTerminalObj₀.uniqueUpToIso terminalIsTerminal
  have h : terminal.from X = stdSimplex.isTerminalObj₀.from X ≫ e.hom := terminal.hom_ext _ _
  rw [isWeaklyContractible_iff_isIso_toKanHomotopyCategory_map,
    LeanFormalizations.Quasicategories.IsWeaklyContractible, h, Functor.map_comp]
  exact ⟨fun _ ↦ inferInstance, fun _ ↦ IsIso.of_isIso_comp_right _ (toKanHomotopyCategory.map e.hom)⟩

/-- Weak contractibility is invariant under weak homotopy equivalences. -/
theorem isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences {X Y : SSet.{u}}
    {f : X ⟶ Y} (hf : simplicialGeometricWeakEquivalences f) :
    IsWeaklyContractible X ↔ IsWeaklyContractible Y := by
  have : IsIso (toKanHomotopyCategory.map f) :=
    isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences f hf
  rw [isWeaklyContractible_iff_isIso_toKanHomotopyCategory_map,
    isWeaklyContractible_iff_isIso_toKanHomotopyCategory_map,
    show stdSimplex.isTerminalObj₀.from X = f ≫ stdSimplex.isTerminalObj₀.from Y from
      stdSimplex.isTerminalObj₀.hom_ext _ _, Functor.map_comp]
  exact ⟨fun _ ↦ IsIso.of_isIso_comp_left (toKanHomotopyCategory.map f) _, fun _ ↦ inferInstance⟩

/-- A map between weakly contractible simplicial sets is a weak homotopy equivalence. -/
theorem simplicialGeometricWeakEquivalences_of_isWeaklyContractible {X Y : SSet.{u}}
    (f : X ⟶ Y) (hX : IsWeaklyContractible X) (hY : IsWeaklyContractible Y) :
    simplicialGeometricWeakEquivalences f := by
  rw [isWeaklyContractible_iff_isIso_toKanHomotopyCategory_map] at hX hY
  rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map]
  rw [show stdSimplex.isTerminalObj₀.from X = f ≫ stdSimplex.isTerminalObj₀.from Y from
    stdSimplex.isTerminalObj₀.hom_ext _ _, Functor.map_comp] at hX
  exact IsIso.of_isIso_comp_right _ (toKanHomotopyCategory.map (stdSimplex.isTerminalObj₀.from Y))

/-- Weak contractibility is invariant under isomorphisms. -/
theorem isWeaklyContractible_iff_of_iso {X Y : SSet.{u}} (e : X ≅ Y) :
    IsWeaklyContractible X ↔ IsWeaklyContractible Y :=
  isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
    (simplicialGeometricWeakEquivalences_of_isIso_toKanHomotopyCategory_map e.hom inferInstance)

/-- Pulling back along isomorphic maps over the base gives weakly contractible
objects at the same time. -/
private theorem isWeaklyContractible_pullback_iff_of_iso {C D A B : SSet.{u}} (f : C ⟶ D)
    {g : A ⟶ D} {h : B ⟶ D} (e : A ≅ B) (w : e.hom ≫ h = g) :
    IsWeaklyContractible (pullback f g) ↔ IsWeaklyContractible (pullback f h) :=
  isWeaklyContractible_iff_of_iso
    (asIso (pullback.map f g f h (𝟙 C) e.hom (𝟙 D) (by simp) (by simp [w])))

/-- HTT Theorem 4.1.3.1 (Joyal, Quillen's Theorem A). Let `f : C ⟶ D` be a map of
simplicial sets, where `D` is an ∞-category. Then `f` is cofinal if and only if for
every object `d` of `D` the simplicial set `C ×_D D_{d/}` is weakly contractible.

Here `D_{d/}` is the undercategory of the vertex `d`. Its simplices are maps from
joins `Δ[0] ⋆ Δ[n]` with `d` on the initial factor, and the comma object is the
pullback of `f` along the projection `D_{d/} ⟶ D`. -/
theorem isCofinal_iff_isWeaklyContractible_pullback {C D : SSet.{u}} [D.Quasicategory]
    (f : C ⟶ D) :
    IsCofinal f ↔ ∀ d : D _⦋0⦌, IsWeaklyContractible
      (pullback f (simplicialUndercategoryProjection (SSet.const d : Δ[0] ⟶ D))) := by
  rw [isCofinal_iff_isRightCofinal, isRightCofinal_iff_weaklyContractible]
  refine forall_congr' fun d ↦ ?_
  rw [← isWeaklyContractible_iff_shared]
  exact (isWeaklyContractible_pullback_iff_of_iso f (simplicialUndercategoryIsoShared _)
    (simplicialUndercategoryIsoShared_projection _)).symm

/-- The dual of HTT Theorem 4.1.3.1, for the shared left cofinality test. A map
`f : C ⟶ D` into an ∞-category is left cofinal if and only if for every object
`d` of `D` the simplicial set `C ×_D D_{/d}` is weakly contractible.

Left cofinality asks that restriction of sections along `f` is a homotopy
equivalence for every left fibration over `D`. The overcategory `D_{/d}` has
`d` on the terminal factor of each join `Δ[n] ⋆ Δ[0]`. -/
theorem isLeftCofinal_iff_isWeaklyContractible_pullback {C D : SSet.{u}} [D.Quasicategory]
    (f : C ⟶ D) :
    IsLeftCofinal f ↔ ∀ d : D _⦋0⦌, IsWeaklyContractible
      (pullback f (simplicialOvercategoryProjection (SSet.const d : Δ[0] ⟶ D))) := by
  rw [isLeftCofinal_iff_weaklyContractible]
  refine forall_congr' fun d ↦ ?_
  rw [← isWeaklyContractible_iff_shared]
  exact (isWeaklyContractible_pullback_iff_of_iso f (simplicialOvercategoryIsoShared _)
    (simplicialOvercategoryIsoShared_projection _)).symm

/-- Trivial Kan fibrations are weak homotopy equivalences. -/
theorem simplicialGeometricWeakEquivalences_of_trivialKanFibrations {X Y : SSet.{u}}
    {p : X ⟶ Y} (hp : trivialKanFibrations p) : simplicialGeometricWeakEquivalences p :=
  simplicialGeometricWeakEquivalences_of_homotopyInverse
    (hasSimplicialHomotopyInverse_of_rlp_monomorphisms p (by rwa [SSet.rlp_monomorphisms]))

/-- Right anodyne maps are weak homotopy equivalences. -/
theorem simplicialGeometricWeakEquivalences_of_isRightAnodyne {A B : SSet.{u}}
    {i : A ⟶ B} (hi : IsRightAnodyne i) : simplicialGeometricWeakEquivalences i :=
  simplicialGeometricWeakEquivalences_of_anodyneExtensions
    (rightAnodyneExtensions_le_anodyneExtensions _
      ((isRightAnodyne_iff_rightAnodyneExtensions i).1 hi))

/-- HTT Proposition 4.1.1.3(3). A cofinal map of simplicial sets is a weak homotopy
equivalence: its geometric realization is a weak homotopy equivalence of
topological spaces. -/
theorem simplicialGeometricWeakEquivalences_of_isCofinal {S T : SSet.{u}} {f : S ⟶ T}
    (hf : IsCofinal f) : simplicialGeometricWeakEquivalences f := by
  obtain ⟨Y, i, g, hi, hg, rfl⟩ :=
    (isCofinal_iff_exists_isRightAnodyne_trivialKanFibrations f).1 hf
  change IsWeakHomotopyEquivalence (toTop.map (i ≫ g)).hom
  rw [toTop.map_comp, TopCat.hom_comp]
  exact (simplicialGeometricWeakEquivalences_of_trivialKanFibrations hg).comp
    (simplicialGeometricWeakEquivalences_of_isRightAnodyne hi)

/-- The simplicial form of HTT Corollary 4.1.3.3. Let `F : C ⥤ D` be a functor between
ordinary categories. If for every object `d` of `D` the simplicial fiber product
`N(C) ×_{N(D)} N(D)_{d/}` is weakly contractible, then `N(F)` is a weak homotopy
equivalence.

HTT states the hypothesis for the nerve of the fiber product category
`C ×_D D_{d/}`. That nerve is identified with the simplicial fiber product by
`nerveStructuredArrowIso` in `HigherToposTheory.Chapter4.OrdinaryQuillenTheoremA`,
which also states the corollary in its printed form. -/
theorem simplicialGeometricWeakEquivalences_nerveMap_of_isWeaklyContractible
    {C D : Type u} [Category.{u} C] [Category.{u} D] (F : C ⥤ D)
    (h : ∀ d : (nerve D) _⦋0⦌, IsWeaklyContractible
      (pullback (nerveMap F) (simplicialUndercategoryProjection (SSet.const d : Δ[0] ⟶ nerve D)))) :
    simplicialGeometricWeakEquivalences (nerveMap F) :=
  simplicialGeometricWeakEquivalences_of_isCofinal
    ((isCofinal_iff_isWeaklyContractible_pullback (nerveMap F)).2 h)

end

end HigherToposTheory
