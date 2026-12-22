module

public import HigherToposTheory.Chapter6.HypercompletionWhitehead
public import HigherToposTheory.Chapter7.InfinityConnectiveSheaves

import HigherToposTheory.Chapter2.HFinalInvariance
import HigherToposTheory.Chapter7.FibreLocalFillers
import HigherToposTheory.Chapter7.LocalCoveringDimension
import HigherToposTheory.Chapter7.PullbackSquareFibres
import HigherToposTheory.Chapter7.SheafLimits
import HigherToposTheory.Chapter7.SheafSectionsMapClasses
import HigherToposTheory.Chapter7.StrictSheafPresentations
import all HigherToposTheory.Chapter6.SliceConnectivity
import all HigherToposTheory.Chapter7.EffectiveEpimorphismLocalSections
import all HigherToposTheory.Chapter7.LocalFillersHomotopyGroups
import all HigherToposTheory.Chapter7.StrictSheafGlobalSections

/-!
# Sheaves on spaces of finite covering dimension are hypercomplete

Let `X` be a topological space such that every open subset of `X` is paracompact and normal and has
finite covering dimension. For example, `X` can be a metrizable space of finite covering dimension.
We show that every `∞`-connective morphism of sheaves of spaces on `X` is an equivalence. In other
words, the `∞`-topos `Shv(X)` is hypercomplete
([HTT §6.5.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=687)).

## Relation to the book

[HTT Corollary 7.2.1.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=740), due to Jardine,
says that an `∞`-topos which is locally of homotopy dimension `≤ n` for some integer `n` is
hypercomplete. If the dimensions of the open subsets have a common bound, the result here is the
case of `Shv(X)`. The general statement is not proved here. The book deduces it from the convergence
of Postnikov towers. The proof below does not use them.

A condition on the dimension is needed. In
[HTT Counterexample 6.5.4.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=704) Lurie
describes a sheaf with values in `k`-modules on the Hilbert cube, given by Borel–Moore homology,
which is not hypercomplete.

## Proof

Let `f : F ⟶ G` be `∞`-connective, `U` an open subset and `s` a section of `G` over `U`. The fibre
`E` of `f` over `s` is a sheaf with local fillers for all maps `∂Δ[k] ⟶ E(V)` with `V ⊆ U`
(`IsNConnective.exists_sheafFibre`). It is given by a strict simplicial sheaf with the same
property, so `E(U)` is contractible (`rlp_monomorphisms_terminalFrom_of_hasLocalBoundaryFillers`).
This is the step which uses the covering dimension of `U`. So all homotopy fibres of `F(U) ⟶ G(U)`
are contractible, and `F(U) ⟶ G(U)` is an equivalence (`isIso_homMk_of_contractible_fibres`).

## Main results

- `IsNConnective.isIso_homMk_sheavesOfSpace`: `∞`-connective morphisms are equivalences.
- `isEquivalenceEdge_of_forall_isNConnective`: the same for morphisms which are `n`-connective for
  all natural numbers `n`.
- `hypercompletion_sheavesOfSpace_eq_top`: `Shv(X)` is hypercomplete.
- `HasCoveringDimLE.hypercompletion_sheavesOfSpace_eq_top` and
  `HasCoveringDimLE.hypercompletion_sheavesOfSpace_eq_top_of_metrizableSpace`: the case where only
  the covering dimension of `X` itself is bounded, for Hausdorff spaces with paracompact open
  subsets and for metrizable spaces.
- `isNConnective_top_iff`: a morphism is `∞`-connective if it is `n`-connective for every natural
  number `n`.
- `isFinal_sheafValue_of_local_boundary_fillers`: a criterion for contractible sections.
-/

public section

open CategoryTheory Limits Opposite SSet TopologicalSpace
open LeanFormalizations.Quasicategories (IsFinal)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory

variable {X : Type u} [TopologicalSpace X]

/-! ### Contractible sections -/

/-- Local fillers for the sections of the sheaf given by a presheaf `G` of Kan complexes are local
fillers for `G`. -/
private theorem hasLocalBoundaryFillers_of_sheafSections {G : (Opens X)ᵒᵖ ⥤ SSet.{u}}
    {hG : ∀ V, (G.obj V).KanComplex} {hs : IsSheaf (strictPresheafDiagramOfSpace G hG)}
    {U : Opens (ULift.{u + 1} X)}
    (h : ∀ (k : ℕ), ∀ V ≤ U, ∀ (g : (∂Δ[k] : SSet.{u}) ⟶ sheafSections (sheafOfDiagram _ hs) V),
      ∀ x ∈ V, ∃ (W : Opens (ULift.{u + 1} X)) (hWV : W ≤ V), x ∈ W ∧
        ∃ φ : (Δ[k] : SSet.{u}) ⟶ sheafSections (sheafOfDiagram _ hs) W,
          (SSet.boundary k).ι ≫ φ = g ≫ sheafSectionsRestriction _ hWV) :
    HasLocalBoundaryFillers G ((Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr U) := by
  let φ := (Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr
  intro V hVU k g x hx
  obtain ⟨V, rfl⟩ := φ.surjective V
  obtain ⟨g', hg'⟩ := exists_extension_of_edge (SSet.boundary k).ι
    (x := sheafValue (sheafOfDiagram _ hs) V) (A := (strictKanDiagram G hG).obj (op (φ V)))
    (by rw [sheafValue, sheafDiagram_sheafOfDiagram]; exact strictPresheafDiagram_vertex _ G hG V)
    g
  obtain ⟨W, hWV, hxW, e⟩ := h k V (φ.le_iff_le.1 hVU) g' (ULift.up x) hx
  exact ⟨φ W, φ.monotone hWV, hxW, hg'
    (by rw [sheafValue, sheafDiagram_sheafOfDiagram]; exact strictPresheafDiagram_vertex _ G hG W)
    _ _ (sheafRestriction_strict_edge hWV) e⟩

/-- **Contractible sections from local fillers.** Let `E` be a sheaf of spaces on `X` and `U` an
open subset of `X` which is paracompact and normal and has finite covering dimension. Suppose that
maps from boundaries of simplices to the sections of `E` over open subsets `V` of `U` extend to the
simplex near every point of `V`, in all degrees. Then `E(U)` is contractible. -/
theorem isFinal_sheafValue_of_local_boundary_fillers
    (E : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (U : Opens (ULift.{u + 1} X))
    [NormalSpace ((Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr U)]
    [ParacompactSpace ((Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr U)] {n : ℕ}
    (hU : HasCoveringDimLE ((Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr U) n)
    (h : ∀ (k : ℕ), ∀ V ≤ U, ∀ (g : (∂Δ[k] : SSet.{u}) ⟶ sheafSections E V), ∀ x ∈ V,
      ∃ (W : Opens (ULift.{u + 1} X)) (hWV : W ≤ V), x ∈ W ∧
        ∃ φ : (Δ[k] : SSet.{u}) ⟶ sheafSections E W,
          (SSet.boundary k).ι ≫ φ = g ≫ sheafSectionsRestriction E hWV) :
    IsFinal spaces.{u} (sheafValue E U) := by
  obtain ⟨G, hG, hs, e, e', he', he⟩ := exists_strictSheaf_edges E
  have hloc := hasLocalBoundaryFillers_of_sheafSections (hs := hs) (U := U) fun k V hVU g x hx ↦
    exists_local_boundary_filler_of_homMk_comp_eq_id he (h k V hVU) g hx
  have hfin : IsFinal spaces.{u} (sheafValue (sheafOfDiagram _ hs) U) := by
    rw [sheafValue, sheafDiagram_sheafOfDiagram, strictPresheafDiagram_vertex]
    exact isFinal_ofKan_of_rlp_monomorphisms _
      (rlp_monomorphisms_terminalFrom_of_hasLocalBoundaryFillers hG
        ((isSimplicialPresheafSheaf_iff_isSheaf _ G hG).2 hs) hloc hU)
  have : IsIso (homMk e) := ⟨_, he', he⟩
  have := isIso_homMk_iff_forall_isIso_sheafValueMap.1 this U
  rwa [← SimplicialMap.isHFinal_iff_isFinal, SimplicialMap.isHFinal_iff_of_homotopyCategoryIso
    (asIso (homMk (sheafValueMap e U))), SimplicialMap.isHFinal_iff_isFinal]

/-! ### Hypercompleteness -/

/-- A morphism which is `n`-connective for every natural number `n` is `∞`-connective. -/
theorem isNConnective_top_iff {C : SSet.{u}} {x y : C _⦋0⦌} {f : Edge x y} :
    IsNConnective ⊤ f ↔ ∀ n : ℕ, IsNConnective ((n : WithTop ℕ) : WithBot (WithTop ℕ)) f :=
  ⟨fun h n ↦ h.of_top n, fun h ↦ ⟨(h 0).1, fun k _ ↦ (h (k + 1)).2 k
    (WithTop.coe_lt_coe.2 k.lt_succ_self)⟩⟩

/-- **Whitehead's theorem for sheaves on finite-dimensional spaces.** Let `X` be a space such that
every open subset of `X` is paracompact and normal and has finite covering dimension. Then every
`∞`-connective morphism of sheaves of spaces on `X` is an equivalence. The dimensions of the open
subsets need not have a common bound. -/
theorem IsNConnective.isIso_homMk_sheavesOfSpace [∀ U : Opens X, NormalSpace U]
    [∀ U : Opens X, ParacompactSpace U] (hX : ∀ U : Opens X, ∃ n : ℕ, HasCoveringDimLE U n)
    {F G : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌} {f : Edge F G}
    (hf : IsNConnective ⊤ f) : IsIso (homMk f) := by
  refine isIso_homMk_iff_forall_isIso_sheafValueMap.2 fun U ↦
    isIso_homMk_of_contractible_fibres _ fun s ↦ ?_
  obtain ⟨E, hE, hsq⟩ := hf.exists_sheafFibre (U := U) s
  obtain ⟨T, hT, S, e₁, e₂, e₃, hS, h₁, h₂, h₃, h₄, hs⟩ := hsq U le_rfl
  obtain ⟨n, hn⟩ := hX ((Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr U)
  exact ⟨_, T, isFinal_sheafValue_of_local_boundary_fillers E U hn fun k ↦ hE k le_top, hT, S,
    e₁, e₂, e₃, hS, ⟨h₁, h₂, h₃, h₄⟩,
    fun m ↦ (hs m).trans (mapπ₀_sheafSectionsRestriction_refl G U _)⟩

/-- The form of `IsNConnective.isIso_homMk_sheavesOfSpace` for morphisms which are `n`-connective
for every natural number `n`, as a statement about edges of the simplicial set `Shv(X)`. -/
theorem isEquivalenceEdge_of_forall_isNConnective [∀ U : Opens X, NormalSpace U]
    [∀ U : Opens X, ParacompactSpace U] (hX : ∀ U : Opens X, ∃ n : ℕ, HasCoveringDimLE U n)
    {F G : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌} {f : Edge F G}
    (hf : ∀ n : ℕ, IsNConnective ((n : WithTop ℕ) : WithBot (WithTop ℕ)) f) :
    IsEquivalenceEdge (SSet.yonedaEquiv.symm f.edge) :=
  isIso_homMk_of_edge_eq f _ (Equiv.apply_symm_apply _ _).symm
    ((isNConnective_top_iff.2 hf).isIso_homMk_sheavesOfSpace hX)

/-- **Hypercompleteness of `Shv(X)`.** Let `X` be a space such that every open subset of `X` is
paracompact and normal and has finite covering dimension. Then the `∞`-topos `Shv(X)` is
hypercomplete: its hypercompletion is all of `Shv(X)`. See
[HTT Corollary 7.2.1.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=740). -/
theorem hypercompletion_sheavesOfSpace_eq_top [∀ U : Opens X, NormalSpace U]
    [∀ U : Opens X, ParacompactSpace U] (hX : ∀ U : Opens X, ∃ n : ℕ, HasCoveringDimLE U n) :
    hypercompletion (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) = ⊤ :=
  hypercompletion_eq_top_iff.2 fun _ hf ↦ IsNConnective.isIso_homMk_sheavesOfSpace hX hf

/-- **Hypercompleteness and covering dimension.** Let `X` be a Hausdorff space of finite covering
dimension all of whose open subsets are paracompact. Then `Shv(X)` is hypercomplete. -/
theorem HasCoveringDimLE.hypercompletion_sheavesOfSpace_eq_top [T2Space X]
    [∀ U : Opens X, ParacompactSpace U] {n : ℕ} (hX : HasCoveringDimLE X n) :
    hypercompletion (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) = ⊤ :=
  HigherToposTheory.hypercompletion_sheavesOfSpace_eq_top fun U ↦ ⟨n, hX.opens U⟩

/-- **Metrizable spaces.** Let `X` be a metrizable space of finite covering dimension. Then `Shv(X)`
is hypercomplete. -/
theorem HasCoveringDimLE.hypercompletion_sheavesOfSpace_eq_top_of_metrizableSpace
    [MetrizableSpace X] {n : ℕ} (hX : HasCoveringDimLE X n) :
    hypercompletion (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) = ⊤ :=
  have := paracompactSpace_opens_of_metrizableSpace X
  hX.hypercompletion_sheavesOfSpace_eq_top

end HigherToposTheory
