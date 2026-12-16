/-
The proof of `HigherToposTheory.rlp_monomorphisms_rightMappingSpaceMap` follows the proof of
`rightFibrations_rightMappingSpaceMap` in
LeanFormalizations/Quasicategories/RightMappingSpaceFibrations.lean at
8ee304188d38b22d3972836a7a7f75c9c4a04c41, with boundary inclusions in place of horns. Its
vertex case adapts the private `joinPoints_inr` of LeanFormalizations/Quasicategories/
JoinExtensions.lean, and the section of a trivial fibration follows the proof of
`hasSimplicialHomotopyInverse_of_rlp_monomorphisms` in
LeanFormalizations/Quasicategories/KanPullbackHomotopyEquivalence.lean, both at the same revision.
Copyright (c) 2026 The lean-formalizations contributors.
Used under Apache-2.0, see LICENSES/lean-formalizations-Apache-2.0.txt.
-/
module

public import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
public import HigherToposTheory.Chapter2.HFinalContractibility
public import HigherToposTheory.Chapter2.RightMappingComparison
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory.Chapter1.RealizedKanComparison
import HigherToposTheory.Chapter2.RightMappingGeometricCounit
import LeanFormalizations.Quasicategories.CategoricalBrownFactorization
import LeanFormalizations.Quasicategories.CategoricalTrivialFibrations
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
import LeanFormalizations.Quasicategories.QuasicategoryReplacement
import LeanFormalizations.Quasicategories.SuffixPointJoinBoundaryPushout
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits

/-!
# Shared categorical equivalences are categorical equivalences, given Proposition 2.2.4.1

The shared library tests categorical equivalence by restriction into every quasicategory
(`SSet.categoricalEquivalences`, Joyal's weak categorical equivalences). The Book's
categorical equivalences are those of
[HTT Definition 1.1.5.14](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=43)
(`SimplicialMap.IsCategoricalEquivalence`).
[HTT Proposition 2.2.5.8, printed p. 94](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=112)
identifies the two. We prove that every shared equivalence is a Book equivalence, under an
explicit hypothesis: the map of
[HTT Proposition 2.2.4.1, printed p. 88](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=106)
is a geometric weak equivalence for every pair of vertices of every quasicategory. The
hypothesis has the form used in `SimplicialMap.isHFinal_of_isFinal_of_rightMappingComparison`.
The converse is not treated here.

The case of a trivial fibration between quasicategories follows the end of step (3) in the
proof of
[HTT Theorem 2.2.5.1, printed pp. 89–91](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=107).
The reduction of a shared equivalence to that case is not the source's. The source deduces
Proposition 2.2.5.8 from the model structure; here the quasicategory replacement and the
shared Brown factorization suffice.

* **Right mapping spaces (unconditional).** A map with the right lifting property against all
  monomorphisms induces maps with the same property on right mapping spaces. A lifting problem
  for a boundary inclusion of right mapping spaces becomes a boundary lifting problem one
  dimension up in the ambient simplicial sets. The vertex case lifts an edge with both endpoints
  prescribed.
* **Trivial fibrations.** Such a map is surjective on vertices, hence essentially surjective.
  For full faithfulness, the induced map of right mapping spaces is a geometric weak
  equivalence. So is its Q-realization, by naturality of the projection of Proposition 2.2.2.7.
  When the map of Proposition 2.2.4.1 is a geometric weak equivalence at the source and at the
  target, its naturality makes the induced map of coherent Homs a geometric weak equivalence.
* **Shared equivalences.** The shared quasicategory replacement has inner anodyne units, so it
  reduces the claim to quasicategories. There the shared Brown factorization writes the map as
  a section of a trivial fibration followed by a trivial fibration of quasicategories. Both
  trivial fibrations are Book equivalences, and two-out-of-three concludes.

As a corollary, under the same hypothesis every trivial fibration of simplicial sets is a
Book categorical equivalence, as in step (3) of the proof of Theorem 2.2.5.1.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open LeanFormalizations
open LeanFormalizations.Quasicategories.RightMappingComparison
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- A map from `∂Δ[1]` with prescribed vertices. This repeats the private helper of the same
name in `HigherToposTheory/Chapter2/OneSidedFibrationsKanBase.lean`. -/
private def boundaryOneDesc {Z : SSet.{u}} (v₀ v₁ : (Δ[0] : SSet.{u}) ⟶ Z) :
    { f : (∂Δ[1] : SSet.{u}) ⟶ Z // boundary.ι (1 : Fin 2) ≫ f = v₀ ∧
        boundary.ι (0 : Fin 2) ≫ f = v₁ } := by
  let h : Subcomplex.BicartSq (⊥ : (Δ[1] : SSet.{u}).Subcomplex)
      (stdSimplex.face {1}ᶜ) (stdSimplex.face {0}ᶜ) (boundary 1) := by
    constructor
    · rw [boundary_eq_iSup]
      apply le_antisymm
      · exact sup_le (le_iSup (fun i : Fin 2 ↦ stdSimplex.face {i}ᶜ) 1)
          (le_iSup (fun i : Fin 2 ↦ stdSimplex.face {i}ᶜ) 0)
      · exact iSup_le (Fin.forall_fin_two.2 ⟨le_sup_right, le_sup_left⟩)
    · rw [stdSimplex.face_inter_face]
      have h : ({(1 : Fin 2)}ᶜ ⊓ {(0 : Fin 2)}ᶜ : Finset (Fin 2)) = ∅ := by decide
      rw [h, stdSimplex.face_empty]
  let f₀ := (stdSimplex.faceSingletonComplIso (1 : Fin 2)).inv ≫ v₀
  let f₁ := (stdSimplex.faceSingletonComplIso (0 : Fin 2)).inv ≫ v₁
  let f := h.isPushout.desc f₀ f₁ (Subcomplex.isInitialBot.hom_ext _ _)
  refine ⟨f, ?_, ?_⟩
  · rw [← cancel_epi (stdSimplex.faceSingletonComplIso (1 : Fin 2)).inv, ← Category.assoc,
      boundary.faceSingletonComplIso_inv_ι]
    exact h.isPushout.inl_desc _ _ _
  · rw [← cancel_epi (stdSimplex.faceSingletonComplIso (0 : Fin 2)).inv, ← Category.assoc,
      boundary.faceSingletonComplIso_inv_ι]
    exact h.isPushout.inr_desc _ _ _

private theorem pointJoinStdIso_inl :
    Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫
        (Quasicategories.simplicialJoinStdIso 0 0).hom = stdSimplex.δ (1 : Fin 2) :=
  Quasicategories.suffixPointJoinStdIso_base 0

private theorem pointJoinStdIso_inr :
    Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫
        (Quasicategories.simplicialJoinStdIso 0 0).hom = stdSimplex.δ (0 : Fin 2) := by
  rw [Quasicategories.simplicialJoinStdIso_inr]
  congr 1
  ext i
  fin_cases i
  rfl

/-- The vertex case: an edge of the target with lifted endpoints lifts. -/
private theorem rightMappingSpaceMap_vertexLift {X Y : SSet.{u}} {p : X ⟶ Y}
    (hp : (monomorphisms SSet.{u}).rlp p) (x y : X _⦋0⦌)
    (g : (Δ[0] : SSet.{u}) ⟶
      Quasicategories.rightMappingSpace (p.app (op ⦋0⦌) x) (p.app (op ⦋0⦌) y)) :
    ∃ h : (Δ[0] : SSet.{u}) ⟶ Quasicategories.rightMappingSpace x y,
      h ≫ Quasicategories.rightMappingSpaceMap p x y = g := by
  let P := (Δ[0] : SSet.{u})
  let e := Quasicategories.simplicialJoinStdIso.{u} 0 0
  let gJ := Quasicategories.rightMappingSpaceHomEquiv P _ _ g
  obtain ⟨s, hs₁, hs₀⟩ := boundaryOneDesc (SSet.const x) (SSet.const y)
  let t := e.inv ≫ gJ.val
  have rel : CommSq s (boundary 1).ι p t := ⟨by
    apply boundary.hom_ext
    intro i
    fin_cases i
    · change boundary.ι (0 : Fin 2) ≫ s ≫ p = boundary.ι (0 : Fin 2) ≫ (boundary 1).ι ≫ t
      rw [← Category.assoc, hs₀, SSet.const_comp, ← Category.assoc, boundary.ι_ι,
        ← pointJoinStdIso_inr, Category.assoc, Iso.hom_inv_id_assoc]
      exact gJ.property.2.symm
    · change boundary.ι (1 : Fin 2) ≫ s ≫ p = boundary.ι (1 : Fin 2) ≫ (boundary 1).ι ≫ t
      rw [← Category.assoc, hs₁, SSet.const_comp, ← Category.assoc, boundary.ι_ι,
        ← pointJoinStdIso_inl, Category.assoc, Iso.hom_inv_id_assoc]
      exact gJ.property.1.symm⟩
  obtain ⟨lift⟩ := ((hp _ (monomorphisms.infer_property _)).sq_hasLift rel).exists_lift
  let l := e.hom ≫ lift.l
  have hBase : Quasicategories.simplicialJoinInl P P ≫ l = SSet.const x := by
    change Quasicategories.simplicialJoinInl P P ≫ e.hom ≫ lift.l = _
    rw [← Category.assoc, pointJoinStdIso_inl, ← boundary.ι_ι, Category.assoc, lift.fac_left, hs₁]
  have hTarget : Quasicategories.simplicialJoinInr P P ≫ l = SSet.const y := by
    change Quasicategories.simplicialJoinInr P P ≫ e.hom ≫ lift.l = _
    rw [← Category.assoc, pointJoinStdIso_inr, ← boundary.ι_ι, Category.assoc, lift.fac_left, hs₀]
  have hDown : l ≫ p = gJ.val := by
    simp [l, lift.fac_right, t]
  let lJ : { m : Quasicategories.simplicialJoin P P ⟶ X //
      Quasicategories.simplicialJoinInl P P ≫ m = SSet.const x ∧
        Quasicategories.simplicialJoinInr P P ≫ m = SSet.const y } := ⟨l, hBase, hTarget⟩
  let h := (Quasicategories.rightMappingSpaceHomEquiv P x y).symm lJ
  have hh : Quasicategories.rightMappingSpaceHomEquiv P x y h = lJ := Equiv.apply_symm_apply _ _
  refine ⟨h, (Quasicategories.rightMappingSpaceHomEquiv P _ _).injective (Subtype.ext ?_)⟩
  rw [Quasicategories.rightMappingSpaceMap_homEquiv, hh]
  exact hDown

/-- The shared form of the next result, in the shared right mapping spaces. -/
private theorem rlp_monomorphisms_sharedRightMappingSpaceMap {X Y : SSet.{u}} {p : X ⟶ Y}
    (hp : (monomorphisms SSet.{u}).rlp p) (x y : X _⦋0⦌) :
    (monomorphisms SSet.{u}).rlp (Quasicategories.rightMappingSpaceMap p x y) := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {f g} sq ↦ ?_⟩
  cases n with
  | zero =>
    obtain ⟨h, hh⟩ := rightMappingSpaceMap_vertexLift hp x y g
    exact CommSq.HasLift.mk' ⟨h, boundary.hom_ext₀, hh⟩
  | succ n =>
    let H := (∂Δ[n + 1] : SSet.{u})
    let D := (Δ[n + 1] : SSet.{u})
    let P := (Δ[0] : SSet.{u})
    let ι : H ⟶ D := (boundary (n + 1)).ι
    let J := Quasicategories.simplicialJoinBifunctor.map (ι ×ₘ 𝟙 P)
    let e := Quasicategories.simplicialJoinStdIso.{u} (n + 1) 0
    let a := Quasicategories.suffixPointJoinBoundaryToBoundary.{u} n
    let b := Quasicategories.suffixPointJoinBaseToBoundary.{u} n
    let k := (boundary (n + 2)).ι
    let pushout := Quasicategories.suffixPointJoinBoundary_isPushout.{u} n
    let x' := p.app (op ⦋0⦌) x
    let y' := p.app (op ⦋0⦌) y
    let fJ := Quasicategories.rightMappingSpaceHomEquiv H x y f
    let gJ := Quasicategories.rightMappingSpaceHomEquiv D x' y' g
    have agree : Quasicategories.simplicialJoinInl H P ≫ fJ.val =
        ι ≫ (SSet.const x : D ⟶ _) :=
      fJ.property.1.trans (SSet.comp_const ι x).symm
    let s := pushout.desc fJ.val (SSet.const x) agree
    let t := e.inv ≫ gJ.val
    have hj : a ≫ k = J ≫ e.hom := Quasicategories.suffixPointJoinBoundaryToBoundary_ι n
    have hb : b ≫ k = Quasicategories.simplicialJoinInl D P ≫ e.hom :=
      (Quasicategories.suffixPointJoinBaseToBoundary_ι n).trans
        (Quasicategories.suffixPointJoinStdIso_base (n + 1)).symm
    have hmap : fJ.val ≫ p = J ≫ gJ.val := by
      have h := congrArg (fun m ↦ (Quasicategories.rightMappingSpaceHomEquiv H x' y' m).val) sq.w
      rw [Quasicategories.rightMappingSpaceMap_homEquiv,
        Quasicategories.rightMappingSpaceHomEquiv_naturality] at h
      exact h
    have rel : CommSq s k p t := ⟨by
      apply pushout.hom_ext
      · rw [← Category.assoc a, pushout.inl_desc, hmap, ← Category.assoc a, hj]
        simp [t]
      · rw [← Category.assoc b, pushout.inr_desc, ← Category.assoc b, hb, SSet.const_comp]
        simpa [t] using gJ.property.1.symm⟩
    obtain ⟨lift⟩ := ((hp k (monomorphisms.infer_property _)).sq_hasLift rel).exists_lift
    let l := e.hom ≫ lift.l
    have hBase : Quasicategories.simplicialJoinInl D P ≫ l = SSet.const x := by
      rw [← Category.assoc, ← hb, Category.assoc, lift.fac_left]
      exact pushout.inr_desc _ _ _
    have hJoin : J ≫ l = fJ.val := by
      rw [← Category.assoc, ← hj, Category.assoc, lift.fac_left]
      exact pushout.inl_desc _ _ _
    have hTarget : Quasicategories.simplicialJoinInr D P ≫ l = SSet.const y := by
      have h := Quasicategories.simplicialJoinInr_naturality ι (𝟙 P)
      rw [Category.id_comp] at h
      rw [← h, Category.assoc, hJoin]
      exact fJ.property.2
    have hDown : l ≫ p = gJ.val := by
      simp [l, lift.fac_right, t]
    let lJ : { m : Quasicategories.simplicialJoin D P ⟶ _ //
        Quasicategories.simplicialJoinInl D P ≫ m = SSet.const x ∧
          Quasicategories.simplicialJoinInr D P ≫ m = SSet.const y } := ⟨l, hBase, hTarget⟩
    let h := (Quasicategories.rightMappingSpaceHomEquiv D x y).symm lJ
    have hh : Quasicategories.rightMappingSpaceHomEquiv D x y h = lJ :=
      Equiv.apply_symm_apply _ _
    refine CommSq.HasLift.mk' ⟨h, ?_, ?_⟩
    · apply (Quasicategories.rightMappingSpaceHomEquiv H x y).injective
      apply Subtype.ext
      rw [Quasicategories.rightMappingSpaceHomEquiv_naturality, hh]
      exact hJoin
    · apply (Quasicategories.rightMappingSpaceHomEquiv D x' y').injective
      apply Subtype.ext
      rw [Quasicategories.rightMappingSpaceMap_homEquiv, hh]
      exact hDown

/-- **Trivial fibrations of right mapping spaces.** A map with the right lifting property
against all monomorphisms induces maps with the same property on the Book right mapping
spaces. No quasicategory hypothesis is needed. This is the fact used at the end of step (3)
in the proof of HTT Theorem 2.2.5.1. -/
theorem rlp_monomorphisms_rightMappingSpaceMap {X Y : SSet.{u}} {p : X ⟶ Y}
    (hp : (monomorphisms SSet.{u}).rlp p) (x y : X _⦋0⦌) :
    (monomorphisms SSet.{u}).rlp (rightMappingSpaceMap p x y) := by
  let e := rightMappingSpaceIso x y
  let e' := rightMappingSpaceIso (p.app (op ⦋0⦌) x) (p.app (op ⦋0⦌) y)
  have h : rightMappingSpaceMap p x y =
      e.hom ≫ Quasicategories.rightMappingSpaceMap p x y ≫ e'.inv := by
    rw [← Category.assoc, ← rightMappingSpaceIso_naturality, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  rw [h]
  exact comp_mem _ _ _ (rlp_of_isIso _ _)
    (comp_mem _ _ _ (rlp_monomorphisms_sharedRightMappingSpaceMap hp x y) (rlp_of_isIso _ _))

/-- A map with the right lifting property against all monomorphisms has a section. -/
private theorem exists_section_of_rlp_monomorphisms {X Y : SSet.{u}} {p : X ⟶ Y}
    (hp : (monomorphisms SSet.{u}).rlp p) : ∃ s : Y ⟶ X, s ≫ p = 𝟙 Y := by
  let A : Y.Subcomplex := ⊥
  have sq : CommSq (Subcomplex.isInitialBot.to X) A.ι p (𝟙 Y) := ⟨Subsingleton.elim _ _⟩
  have := hp A.ι (monomorphisms.infer_property A.ι)
  exact ⟨sq.lift, sq.fac_right⟩

namespace SimplicialMap

/-- A map with the right lifting property against all monomorphisms is surjective on vertices,
so it is essentially surjective in the sense of HTT Definition 1.2.10.1. -/
theorem isEssentiallySurjective_of_rlp_monomorphisms {X Y : SSet.{u}} {p : X ⟶ Y}
    (hp : (monomorphisms SSet.{u}).rlp p) : IsEssentiallySurjective p := by
  obtain ⟨s, hs⟩ := exists_section_of_rlp_monomorphisms hp
  refine Functor.essSurj_of_surj fun d ↦ ?_
  induction d using SSet.HomotopyCategory.rec with
  | mk y =>
    have h : p.app (op ⦋0⦌) (s.app (op ⦋0⦌) y) = y :=
      congrArg (fun g : Y ⟶ Y ↦ g.app (op ⦋0⦌) y) hs
    exact ⟨SSet.HomotopyCategory.mk (s.app (op ⦋0⦌) y), congrArg SSet.HomotopyCategory.mk h⟩

/-- A map with the right lifting property against all monomorphisms is fully faithful in the
sense of HTT Definition 1.2.10.1, provided the map of HTT Proposition 2.2.4.1 is a geometric
weak equivalence for all pairs of vertices of its source and of its target. -/
theorem isFullyFaithful_of_rlp_monomorphisms_of_rightMappingComparison {X Y : SSet.{u}}
    {p : X ⟶ Y} (hp : (monomorphisms SSet.{u}).rlp p)
    (hX : ∀ a b : X _⦋0⦌, simplicialGeometricWeakEquivalences (rightMappingComparison a b))
    (hY : ∀ a b : Y _⦋0⦌, simplicialGeometricWeakEquivalences (rightMappingComparison a b)) :
    IsFullyFaithful p := by
  rw [isFullyFaithful_iff Quasicategories.toKanHomotopyCategory]
  intro x y
  let K := Quasicategories.toKanHomotopyCategory.{u}
  let φ := rightMappingSpaceMap p x y
  have hφ : IsIso (K.map φ) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map φ).1
      (simplicialGeometricWeakEquivalences_of_homotopyInverse
        (Quasicategories.hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
          (rlp_monomorphisms_rightMappingSpaceMap hp x y)))
  have proj (A : SSet.{u}) : IsIso (K.map (coherentRightMappingProjection.app A)) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      (coherentRightMappingProjection_geometricWeakEquivalence A)
  have hRφ : IsIso (K.map (rightMappingRealization.map φ)) := by
    have h : K.map (rightMappingRealization.map φ) ≫ K.map (coherentRightMappingProjection.app _) =
        K.map (coherentRightMappingProjection.app _) ≫ K.map φ := by
      rw [← K.map_comp, ← K.map_comp]
      exact congrArg K.map (coherentRightMappingProjection.naturality φ)
    have : IsIso (K.map (rightMappingRealization.map φ) ≫
        K.map (coherentRightMappingProjection.app _)) := by
      rw [h]
      infer_instance
    exact IsIso.of_isIso_comp_right _ (K.map (coherentRightMappingProjection.app _))
  have hcX : IsIso (K.map (rightMappingComparison x y)) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 (hX x y)
  have hcY : IsIso (K.map (rightMappingComparison (p.app (op ⦋0⦌) x) (p.app (op ⦋0⦌) y))) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 (hY _ _)
  have h : K.map (rightMappingComparison x y) ≫ K.map (realizedHomMap coherentRealization
      coherentRealizationObjectsIso p (x := x) (y := y) rfl rfl) =
      K.map (rightMappingRealization.map φ) ≫
        K.map (rightMappingComparison (p.app (op ⦋0⦌) x) (p.app (op ⦋0⦌) y)) := by
    rw [← K.map_comp, ← K.map_comp, rightMappingComparison_naturality]
  have : IsIso (K.map (rightMappingComparison x y) ≫ K.map (realizedHomMap coherentRealization
      coherentRealizationObjectsIso p (x := x) (y := y) rfl rfl)) := by
    rw [h]
    infer_instance
  exact IsIso.of_isIso_comp_left (K.map (rightMappingComparison x y)) _

/-- **Trivial fibrations, conditionally on HTT Proposition 2.2.4.1 at both ends.** A map with
the right lifting property against all monomorphisms is a categorical equivalence in the sense
of HTT Definition 1.1.5.14, provided the map of Proposition 2.2.4.1 is a geometric weak
equivalence for all pairs of vertices of its source and of its target. -/
theorem isCategoricalEquivalence_of_rlp_monomorphisms_of_rightMappingComparison
    {X Y : SSet.{u}} {p : X ⟶ Y} (hp : (monomorphisms SSet.{u}).rlp p)
    (hX : ∀ a b : X _⦋0⦌, simplicialGeometricWeakEquivalences (rightMappingComparison a b))
    (hY : ∀ a b : Y _⦋0⦌, simplicialGeometricWeakEquivalences (rightMappingComparison a b)) :
    IsCategoricalEquivalence p :=
  (isGeometricEquivalence_iff p).2
    ⟨isFullyFaithful_of_rlp_monomorphisms_of_rightMappingComparison hp hX hY,
      isEssentiallySurjective_of_rlp_monomorphisms hp⟩

/-- **Conditional comparison of categorical equivalences, shared to Book.** Assume the map of
HTT Proposition 2.2.4.1 is a geometric weak equivalence for every quasicategory. Then every map
in the shared `SSet.categoricalEquivalences` is a categorical equivalence in the sense of HTT
Definition 1.1.5.14. This is one direction of HTT Proposition 2.2.5.8. -/
theorem isCategoricalEquivalence_of_categoricalEquivalences
    (H : ∀ (S : SSet.{u}) [S.Quasicategory] (a b : S _⦋0⦌),
      simplicialGeometricWeakEquivalences (rightMappingComparison a b))
    {X Y : SSet.{u}} (f : X ⟶ Y) (hf : categoricalEquivalences f) :
    IsCategoricalEquivalence f := by
  rw [isCategoricalEquivalence_iff_quasicategoryReplacement_map]
  obtain ⟨P, hP, s, r, t, sr, st, hr, ht⟩ :=
    ((categoricalEquivalences_quasicategoryReplacement_map_iff f).2 hf).exists_brownFactorization
  have hr' : IsCategoricalEquivalence r :=
    isCategoricalEquivalence_of_rlp_monomorphisms_of_rightMappingComparison hr (H P) (H _)
  have ht' : IsCategoricalEquivalence t :=
    isCategoricalEquivalence_of_rlp_monomorphisms_of_rightMappingComparison ht (H P) (H _)
  have hs : IsCategoricalEquivalence s := by
    refine hr'.of_postcomp ?_
    rw [sr]
    exact IsCategoricalEquivalence.id _
  rw [← st]
  exact hs.comp ht'

/-- **Trivial fibrations, conditionally on HTT Proposition 2.2.4.1.** Assume the map of
Proposition 2.2.4.1 is a geometric weak equivalence for every quasicategory. Then every map with
the right lifting property against all monomorphisms is a categorical equivalence in the sense
of HTT Definition 1.1.5.14. This is the claim of step (3) in the proof of HTT Theorem 2.2.5.1,
deduced here from the comparison. -/
theorem isCategoricalEquivalence_of_rlp_monomorphisms
    (H : ∀ (S : SSet.{u}) [S.Quasicategory] (a b : S _⦋0⦌),
      simplicialGeometricWeakEquivalences (rightMappingComparison a b))
    {X Y : SSet.{u}} {p : X ⟶ Y} (hp : (monomorphisms SSet.{u}).rlp p) :
    IsCategoricalEquivalence p := by
  rw [← categoricalFibrations_inf_categoricalEquivalences] at hp
  exact isCategoricalEquivalence_of_categoricalEquivalences H p hp.2

/-- The comparison with the hypothesis placed on the open first factor `f′` of Proposition
2.2.4.1, that is, Proposition 2.2.3.15 for `S_{/y} → S` at each vertex of each quasicategory. -/
theorem isCategoricalEquivalence_of_categoricalEquivalences_of_fiberToStraightening
    (H : ∀ (S : SSet.{u}) [S.Quasicategory] (a b : S _⦋0⦌),
      simplicialGeometricWeakEquivalences (Quasicategories.Straightening.fiberToStraightening
        coherentRealization coherentRealizationObjectsIso
        (Quasicategories.Straightening.sliceProjection b) a))
    {X Y : SSet.{u}} (f : X ⟶ Y) (hf : categoricalEquivalences f) :
    IsCategoricalEquivalence f :=
  isCategoricalEquivalence_of_categoricalEquivalences
    (fun S _ a b ↦ (simplicialGeometricWeakEquivalences_rightMappingComparison_iff a b).2 (H S a b))
    f hf

end SimplicialMap

end

end HigherToposTheory
