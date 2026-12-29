module

public import HigherToposTheory.Chapter2.NCategories
public import HigherToposTheory.Chapter2.EquivalencePrismStages
import HigherToposTheory.Chapter2.SimplicialFactorizations
import LeanFormalizations.Quasicategories.PrefixPointJoinHornPushout
import LeanFormalizations.Quasicategories.EquivalenceCoreUniversalProperty

/-!
# Minimal simplex uniqueness from boundary extensions

The last simplex in the standard prism changes its upper end while keeping
the side fixed. This is the relative homotopy used in the reverse implication
of HTT Proposition 2.3.4.18 (April 2017 edition, printed p. 113).
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MorphismProperty Opposite SSet
open CartesianMonoidalCategory (fst lift)
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false in
private theorem prefixBoundaryBase {m : ℕ} :
    LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) (∂Δ[m] : SSet.{u}) ≫
      (prefixPointJoinBoundaryIso m).hom ≫ (horn (m + 1) 0).ι =
    (boundary m).ι ≫ stdSimplex.δ (0 : Fin (m + 2)) := by
  rw [prefixPointJoinBoundaryIso_hom_ι, ← Category.assoc,
    LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
    Category.assoc, prefixPointJoinStdIso_base]

private theorem stageOne_bottom_range (m : ℕ) :
    Subcomplex.range (ι₀ : (Δ[m] : SSet.{u}) ⟶ Δ[m] ⊗ Δ[1]) ≤ prismStage m 1 := by
  refine le_trans ?_ (show initialPrism m ≤ prismStage m 1 from le_sup_left)
  rintro ⟨d⟩ y ⟨x, rfl⟩
  induction d using SimplexCategory.rec with | _ d => ?_
  apply (Subcomplex.mem_unionProd_iff _ _ _).2
  left
  rw [initialEndpoint, stdSimplex.mem_face_iff]
  exact fun i ↦ Finset.mem_singleton.2 (ι₀_app_snd_apply x i)

set_option backward.isDefEq.respectTransparency false in
private theorem relativeSide_factor (m : ℕ) :
    ∃ j : (∂Δ[m] : SSet.{u}) ⊗ Δ[1] ⟶ prismStage m 1,
      j ≫ (prismStage m 1).ι = (boundary m).ι ▷ Δ[1] :=
  ⟨Subcomplex.unionProd.ι₂ (boundary m) initialEndpoint ≫ initialPrismToStageOne m, by
    rw [Category.assoc, initialPrismToStageOne_ι]
    exact Subcomplex.unionProd.ι₂_ι _ _⟩

set_option backward.isDefEq.respectTransparency false in
/-- If all boundaries in dimension `m+1` extend, two `m`-simplices with
equal boundary have a cylinder between them that is constant on their boundary. -/
theorem exists_boundary_constant_cylinder_of_boundary_extensions {X : SSet.{u}} {m : ℕ}
    (hfill : ∀ a : (∂Δ[m + 1] : SSet.{u}) ⟶ X,
      ∃ b : (Δ[m + 1] : SSet.{u}) ⟶ X, (boundary (m + 1)).ι ≫ b = a)
    (f g : (Δ[m] : SSet.{u}) ⟶ X) (he : (boundary m).ι ≫ f = (boundary m).ι ≫ g) :
    ∃ H : (Δ[m] : SSet.{u}) ⊗ Δ[1] ⟶ X,
      ι₀ ≫ H = f ∧ ι₁ ≫ H = g ∧ ((boundary m).ι ▷ Δ[1]) ≫ H = fst _ _ ≫ (boundary m).ι ≫ f := by
  let e := prefixPointJoinBoundaryIso.{u} m
  let A := prismStage.{u} m 1
  let a := A.ι ≫ fst _ _ ≫ f
  let P := prismSimplex.{u} (0 : Fin (m + 1))
  let h := (horn (m + 1) (0 : Fin (m + 2))).ι
  let j : (horn (m + 1) (0 : Fin (m + 2)) : SSet.{u}) ⟶ A :=
    prismAttachingMap (0 : Fin (m + 1))
  have hja : j ≫ A.ι = h ≫ P := prismAttachingMap_comp_inclusion (0 : Fin (m + 1))
  have hj : j ≫ a = h ≫ P ≫ fst _ _ ≫ f := by
    change j ≫ A.ι ≫ fst _ _ ≫ f = _
    rw [← Category.assoc, hja, Category.assoc]
  let s := LeanFormalizations.Quasicategories.simplicialJoinInr
    (Δ[0] : SSet.{u}) (∂Δ[m] : SSet.{u})
  have hs : (s ≫ e.hom) ≫ h = (boundary m).ι ≫ stdSimplex.δ (0 : Fin (m + 2)) :=
    (Category.assoc _ _ _).trans prefixBoundaryBase
  have compatibility : s ≫
      (e.hom ≫ j ≫ a) = (boundary m).ι ≫ g := by
    rw [hj, ← Category.assoc s,
      ← Category.assoc (s ≫ e.hom), hs, Category.assoc,
      ← Category.assoc (stdSimplex.δ (0 : Fin (m + 2))), prismSimplex_zero_topFace, ι₁_fst_assoc]
    exact he
  let po := prefixPointJoinBoundary_isPushout.{u} m
  let z := po.desc (e.hom ≫ j ≫ a) g compatibility
  obtain ⟨b, hb⟩ := hfill z
  have hbTop : stdSimplex.δ (0 : Fin (m + 2)) ≫ b = g := by
    rw [← boundary.ι_ι, Category.assoc, hb]
    exact po.inr_desc _ _ _
  have hbHorn : h ≫ b = j ≫ a := by
    apply (cancel_epi e.hom).1
    rw [← Category.assoc, prefixPointJoinBoundaryIso_hom_ι]
    have hι := prefixPointJoinBoundaryToBoundary_ι.{u} m
    rw [← hι, Category.assoc, hb]
    exact po.inl_desc _ _ _
  obtain ⟨H, hH, _, h₁⟩ := exists_extension_prism_of_stageOne m a b hbHorn
  let p₀ := A.lift (ι₀ : (Δ[m] : SSet.{u}) ⟶ Δ[m] ⊗ Δ[1]) (stageOne_bottom_range m)
  have hp₀ : p₀ ≫ A.ι = ι₀ := Subcomplex.lift_ι _ _
  obtain ⟨s, hs⟩ := relativeSide_factor.{u} m
  refine ⟨H, ?_, h₁.trans hbTop, ?_⟩
  · rw [← hp₀, Category.assoc, hH]
    change p₀ ≫ A.ι ≫ fst _ _ ≫ f = _
    rw [← Category.assoc, hp₀, ι₀_fst_assoc]
  · rw [← hs, Category.assoc, hH]
    change s ≫ A.ι ≫ fst _ _ ≫ f = _
    rw [← Category.assoc, hs, CartesianMonoidalCategory.whiskerRight_fst_assoc]

private theorem cylinderEdge_eq_of_boundary_constant {X : SSet.{u}} {m : ℕ}
    (hm : 0 < m) {H : (Δ[m] : SSet.{u}) ⊗ Δ[1] ⟶ X} {f : (Δ[m] : SSet.{u}) ⟶ X}
    (hH : ((boundary m).ι ▷ Δ[1]) ≫ H = fst _ _ ≫ (boundary m).ι ≫ f)
    (v : (Δ[m] : SSet.{u}) _⦋0⦌) :
    cylinderEdge H v = cylinderEdge (fst _ _ ≫ f) v := by
  have hv : v ∈ (boundary m).obj (op ⦋0⦌) := by
    have : Nontrivial (Fin (m + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
    obtain ⟨i, hi⟩ := exists_ne (v 0)
    refine (mem_boundary_iff_notMem_range v).2 ⟨i, ?_⟩
    rintro ⟨j, hj⟩
    rw [Fin.eq_zero j] at hj
    exact hi hj.symm
  let w : (∂Δ[m] : SSet.{u}) _⦋0⦌ := ⟨v, hv⟩
  let i := (boundary m).ι
  have hL : lift (SSet.const w) (𝟙 Δ[1]) ≫ (i ▷ Δ[1]) =
      lift (SSet.const v) (𝟙 Δ[1]) := by
    rw [CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
    rfl
  unfold cylinderEdge
  congr 1
  rw [← hL, Category.assoc, hH, ← CartesianMonoidalCategory.whiskerRight_fst_assoc,
    ← Category.assoc, hL]

private theorem kanComplex_of_positive_boundary_extensions {X : SSet.{u}}
    (v : (Δ[0] : SSet.{u}) ⟶ X)
    (hfill : ∀ d : ℕ, 0 < d → ∀ a : (∂Δ[d] : SSet.{u}) ⟶ X,
      ∃ b : (Δ[d] : SSet.{u}) ⟶ X, (boundary d).ι ≫ b = a) :
    X.KanComplex := by
  let p := terminal.from X
  have hR : (monomorphisms SSet.{u}).rlp p := by
    rw [SSet.rlp_monomorphisms]
    apply (trivialKanFibrations_iff p).2
    intro d
    constructor
    intro a b sq
    rcases d with _ | d
    · have h0 : IsInitial (∂Δ[0] : SSet.{u}) := by
        rw [boundary_zero]
        exact Subcomplex.isInitialBot
      exact ⟨⟨v, h0.hom_ext _ _, terminal.hom_ext _ _⟩⟩
    · obtain ⟨l, hl⟩ := hfill (d + 1) (Nat.succ_pos _) a
      exact ⟨⟨l, hl, terminal.hom_ext _ _⟩⟩
  change Fibration p
  exact (SSet.modelCategoryQuillen.fibration_iff p).2
    (MorphismProperty.antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms p hR)

/-- For `n ≥ -1`, a minimal quasicategory is an `n`-category if all
boundaries above dimension `n + 1` admit extensions. -/
theorem IsMinimalQuasicategory.isNCategory_of_boundary_extensions {n : ℤ} {X : SSet.{u}}
    (hmin : IsMinimalQuasicategory X) (hn : -1 ≤ n)
    (hfill : ∀ d : ℕ, n + 1 < (d : ℤ) → ∀ a : (∂Δ[d] : SSet.{u}) ⟶ X,
      ∃ b : (Δ[d] : SSet.{u}) ⟶ X, (boundary d).ι ≫ b = a) :
    IsNCategory n X where
  nonempty_iso_of_le h := by omega
  quasicategory := (quasicategory_iff_innerFibration X).2 hmin.1
  eq_of_isHomotopicRelOver m _ f g h := hmin.2 m f g h
  eq_of_boundary_eq m hm f g he := by
    apply hmin.2 m f g
    apply (isHomotopicRelOver_iff_of_isTerminal _ terminalIsTerminal _ _ _ _ _).2
    obtain ⟨H, h0, h1, hside⟩ := exists_boundary_constant_cylinder_of_boundary_extensions
      (hfill (m + 1) (by omega)) f g he
    refine ⟨H, h0, h1, hside, fun v ↦ ?_⟩
    by_cases hpos : 0 < m
    · rw [cylinderEdge_eq_of_boundary_constant hpos hside]
      exact nonempty_invStruct_cylinderEdge_fst f v
    · have hm0 : m = 0 := by omega
      subst m
      let : X.KanComplex := kanComplex_of_positive_boundary_extensions f
        (fun d hd ↦ hfill d (by omega))
      exact edge_mem_equivalenceCore_iff.mp
        (range_le_equivalenceCore_of_kanComplex (𝟙 X) (op ⦋1⦌) ⟨_, rfl⟩)

end

end HigherToposTheory
