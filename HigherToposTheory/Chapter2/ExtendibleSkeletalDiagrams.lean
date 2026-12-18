module

public import HigherToposTheory.Chapter2.NCategoryCharacterizations
public import HigherToposTheory.Chapter2.EquivalenceCylinderBoundaryReduction
import HigherToposTheory.Chapter2.MinimalModels
import LeanFormalizations.Quasicategories.EquivalenceCoreKanFibration
import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence
import LeanFormalizations.Quasicategories.InternalHomPushout
import LeanFormalizations.Quasicategories.HomotopyPullbackConservativity
import LeanFormalizations.Quasicategories.SectionSpaceRestriction

/-!
# Extendible skeletal diagrams

HTT Notation 2.3.4.11, April 2017 edition, printed p. 110, takes classes of
diagrams on a skeleton that extend one dimension further. Relative homotopy
is tested in the actual target. The restriction map induces a Kan fibration
on equivalence cores, so triangles between diagrams can be filled while the
specified restriction remains constant.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst lift lift_fst)
open LeanFormalizations.Quasicategories
open HigherToposTheory.EquivalenceCylinderBoundaryReduction
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

/-- An extension along a monomorphism exists for either endpoint of a
vertexwise-invertible cylinder if it exists for the other. The restriction
of a transferred extension agrees with the prescribed endpoint exactly. -/
theorem exists_extension_iff_of_equivalenceCylinder {A B C : SSet.{u}} [C.Quasicategory]
    (i : A ⟶ B) [Mono i] (H : A ⊗ Δ[1] ⟶ C) (hH : IsEquivalenceCylinder H) :
    (∃ f : B ⟶ C, i ≫ f = ι₀ ≫ H) ↔ ∃ f : B ⟶ C, i ≫ f = ι₁ ≫ H := by
  have h := functionSpaceIsoClass_eq_of_cylinder H fun a ↦
    edge_mem_equivalenceCore_iff.1 ((edge_mem_equivalenceCore_iff_isIso_homMk
      (Edge.mk' (cylinderEdge H a))).2 ((isEquivalenceCylinder_iff H).1 hH a))
  constructor
  · rintro ⟨f, hf⟩
    exact exists_extension_of_functionSpaceIsoClass_eq i f _ (hf ▸ h)
  · rintro ⟨f, hf⟩
    exact exists_extension_of_functionSpaceIsoClass_eq i f _ (hf ▸ h.symm)

private theorem uncurry_const_diagram {A C T : SSet.{u}} (u : A ⟶ C) :
    uncurry (SSet.const (X := T) (functionSpaceVertexEquiv A C u)) = fst A T ≫ u := by
  simpa only [functionSpaceDiagramPoint, yonedaEquiv_symm_zero, SSet.comp_const] using
    uncurry_functionSpaceDiagramPoint u T

private theorem uncurry_face_source {B C : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ (ihom B).obj C) :
    uncurry (stdSimplex.δ (1 : Fin 2) ≫ f) = fst B Δ[0] ≫ ι₀ ≫ uncurry f := by
  simp only [uncurry_natural_left, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp [Category.assoc]
  · simp [Category.assoc, stdSimplex.δ_one_eq_const]

private theorem uncurry_face_target {B C : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ (ihom B).obj C) :
    uncurry (stdSimplex.δ (0 : Fin 2) ≫ f) = fst B Δ[0] ≫ ι₁ ≫ uncurry f := by
  simp only [uncurry_natural_left, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp [Category.assoc]
  · simp [Category.assoc, stdSimplex.δ_zero_eq_const]

private def cylinderInCore {B C : SSet.{u}} [C.Quasicategory]
    (H : B ⊗ Δ[1] ⟶ C) (hH : IsEquivalenceCylinder H) :
    (Δ[1] : SSet.{u}) ⟶ (equivalenceCore ((ihom B).obj C) : SSet.{u}) :=
  Subcomplex.lift (curry H) (by
    rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff]
    exact (edge_mem_equivalenceCore_iff_isIso_homMk (Edge.mk' (SSet.yonedaEquiv (curry H)))).2 hH)

private theorem core_cylinder_ι {B C : SSet.{u}} [C.Quasicategory]
    (H : B ⊗ Δ[1] ⟶ C) (hH : IsEquivalenceCylinder H) :
    cylinderInCore H hH ≫ (equivalenceCore ((ihom B).obj C)).ι = curry H :=
  Subcomplex.lift_ι _ _

private theorem exists_relative_cylinder_of_common_source {A B C : SSet.{u}} [C.Quasicategory]
    (i : A ⟶ B) [Mono i] (H₁ H₂ : B ⊗ Δ[1] ⟶ C)
    (h₁ : IsEquivalenceCylinder H₁) (h₂ : IsEquivalenceCylinder H₂)
    (h₀ : ι₀ ≫ H₁ = ι₀ ≫ H₂) (u : A ⟶ C)
    (hu₁ : (i ▷ Δ[1]) ≫ H₁ = fst A Δ[1] ≫ u)
    (hu₂ : (i ▷ Δ[1]) ≫ H₂ = fst A Δ[1] ≫ u) :
    ∃ H : B ⊗ Δ[1] ⟶ C, IsEquivalenceCylinder H ∧
      ι₀ ≫ H = ι₁ ≫ H₁ ∧ ι₁ ≫ H = ι₁ ≫ H₂ ∧ (i ▷ Δ[1]) ≫ H = fst A Δ[1] ≫ u := by
  let F := (ihom B).obj C
  let G := (ihom A).obj C
  let p : F ⟶ G := (pre i).app C
  let P := equivalenceCoreMap p
  let e₁ := cylinderInCore H₁ h₁
  let e₂ := cylinderInCore H₂ h₂
  let v : (equivalenceCore G : SSet.{u}) _⦋0⦌ :=
    ⟨functionSpaceVertexEquiv A C u, by
      let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
      apply range_le_equivalenceCore_of_kanComplex (functionSpaceDiagramPoint u) _
      refine ⟨stdSimplex.obj₀Equiv.symm 0, ?_⟩
      simp [functionSpaceDiagramPoint, SSet.yonedaEquiv_symm_zero]⟩
  have hpre {H : B ⊗ Δ[1] ⟶ C} (hH : IsEquivalenceCylinder H)
      (hR : (i ▷ Δ[1]) ≫ H = fst A Δ[1] ≫ u) :
      cylinderInCore H hH ≫ P = SSet.const v := by
    apply (cancel_mono (equivalenceCore G).ι).1
    rw [Category.assoc, equivalenceCoreMap_ι, ← Category.assoc, core_cylinder_ι, SSet.const_comp]
    apply uncurry_injective
    rw [uncurry_pre_app, uncurry_curry, hR]
    exact (uncurry_const_diagram u).symm
  have he : stdSimplex.δ (1 : Fin 2) ≫ e₁ = stdSimplex.δ (1 : Fin 2) ≫ e₂ := by
    apply (cancel_mono (equivalenceCore F).ι).1
    rw [Category.assoc, Category.assoc, core_cylinder_ι, core_cylinder_ι]
    apply uncurry_injective
    rw [uncurry_face_source, uncurry_face_source, uncurry_curry, uncurry_curry, h₀]
  let a := horn₂₀.isPushout.desc e₁ e₂ he
  have ha₁ : horn₂₀.ι₀₁ ≫ a = e₁ := horn₂₀.isPushout.inl_desc _ _ _
  have ha₂ : horn₂₀.ι₀₂ ≫ a = e₂ := horn₂₀.isPushout.inr_desc _ _ _
  let b : (Δ[2] : SSet.{u}) ⟶ equivalenceCore G := SSet.const v
  have sq : CommSq a (horn 2 0).ι P b := ⟨by
    apply horn₂₀.isPushout.hom_ext
    · rw [← Category.assoc, ha₁, hpre h₁ hu₁]
      exact (SSet.comp_const _ _).symm
    · rw [← Category.assoc, ha₂, hpre h₂ hu₂]
      exact (SSet.comp_const _ _).symm⟩
  let : Fibration P :=
    fibration_equivalenceCoreMap_of_quasicategoryIsofibrations p (quasicategoryIsofibrations_pre_of_mono i C)
  have hp := (SSet.modelCategoryQuillen.fibration_iff P).1 inferInstance
  obtain ⟨l⟩ := ((hp _ (SSet.modelCategoryQuillen.horn_ι_mem_J 2 (0 : Fin 3))).sq_hasLift sq).exists_lift
  let e := stdSimplex.δ (0 : Fin 3) ≫ l.l
  let k := e ≫ (equivalenceCore F).ι
  have hk₁ : stdSimplex.δ (1 : Fin 3) ≫ l.l = e₂ := by
    have hδ : stdSimplex.δ (1 : Fin 3) = horn₂₀.ι₀₂.{u} ≫ (horn 2 0).ι := by simp
    rw [hδ, Category.assoc, l.fac_left]
    exact ha₂
  have hk₂ : stdSimplex.δ (2 : Fin 3) ≫ l.l = e₁ := by
    have hδ : stdSimplex.δ (2 : Fin 3) = horn₂₀.ι₀₁.{u} ≫ (horn 2 0).ι := by simp
    rw [hδ, Category.assoc, l.fac_left]
    exact ha₁
  have hEndpoint₀ : stdSimplex.δ (1 : Fin 2) ≫ k = stdSimplex.δ (0 : Fin 2) ≫ curry H₁ := by
    change stdSimplex.δ 1 ≫ (stdSimplex.δ 0 ≫ l.l) ≫ (equivalenceCore F).ι = _
    have hδ : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
        stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
      exact (stdSimplex.δ_comp_δ (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide)).symm
    calc
      _ = (stdSimplex.δ 1 ≫ stdSimplex.δ 0) ≫ l.l ≫ (equivalenceCore F).ι := by
        simp only [Category.assoc]
      _ = stdSimplex.δ 0 ≫ (stdSimplex.δ 2 ≫ l.l) ≫ (equivalenceCore F).ι := by
        rw [hδ]
        simp only [Category.assoc]
      _ = _ := by rw [hk₂, core_cylinder_ι]
  have hEndpoint₁ : stdSimplex.δ (0 : Fin 2) ≫ k = stdSimplex.δ (0 : Fin 2) ≫ curry H₂ := by
    change stdSimplex.δ 0 ≫ (stdSimplex.δ 0 ≫ l.l) ≫ (equivalenceCore F).ι = _
    have hδ : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
        stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) := by
      exact (stdSimplex.δ_comp_δ (i := (0 : Fin 2)) (j := (0 : Fin 2)) (by decide)).symm
    calc
      _ = (stdSimplex.δ 0 ≫ stdSimplex.δ 0) ≫ l.l ≫ (equivalenceCore F).ι := by
        simp only [Category.assoc]
      _ = stdSimplex.δ 0 ≫ (stdSimplex.δ 1 ≫ l.l) ≫ (equivalenceCore F).ι := by
        rw [hδ]
        simp only [Category.assoc]
      _ = _ := by rw [hk₁, core_cylinder_ι]
  have hSide : k ≫ p = SSet.const (functionSpaceVertexEquiv A C u) := by
    change (stdSimplex.δ 0 ≫ l.l) ≫ (equivalenceCore F).ι ≫ p = _
    rw [← equivalenceCoreMap_ι, ← Category.assoc, Category.assoc (stdSimplex.δ (0 : Fin 3)),
      l.fac_right, SSet.comp_const, SSet.const_comp]
    rfl
  refine ⟨uncurry k, ?_, ?_, ?_, ?_⟩
  · unfold IsEquivalenceCylinder
    rw [curry_uncurry]
    apply (edge_mem_equivalenceCore_iff_isIso_homMk _).1
    change SSet.yonedaEquiv k ∈ (equivalenceCore F).obj (op ⦋1⦌)
    rw [SSet.yonedaEquiv_comp]
    exact (SSet.yonedaEquiv e).2
  · have h := congrArg uncurry hEndpoint₀
    rw [uncurry_face_source, uncurry_face_target, uncurry_curry] at h
    let : Epi (fst B (Δ[0] : SSet.{u})) := epi_of_epi_fac
      (lift_fst (𝟙 B) (stdSimplex.isTerminalObj₀.from B))
    exact (cancel_epi (fst B (Δ[0] : SSet.{u}))).1 h
  · have h := congrArg uncurry hEndpoint₁
    rw [uncurry_face_target, uncurry_face_target, uncurry_curry] at h
    let : Epi (fst B (Δ[0] : SSet.{u})) := epi_of_epi_fac
      (lift_fst (𝟙 B) (stdSimplex.isTerminalObj₀.from B))
    exact (cancel_epi (fst B (Δ[0] : SSet.{u}))).1 h
  · rw [← uncurry_pre_app]
    exact (congrArg uncurry hSide).trans (uncurry_const_diagram u)

private theorem homotopicRel_terminal_common_source {A B C : SSet.{u}} [C.Quasicategory]
    {i : A ⟶ B} [Mono i] {f g₁ g₂ : B ⟶ C}
    (h₁ : IsHomotopicRelOver (terminal.from C) i (i ≫ f) (f ≫ terminal.from C) f g₁)
    (h₂ : IsHomotopicRelOver (terminal.from C) i (i ≫ f) (f ≫ terminal.from C) f g₂) :
    IsHomotopicRelOver (terminal.from C) i (i ≫ g₁) (g₁ ≫ terminal.from C) g₁ g₂ := by
  have hr := h₁.restrict_tgt
  have eqv := isHomotopicRelOver_iff_of_isTerminal
    (A := A) (B := B) (terminal.from C) terminalIsTerminal
  obtain ⟨H₁, hs₁, ht₁, hR₁, hV₁⟩ := (eqv i _ _ f g₁).1 h₁
  obtain ⟨H₂, hs₂, ht₂, hR₂, hV₂⟩ := (eqv i _ _ f g₂).1 h₂
  have heq {H : B ⊗ Δ[1] ⟶ C} (hv : ∀ x, Nonempty (Edge.mk' (cylinderEdge H x)).InvStruct) :
      IsEquivalenceCylinder H :=
    (isEquivalenceCylinder_iff H).2 fun x ↦
      (edge_mem_equivalenceCore_iff_isIso_homMk (Edge.mk' (cylinderEdge H x))).1
        (edge_mem_equivalenceCore_iff.2 (hv x))
  obtain ⟨H, heH, hs, ht, hR⟩ :=
    exists_relative_cylinder_of_common_source i H₁ H₂ (heq hV₁) (heq hV₂)
      (hs₁.trans hs₂.symm) (i ≫ f) hR₁ hR₂
  apply (eqv i _ _ g₁ g₂).2
  exact ⟨H, hs.trans ht₁, ht.trans ht₂, hR.trans (congrArg (fst A Δ[1] ≫ ·) hr.symm),
    fun x ↦ edge_mem_equivalenceCore_iff.1 ((edge_mem_equivalenceCore_iff_isIso_homMk
      (Edge.mk' (cylinderEdge H x))).2 ((isEquivalenceCylinder_iff H).1 heH x))⟩

/-- Homotopy over the point relative to a simplicial subobject is symmetric. -/
theorem IsHomotopicRelOver.symm_terminal {A B C : SSet.{u}} [C.Quasicategory]
    {i : A ⟶ B} [Mono i] {f g : B ⟶ C}
    (h : IsHomotopicRelOver (terminal.from C) i (i ≫ f) (f ≫ terminal.from C) f g) :
    IsHomotopicRelOver (terminal.from C) i (i ≫ g) (g ≫ terminal.from C) g f :=
  homotopicRel_terminal_common_source h (IsHomotopicRelOver.refl _ _ _)

/-- Homotopy over the point relative to a simplicial subobject is transitive. -/
theorem IsHomotopicRelOver.trans_terminal {A B C : SSet.{u}} [C.Quasicategory]
    {i : A ⟶ B} [Mono i] {f g h : B ⟶ C}
    (h₁ : IsHomotopicRelOver (terminal.from C) i (i ≫ f) (f ≫ terminal.from C) f g)
    (h₂ : IsHomotopicRelOver (terminal.from C) i (i ≫ g) (g ≫ terminal.from C) g h) :
    IsHomotopicRelOver (terminal.from C) i (i ≫ f) (f ≫ terminal.from C) f h :=
  homotopicRel_terminal_common_source h₁.symm_terminal h₂

/-- The inclusion into the next skeleton, with Mathlib's indexing. -/
abbrev skeletonInclusion (K : SSet.{u}) (n : ℕ) :
    (K.skeleton n : SSet.{u}) ⟶ K.skeleton (n + 1) :=
  Subcomplex.homOfLE (K.skeleton.monotone (Nat.le_succ n))

/-- Maps on the source's `n`-skeleton which extend to its `(n+1)`-skeleton.
Mathlib's skeleton index counts dimensions strictly below the index. -/
abbrev ExtendibleSkeletalDiagram (n : ℕ) (K C : SSet.{u}) :=
  { f : (K.skeleton (n + 1) : SSet.{u}) ⟶ C //
    ∃ g : (K.skeleton (n + 2) : SSet.{u}) ⟶ C, skeletonInclusion K (n + 1) ≫ g = f }

/-- The relative homotopy relation of HTT Notation 2.3.4.11 on extendible diagrams. -/
@[expose]
def ExtendibleSkeletalDiagram.Rel {n : ℕ} {K C : SSet.{u}} (f g : ExtendibleSkeletalDiagram n K C) : Prop :=
  IsHomotopicRelOver (terminal.from C) (skeletonInclusion K n)
    (skeletonInclusion K n ≫ f.val) (f.val ≫ terminal.from C) f.val g.val

/-- Relative homotopy gives an equivalence relation on the extendible diagrams. -/
def extendibleSkeletalDiagramSetoid (n : ℕ) (K C : SSet.{u}) [C.Quasicategory] :
    Setoid (ExtendibleSkeletalDiagram n K C) where
  r := ExtendibleSkeletalDiagram.Rel
  iseqv := ⟨fun f ↦ IsHomotopicRelOver.refl _ _ f.val,
    fun h ↦ IsHomotopicRelOver.symm_terminal h,
    fun h₁ h₂ ↦ IsHomotopicRelOver.trans_terminal h₁ h₂⟩

/-- The classes `[K,C]ₙ/∼` of HTT Notation 2.3.4.11. -/
abbrev SkeletalDiagramClasses (n : ℕ) (K C : SSet.{u}) [C.Quasicategory] :=
  Quotient (extendibleSkeletalDiagramSetoid n K C)

/-- Send an extendible diagram to its class under relative homotopy. -/
@[expose]
def ExtendibleSkeletalDiagram.classOf {n : ℕ} {K C : SSet.{u}} [C.Quasicategory]
    (f : ExtendibleSkeletalDiagram n K C) : SkeletalDiagramClasses n K C :=
  Quotient.mk _ f

/-- Equality of classes is precisely the relative homotopy relation. -/
theorem ExtendibleSkeletalDiagram.classOf_eq_iff {n : ℕ} {K C : SSet.{u}} [C.Quasicategory]
    (f g : ExtendibleSkeletalDiagram n K C) : f.classOf = g.classOf ↔ f.Rel g :=
  Quotient.eq

/-- The map of skeleta induced by a simplicial map. -/
def mapSkeleton {K L : SSet.{u}} (a : K ⟶ L) (j : ℕ) :
    (K.skeleton j : SSet.{u}) ⟶ L.skeleton j :=
  Subcomplex.lift ((K.skeleton j).ι ≫ a) (by
    rintro q _ ⟨x, rfl⟩
    exact (skeleton_le_preimage_skeleton a j) q x.prop)

@[reassoc]
theorem mapSkeleton_ι {K L : SSet.{u}} (a : K ⟶ L) (j : ℕ) :
    mapSkeleton a j ≫ (L.skeleton j).ι = (K.skeleton j).ι ≫ a :=
  Subcomplex.lift_ι _ _

theorem mapSkeleton_comm {K L : SSet.{u}} (a : K ⟶ L) (j : ℕ) :
    skeletonInclusion K j ≫ mapSkeleton a (j + 1) = mapSkeleton a j ≫ skeletonInclusion L j := by
  apply (cancel_mono (L.skeleton (j + 1)).ι).1
  simp only [Category.assoc, mapSkeleton_ι, Subcomplex.homOfLE_ι, Subcomplex.homOfLE_ι_assoc]

private theorem mapSkeleton_id (K : SSet.{u}) (j : ℕ) :
    mapSkeleton (𝟙 K) j = 𝟙 _ := by
  apply (cancel_mono (K.skeleton j).ι).1
  rw [mapSkeleton_ι, Category.comp_id, Category.id_comp]

private theorem mapSkeleton_comp {K L M : SSet.{u}} (a : K ⟶ L) (b : L ⟶ M) (j : ℕ) :
    mapSkeleton (a ≫ b) j = mapSkeleton a j ≫ mapSkeleton b j := by
  apply (cancel_mono (M.skeleton j).ι).1
  rw [mapSkeleton_ι, Category.assoc, mapSkeleton_ι, mapSkeleton_ι_assoc]

@[simp]
theorem mapSkeleton_app {K L : SSet.{u}} (a : K ⟶ L) (j : ℕ)
    (p : SimplexCategoryᵒᵖ) (x : (K.skeleton j : SSet.{u}).obj p) :
    ((mapSkeleton a j).app p x).val = a.app p x.val := by
  unfold mapSkeleton
  rfl

/-- An extendible diagram restricts along any map of simplicial shapes. -/
def ExtendibleSkeletalDiagram.restrict {n : ℕ} {K L C : SSet.{u}} (a : K ⟶ L)
    (f : ExtendibleSkeletalDiagram n L C) : ExtendibleSkeletalDiagram n K C := by
  refine ⟨mapSkeleton a (n + 1) ≫ f.val, ?_⟩
  obtain ⟨g, hg⟩ := f.prop
  refine ⟨mapSkeleton a (n + 2) ≫ g, ?_⟩
  rw [← Category.assoc, mapSkeleton_comm, Category.assoc, hg]

@[simp]
theorem ExtendibleSkeletalDiagram.restrict_val {n : ℕ} {K L C : SSet.{u}} (a : K ⟶ L)
    (f : ExtendibleSkeletalDiagram n L C) :
    (f.restrict a).val = mapSkeleton a (n + 1) ≫ f.val := by
  unfold ExtendibleSkeletalDiagram.restrict
  rfl

private theorem ExtendibleSkeletalDiagram.Rel.restrict {n : ℕ} {K L C : SSet.{u}}
    {f g : ExtendibleSkeletalDiagram n L C} (h : ExtendibleSkeletalDiagram.Rel f g)
    (a : K ⟶ L) : ExtendibleSkeletalDiagram.Rel (f.restrict a) (g.restrict a) := by
  unfold ExtendibleSkeletalDiagram.Rel at h ⊢
  change IsHomotopicRelOver (terminal.from C) (skeletonInclusion K n)
    (skeletonInclusion K n ≫ mapSkeleton a (n + 1) ≫ f.val)
    (mapSkeleton a (n + 1) ≫ f.val ≫ terminal.from C)
    (mapSkeleton a (n + 1) ≫ f.val) (mapSkeleton a (n + 1) ≫ g.val)
  rw [← Category.assoc (skeletonInclusion K n), mapSkeleton_comm, Category.assoc]
  exact h.precomp (mapSkeleton a (n + 1)) (mapSkeleton a n) (mapSkeleton_comm a n)

/-- Restriction of skeletal homotopy classes along a map of shapes. -/
def restrictSkeletalDiagramClasses {n : ℕ} {K L C : SSet.{u}} [C.Quasicategory] (a : K ⟶ L) :
    SkeletalDiagramClasses n L C → SkeletalDiagramClasses n K C :=
  Quotient.map (ExtendibleSkeletalDiagram.restrict a) (fun _ _ h ↦
    ExtendibleSkeletalDiagram.Rel.restrict h a)

@[simp]
theorem restrictSkeletalDiagramClasses_classOf {n : ℕ} {K L C : SSet.{u}} [C.Quasicategory]
    (a : K ⟶ L) (f : ExtendibleSkeletalDiagram n L C) :
    restrictSkeletalDiagramClasses a f.classOf = (f.restrict a).classOf := by
  unfold restrictSkeletalDiagramClasses
  rfl

@[simp]
theorem restrictSkeletalDiagramClasses_id {n : ℕ} {K C : SSet.{u}} [C.Quasicategory]
    (x : SkeletalDiagramClasses n K C) :
    restrictSkeletalDiagramClasses (𝟙 K) x = x := by
  refine Quotient.inductionOn x fun f ↦ ?_
  apply congrArg (Quotient.mk _)
  apply Subtype.ext
  change mapSkeleton (𝟙 K) (n + 1) ≫ f.val = f.val
  rw [mapSkeleton_id, Category.id_comp]

theorem restrictSkeletalDiagramClasses_comp {n : ℕ} {K L M C : SSet.{u}} [C.Quasicategory]
    (a : K ⟶ L) (b : L ⟶ M) (x : SkeletalDiagramClasses n M C) :
    restrictSkeletalDiagramClasses (a ≫ b) x =
      restrictSkeletalDiagramClasses a (restrictSkeletalDiagramClasses b x) := by
  refine Quotient.inductionOn x fun f ↦ ?_
  apply congrArg (Quotient.mk _)
  apply Subtype.ext
  change mapSkeleton (a ≫ b) (n + 1) ≫ f.val =
    mapSkeleton a (n + 1) ≫ mapSkeleton b (n + 1) ≫ f.val
  rw [mapSkeleton_comp, Category.assoc]

end

end HigherToposTheory
