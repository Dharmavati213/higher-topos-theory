module

import HigherToposTheory.Chapter4.GeneralLeftKanFactorizationChoice
import HigherToposTheory.Chapter4.RelativeColimits
import LeanFormalizations.Quasicategories.CoherentCylinder
import LeanFormalizations.Quasicategories.UndercategoryRelativeTrivialFibration

/-!
A cylinder diagram sends time zero and time one to different vertices of the
walking coherent isomorphism. The same diagram descends along two prescribed
embeddings obtained by inserting its two vertices in a new product factor. Each
embedding misses a vertex of the strict zero fiber, where the resulting diagram
still satisfies the pointwise colimit condition.
-/

open CategoryTheory CartesianMonoidalCategory HigherToposTheory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
  (rlp_monomorphisms_joinExtensionsRelativeComparison_of_rlp_monomorphisms)
open scoped Simplicial CategoryTheory.Prod

namespace GeneralLeftKanFactorizationChoiceExamples

noncomputable section

universe u

private abbrev I := (Δ[1] : SSet.{u})
private abbrev W := I.{u} ⊗ I.{u}
private abbrev Q := W.{u} ⊗ coherentIso.{u}
private abbrev δ : I.{u} ⟶ I.{u} := 𝟙 _

private instance : IsIso (LeftExtensionCylinder.prismIn δ.{u}) :=
  (LeftExtensionCylinder.isPushout δ).isIso_inl_of_isIso

private def edge : I.{u} ⟶ coherentIso.{u} := yonedaEquiv.symm coherentIso.hom.edge

private def F : LeftExtensionCylinder δ.{u} ⟶ coherentIso.{u} :=
  LeftExtensionCylinder.projection δ ≫ edge

private def fromCylinder : LeftExtensionCylinder δ.{u} ⟶ W.{u} :=
  inv (LeftExtensionCylinder.prismIn δ)

private instance : IsIso fromCylinder.{u} := by
  dsimp [fromCylinder]
  infer_instance

private theorem coherentIso_cone_colimit {X : SSet.{u}}
    (c : simplicialJoin X Δ[0] ⟶ coherentIso.{u}) : IsColimitDiagram c := by
  let i := simplicialJoinInl X (Δ[0] : SSet.{u})
  let e := simplicialJoinRightUnitIso (Subcomplex.isInitialBot (X := (Δ[0] : SSet.{u}))) X
  let j := (⊥ : Subcomplex (Δ[0] : SSet.{u})).ι
  have h : i = e.hom ≫ simplicialJoinBifunctor.map (𝟙 X ×ₘ j) := by
    rw [simplicialJoinRightUnitIso_hom, simplicialJoinInl_naturality, Category.id_comp]
  let : Mono i := by
    rw [h]
    let : Mono (simplicialJoinBifunctor.map (𝟙 X ×ₘ j)) := simplicialJoin_map_mono (𝟙 X) j
    infer_instance
  apply (isRelativeColimitDiagram_terminal_iff c).1
  apply (isRelativeColimitDiagram_iff_shared (terminal.from coherentIso) c).2
  exact rlp_monomorphisms_joinExtensionsRelativeComparison_of_rlp_monomorphisms i c _
    coherentIso.rlp_terminal_from

private def factorization : LeftKanExtension.Factorization F.{u} where
  shape := W
  quasicategory := quasicategory_of_innerFibration (snd I I)
  projection := snd I I
  fromCylinder := fromCylinder
  categoricalEquivalence := categoricalEquivalences.of_isIso _
  overInterval := by
    apply (cancel_epi (LeftExtensionCylinder.prismIn δ)).1
    simp [fromCylinder]
  diagram := snd I I ≫ edge
  fac := by
    apply (cancel_epi (LeftExtensionCylinder.prismIn δ)).1
    simp [F, fromCylinder]
  isLeftKan := fun _ ↦ coherentIso_cone_colimit _

private def projection : Q.{u} ⟶ I.{u} := fst W coherentIso ≫ snd I I

private def comparison (v : coherentIso.{u} _⦋0⦌) : LeftExtensionCylinder δ.{u} ⟶ Q.{u} :=
  fromCylinder ≫ lift (𝟙 W.{u}) (SSet.const v)

private theorem comparison_fst (v : coherentIso.{u} _⦋0⦌) :
    comparison v ≫ fst W coherentIso = fromCylinder := by
  rw [comparison, Category.assoc, lift_fst, Category.comp_id]

private instance (v : coherentIso.{u} _⦋0⦌) : Mono (comparison v) := by
  have : Mono (comparison v ≫ fst W coherentIso) := by
    rw [comparison_fst]
    infer_instance
  exact mono_of_mono (comparison v) (fst W coherentIso)

private theorem comparison_over (v : coherentIso.{u} _⦋0⦌) :
    comparison v ≫ projection = LeftExtensionCylinder.projection δ := by
  rw [projection, ← Category.assoc, comparison_fst]
  exact factorization.overInterval

private theorem comparison_categoricalEquivalence (v : coherentIso.{u} _⦋0⦌) :
    categoricalEquivalences (comparison v) :=
  categoricalEquivalences.comp_mem _ _ factorization.categoricalEquivalence
    (coherentIso.categoricalEquivalence_cylinder_endpoint W v)

private def vertex (v : coherentIso.{u} _⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ Q.{u} :=
  lift (lift LeftKanExtension.zeroEndpoint LeftKanExtension.zeroEndpoint) (SSet.const v)

private theorem vertex_over (v : coherentIso.{u} _⦋0⦌) :
    vertex v ≫ projection = LeftKanExtension.zeroEndpoint := by
  simp [vertex, projection, ← Category.assoc]

private theorem misses_vertex {a b : coherentIso.{u} _⦋0⦌} (hne : a ≠ b) :
    ¬ ∃ x : (Δ[0] : SSet.{u}) ⟶ LeftExtensionCylinder δ.{u}, x ≫ comparison a = vertex b := by
  rintro ⟨x, hx⟩
  have h := congrArg (· ≫ snd W coherentIso) hx
  have ev : (SSet.const a : (Δ[0] : SSet.{u}) ⟶ coherentIso) = SSet.const b := by
    simpa only [comparison, vertex, Category.assoc, lift_snd, SSet.comp_const] using h
  apply hne
  simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv ev

private theorem descent_at_omitted_vertex {a b : coherentIso.{u} _⦋0⦌} (hne : a ≠ b) :
    (¬ ∃ x : (Δ[0] : SSet.{u}) ⟶ LeftExtensionCylinder δ.{u}, x ≫ comparison a = vertex b) ∧
    ∃ G : Q.{u} ⟶ coherentIso.{u}, comparison a ≫ G = F ∧
      LeftKanExtension.IsLeftKanFromZeroFiber projection G ∧
      IsColimitDiagram (LeftKanExtension.zeroFiberCone projection G (SSet.yonedaEquiv (vertex b))) := by
  let : W.{u}.Quasicategory := factorization.quasicategory
  let : Q.{u}.Quasicategory := quasicategory_of_innerFibration (snd W coherentIso)
  obtain ⟨G, hG, hKan⟩ := IsLeftKanExtensionAlong.exists_factorization_diagram ⟨factorization⟩
    projection (comparison a) (comparison_categoricalEquivalence a) (comparison_over a)
  exact ⟨misses_vertex hne, G, hG, hKan, hKan _⟩

example : (LeftExtensionCylinder.sourceIn δ.{u} ≫ F ≠ LeftExtensionCylinder.targetIn δ ≫ F) ∧
    vertex coherentIso.x₀ ≫ projection = LeftKanExtension.zeroEndpoint ∧
    vertex coherentIso.x₁ ≫ projection = LeftKanExtension.zeroEndpoint ∧
    ∃ G₀ G₁ : Q.{u} ⟶ coherentIso.{u},
      comparison coherentIso.x₀.{u} ≠ comparison coherentIso.x₁ ∧
      comparison coherentIso.x₀ ≫ G₀ = F ∧ comparison coherentIso.x₁ ≫ G₁ = F ∧
      IsColimitDiagram (LeftKanExtension.zeroFiberCone projection G₀
        (SSet.yonedaEquiv (vertex coherentIso.x₁))) ∧
      IsColimitDiagram (LeftKanExtension.zeroFiberCone projection G₁
        (SSet.yonedaEquiv (vertex coherentIso.x₀))) := by
  have hx : coherentIso.x₀.{u} ≠ coherentIso.x₁ := fun h ↦
    (by decide : WalkingIso.zero.{u} ≠ WalkingIso.one) (congrArg nerveEquiv h)
  obtain ⟨_, G₀, hG₀, _, hcolim₀⟩ := descent_at_omitted_vertex hx
  obtain ⟨_, G₁, hG₁, _, hcolim₁⟩ := descent_at_omitted_vertex hx.symm
  refine ⟨?_, vertex_over _, vertex_over _, G₀, G₁, ?_, hG₀, hG₁, hcolim₀, hcolim₁⟩
  · intro h
    have hFace : (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ I.{u}) ≫ edge =
        stdSimplex.δ (0 : Fin 2) ≫ edge := by
      simpa only [F, ← Category.assoc, LeftExtensionCylinder.sourceIn_projection,
        LeftExtensionCylinder.targetIn_projection, SSet.comp_const, stdSimplex.δ_one_eq_const,
        stdSimplex.δ_zero_eq_const] using congrArg (stdSimplex.δ (1 : Fin 2) ≫ ·) h
    apply hx
    simpa only [edge, stdSimplex.δ_comp_yonedaEquiv_symm, coherentIso.hom.src_eq,
      coherentIso.hom.tgt_eq, Equiv.apply_symm_apply] using congrArg SSet.yonedaEquiv hFace
  · intro h
    apply misses_vertex hx
    let x := lift LeftKanExtension.zeroEndpoint LeftKanExtension.zeroEndpoint ≫
      LeftExtensionCylinder.prismIn δ.{u}
    refine ⟨x, (congrArg (x ≫ ·) h).trans ?_⟩
    apply CartesianMonoidalCategory.hom_ext
    · simp [x, comparison_fst, fromCylinder, vertex, Category.assoc]
    · simp [x, comparison, vertex, Category.assoc, SSet.comp_const, lift_snd]

end

end GeneralLeftKanFactorizationChoiceExamples
