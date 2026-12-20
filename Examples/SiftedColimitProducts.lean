module

import HigherToposTheory
import all HigherToposTheory.Chapter5.ColimitDiagramRestriction
import all LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory

/-!
# A moving binary product cone

The shape and target are the walking isomorphism. The first factor is the
identity diagram, which traverses its nonidentity edge. The second factor
is constant at the target vertex. The two evaluations of the binary cone
recover these particular factors.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open Opposite SSet HigherToposTheory LeanFormalizations.Quasicategories
open scoped Simplicial

noncomputable section

namespace SiftedColimitProductsExamples

private abbrev I := coherentIso.{0}
private abbrev P := binaryProductShape.{0}
private abbrev V := simplicialLeftCone P

private theorem terminalFibration : trivialKanFibrations (terminal.from I) := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  exact coherentIso.rlp_terminal_from

private theorem allColimits {X J : SSet.{0}} (h : trivialKanFibrations (terminal.from X))
    (c : simplicialRightCone J ⟶ X) : IsColimitDiagram c :=
  (isColimitDiagram_iff_isRelativeColimit_of_isTerminal terminalIsTerminal _ c).2
    (isRelativeColimitDiagram_of_trivialKanFibrations h c)

private theorem oppositeTerminalFibration : trivialKanFibrations (terminal.from I.op) := by
  let f := terminal.from I
  have hf := coherentIso.rlp_terminal_from.{0}
  have ho : trivialKanFibrations (SSet.opFunctor.map f) := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms]
    intro A B i hi
    let : Mono i := hi
    have hiOp : (MorphismProperty.monomorphisms SSet.{0}) (SSet.opFunctor.map i) :=
      inferInstanceAs (Mono (SSet.opEquivalence.{0}.functor.map i))
    have h₁ : HasLiftingProperty (SSet.opFunctor.map i) f := hf _ hiOp
    have h₂ := (SSet.opEquivalence.{0}.functor.hasLiftingProperty_iff_of_isEquivalence
      (SSet.opFunctor.map i) f).2 h₁
    let e : Arrow.mk (SSet.opFunctor.map (SSet.opFunctor.map i)) ≅ Arrow.mk i :=
      Arrow.isoMk (SSet.opEquivalence.{0}.counitIso.app A)
        (SSet.opEquivalence.{0}.counitIso.app B)
        (SSet.opEquivalence.{0}.counitIso.hom.naturality i).symm
    exact (HasLiftingProperty.iff_of_arrow_iso_left e (SSet.opFunctor.map f)).1 h₂
  let hT : IsTerminal (⊤_ SSet.{0}).op :=
    terminalIsTerminal.isTerminalObj SSet.opFunctor
  let e := hT.uniqueUpToIso terminalIsTerminal
  have h := trivialKanFibrations.comp_mem _ _ ho (trivialKanFibrations.of_isIso e.hom)
  simpa only [terminalIsTerminal.hom_ext (SSet.opFunctor.map f ≫ e.hom) (terminal.from I.op)] using h

private theorem allLimits {J : SSet.{0}} (c : simplicialLeftCone J ⟶ I) : IsLimitDiagram c :=
  (isLimitDiagram_iff_isColimitDiagram_opposite c).2
    (allColimits oppositeTerminalFibration _)

private theorem siftedDiagonal : IsCofinal (lift (𝟙 I) (𝟙 I)) := by
  let f := terminal.from I
  have hP : trivialKanFibrations (fst I I) := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms]
    exact coherentIso.rlp_cylinder_fst I
  have hT : trivialKanFibrations (terminal.from (I ⊗ I)) := by
    have h := trivialKanFibrations.comp_mem _ _ hP terminalFibration
    rw [terminalIsTerminal.hom_ext (fst I I ≫ f) _] at h
    exact h
  have hT' : SimplicialMap.IsCategoricalEquivalence (terminal.from (I ⊗ I)) := by
    apply SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences
    apply categoricalEquivalence_of_rlp_monomorphisms
    rw [← trivialKanFibrations_eq_rlp_monomorphisms]
    exact hT
  apply (isCofinal_comp_iff_of_isCategoricalEquivalence _ hT').1
  rw [terminalIsTerminal.hom_ext (lift (𝟙 I) (𝟙 I) ≫ terminal.from (I ⊗ I)) f]
  exact isCofinal_of_isCategoricalEquivalence
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      (categoricalEquivalence_of_rlp_monomorphisms coherentIso.rlp_terminal_from))

private theorem x₀_ne_x₁ : coherentIso.x₀.{0} ≠ coherentIso.x₁.{0} := by
  intro h
  have hh := congrArg (fun a : I _⦋0⦌ ↦ a.obj 0) h
  exact (by decide : WalkingIso.zero ≠ WalkingIso.one) hh

private theorem feet_distinct : binaryProductFoot.{0} false ≠ binaryProductFoot.{0} true := by
  intro h
  let j := simplicialLeftConeDiagram.app P
  let : Mono j := LeanFormalizations.Quasicategories.mono_inr (Δ[0] : SSet.{0}) P
  have h' : (coprod.inl : (Δ[0] : SSet.{0}) ⟶ P) ≫ j = coprod.inr ≫ j :=
    SSet.yonedaEquiv.injective h
  have h'' := (cancel_mono j).1 h'
  let b : P ⟶ I := coprod.desc (SSet.const coherentIso.x₀) (SSet.const coherentIso.x₁)
  have hh := congrArg (fun k : (Δ[0] : SSet.{0}) ⟶ P ↦ SSet.yonedaEquiv (k ≫ b)) h''
  simp only [b, coprod.inl_desc, coprod.inr_desc, SSet.yonedaEquiv_const] at hh
  exact x₀_ne_x₁ hh

private def label (z : (V ⊗ (I ⊗ I)) _⦋0⦌) : WalkingIso := by
  classical
  exact if (fst V (I ⊗ I)).app (op ⦋0⦌) z = binaryProductFoot true then
    ((snd V (I ⊗ I) ≫ snd I I).app (op ⦋0⦌) z).obj 0
  else
    ((snd V (I ⊗ I) ≫ fst I I).app (op ⦋0⦌) z).obj 0

private def family : I ⊗ I ⟶ (ihom V).obj I :=
  curry ((coherentIso.homEquivVertices _).symm label)

private theorem constant_vertex {A B : SSet.{0}} (y : B _⦋0⦌) (z : A _⦋0⦌) :
    (SSet.const y : A ⟶ B).app (op ⦋0⦌) z = y := by
  change B.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y = y
  rw [SimplexCategory.const_eq_id, op_id, B.map_id_apply]

private theorem family_foot (i : Bool) :
    family ≫ evalAtVertex (binaryProductFoot i) I = if i then snd I I else fst I I := by
  classical
  rw [comp_evalAtVertex, family, uncurry_curry]
  apply (coherentIso.homEquivVertices _).injective
  funext z
  rw [coherentIso.homEquivVertices_comp_apply, Equiv.apply_symm_apply]
  let l : I ⊗ I ⟶ V ⊗ (I ⊗ I) := lift (SSet.const (binaryProductFoot i)) (𝟙 _)
  change (if ((l ≫ fst V (I ⊗ I)).app (op ⦋0⦌) z) = binaryProductFoot true then
    ((l ≫ snd V (I ⊗ I) ≫ snd I I).app (op ⦋0⦌) z).obj 0 else
    ((l ≫ snd V (I ⊗ I) ≫ fst I I).app (op ⦋0⦌) z).obj 0) = _
  rw [lift_fst, ← Category.assoc l, ← Category.assoc l, lift_snd,
    Category.id_comp, Category.id_comp, constant_vertex]
  cases i
  · rw [ite_eq_right feet_distinct]
    rfl
  · rw [ite_eq_left rfl]
    rfl

private def movingCone : V ⟶ (ihom I).obj I :=
  pointwiseBinaryProductCone family (𝟙 I) (SSet.const coherentIso.x₁)

example : functorSimplicialSetVertexEquiv I I
    (movingCone.app (op ⦋0⦌) (binaryProductFoot false)) = 𝟙 I :=
  pointwiseBinaryProductCone_foot family _ _ false (family_foot false)

example : functorSimplicialSetVertexEquiv I I
    (movingCone.app (op ⦋0⦌) (binaryProductFoot true)) = SSet.const coherentIso.x₁ :=
  pointwiseBinaryProductCone_foot family _ _ true (family_foot true)

example : ¬ ∃ x : I _⦋0⦌, (𝟙 I : I ⟶ I) = SSet.const x := by
  rintro ⟨x, hx⟩
  have he (a : I _⦋0⦌) : a = x := by
    have hh := congrArg (fun m : I ⟶ I ↦ m.app (op ⦋0⦌) a) hx
    simpa [SSet.const_app] using hh
  exact x₀_ne_x₁ ((he _).trans (he _).symm)

private theorem preserved_moving_cone {s : functorSimplicialSet I I ⟶ (colimitDiagrams I I : SSet.{0})}
    (hs : s ≫ colimitDiagramRestriction I I = 𝟙 _) :
    IsLimitDiagram (movingCone ≫ colimitFunctorFromSection s) := by
  have hcol (p : I ⟶ I) : ∃ c : simplicialRightCone I ⟶ I,
      simplicialRightConeDiagram.app I ≫ c = p ∧ IsColimitDiagram c := by
    let j := simplicialRightConeDiagram.app I
    have hmono : Mono j := mono_rightConeInclusion I
    let sq : CommSq p j (terminal.from I) (terminal.from (simplicialRightCone I)) :=
      ⟨terminalIsTerminal.hom_ext _ _⟩
    let _ := coherentIso.rlp_terminal_from j hmono
    exact ⟨sq.lift, sq.fac_left, allColimits terminalFibration _⟩
  have hb (z : (I ⊗ I) _⦋0⦌) : IsLimitDiagram
      (functorSimplicialSetVertexEquiv V I (family.app (op ⦋0⦌) z)) :=
    allLimits _
  let t : simplicialLeftCone (⊥_ SSet.{0}) ⟶ I := SSet.const coherentIso.x₁
  have h := colimitFunctorFromSection_preservesFiniteProducts_of_sifted
    ⟨coherentIso.x₀⟩ siftedDiagonal hcol t (allLimits t) family
    (family_foot false) (family_foot true) hb
    (fun _ _ _ ↦ allColimits terminalFibration _) (fun _ _ _ ↦ allColimits terminalFibration _) hs
  exact h.2 movingCone (isLimitDiagram_pointwiseBinaryProductCone family hb _ _)

example : ∃ s : functorSimplicialSet I I ⟶ (colimitDiagrams I I : SSet.{0}),
    s ≫ colimitDiagramRestriction I I = 𝟙 _ ∧
      IsLimitDiagram (movingCone ≫ colimitFunctorFromSection s) := by
  let j := simplicialRightConeDiagram.app I
  let : Mono j := mono_rightConeInclusion I
  let sq : CommSq (𝟙 I) j (terminal.from I) (terminal.from (simplicialRightCone I)) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  let _ := coherentIso.rlp_terminal_from j inferInstance
  let r := sq.lift
  have hr : j ≫ r = 𝟙 I := sq.fac_left
  let g : functorSimplicialSet I I ⟶ functorSimplicialSet (simplicialRightCone I) I :=
    (pre r).app I
  have hg : Subcomplex.range g ≤ colimitDiagrams I I := by
    rintro d z ⟨_, rfl⟩
    exact (mem_colimitDiagrams _).2 (fun _ ↦ allColimits terminalFibration _)
  let s := Subcomplex.lift g hg
  have hs : s ≫ colimitDiagramRestriction I I = 𝟙 _ := by
    unfold colimitDiagramRestriction
    change s ≫ (colimitDiagrams I I).ι ≫ (pre j).app I = 𝟙 _
    rw (config := {transparency := .default}) [← Category.assoc,
      show s ≫ (colimitDiagrams I I).ι = g from Subcomplex.lift_ι g hg]
    change (pre r).app I ≫ (pre j).app I = 𝟙 ((ihom I).obj I)
    apply uncurry_injective
    rw (config := {transparency := .default})
      [uncurry_pre_app, ← Category.id_comp ((pre r).app I), uncurry_pre_app,
        ← Category.assoc, ← MonoidalCategory.comp_whiskerRight, hr,
        MonoidalCategory.id_whiskerRight, Category.id_comp]
  exact ⟨s, hs, preserved_moving_cone hs⟩

end SiftedColimitProductsExamples
