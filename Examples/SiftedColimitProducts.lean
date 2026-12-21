module

import HigherToposTheory.Chapter1.SimplicialJoin
import HigherToposTheory.Chapter4.CofinalCategoricalEquivalences
import HigherToposTheory.Chapter4.OppositeLimitDiagrams
import HigherToposTheory.Chapter4.RelativeColimitBaseChange
import HigherToposTheory.Chapter4.RelativeColimits
import HigherToposTheory.Chapter5.SiftedColimitProducts
import LeanFormalizations.Quasicategories.CoherentCylinder
import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence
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

private theorem oppositeTerminalFibration_of {X : SSet.{0}}
    (h : trivialKanFibrations (terminal.from X)) : trivialKanFibrations (terminal.from X.op) := by
  let f := terminal.from X
  have hf := (trivialKanFibrations_eq_rlp_monomorphisms ▸ h)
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
  simpa only [terminalIsTerminal.hom_ext (SSet.opFunctor.map f ≫ e.hom) (terminal.from X.op)] using h

private theorem allLimits {J : SSet.{0}} (c : simplicialLeftCone J ⟶ I) : IsLimitDiagram c :=
  (isLimitDiagram_iff_isColimitDiagram_opposite c).2
    (allColimits (oppositeTerminalFibration_of terminalFibration) _)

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

-- Join the apex with each inclusion of the two-point shape separately.
private def footInclusion (i : Bool) : (Δ[0] : SSet.{0}) ⟶ P :=
  if i then coprod.inr else coprod.inl

private def projectionEdge (i : Bool) : (Δ[1] : SSet.{0}) ⟶ V :=
  (HigherToposTheory.simplicialJoinStdIso.{0} 0 0).inv ≫ simplicialLeftConeFunctor.map (footInclusion i)

private theorem projectionSource (i : Bool) :
    stdSimplex.δ (1 : Fin 2) ≫ projectionEdge i = simplicialLeftConePoint.app P := by
  have h : HigherToposTheory.simplicialJoinInl (Δ[0] : SSet.{0}) (Δ[0] : SSet.{0}) ≫
      (HigherToposTheory.simplicialJoinStdIso.{0} 0 0).hom = stdSimplex.δ (1 : Fin 2) := by
    rw [HigherToposTheory.simplicialJoinStdIso_inl 0 0]
    congr 1
    ext j
    fin_cases j
    rfl
  rw (config := {transparency := .default}) [← h, projectionEdge, Category.assoc, Iso.hom_inv_id_assoc]
  exact (simplicialLeftConePoint.naturality (footInclusion i)).symm.trans (Category.id_comp _)

private theorem projectionTarget (i : Bool) :
    stdSimplex.δ (0 : Fin 2) ≫ projectionEdge i =
      footInclusion i ≫ simplicialLeftConeDiagram.app P := by
  have h : HigherToposTheory.simplicialJoinInr (Δ[0] : SSet.{0}) (Δ[0] : SSet.{0}) ≫
      (HigherToposTheory.simplicialJoinStdIso.{0} 0 0).hom = stdSimplex.δ (0 : Fin 2) := by
    rw [HigherToposTheory.simplicialJoinStdIso_inr 0 0]
    congr 1
    ext j
    fin_cases j
    rfl
  rw (config := {transparency := .default}) [← h, projectionEdge, Category.assoc, Iso.hom_inv_id_assoc]
  exact (simplicialLeftConeDiagram.naturality (footInclusion i)).symm

private theorem originalTarget (i : Bool) :
    functorSimplicialSetVertexEquiv I I
      (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫
        (projectionEdge i ≫ movingCone))) = if i then SSet.const coherentIso.x₁ else 𝟙 I := by
  have ht := congrArg (fun f : (Δ[0] : SSet.{0}) ⟶ V ↦ f ≫ movingCone) (projectionTarget i)
  rw [Category.assoc] at ht
  have h := congrArg (fun f : (Δ[0] : SSet.{0}) ⟶ functorSimplicialSet I I ↦
    functorSimplicialSetVertexEquiv I I (SSet.yonedaEquiv f)) ht
  have hf : SSet.yonedaEquiv ((footInclusion i ≫ simplicialLeftConeDiagram.app P) ≫
      (movingCone : V ⟶ functorSimplicialSet I I)) =
      movingCone.app (op ⦋0⦌) (binaryProductFoot i) :=
    SSet.yonedaEquiv_comp (footInclusion i ≫ simplicialLeftConeDiagram.app P)
      (movingCone : V ⟶ functorSimplicialSet I I)
  exact h.trans ((congrArg (functorSimplicialSetVertexEquiv I I) hf).trans
    (pointwiseBinaryProductCone_foot family _ _ i (family_foot i)))

theorem originalProjections :
    (stdSimplex.δ (1 : Fin 2) ≫ (projectionEdge false ≫ movingCone) =
      stdSimplex.δ (1 : Fin 2) ≫ (projectionEdge true ≫ movingCone)) ∧
    (functorSimplicialSetVertexEquiv I I
      (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ (projectionEdge false ≫ movingCone))) = 𝟙 I) ∧
    (functorSimplicialSetVertexEquiv I I
      (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ (projectionEdge true ≫ movingCone))) =
        SSet.const coherentIso.x₁) := by
  refine ⟨?_, originalTarget false, originalTarget true⟩
  simp only [← Category.assoc, projectionSource]

private theorem moving_ne_constant : (𝟙 I : I ⟶ I) ≠ SSet.const coherentIso.x₁ := by
  intro h
  have hh := congrArg (fun m : I ⟶ I ↦ m.app (op ⦋0⦌) coherentIso.x₀) h
  exact x₀_ne_x₁ (by simpa only [NatTrans.id_app, types_id_apply, constant_vertex] using hh)

theorem originalProjections_ne :
    projectionEdge false ≫ movingCone ≠ projectionEdge true ≫ movingCone := by
  intro h
  apply moving_ne_constant
  exact originalProjections.2.1.symm.trans
    ((congrArg (fun e : (Δ[1] : SSet.{0}) ⟶ (ihom I).obj I ↦
      functorSimplicialSetVertexEquiv I I (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ e))) h).trans
      originalProjections.2.2)

private def originalTerminalCone : simplicialLeftCone (⊥_ SSet.{0}) ⟶ (ihom I).obj I :=
  SSet.const ((functorSimplicialSetVertexEquiv I I).symm (SSet.const coherentIso.x₀))

private theorem originalTerminalLimit : IsLimitDiagram originalTerminalCone := by
  let H := ihom I
  have hmap : trivialKanFibrations (H.map (terminal.from I)) := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms]
    intro A B i hi
    let : Mono i := hi
    exact (Adjunction.hasLiftingProperty_iff (ihom.adjunction I) i (terminal.from I)).1
      (coherentIso.rlp_terminal_from ((tensorLeft I).map i) inferInstance)
  let e := (terminalIsTerminal.isTerminalObj H).uniqueUpToIso terminalIsTerminal
  have h := trivialKanFibrations.comp_mem _ _ hmap (trivialKanFibrations.of_isIso e.hom)
  have hF : trivialKanFibrations (terminal.from (H.obj I)) := by
    rw [terminalIsTerminal.hom_ext (H.map (terminal.from I) ≫ e.hom) _] at h
    exact h
  exact (isLimitDiagram_iff_isColimitDiagram_opposite originalTerminalCone).2
    (allColimits (oppositeTerminalFibration_of hF) _)

example : ∃ s : functorSimplicialSet I I ⟶ (colimitDiagrams I I : SSet.{0}),
    s ≫ colimitDiagramRestriction I I = 𝟙 _ ∧
      IsLimitDiagram (movingCone ≫ colimitFunctorFromSection s) ∧
      IsLimitDiagram (originalTerminalCone ≫ colimitFunctorFromSection s) := by
  have hcol (p : I ⟶ I) : ∃ c : simplicialRightCone I ⟶ I,
      simplicialRightConeDiagram.app I ≫ c = p ∧ IsColimitDiagram c := by
    let j := simplicialRightConeDiagram.app I
    have hmono : Mono j := mono_rightConeInclusion I
    let sq : CommSq p j (terminal.from I) (terminal.from (simplicialRightCone I)) :=
      ⟨terminalIsTerminal.hom_ext _ _⟩
    let _ := coherentIso.rlp_terminal_from j hmono
    exact ⟨sq.lift, sq.fac_left, allColimits terminalFibration _⟩
  have hprod (d : P ⟶ I) : ∃ c : V ⟶ I,
      simplicialLeftConeDiagram.app P ≫ c = d ∧ IsLimitDiagram c := by
    let j := simplicialLeftConeDiagram.app P
    have hj : Mono j := LeanFormalizations.Quasicategories.mono_inr (Δ[0] : SSet.{0}) P
    let sq : CommSq d j (terminal.from I) (terminal.from V) :=
      ⟨terminalIsTerminal.hom_ext _ _⟩
    let _ := coherentIso.rlp_terminal_from j hj
    exact ⟨sq.lift, sq.fac_left, allLimits _⟩
  have hb : IsBinaryProductFamily family :=
    ⟨family_foot false, family_foot true, fun _ ↦ allLimits _⟩
  have hsep : BinaryProductPreservesColimitsSeparately I family :=
    ⟨fun _ _ _ ↦ allColimits terminalFibration _, fun _ _ _ ↦ allColimits terminalFibration _⟩
  have hsep' := (binaryProductPreservesColimitsSeparately_iff hb
    (isBinaryProductFamily_binaryProductFamily hprod)).1 hsep
  let t : simplicialLeftCone (⊥_ SSet.{0}) ⟶ I := SSet.const coherentIso.x₁
  obtain ⟨s, hs, hterminal, hbinary⟩ := exists_colimitFunctor_preservesFiniteProducts_of_sifted
    ⟨coherentIso.x₀⟩ siftedDiagonal hcol ⟨t, allLimits t⟩ hprod hsep'
  exact ⟨s, hs, hbinary movingCone (isLimitDiagram_pointwiseBinaryProductCone family hb.isLimit _ _),
    hterminal originalTerminalCone originalTerminalLimit⟩

end SiftedColimitProductsExamples
