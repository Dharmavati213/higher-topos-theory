module

public import HigherToposTheory.Chapter1.HomotopyGroupoids
public import HigherToposTheory.Chapter2.OneSidedFibrationDuality
public import LeanFormalizations.Quasicategories.KanReplacement
public import LeanFormalizations.Quasicategories.LeftFibrationTransportFunctor

/-!
# Edge transport for left fibrations

Let `q : X ⟶ S` be a left fibration. Its strict fiber `X_s = X ×_S {s}` over
each vertex `s` is a Kan complex. For an edge `f : s ⟶ s'` of `S`, a solution
`P : Δ¹ × X_s ⟶ X` over `f` of the lifting problem starting at the inclusion
`{0} × X_s ⊆ X` restricts at `1` to a map `f_! : X_s ⟶ X_{s'}`
([HTT p. 58](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=76), April 9,
2017, PDF p. 76). The Lean statements put the fiber first, as in Mathlib's
cylinder `X_s ⊗ Δ[1]` with its endpoint inclusions `ι₀` and `ι₁`.

The homotopy category `H` of spaces is modelled by the shared
`KanHomotopyCategory`: its objects are Kan complexes and its morphisms are
ordinary simplicial homotopy classes. This is the model used for `H` elsewhere
in the Book, through `toKanHomotopyCategory`.

* [HTT Lemma 2.1.1.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=76)
  (printed p. 58). `leftFibrationTransport` is the functor
  `hS ⥤ H`, `s ↦ X_s`, `f ↦ f_!`. It is the shared
  `leftFibrationTransportFunctor`. The homotopy class of `f_!` does not depend
  on the solution `P`. The characterization of `f_!` in the source proof is
  `homotopic_comp_transport_iff_exists_family`. Identities go to identities, and a
  2-simplex of `S` gives the composition law.
* [HTT Proposition 2.1.3.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=84)
  (printed p. 66). A left fibration is a Kan fibration exactly when every
  `f_!` is an isomorphism in `H`, equivalently when every representative of
  `f_!` has a simplicial homotopy inverse. The core is the shared
  `fibration_iff_edgeTransport_homotopyInverse`, stated for sections over an
  arbitrary map `Δ[1] ⟶ S`.
* [HTT Lemma 2.1.3.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=84)
  (printed p. 66). A left fibration between Kan complexes that is a homotopy
  equivalence is surjective on vertices. The proof only uses the homotopy
  `r ≫ p ≃ 𝟙` given by a simplicial homotopy inverse `r`, so the general form
  needs no Kan hypotheses.
* [HTT Remark 2.1.3.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=86)
  (printed p. 68), second sentence: when `hS` is a groupoid, in particular when
  `S` is a Kan complex, every left fibration over `S` is a Kan fibration.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MorphismProperty Opposite
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories LeanFormalizations.Quasicategories.KanHomotopyCategory
open SSet (Edge yonedaEquiv ι₀ ι₁)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

/-! ### HTT Lemma 2.1.1.4 -/

/-- HTT Lemma 2.1.1.4. A left fibration `q : X ⟶ S` determines a functor from the
homotopy category `hS` to the homotopy category `H` of spaces, modelled by
Kan complexes and simplicial homotopy classes. A vertex `s` goes to the strict
fiber `X_s` and an edge `f` goes to the class of the transport `f_!`. -/
@[expose]
def leftFibrationTransport {X S : SSet.{u}} (q : X ⟶ S) (hq : IsLeftFibration q) :
    S.HomotopyCategory ⥤ KanHomotopyCategory.{u} :=
  leftFibrationTransportFunctor q ((isLeftFibration_iff_leftFibrations q).1 hq)

/-- The transport functor sends a vertex `s` to the strict fiber `X_s`. -/
@[simp]
theorem leftFibrationTransport_obj_mk {X S : SSet.{u}} (q : X ⟶ S) (hq : IsLeftFibration q)
    (s : S _⦋0⦌) :
    (leftFibrationTransport q hq).obj (.mk s) =
      vertexFiber q ((isLeftFibration_iff_leftFibrations q).1 hq) (yonedaEquiv.symm s) :=
  rfl

/-- The Kan complex underlying the image of `s` is the strict pullback of `q`
along `s`. -/
theorem leftFibrationTransport_obj_mk_obj {X S : SSet.{u}} (q : X ⟶ S)
    (hq : IsLeftFibration q) (s : S _⦋0⦌) :
    ((leftFibrationTransport q hq).obj (.mk s)).obj = pullback q (yonedaEquiv.symm s) :=
  rfl

/-- On an edge the transport functor is the shared transport class. -/
@[simp]
theorem leftFibrationTransport_map_homMk {X S : SSet.{u}} (q : X ⟶ S) (hq : IsLeftFibration q)
    {x y : S _⦋0⦌} (e : Edge x y) :
    (leftFibrationTransport q hq).map (homMk e) =
      transportOnEdge q ((isLeftFibration_iff_leftFibrations q).1 hq) e :=
  leftFibrationTransportFunctor_map_homMk q _ e

/-- Identity edges give identity transport (HTT Lemma 2.1.1.4). -/
theorem leftFibrationTransport_map_homMk_id {X S : SSet.{u}} (q : X ⟶ S)
    (hq : IsLeftFibration q) (x : S _⦋0⦌) :
    (leftFibrationTransport q hq).map (homMk (Edge.id x)) = 𝟙 _ := by
  rw [SSet.HomotopyCategory.homMk_id, CategoryTheory.Functor.map_id]

/-- A 2-simplex with boundary `f`, `g`, `h` gives `h_! = g_! ∘ f_!` in `H`
(HTT Lemma 2.1.1.4). -/
theorem leftFibrationTransport_map_homMk_comp {X S : SSet.{u}} (q : X ⟶ S)
    (hq : IsLeftFibration q) {x₀ x₁ x₂ : S _⦋0⦌} {e₀₁ : Edge x₀ x₁} {e₁₂ : Edge x₁ x₂}
    {e₀₂ : Edge x₀ x₂} (t : Edge.CompStruct e₀₁ e₁₂ e₀₂) :
    (leftFibrationTransport q hq).map (homMk e₀₁) ≫ (leftFibrationTransport q hq).map (homMk e₁₂) =
      (leftFibrationTransport q hq).map (homMk e₀₂) := by
  rw [← Functor.map_comp, SSet.HomotopyCategory.homMk_comp_homMk t]

/-! #### Families over an edge and sections -/

private theorem ι₀_braiding (K : SSet.{u}) :
    ι₀ ≫ (β_ K Δ[1]).hom =
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 K) ≫
        SSet.stdSimplex.δ (1 : Fin 2) ▷ K := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [SSet.ι₀, SSet.stdSimplex.δ_one_eq_const, SSet.comp_const]
  · simp [SSet.ι₀]

private theorem ι₁_braiding (K : SSet.{u}) :
    ι₁ ≫ (β_ K Δ[1]).hom =
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 K) ≫
        SSet.stdSimplex.δ (0 : Fin 2) ▷ K := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [SSet.ι₁, SSet.stdSimplex.δ_zero_eq_const, SSet.comp_const]
  · simp [SSet.ι₁]

/-- Two maps into a strict vertex fiber agree when they agree in the total space. -/
private theorem fiber_hom_ext {X S K : SSet.{u}} (q : X ⟶ S) (v : (Δ[0] : SSet.{u}) ⟶ S)
    {a b : K ⟶ pullback q v} (h : a ≫ pullback.fst q v = b ≫ pullback.fst q v) : a = b :=
  pullback.hom_ext h (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- Evaluation of a family of lifts at the endpoints of the edge is the
restriction of the corresponding cylinder `K ⊗ Δ[1] ⟶ X`. -/
private theorem family_endpoints {X S K : SSet.{u}} (q : X ⟶ S) {x y : S _⦋0⦌} (e : Edge x y)
    (c : K ⟶ sectionSpace q (yonedaEquiv.symm e.edge)) :
    (c ≫ edgeSourceEvaluation q e) ≫ pullback.fst q (yonedaEquiv.symm x) =
        ι₀ ≫ (β_ K Δ[1]).hom ≫ (sectionSpaceHomEquiv q _ K c).val ∧
      (c ≫ edgeTargetEvaluation q e) ≫ pullback.fst q (yonedaEquiv.symm y) =
        ι₁ ≫ (β_ K Δ[1]).hom ≫ (sectionSpaceHomEquiv q _ K c).val := by
  constructor
  · rw [Category.assoc, edgeSourceEvaluation_fst, edgeSectionEvaluationToTotal_comp,
      ← Category.assoc ι₀, ι₀_braiding, Category.assoc]
  · rw [Category.assoc, edgeTargetEvaluation_fst, edgeSectionEvaluationToTotal_comp,
      ← Category.assoc ι₁, ι₁_braiding, Category.assoc]

/-- A cylinder `K ⊗ Δ[1] ⟶ X` over an edge is a family of lifts of the edge. -/
private theorem exists_section_of_family {X S K : SSet.{u}} (q : X ⟶ S) {x y : S _⦋0⦌}
    (e : Edge x y) (P : K ⊗ Δ[1] ⟶ X) (hP : P ≫ q = snd K Δ[1] ≫ yonedaEquiv.symm e.edge) :
    ∃ c : K ⟶ sectionSpace q (yonedaEquiv.symm e.edge),
      (c ≫ edgeSourceEvaluation q e) ≫ pullback.fst q (yonedaEquiv.symm x) = ι₀ ≫ P ∧
      (c ≫ edgeTargetEvaluation q e) ≫ pullback.fst q (yonedaEquiv.symm y) = ι₁ ≫ P := by
  have hQ : ((β_ Δ[1] K).hom ≫ P) ≫ q = fst Δ[1] K ≫ yonedaEquiv.symm e.edge := by
    rw [Category.assoc, hP, CartesianMonoidalCategory.braiding_hom_snd_assoc]
  let c := (sectionSpaceHomEquiv q (yonedaEquiv.symm e.edge) K).symm ⟨_, hQ⟩
  have hc : (sectionSpaceHomEquiv q (yonedaEquiv.symm e.edge) K c).val = (β_ Δ[1] K).hom ≫ P := by
    simp only [c, Equiv.apply_symm_apply]
  obtain ⟨h₀, h₁⟩ := family_endpoints q e c
  refine ⟨c, ?_, ?_⟩
  · rw [h₀, hc, SymmetricCategory.symmetry_assoc]
  · rw [h₁, hc, SymmetricCategory.symmetry_assoc]

/-- A family of lifts of the edge is a cylinder `K ⊗ Δ[1] ⟶ X` over the edge. -/
private theorem exists_family_of_section {X S K : SSet.{u}} (q : X ⟶ S) {x y : S _⦋0⦌}
    (e : Edge x y) (c : K ⟶ sectionSpace q (yonedaEquiv.symm e.edge)) :
    ∃ P : K ⊗ Δ[1] ⟶ X, P ≫ q = snd K Δ[1] ≫ yonedaEquiv.symm e.edge ∧
      (c ≫ edgeSourceEvaluation q e) ≫ pullback.fst q (yonedaEquiv.symm x) = ι₀ ≫ P ∧
      (c ≫ edgeTargetEvaluation q e) ≫ pullback.fst q (yonedaEquiv.symm y) = ι₁ ≫ P := by
  obtain ⟨h₀, h₁⟩ := family_endpoints q e c
  refine ⟨(β_ K Δ[1]).hom ≫ (sectionSpaceHomEquiv q _ K c).val, ?_, h₀, h₁⟩
  rw [Category.assoc, (sectionSpaceHomEquiv q _ K c).property,
    CartesianMonoidalCategory.braiding_hom_fst_assoc]

/-- Source evaluation of a left fibration over an edge is a trivial Kan fibration. -/
private theorem rlp_monomorphisms_edgeSourceEvaluation' {X S : SSet.{u}} (q : X ⟶ S)
    (hq : leftFibrations q) {x y : S _⦋0⦌} (e : Edge x y) :
    (monomorphisms SSet.{u}).rlp (edgeSourceEvaluation q e) := by
  unfold edgeSourceEvaluation
  exact ((monomorphisms SSet.{u}).rlp).comp_mem _ _
    (rlp_monomorphisms_edgeSectionEvaluation_source q hq (yonedaEquiv.symm e.edge))
    (rlp_of_isIso _ _)

/-- HTT p. 58: the lifting problem defining `f_!` has a solution. There is a
cylinder `P : X_s ⊗ Δ[1] ⟶ X` over the edge which is the inclusion of the fiber
at `0`. Its restriction at `1` factors through the fiber over the target. -/
theorem exists_leftFibrationTransport_lift {X S : SSet.{u}} (q : X ⟶ S)
    (hq : IsLeftFibration q) {x y : S _⦋0⦌} (e : Edge x y) :
    ∃ (P : pullback q (yonedaEquiv.symm x) ⊗ Δ[1] ⟶ X)
      (b : pullback q (yonedaEquiv.symm x) ⟶ pullback q (yonedaEquiv.symm y)),
      P ≫ q = snd _ _ ≫ yonedaEquiv.symm e.edge ∧
      ι₀ ≫ P = pullback.fst q (yonedaEquiv.symm x) ∧
      b ≫ pullback.fst q (yonedaEquiv.symm y) = ι₁ ≫ P := by
  have hq' := (isLeftFibration_iff_leftFibrations q).1 hq
  obtain ⟨c, _, hc, _, _, _⟩ :=
    SSet.exists_coherentSection_of_rlp_monomorphisms
      (rlp_monomorphisms_edgeSourceEvaluation' q hq' e)
  obtain ⟨P, hP, h₀, h₁⟩ := exists_family_of_section q e c
  refine ⟨P, c ≫ edgeTargetEvaluation q e, hP, ?_, h₁⟩
  rw [← h₀, hc, Category.id_comp]

/-- HTT Lemma 2.1.1.4: `f_!` is well defined in `H`. For any solution
`P : X_s ⊗ Δ[1] ⟶ X` of the lifting problem over the edge `f` starting at the
inclusion of `X_s`, the restriction `b : X_s ⟶ X_{s'}` of `P` at `1` has the
homotopy class of the transport functor on `f`. -/
theorem leftFibrationTransport_map_homMk_eq_classOf {X S : SSet.{u}} (q : X ⟶ S)
    (hq : IsLeftFibration q) {x y : S _⦋0⦌} (e : Edge x y)
    (P : pullback q (yonedaEquiv.symm x) ⊗ Δ[1] ⟶ X)
    (hP : P ≫ q = snd _ _ ≫ yonedaEquiv.symm e.edge)
    (h₀ : ι₀ ≫ P = pullback.fst q (yonedaEquiv.symm x))
    (b : pullback q (yonedaEquiv.symm x) ⟶ pullback q (yonedaEquiv.symm y))
    (hb : b ≫ pullback.fst q (yonedaEquiv.symm y) = ι₁ ≫ P) :
    (leftFibrationTransport q hq).map (homMk e) = classOf b := by
  have hq' := (isLeftFibration_iff_leftFibrations q).1 hq
  obtain ⟨c, hc₀, hc₁⟩ := exists_section_of_family q e P hP
  have hs : c ≫ edgeSourceEvaluation q e = 𝟙 _ :=
    fiber_hom_ext q _ (by rw [hc₀, h₀, Category.id_comp])
  have ht : c ≫ edgeTargetEvaluation q e = b := fiber_hom_ext q _ (by rw [hc₁, hb])
  rw [leftFibrationTransport_map_homMk, ← transportOnEdge_eq_of_sourceSection q hq' e c hs]
  exact congrArg (classOf (X := vertexFiber q hq' _) (Y := vertexFiber q hq' _)) ht

/-- The characterization of `f_!` in the proof of HTT Lemma 2.1.1.4. Let `t`
represent `f_!`. For maps `a : K ⟶ X_s` and `b : K ⟶ X_{s'}`, the class of `b`
is `f_! ∘ [a]` exactly when some cylinder `P : K ⊗ Δ[1] ⟶ X` over `f` restricts
at `0` and `1` to maps homotopic to `a` and `b`. -/
theorem homotopic_comp_transport_iff_exists_family {X S : SSet.{u}} (q : X ⟶ S)
    (hq : IsLeftFibration q) {x y : S _⦋0⦌} (e : Edge x y) {K : SSet.{u}}
    (t : pullback q (yonedaEquiv.symm x) ⟶ pullback q (yonedaEquiv.symm y))
    (ht : classOf t = (leftFibrationTransport q hq).map (homMk e))
    (a : K ⟶ pullback q (yonedaEquiv.symm x)) (b : K ⟶ pullback q (yonedaEquiv.symm y)) :
    Nonempty (SSet.Homotopy (a ≫ t) b) ↔
      ∃ (P : K ⊗ Δ[1] ⟶ X) (a' : K ⟶ pullback q (yonedaEquiv.symm x))
        (b' : K ⟶ pullback q (yonedaEquiv.symm y)),
        P ≫ q = snd _ _ ≫ yonedaEquiv.symm e.edge ∧
        a' ≫ pullback.fst q _ = ι₀ ≫ P ∧ b' ≫ pullback.fst q _ = ι₁ ≫ P ∧
        Nonempty (SSet.Homotopy a' a) ∧ Nonempty (SSet.Homotopy b' b) := by
  have hq' := (isLeftFibration_iff_leftFibrations q).1 hq
  have : (pullback q (yonedaEquiv.symm y)).KanComplex :=
    (vertexFiber q hq' (yonedaEquiv.symm y)).isKan
  have : (pullback q (yonedaEquiv.symm x)).KanComplex :=
    (vertexFiber q hq' (yonedaEquiv.symm x)).isKan
  have Ex := equivalence_simplicialHomotopy K (pullback q (yonedaEquiv.symm x))
  have E := equivalence_simplicialHomotopy K (pullback q (yonedaEquiv.symm y))
  have hr := rlp_monomorphisms_edgeSourceEvaluation' q hq' e
  obtain ⟨s, _, hs, _, _, _⟩ := SSet.exists_coherentSection_of_rlp_monomorphisms hr
  -- The chosen section represents `f_!`, so it is homotopic to `t`.
  have hst : Nonempty (SSet.Homotopy (s ≫ edgeTargetEvaluation q e) t) := by
    apply (classOf_eq_iff_homotopy (X := vertexFiber q hq' (yonedaEquiv.symm x))
      (Y := vertexFiber q hq' (yonedaEquiv.symm y)) _ _).1
    exact (transportOnEdge_eq_of_sourceSection q hq' e s hs).trans
      ((leftFibrationTransport_map_homMk q hq e).symm.trans ht.symm)
  constructor
  · rintro ⟨H⟩
    obtain ⟨P, hP, h₀, h₁⟩ := exists_family_of_section q e (a ≫ s)
    refine ⟨P, (a ≫ s) ≫ edgeSourceEvaluation q e, (a ≫ s) ≫ edgeTargetEvaluation q e,
      hP, h₀, h₁, ?_, ?_⟩
    · rw [Category.assoc, hs, Category.comp_id]
      exact Ex.refl a
    · rw [Category.assoc]
      exact E.trans (homotopy_precomp a hst.some) ⟨H⟩
  · rintro ⟨P, a', b', hP, ha', hb', ⟨Ha⟩, ⟨Hb⟩⟩
    obtain ⟨c, hc₀, hc₁⟩ := exists_section_of_family q e P hP
    have hca : c ≫ edgeSourceEvaluation q e = a' := fiber_hom_ext q _ (by rw [hc₀, ha'])
    have hcb : c ≫ edgeTargetEvaluation q e = b' := fiber_hom_ext q _ (by rw [hc₁, hb'])
    -- `c` and `a' ≫ s` have the same source evaluation, so their targets are homotopic.
    have hsrc : (a' ≫ s) ≫ edgeSourceEvaluation q e = a' := by
      rw [Category.assoc, hs, Category.comp_id]
    obtain ⟨L, hL₀, hL₁, _⟩ := SSet.exists_coherentHomotopy_over_of_rlp_monomorphisms hr hca hsrc
    have hcs : Nonempty (SSet.Homotopy b' (a' ≫ s ≫ edgeTargetEvaluation q e)) := by
      refine ⟨homotopyOfCoherentCylinder (L ≫ edgeTargetEvaluation q e) ?_ ?_⟩
      · rw [← Category.assoc, hL₀, hcb]
      · rw [← Category.assoc, hL₁, Category.assoc]
    exact E.trans (E.symm (homotopy_postcomp Ha t)) <|
      E.trans (E.symm (homotopy_precomp a' hst.some)) <| E.trans (E.symm hcs) ⟨Hb⟩

/-! ### HTT Proposition 2.1.3.1 -/

private theorem hasSimplicialHomotopyInverse_eqToHom_iff {A A' B B' : SSet.{u}}
    (hA : A' = A) (hB : B = B') (f : A ⟶ B) :
    HasSimplicialHomotopyInverse (eqToHom hA ≫ f ≫ eqToHom hB) ↔
      HasSimplicialHomotopyInverse f := by
  subst hA hB
  simp

/-- Transport along an edge is invertible in `H` exactly when the transport
map chosen by any section over the corresponding map `Δ[1] ⟶ S` has a
simplicial homotopy inverse. -/
private theorem isIso_transportOnEdge_iff {X S : SSet.{u}} (q : X ⟶ S)
    (hq : leftFibrations q) {x y : S _⦋0⦌} (e : Edge x y)
    (s : pullback q (SSet.stdSimplex.δ (1 : Fin 2) ≫ yonedaEquiv.symm e.edge) ⟶
      sectionSpace q (yonedaEquiv.symm e.edge))
    (hs : s ≫ edgeSectionEvaluation q _ 1 = 𝟙 _) :
    IsIso (transportOnEdge q hq e) ↔
      HasSimplicialHomotopyInverse (s ≫ edgeSectionEvaluation q _ 0) := by
  let hx := congrArg (fun a : (Δ[0] : SSet.{u}) ⟶ S ↦ pullback q a) (edgeMap_source e)
  let hy := congrArg (fun a : (Δ[0] : SSet.{u}) ⟶ S ↦ pullback q a) (edgeMap_target e)
  have hs' : (eqToHom hx.symm ≫ s) ≫ edgeSourceEvaluation q e = 𝟙 _ := by
    change (eqToHom hx.symm ≫ s) ≫ edgeSectionEvaluation q _ 1 ≫ eqToHom hx = 𝟙 _
    rw [Category.assoc, ← Category.assoc s, hs, Category.id_comp, eqToHom_trans, eqToHom_refl]
  rw [← transportOnEdge_eq_of_sourceSection q hq e _ hs',
    isIso_classOf_iff_hasSimplicialHomotopyInverse, ← hasSimplicialHomotopyInverse_eqToHom_iff
      hx.symm hy]
  change HasSimplicialHomotopyInverse
      ((eqToHom hx.symm ≫ s) ≫ edgeSectionEvaluation q _ 0 ≫ eqToHom hy) ↔ _
  simp only [Category.assoc]

/-- HTT Proposition 2.1.3.1. A left fibration `p` is a Kan fibration exactly
when, for every edge `f` of the base, `f_!` is an isomorphism in `H`. -/
theorem fibration_iff_isIso_leftFibrationTransport_map_homMk {X S : SSet.{u}} (p : X ⟶ S)
    (hp : IsLeftFibration p) :
    Fibration p ↔ ∀ {x y : S _⦋0⦌} (e : Edge x y),
      IsIso ((leftFibrationTransport p hp).map (homMk e)) := by
  have hp' := (isLeftFibration_iff_leftFibrations p).1 hp
  rw [fibration_iff_edgeTransport_homotopyInverse p hp']
  constructor
  · intro h x y e
    obtain ⟨s, hs, hInv⟩ := h (yonedaEquiv.symm e.edge)
    rw [leftFibrationTransport_map_homMk]
    exact (isIso_transportOnEdge_iff p hp' e s hs).2 hInv
  · intro h g
    let e : Edge (S.δ 1 (yonedaEquiv g)) (S.δ 0 (yonedaEquiv g)) := Edge.mk (yonedaEquiv g)
    have hg : yonedaEquiv.symm e.edge = g := by simp [e]
    have key : ∀ g' : (Δ[1] : SSet.{u}) ⟶ S, g' = g →
        (∃ s : pullback p (SSet.stdSimplex.δ (1 : Fin 2) ≫ g') ⟶ sectionSpace p g',
          s ≫ edgeSectionEvaluation p g' 1 = 𝟙 _ ∧
          HasSimplicialHomotopyInverse (s ≫ edgeSectionEvaluation p g' 0)) →
        ∃ s : pullback p (SSet.stdSimplex.δ (1 : Fin 2) ≫ g) ⟶ sectionSpace p g,
          s ≫ edgeSectionEvaluation p g 1 = 𝟙 _ ∧
          HasSimplicialHomotopyInverse (s ≫ edgeSectionEvaluation p g 0) := by
      rintro _ rfl h
      exact h
    apply key _ hg
    obtain ⟨s, hs⟩ := exists_section_edgeSectionEvaluation_source p hp' (yonedaEquiv.symm e.edge)
    have hIso := h e
    rw [leftFibrationTransport_map_homMk] at hIso
    exact ⟨s, hs, (isIso_transportOnEdge_iff p hp' e s hs).1 hIso⟩

/-- HTT Proposition 2.1.3.1 for the whole functor: a left fibration is a Kan
fibration exactly when its transport functor `hS ⥤ H` inverts every morphism. -/
theorem fibration_iff_isIso_leftFibrationTransport_map {X S : SSet.{u}} (p : X ⟶ S)
    (hp : IsLeftFibration p) :
    Fibration p ↔ ∀ {a b : S.HomotopyCategory} (f : a ⟶ b),
      IsIso ((leftFibrationTransport p hp).map f) := by
  rw [fibration_iff_isIso_leftFibrationTransport_map_homMk]
  refine ⟨fun h a b f ↦ ?_, fun h x y e ↦ h (homMk e)⟩
  induction f using SSet.HomotopyCategory.hom_rec with
  | homMk e => exact h e
  | comp f g hf hg =>
    rw [Functor.map_comp]
    infer_instance

/-- An isomorphism in `H` between the Kan fibers is a simplicial homotopy
equivalence: `f_!` is invertible in `H` exactly when the restriction at `1` of any
solution of its lifting problem has a simplicial homotopy inverse. -/
theorem isIso_leftFibrationTransport_map_homMk_iff {X S : SSet.{u}} (q : X ⟶ S)
    (hq : IsLeftFibration q) {x y : S _⦋0⦌} (e : Edge x y)
    (P : pullback q (yonedaEquiv.symm x) ⊗ Δ[1] ⟶ X)
    (hP : P ≫ q = snd _ _ ≫ yonedaEquiv.symm e.edge)
    (h₀ : ι₀ ≫ P = pullback.fst q (yonedaEquiv.symm x))
    (b : pullback q (yonedaEquiv.symm x) ⟶ pullback q (yonedaEquiv.symm y))
    (hb : b ≫ pullback.fst q (yonedaEquiv.symm y) = ι₁ ≫ P) :
    IsIso ((leftFibrationTransport q hq).map (homMk e)) ↔ HasSimplicialHomotopyInverse b := by
  rw [leftFibrationTransport_map_homMk_eq_classOf q hq e P hP h₀ b hb]
  exact isIso_classOf_iff_hasSimplicialHomotopyInverse _

/-- HTT Proposition 2.1.3.1 with homotopy equivalences of Kan fibers. A left
fibration is a Kan fibration exactly when every transport map `f_! : X_s ⟶ X_{s'}`,
obtained by solving the lifting problem over the edge `f`, has a simplicial
homotopy inverse. -/
theorem fibration_iff_hasSimplicialHomotopyInverse_transport {X S : SSet.{u}} (p : X ⟶ S)
    (hp : IsLeftFibration p) :
    Fibration p ↔ ∀ {x y : S _⦋0⦌} (e : Edge x y)
      (P : pullback p (yonedaEquiv.symm x) ⊗ Δ[1] ⟶ X)
      (_ : P ≫ p = snd _ _ ≫ yonedaEquiv.symm e.edge)
      (_ : ι₀ ≫ P = pullback.fst p (yonedaEquiv.symm x))
      (b : pullback p (yonedaEquiv.symm x) ⟶ pullback p (yonedaEquiv.symm y))
      (_ : b ≫ pullback.fst p (yonedaEquiv.symm y) = ι₁ ≫ P),
      HasSimplicialHomotopyInverse b := by
  rw [fibration_iff_isIso_leftFibrationTransport_map_homMk]
  constructor
  · intro h x y e P hP h₀ b hb
    exact (isIso_leftFibrationTransport_map_homMk_iff p hp e P hP h₀ b hb).1 (h e)
  · intro h x y e
    obtain ⟨P, b, hP, h₀, hb⟩ := exists_leftFibrationTransport_lift p hp e
    exact (isIso_leftFibrationTransport_map_homMk_iff p hp e P hP h₀ b hb).2
      (h e P hP h₀ b hb)

/-! ### HTT Lemma 2.1.3.2 -/

/-- HTT Lemma 2.1.3.2. A left fibration with a simplicial homotopy inverse is
surjective on vertices. A vertex `t` of the base is joined to `p(r(t))` by the
homotopy `r ≫ p ≃ 𝟙`, and the edge lifts from `r(t)`. The Kan hypotheses of
the source are not needed, because the inverse comes with a homotopy in this
direction. -/
theorem surjective_of_isLeftFibration_of_hasSimplicialHomotopyInverse {X S : SSet.{u}}
    (p : X ⟶ S) (hp : IsLeftFibration p) (h : HasSimplicialHomotopyInverse p) :
    Function.Surjective (p.app (op ⦋0⦌)) := by
  intro t
  obtain ⟨r, -, ⟨H⟩⟩ := h
  let tv : (Δ[0] : SSet.{u}) ⟶ S := yonedaEquiv.symm t
  let γ : (Δ[1] : SSet.{u}) ⟶ S := lift (SSet.const t) (𝟙 _) ≫ H.h
  have hγ (i : Fin 2) (v : Fin 2) (hv : SSet.stdSimplex.δ i =
      SSet.const (SSet.stdSimplex.obj₀Equiv.symm v)) :
      SSet.stdSimplex.δ i ≫ γ = tv ≫ lift (𝟙 S) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm v)) ≫
        H.h := by
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp [tv, SSet.comp_const, SSet.yonedaEquiv_symm_zero]
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.comp_id, Category.assoc,
        CartesianMonoidalCategory.lift_snd, SSet.comp_const, hv]
  have hsq : CommSq (tv ≫ r) (SSet.stdSimplex.δ (1 : Fin 2)) p γ := by
    constructor
    rw [hγ 1 0 SSet.stdSimplex.δ_one_eq_const, Category.assoc]
    exact congrArg (tv ≫ ·) H.h₀.symm
  have hl : HasLiftingProperty (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) p :=
    leftAnodyneExtensions_initialEndpoint p ((isLeftFibration_iff_leftFibrations p).1 hp)
  refine ⟨yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2) ≫ hsq.lift), ?_⟩
  rw [← SSet.yonedaEquiv_comp, Category.assoc, hsq.fac_right,
    hγ 0 1 SSet.stdSimplex.δ_zero_eq_const]
  change yonedaEquiv (tv ≫ ι₁ ≫ H.h) = t
  rw [H.h₁, Category.comp_id, Equiv.apply_symm_apply]

/-- HTT Lemma 2.1.3.2 as stated in the source: a left fibration between Kan
complexes which is a homotopy equivalence, i.e. an isomorphism in `H`, is
surjective on vertices. -/
theorem surjective_of_isLeftFibration_of_isIso_toKanHomotopyCategory_map {X S : SSet.{u}}
    [X.KanComplex] [S.KanComplex] (p : X ⟶ S) (hp : IsLeftFibration p)
    (h : IsIso (toKanHomotopyCategory.map p)) :
    Function.Surjective (p.app (op ⦋0⦌)) :=
  surjective_of_isLeftFibration_of_hasSimplicialHomotopyInverse p hp
    ((isIso_toKanHomotopyCategory_map_iff_of_kan p).1 h)

/-! ### HTT Remark 2.1.3.5 -/

/-- HTT Remark 2.1.3.5, second sentence. If the homotopy category of the base is
a groupoid, the transport functor carries every edge to an isomorphism, so every
left fibration over the base is a Kan fibration by Proposition 2.1.3.1. With
`homotopyCategory_isGroupoid_of_kanComplex` this recovers Lemma 2.1.3.3. -/
theorem fibration_of_isLeftFibration_of_isGroupoid {X S : SSet.{u}}
    [IsGroupoid S.HomotopyCategory] (p : X ⟶ S) (hp : IsLeftFibration p) : Fibration p :=
  (fibration_iff_isIso_leftFibrationTransport_map p hp).2 fun _ ↦ inferInstance

end

end HigherToposTheory
