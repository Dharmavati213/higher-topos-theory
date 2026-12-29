/-
The prism lifting argument adapts `rightAnodyneExtensions_of_deformation` in
LeanFormalizations/Quasicategories/CofinalRestriction.lean at add9228c0df77a23adcc9653d123929c556bdde1.
Copyright (c) 2026 The lean-formalizations contributors.
Used under Apache-2.0, see LICENSES/lean-formalizations-Apache-2.0.txt.
-/
module

public import HigherToposTheory.Chapter3.SharpRightAnodyne
public import HigherToposTheory.Chapter3.MarkedCartesianBaseChange
public import HigherToposTheory.Chapter3.MarkedOpposite
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import all LeanFormalizations.Quasicategories.RightHornTerminalPrism
import all HigherToposTheory.Chapter3.MarkedOppositeFamily
public import HigherToposTheory.Chapter3.AbsoluteMarkedEquivalences
public import HigherToposTheory.Chapter3.MarkedPullbackColimits
import all HigherToposTheory.Chapter3.SharpRightAnodyne
import HigherToposTheory.Chapter3.MarkedSmallObject
import all LeanFormalizations.Quasicategories.OneSidedFactorizations

/-!
# Pullbacks of marked cylinder inclusions

Lifting a sharp interval transports a relative deformation of a marked
simplicial set along a marked fibration with the opposite lifting convention.
For a relative marked prism, one can then use the pushout square of its two
faces and cancellation for Cartesian equivalences over the point.
The resulting pullback statements are the cases of
[Hebestreit–Heuts–Ruit, Proposition 5.1](https://arxiv.org/pdf/2111.00069#page=25)
used for HTT Proposition 3.3.1.7.
-/

public section

section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MorphismProperty SSet
open scoped Simplicial
open LeanFormalizations.Quasicategories

universe u

namespace HigherToposTheory.MarkedSSet

private abbrev I : MarkedSSet.{u} := sharp.obj (Δ[1] : SSet.{u})
private abbrev P : MarkedSSet.{u} := sharp.obj (Δ[0] : SSet.{u})

private def endpoint (v : Fin 2) : P.{u} ⟶ I.{u} :=
  sharp.map (SSet.const (stdSimplex.obj₀Equiv.symm v))

private def atEndpoint (Z : MarkedSSet.{u}) (v : Fin 2) : Z ⟶ Z ⊗ I.{u} :=
  lift (𝟙 Z) ((sharpHomEquiv Z _).symm (SSet.const (stdSimplex.obj₀Equiv.symm v)))

private theorem atEndpoint_naturality {X Y : MarkedSSet.{u}} (f : X ⟶ Y) (v : Fin 2) :
    atEndpoint X v ≫ (f ▷ I.{u}) = f ≫ atEndpoint Y v := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [atEndpoint]
  · rw [Category.assoc, whiskerRight_snd, Category.assoc, atEndpoint, lift_snd, atEndpoint, lift_snd]
    apply hom_ext
    change SSet.const _ = f.hom ≫ SSet.const _
    rw [SSet.comp_const]

private theorem whiskerLeft_endpoint (Z : MarkedSSet.{u}) (v : Fin 2) :
    Z ◁ endpoint v = fst Z P.{u} ≫ atEndpoint Z v := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [whiskerLeft_fst, Category.assoc, atEndpoint, lift_fst, Category.comp_id]
  · rw [whiskerLeft_snd, Category.assoc, atEndpoint, lift_snd]
    apply hom_ext
    change _ ≫ SSet.const _ = _ ≫ SSet.const _
    rw [SSet.comp_const, SSet.comp_const]

private theorem markedAnodyne_terminal : markedAnodyne (endpoint.{u} 1) := by
  apply markedAnodyne_sharp_map_of_rightAnodyne
  rw [← stdSimplex.δ_zero_eq_const]
  exact rightAnodyneExtensions_terminalEndpoint

private theorem markedAnodyne_atTerminal (Z : MarkedSSet.{u}) :
    markedAnodyne (atEndpoint Z 1) := by
  let s := lift (𝟙 Z) ((sharpHomEquiv Z _).symm (stdSimplex.isTerminalObj₀.from Z.obj))
  have hs : s ≫ fst Z P.{u} = 𝟙 _ := lift_fst _ _
  have ht : fst Z P.{u} ≫ s = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [s]
    · apply hom_ext
      exact stdSimplex.isTerminalObj₀.hom_ext _ _
  let : IsIso s := ⟨⟨_, hs, ht⟩⟩
  have h := (markedAnodyne_iff_llp_rlp _).2
    (markedAnodyne.rlp.llp.comp_mem s _ (markedAnodyne.rlp.llp.of_isIso _)
      ((markedAnodyne_iff_llp_rlp _).1 (markedAnodyne_whiskerLeft markedAnodyne_terminal Z)))
  rwa [whiskerLeft_endpoint, ← Category.assoc, hs, Category.id_comp] at h

private theorem markedAnodyne_of_cylinderDeformation
    {D C : MarkedSSet.{u}} (s : D ⟶ C) (hs : cofibrations s) (r : C ⟶ D)
    (H : C ⊗ I.{u} ⟶ C) (G : D ⊗ I.{u} ⟶ D)
    (h₀ : atEndpoint C 0 ≫ H = 𝟙 C) (h₁ : atEndpoint C 1 ≫ H = r ≫ s)
    (hrel : (s ▷ I.{u}) ≫ H = G ≫ s) : markedAnodyne s := by
  let : Mono s := by rwa [cofibrations_eq_monomorphisms] at hs
  have g₀ : atEndpoint D 0 ≫ G = 𝟙 D := by
    apply (cancel_mono s).1
    rw [Category.assoc, ← hrel, ← Category.assoc, atEndpoint_naturality,
      Category.assoc, h₀, Category.comp_id, Category.id_comp]
  have g₁ : atEndpoint D 1 ≫ G = s ≫ r := by
    apply (cancel_mono s).1
    rw [Category.assoc, ← hrel, ← Category.assoc, atEndpoint_naturality,
      Category.assoc, h₁, Category.assoc]
  apply (markedAnodyne_iff_llp_rlp _).2
  intro X Y q hq
  refine ⟨fun {a b} h ↦ ?_⟩
  let d := endpoint.{u} 1
  let pp := Functor.PushoutObjObj.ofHasPushout (curriedTensor MarkedSSet.{u}) s d
  let top := fst C P.{u} ≫ r ≫ a
  let side := G ≫ a
  have compat : (s ▷ P.{u}) ≫ top = (D ◁ d) ≫ side := by
    dsimp only [top, side, d]
    rw [whiskerRight_fst_assoc, whiskerLeft_endpoint, Category.assoc,
      ← Category.assoc (atEndpoint D 1), g₁, Category.assoc]
  let u := pp.isPushout.desc top side compat
  have sq : CommSq u pp.ι q (H ≫ b) := ⟨by
    apply pp.isPushout.hom_ext
    · rw [← Category.assoc, pp.isPushout.inl_desc, ← Category.assoc pp.inl, pp.inl_ι]
      change (fst C P.{u} ≫ r ≫ a) ≫ q = C ◁ endpoint 1 ≫ H ≫ b
      rw [whiskerLeft_endpoint, Category.assoc, Category.assoc, h.w, Category.assoc,
        ← Category.assoc (atEndpoint C 1), h₁, Category.assoc]
    · rw [← Category.assoc, pp.isPushout.inr_desc, ← Category.assoc pp.inr, pp.inr_ι]
      change (G ≫ a) ≫ q = (s ▷ I.{u}) ≫ H ≫ b
      rw [Category.assoc, h.w, ← Category.assoc (s ▷ I.{u}), hrel, Category.assoc]⟩
  obtain ⟨L⟩ := ((hq _ ((markedAnodyne_pushoutProduct_iff pp).1 ((markedAnodyne_pushoutProduct_comm).1
    (markedAnodyne_pushoutProduct markedAnodyne_terminal hs)))).sq_hasLift sq).exists_lift
  have hl : (s ▷ I.{u}) ≫ L.l = side := by
    rw [← show pp.inr ≫ pp.ι = s ▷ I.{u} from pp.inr_ι, Category.assoc, L.fac_left, pp.isPushout.inr_desc]
  refine CommSq.HasLift.mk' ⟨atEndpoint C 0 ≫ L.l, ?_, ?_⟩
  · rw [← Category.assoc, ← atEndpoint_naturality, Category.assoc, hl]
    rw [show side = G ≫ a from rfl, ← Category.assoc, g₀, Category.id_comp]
  · rw [Category.assoc, L.fac_right, ← Category.assoc, h₀, Category.id_comp]

private noncomputable def oppositeCylinderIso (Z : MarkedSSet.{u}) :
    oppositeFunctor.obj (Z ⊗ I.{u}) ≅ oppositeFunctor.obj Z ⊗ I.{u} := by
  let : oppositeFunctor.{u}.IsEquivalence := oppositeEquivalence.isEquivalence_functor
  exact prodComparisonIso oppositeFunctor Z I.{u} ≪≫
    tensorIso (Iso.refl (oppositeFunctor.obj Z)) (sharpSimplexOppositeIso ⦋1⦌)

private theorem opposite_atInitial (Z : MarkedSSet.{u}) :
    oppositeFunctor.map (atEndpoint Z 0) ≫ (oppositeCylinderIso Z).hom =
      atEndpoint (oppositeFunctor.obj Z) 1 := by
  have hfst : (oppositeCylinderIso Z).hom ≫ fst _ _ = oppositeFunctor.map (fst Z I.{u}) := by
    simp only [oppositeCylinderIso, Iso.trans_hom, Category.assoc, tensorIso_hom, Iso.refl_hom,
      tensorHom_fst, Category.comp_id, prodComparisonIso_hom, CartesianMonoidalCategory.prodComparison_fst]
  have hsnd : (oppositeCylinderIso Z).hom ≫ snd _ _ =
      oppositeFunctor.map (snd Z I.{u}) ≫ (sharpSimplexOppositeIso ⦋1⦌).hom := by
    simp only [oppositeCylinderIso, Iso.trans_hom, Category.assoc, tensorIso_hom, Iso.refl_hom,
      tensorHom_snd, prodComparisonIso_hom, CartesianMonoidalCategory.prodComparison_snd_assoc]
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, hfst, ← Functor.map_comp]
    simp [atEndpoint]
  · rw [Category.assoc, hsnd, ← Functor.map_comp_assoc, atEndpoint, lift_snd, atEndpoint, lift_snd]
    apply hom_ext
    simp only [comp_hom, sharpSimplexOppositeIso_hom_hom]
    have h0 : SSet.const (X := Z.obj) (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) =
        stdSimplex.isTerminalObj₀.from Z.obj ≫ stdSimplex.δ (1 : Fin 2) := by
      rw [stdSimplex.δ_one_eq_const, SSet.comp_const]
    change SSet.opFunctor.map (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫
      (stdSimplex.opIso ⦋1⦌).hom = SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))
    rw [h0, Functor.map_comp, Category.assoc]
    have heq : opFunctor.map (stdSimplex.δ.{u} (1 : Fin 2)) ≫ (stdSimplex.opIso ⦋1⦌).hom =
        (stdSimplex.opIso ⦋0⦌).hom ≫ stdSimplex.δ (0 : Fin 2) := by
      have h := simplexOpIso_hom_naturality.{u} (SimplexCategory.δ (1 : Fin 2))
      rwa [SimplexCategory.rev_map_δ] at h
    rw [heq, ← Category.assoc, show SSet.opFunctor.map (stdSimplex.isTerminalObj₀.from Z.obj) ≫
      (stdSimplex.opIso ⦋0⦌).hom = stdSimplex.isTerminalObj₀.from _ from
      stdSimplex.isTerminalObj₀.hom_ext _ _, stdSimplex.δ_zero_eq_const, SSet.comp_const]

private theorem lift_markedInitialEndpoint_of_opposite_markedFibration
    {E B : MarkedSSet.{u}} (p : E ⟶ B) (hp : markedAnodyne.rlp (oppositeFunctor.map p))
    (g : E ⊗ I.{u} ⟶ B) (hg : atEndpoint E 0 ≫ g = p) :
    ∃ F : E ⊗ I.{u} ⟶ E, atEndpoint E 0 ≫ F = 𝟙 E ∧ F ≫ p = g := by
  let e := oppositeCylinderIso E
  let gOp := e.inv ≫ oppositeFunctor.map g
  let sq : CommSq (𝟙 _) (atEndpoint (oppositeFunctor.obj E) 1)
      (oppositeFunctor.map p) gOp := ⟨by
    rw [Category.id_comp, ← opposite_atInitial, Category.assoc, Iso.hom_inv_id_assoc,
      ← Functor.map_comp, hg]⟩
  obtain ⟨L⟩ := ((hp _ (markedAnodyne_atTerminal (oppositeFunctor.obj E))).sq_hasLift sq).exists_lift
  let F := oppositeEquivalence.functor.preimage (e.hom ≫ L.l)
  have hF : oppositeFunctor.map F = e.hom ≫ L.l := oppositeEquivalence.functor.map_preimage _
  refine ⟨F, ?_, ?_⟩
  · apply oppositeEquivalence.functor.map_injective
    change oppositeFunctor.map (atEndpoint E 0 ≫ F) = oppositeFunctor.map (𝟙 E)
    rw [oppositeFunctor.map_comp, oppositeFunctor.map_id, hF, ← Category.assoc]
    change (oppositeFunctor.map (atEndpoint E 0) ≫ (oppositeCylinderIso E).hom) ≫ L.l = _
    rw [opposite_atInitial, L.fac_left]
  · apply oppositeEquivalence.functor.map_injective
    change oppositeFunctor.map (F ≫ p) = oppositeFunctor.map g
    rw [Functor.map_comp, hF, Category.assoc, L.fac_right]
    exact e.hom_inv_id_assoc _

private theorem markedAnodyne_pullback_of_markedDeformation
    {A B E U : MarkedSSet.{u}} {i : A ⟶ B} [Mono i] {p : E ⟶ B} {j : U ⟶ E} {a : U ⟶ A}
    (sq : IsPullback a j i p) (hp : markedAnodyne.rlp (oppositeFunctor.map p))
    (H : B ⊗ I.{u} ⟶ B) (h₀ : atEndpoint B 0 ≫ H = 𝟙 B)
    (r : B ⟶ A) (hr : r ≫ i = atEndpoint B 1 ≫ H)
    (G : A ⊗ I.{u} ⟶ A) (hg : G ≫ i = (i ▷ I.{u}) ≫ H) : markedAnodyne j := by
  have : Mono j := sq.flip.mono_fst_of_mono
  obtain ⟨F, hF₀, hF⟩ :=
    lift_markedInitialEndpoint_of_opposite_markedFibration p hp ((p ▷ I.{u}) ≫ H) (by
      rw [← Category.assoc, atEndpoint_naturality, Category.assoc, h₀, Category.comp_id])
  have h₁ : (p ≫ r) ≫ i = (atEndpoint E 1 ≫ F) ≫ p := by
    rw [Category.assoc, hr, Category.assoc, hF, ← Category.assoc (atEndpoint E 1),
      atEndpoint_naturality, Category.assoc]
  have hrel : ((a ▷ I.{u}) ≫ G) ≫ i = ((j ▷ I.{u}) ≫ F) ≫ p := by
    rw [Category.assoc, hg, Category.assoc, hF, ← comp_whiskerRight_assoc,
      sq.w, comp_whiskerRight_assoc]
  exact markedAnodyne_of_cylinderDeformation j
    (by rw [cofibrations_eq_monomorphisms]; infer_instance)
    (sq.lift _ _ h₁) F (sq.lift _ _ hrel) hF₀
    (sq.lift_snd _ _ _).symm (sq.lift_snd _ _ _).symm


private def intervalClamp : I.{u} ⊗ I.{u} ⟶ I.{u} :=
  (sharpHomEquiv _ _).symm (HornPrism.retraction maxFold)

private theorem intervalClamp_comp
    {X : MarkedSSet.{u}} (a b : X ⟶ I.{u}) (v : Fin 2)
    (hb : b.hom = SSet.const (stdSimplex.obj₀Equiv.symm v)) :
    lift a b ≫ intervalClamp = if v = 0 then a else b := by
  rcases (show v = 0 ∨ v = 1 by fin_cases v <;> simp) with rfl | rfl
  · rw [ite_eq_left rfl]
    apply hom_ext
    change lift a.hom b.hom ≫ HornPrism.retraction maxFold = a.hom
    rw [hb]
    apply SSet.hom_ext
    rintro ⟨⟨m⟩⟩
    apply ConcreteCategory.hom_ext
    intro z
    apply stdSimplex.ext
    intro k
    change max ((a.hom.app (Opposite.op ⦋m⦌) z) k) (0 : Fin 2) = _
    exact max_eq_left (Fin.zero_le _)
  · rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    apply hom_ext
    change lift a.hom b.hom ≫ HornPrism.retraction maxFold = b.hom
    rw [hb]
    apply SSet.hom_ext
    rintro ⟨⟨m⟩⟩
    apply ConcreteCategory.hom_ext
    intro z
    apply stdSimplex.ext
    intro k
    change max ((a.hom.app (Opposite.op ⦋m⦌) z) k) (1 : Fin 2) = 1
    exact max_eq_right (Fin.le_last _)

private theorem intervalClamp_comp_terminal
    {X : MarkedSSet.{u}} (a b : X ⟶ I.{u})
    (ha : a.hom = SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) :
    lift a b ≫ intervalClamp = a := by
  apply hom_ext
  change lift a.hom b.hom ≫ HornPrism.retraction maxFold = a.hom
  rw [ha]
  apply SSet.hom_ext
  rintro ⟨⟨m⟩⟩
  apply ConcreteCategory.hom_ext
  intro z
  apply stdSimplex.ext
  intro k
  change max (1 : Fin 2) ((b.hom.app (Opposite.op ⦋m⦌) z) k) = 1
  exact max_eq_left (Fin.le_last _)

private theorem markedAnodyne_pullback_atTerminal {B E : MarkedSSet.{u}}
    (p : E ⟶ B ⊗ I.{u}) (hp : markedAnodyne.rlp (oppositeFunctor.map p)) :
    markedAnodyne (pullback.snd (atEndpoint B 1) p) := by
  let C := B ⊗ I.{u}
  let i := atEndpoint B 1
  let r : C ⟶ B := fst _ _
  let H : C ⊗ I.{u} ⟶ C :=
    lift (fst _ _ ≫ r) (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ intervalClamp)
  have : Mono i := mono_lift_of_mono_left _ _
  have hF : H ≫ fst B I.{u} = fst C I.{u} ≫ r := lift_fst _ _
  have hFr : H ≫ r = fst C I.{u} ≫ r := hF
  have hS : H ≫ snd B I.{u} =
      lift (fst C I.{u} ≫ snd B I.{u}) (snd C I.{u}) ≫ intervalClamp := lift_snd _ _
  have hI : i ≫ r = 𝟙 B := lift_fst _ _
  have hV (Z : MarkedSSet.{u}) (v : Fin 2) :
      atEndpoint Z v ≫ fst Z I.{u} = 𝟙 Z := lift_fst _ _
  have hK (Z : MarkedSSet.{u}) (v : Fin 2) :
      (atEndpoint Z v ≫ snd Z I.{u}).hom = SSet.const (stdSimplex.obj₀Equiv.symm v) := by
    unfold atEndpoint
    rw [lift_snd]
    rfl
  have h1 : (i ≫ snd B I.{u}).hom = SSet.const (stdSimplex.obj₀Equiv.symm 1) := hK B 1
  refine markedAnodyne_pullback_of_markedDeformation
    (IsPullback.of_hasPullback i p) hp H ?_ r ?_ (fst _ _) ?_
  · apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, hF]
      rw [← Category.assoc, hV, Category.id_comp]
    · simp only [Category.assoc, hS, comp_lift_assoc]
      rw [← Category.assoc (atEndpoint C 0), hV,
        Category.id_comp, intervalClamp_comp _ _ 0 (hK C 0), ite_eq_left rfl]
  · apply CartesianMonoidalCategory.hom_ext
    · change r ≫ i ≫ r = (atEndpoint C 1 ≫ H) ≫ r
      rw [Category.assoc (atEndpoint C 1), hFr, hI, Category.comp_id, ← Category.assoc, hV,
        Category.id_comp]
    · simp only [Category.assoc, hS, comp_lift_assoc]
      rw [intervalClamp_comp _ _ 1 (hK C 1), ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
      apply hom_ext
      rw [comp_hom, h1, hK]
      exact SSet.comp_const _ _
  · apply CartesianMonoidalCategory.hom_ext
    · change fst B I.{u} ≫ i ≫ r = (i ▷ I.{u} ≫ H) ≫ r
      rw [Category.assoc (i ▷ I.{u}), hFr, ← Category.assoc (i ▷ I.{u}), whiskerRight_fst,
        Category.assoc, hI, Category.comp_id]
    · simp only [Category.assoc, hS, comp_lift_assoc]
      rw [← Category.assoc (i ▷ I.{u}), whiskerRight_fst, Category.assoc, whiskerRight_snd]
      rw [intervalClamp_comp_terminal _ _ (by
        rw [comp_hom, h1]
        exact SSet.comp_const _ _)]

private theorem markedAnodyne_pullback_sharp_rightHorn
    {n : ℕ} (i : Fin (n + 2)) (hi : 0 < i)
    {E : MarkedSSet.{u}} (p : E ⟶ sharp.obj (Δ[n + 1] : SSet.{u}))
    (hp : markedAnodyne.rlp (oppositeFunctor.map p)) :
    markedAnodyne (pullback.snd (sharp.map (horn (n + 1) i).ι) p) := by
  let B := (Δ[n + 1] : SSet.{u})
  let A := horn.{u} (n + 1) i
  let H := rightHornPrismClamp.{u} n i
  let T := terminalFace.{u}
  let U := A.unionProd T
  let R := Subcomplex.lift (U.ι ≫ H) (range_rightHornPrismClamp n i hi)
  have hR : R ≫ A.ι = U.ι ≫ H := Subcomplex.lift_ι _ _
  let z := stdSimplex.isTerminalObj₀.from B ≫ terminalFaceVertexIso.hom
  let e := lift (𝟙 B) z ≫ Subcomplex.unionProd.ι₁ A T
  have he : e ≫ U.ι = SSet.ι₁ := by
    dsimp only [e, U]
    rw [Category.assoc, Subcomplex.unionProd.ι₁_ι]
    apply CartesianMonoidalCategory.hom_ext
    · simp [B]
    · simp [B, T, z, terminalFaceVertexIso_hom_ι, stdSimplex.δ_zero_eq_const, SSet.comp_const]
  have hEndpoint (v : Fin 2) (hv : v = 0 ∨ v = 1) :
      (atEndpoint (sharp.obj B) v).hom = if v = 0 then SSet.ι₀ else SSet.ι₁ := by
    apply CartesianMonoidalCategory.hom_ext
    · rcases hv with rfl | rfl <;> simp [atEndpoint]
    · rcases hv with rfl | rfl
      · change SSet.const (stdSimplex.obj₀Equiv.symm 0) = _ ≫ snd B Δ[1]
        simp [SSet.ι₀]
      · change SSet.const (stdSimplex.obj₀Equiv.symm 1) = _ ≫ snd B Δ[1]
        simp [SSet.ι₁]
  let Hm : sharp.obj B ⊗ I.{u} ⟶ sharp.obj B := (sharpHomEquiv _ B).symm H
  let Gm : sharp.obj A.toSSet ⊗ I.{u} ⟶ sharp.obj A.toSSet :=
    (sharpHomEquiv _ A.toSSet).symm (Subcomplex.unionProd.ι₂ A T ≫ R)
  let rm := sharp.map (e ≫ R)
  have : Mono (sharp.map A.ι) := (forget.mono_map_iff_mono _).1 (inferInstanceAs (Mono A.ι))
  refine markedAnodyne_pullback_of_markedDeformation
    (IsPullback.of_hasPullback (sharp.map A.ι) p) hp Hm ?_ rm ?_ Gm ?_
  · apply hom_ext
    change (atEndpoint (sharp.obj B) 0).hom ≫ H = 𝟙 B
    rw [hEndpoint 0 (Or.inl rfl), ite_eq_left rfl]
    exact rightHornPrismClamp_lower n i
  · apply hom_ext
    change (e ≫ R) ≫ A.ι = (atEndpoint (sharp.obj B) 1).hom ≫ H
    rw [Category.assoc, hR, ← Category.assoc, he, hEndpoint 1 (Or.inr rfl)]
    rfl
  · apply hom_ext
    change (Subcomplex.unionProd.ι₂ A T ≫ R) ≫ A.ι = (A.ι ▷ Δ[1]) ≫ H
    rw [Category.assoc, hR, ← Category.assoc, Subcomplex.unionProd.ι₂_ι]

end HigherToposTheory.MarkedSSet

end

section

open CategoryTheory Limits MorphismProperty MonoidalCategory CartesianMonoidalCategory SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

set_option backward.isDefEq.respectTransparency false

namespace HigherToposTheory.MarkedSSet

/-- Pull back in the marked slice and take the total space. -/
noncomputable abbrev baseChangeTotal {E S : MarkedSSet.{u}} (p : E ⟶ S) :=
  Over.pullback p ⋙ Over.forget E

instance baseChangeTotal_preservesColimits {E S : MarkedSSet.{u}} (p : E ⟶ S) :
    PreservesColimitsOfSize.{u,u} (baseChangeTotal p) :=
  ⟨fun {_} _ ↦ inferInstance⟩

instance baseChangeTotal_preservesPushouts {E S : MarkedSSet.{u}} (p : E ⟶ S) :
    PreservesColimitsOfShape WalkingSpan (baseChangeTotal p) := inferInstance

/-- The total-space map of slice pullback fits in the pullback square with the original map. -/
theorem isPullback_baseChangeTotal {A B E S : MarkedSSet.{u}}
    (p : E ⟶ S) (f : A ⟶ B) (b : B ⟶ S) :
    IsPullback (pullback.fst (f ≫ b) p)
      ((baseChangeTotal p).map (Over.homMk f : Over.mk (f ≫ b) ⟶ Over.mk b))
      f (pullback.fst b p) := by
  let k := (baseChangeTotal p).map (Over.homMk f : Over.mk (f ≫ b) ⟶ Over.mk b)
  have hk₁ : k ≫ pullback.fst b p = pullback.fst (f ≫ b) p ≫ f :=
    pullback.lift_fst _ _ _
  have hk₂ : k ≫ pullback.snd b p = pullback.snd (f ≫ b) p :=
    pullback.lift_snd _ _ _
  apply IsPullback.flip
  apply IsPullback.of_right _ hk₁ ((IsPullback.of_hasPullback b p).flip)
  rw [hk₂]
  exact (IsPullback.of_hasPullback (f ≫ b) p).flip

private theorem opposite_rlp_pullback_fst
    {B E S : MarkedSSet.{u}} (p : E ⟶ S) (b : B ⟶ S)
    (hp : markedAnodyne.rlp (oppositeFunctor.map p)) :
    markedAnodyne.rlp (oppositeFunctor.map (pullback.fst b p)) := by
  let : oppositeFunctor.{u}.IsEquivalence := oppositeEquivalence.isEquivalence_functor
  exact markedAnodyne.rlp.of_isPullback ((IsPullback.of_hasPullback b p).map oppositeFunctor).flip hp

private theorem markedAnodyne_of_pullback_atTerminal
    {A E C : MarkedSSet.{u}} (p : E ⟶ A ⊗ I.{u})
    (hp : markedAnodyne.rlp (oppositeFunctor.map p))
    {a : C ⟶ A} {k : C ⟶ E} (sq : IsPullback a k (atEndpoint A 1) p) :
    markedAnodyne k := by
  have h : sq.isoPullback.hom ≫ pullback.snd _ _ = k := sq.isoPullback_hom_snd
  exact h ▸ markedAnodyne.comp_mem _ _ (markedAnodyne.of_isIso _)
    (markedAnodyne_pullback_atTerminal p hp)

private theorem markedAnodyne_baseChangeTotal_atTerminal
    {A E S : MarkedSSet.{u}} (p : E ⟶ S) (hp : markedAnodyne.rlp (oppositeFunctor.map p))
    (b : A ⊗ I.{u} ⟶ S) :
    markedAnodyne ((baseChangeTotal p).map
      (Over.homMk (atEndpoint A 1) : Over.mk (atEndpoint A 1 ≫ b) ⟶ Over.mk b)) :=
  markedAnodyne_of_pullback_atTerminal _ (opposite_rlp_pullback_fst p b hp)
    (isPullback_baseChangeTotal p _ b)

private noncomputable def markedTerminalProductIso (A : MarkedSSet.{u}) :
    A ⊗ sharp.obj (terminalEndpoint : SSet.{u}) ≅ A where
  hom := fst _ _
  inv := lift (𝟙 A) ((sharpHomEquiv A _).symm
    (stdSimplex.isTerminalObj₀.from A.obj ≫ terminalFaceVertexIso.hom))
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Category.comp_id, Category.id_comp]
    · apply hom_ext
      exact (stdSimplex.isTerminalObj₀.ofIso terminalFaceVertexIso).hom_ext _ _
  inv_hom_id := lift_fst _ _

private theorem terminalEndpointInclusion_eq (A : MarkedSSet.{u}) :
    A ◁ terminalEndpointInclusion = (markedTerminalProductIso A).hom ≫ atEndpoint A 1 := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [whiskerLeft_fst, Category.assoc, atEndpoint, lift_fst, Category.comp_id]
    rfl
  · rw [whiskerLeft_snd, Category.assoc, atEndpoint, lift_snd]
    apply hom_ext
    change _ ≫ terminalFace.ι = _ ≫ SSet.const _
    have h : (snd A (sharp.obj (terminalEndpoint : SSet.{u}))).hom =
        stdSimplex.isTerminalObj₀.from _ ≫ terminalFaceVertexIso.hom :=
      (stdSimplex.isTerminalObj₀.ofIso terminalFaceVertexIso).hom_ext _ _
    rw [h, Category.assoc, terminalFaceVertexIso_hom_ι, stdSimplex.δ_zero_eq_const,
      SSet.comp_const, SSet.comp_const]

private theorem markedAnodyne_baseChangeTotal_whiskerLeft_terminalEndpoint
    {A E S : MarkedSSet.{u}} (p : E ⟶ S) (hp : markedAnodyne.rlp (oppositeFunctor.map p))
    :
    overTest S (baseChangeTotal p) markedAnodyne (A ◁ terminalEndpointInclusion) := by
  unfold overTest
  intro c
  let i := A ◁ terminalEndpointInclusion
  let t := atEndpoint A 1
  let θ := markedTerminalProductIso A
  let F := baseChangeTotal p
  have h : θ.hom ≫ (t ≫ c) = i ≫ c :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ c) (terminalEndpointInclusion_eq A).symm)
  let e : Over.mk (i ≫ c) ≅ Over.mk (t ≫ c) := Over.isoMk θ h
  let g : Over.mk (t ≫ c) ⟶ Over.mk c := Over.homMk t
  have hg : markedAnodyne (F.map g) := markedAnodyne_baseChangeTotal_atTerminal p hp c
  have he : e.hom ≫ g = (Over.homMk i : Over.mk (i ≫ c) ⟶ Over.mk c) :=
    Over.OverMorphism.ext (terminalEndpointInclusion_eq A).symm
  rw [← he, Functor.map_comp]
  exact markedAnodyne.comp_mem _ _ (markedAnodyne.of_isIso _) hg

private theorem absoluteEquivalence_baseChangeTotal_relativeMarkedPrism
    {E S : MarkedSSet.{u}} (p : E ⟶ S) (hp : markedAnodyne.rlp (oppositeFunctor.map p))
    {B : SSet.{u}} (A : B.Subcomplex) :
    overTest S (baseChangeTotal p) (absoluteCartesianEquivalences ⊓ cofibrations)
      (markedPrismInclusion (flat.obj B) A) := by
  unfold overTest
  intro b
  let g := markedPrismInclusion (flat.obj B) A
  let a := flat.map A.ι ▷ sharp.obj (terminalEndpoint : SSet.{u})
  let c := flat.obj (A : SSet.{u}) ◁ terminalEndpointInclusion
  let i := markedPrismι₁ A
  let j := markedPrismι₂ A
  let d := flat.obj B ◁ terminalEndpointInclusion
  have hi : i ≫ g = d := by apply hom_ext; exact Subcomplex.unionProd.ι₁_ι A terminalEndpoint
  let G := baseChangeTotal p
  let g' : Over.mk (g ≫ b) ⟶ Over.mk b := Over.homMk g
  let i' : Over.mk (d ≫ b) ⟶ Over.mk (g ≫ b) := Over.homMk i (by
    change i ≫ g ≫ b = d ≫ b
    rw [← Category.assoc, hi])
  let j' : Over.mk (j ≫ (g ≫ b)) ⟶ Over.mk (g ≫ b) := Over.homMk j
  let a' : Over.mk (c ≫ (j ≫ (g ≫ b))) ⟶ Over.mk (d ≫ b) := Over.homMk a (by
    change a ≫ d ≫ b = c ≫ j ≫ g ≫ b
    rw [← hi]
    simp only [← Category.assoc]
    exact congrArg (fun k ↦ (k ≫ g) ≫ b) (isPushout_markedPrism A).w)
  let c' : Over.mk (c ≫ (j ≫ (g ≫ b))) ⟶ Over.mk (j ≫ (g ≫ b)) := Over.homMk c
  have po : IsPushout a' c' i' j' := IsPushout.of_map (Over.forget S)
    (Over.OverMorphism.ext (isPushout_markedPrism A).w) (isPushout_markedPrism A)
  have hc : markedAnodyne (G.map c') :=
    markedAnodyne_baseChangeTotal_whiskerLeft_terminalEndpoint p hp (j ≫ (g ≫ b))
  have hd : markedAnodyne (G.map (i' ≫ g')) := by
    have h : i' ≫ g' = (Over.homMk d : Over.mk (d ≫ b) ⟶ Over.mk b) :=
      Over.OverMorphism.ext hi
    rw [h]
    exact markedAnodyne_baseChangeTotal_whiskerLeft_terminalEndpoint p hp b
  let W := absoluteCartesianEquivalences
  have hgi : markedAnodyne (G.map i') := markedAnodyne.of_isPushout (po.map G) hc
  have h1 : W (G.map i') := absoluteCartesianEquivalences_of_markedAnodyne _ hgi
  have h2 : W (G.map (i' ≫ g')) := absoluteCartesianEquivalences_of_markedAnodyne _ hd
  rw [Functor.map_comp] at h2
  have : Mono g := (forget.mono_map_iff_mono g).1 (inferInstanceAs (Mono (A.unionProd terminalEndpoint).ι))
  have hm : Mono (G.map g') := (isPullback_baseChangeTotal p g b).flip.mono_fst_of_mono
  exact ⟨W.of_precomp _ _ h1 h2, (cofibrations_eq_monomorphisms ▸ hm)⟩

/-- The pullback of a terminal horn generator along a marked coCartesian fibration
is a cofibration and a Cartesian equivalence over the point. -/
theorem absoluteEquivalence_baseChangeTotal_lastHornGenerator
    {E S : MarkedSSet.{u}} (p : E ⟶ S) (hp : markedAnodyne.rlp (oppositeFunctor.map p))
    {A B : MarkedSSet.{u}} {f : A ⟶ B} (hf : lastHornGenerators f) :
    overTest S (baseChangeTotal p) (absoluteCartesianEquivalences ⊓ cofibrations) f := by
  let W := absoluteCartesianEquivalences.{u} ⊓ cofibrations
  have : IsWeaklySaturated.{u} (overTest S (baseChangeTotal p) W) :=
    isWeaklySaturated_overTest _ _
  apply weakSaturation_le (G := relativeMarkedPrismInclusions)
    (W := overTest S (baseChangeTotal p) W) _ f
    (lastHornGenerators_le_weakSaturation_relativeMarkedPrismInclusions f hf)
  rintro _ _ _ ⟨⟨B, A⟩⟩
  exact absoluteEquivalence_baseChangeTotal_relativeMarkedPrism p hp A

/-- Sharp right anodyne extensions pull back to marked anodyne maps along marked
coCartesian fibrations. -/
theorem markedAnodyne_baseChangeTotal_sharp_rightAnodyne
    {E S : MarkedSSet.{u}} (p : E ⟶ S) (hp : markedAnodyne.rlp (oppositeFunctor.map p))
    {A B : SSet.{u}} {f : A ⟶ B} (hf : rightAnodyneExtensions f) :
    overTest S (baseChangeTotal p) markedAnodyne (sharp.map f) := by
  let W := overTest S (baseChangeTotal p) markedAnodyne
  have : IsWeaklySaturated.{u} W := isWeaklySaturated_overTest _ _
  have : IsWeaklySaturated.{u} (W.inverseImage sharp) :=
    isWeaklySaturated_inverseImage sharpCoreAdjunction W
  have : HasSmallObjectArgument.{u} rightHornInclusions.{u} :=
    hornSubfamilyHasSmallObjectArgument _ (fun _ _ _ ⟨i, _⟩ ↦ SSet.modelCategoryQuillen.horn_ι_mem_J _ i)
  have h : weakSaturation.{u} rightHornInclusions.{u} f := by
    rw [weakSaturation_eq_llp_rlp]
    exact hf
  apply weakSaturation_le (W := W.inverseImage sharp) _ _ h
  rintro _ _ _ @⟨n, i, hi⟩
  change overTest S (baseChangeTotal p) markedAnodyne (sharp.map (horn (n + 1) i).ι)
  unfold overTest
  intro b
  let r := pullback.fst b p
  let sq := isPullback_baseChangeTotal p (sharp.map (horn (n + 1) i).ι) b
  have he : sq.isoPullback.hom ≫ pullback.snd _ _ = _ := sq.isoPullback_hom_snd
  rw [← he]
  exact markedAnodyne.comp_mem _ _ (markedAnodyne.of_isIso _)
    (markedAnodyne_pullback_sharp_rightHorn i hi r (opposite_rlp_pullback_fst p b hp))

end HigherToposTheory.MarkedSSet

end
