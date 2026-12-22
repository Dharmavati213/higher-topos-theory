module

public import HigherToposTheory.Chapter2.TruncatedKanComplexes
public import HigherToposTheory.Chapter5.DiagonalCofinal
import HigherToposTheory.Chapter1.CartesianKanMonoidalModel
import HigherToposTheory.Chapter1.KanModelStructure
import HigherToposTheory.Chapter2.KanTruncationCharacterization
import HigherToposTheory.Chapter2.TruncatedKanSimplexExtensions
import all HigherToposTheory.Chapter5.TruncatedMorphisms
import all LeanFormalizations.Quasicategories.CylinderEndpointInnerFibration
import LeanFormalizations.Quasicategories.PrefixPointJoinHornPushout
import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction

/-!
# Truncated Kan complexes and diagonal maps from simplex boundaries

[HTT Lemma 5.5.6.17](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=514),
April 2017, printed pp. 496–497. A Kan complex `X` is `k`-truncated (for `k ≥ -2`)
if and only if the constant-diagram diagonal `X ⟶ X^{∂Δ^{k+2}}` is a simplicial
homotopy equivalence (equivalently, a geometric weak equivalence).

The forward implication reduces to showing that restriction `X^{Δ^n} ⟶ X^{∂Δ^n}`
is a trivial Kan fibration via the pushout-product `(∂Δ^m ↪ Δ^m) □ (∂Δ^n ↪ Δ^n)`,
which is surjective in degrees `< n`. The reverse implication proceeds by induction
on `n = k + 2` using the boundary pushout `∂Δ^{r+1} = (Δ^0 ⋆ ∂Δ^r) ∪_{∂Δ^r} Δ^r`,
right properness of the Kan–Quillen model structure, and the path-complex
truncation criterion of Corollary 2.3.4.19.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty Opposite SSet
open CategoryTheory.CartesianMonoidalCategory (fst snd lift tensorProductIsBinaryProduct)
open CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

private abbrev pt : SSet.{u} := Δ[0]

private theorem functorDiagonal_comp_pre {K L X : SSet.{u}} (f : L ⟶ K) :
    functorDiagonal K X ≫ (MonoidalClosed.pre f).app X = functorDiagonal L X := by
  apply uncurry_injective
  rw [uncurry_pre_app, uncurry_functorDiagonal, uncurry_functorDiagonal,
    CartesianMonoidalCategory.whiskerRight_snd]

private theorem functorDiagonal_natural {K X Y : SSet.{u}} (g : X ⟶ Y) :
    functorDiagonal K X ≫ (ihom K).map g = g ≫ functorDiagonal K Y := by
  apply uncurry_injective
  rw [uncurry_natural_right, uncurry_natural_left, uncurry_functorDiagonal,
    uncurry_functorDiagonal, CartesianMonoidalCategory.whiskerLeft_snd]

private theorem kanFibration_of_pullback {P A B S : SSet.{u}}
    {a : P ⟶ A} {b : P ⟶ B} {p : A ⟶ S} {q : B ⟶ S}
    (h : IsPullback a b p q) [Fibration p] : Fibration b :=
  (SSet.modelCategoryQuillen.fibration_iff _).2
    (SSet.modelCategoryQuillen.J.{u}.rlp.of_isPullback h
      ((SSet.modelCategoryQuillen.fibration_iff _).1 inferInstance))

private theorem fibration_ihom_map {K E Y : SSet.{u}} (p : E ⟶ Y) [Fibration p] :
    Fibration ((ihom K).map p) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro U V j hj
  simp only [SSet.modelCategoryQuillen.J, iSup_iff] at hj
  obtain ⟨n, ⟨i⟩⟩ := hj
  have : HasLiftingProperty (K ◁ (horn.{u} (n + 1) i).ι) p :=
    ((SSet.anodyneExtensions.horn_ι i).whiskerLeft K) p
      ((HomotopicalAlgebra.fibration_iff p).1 inferInstance)
  exact ((ihom.adjunction K).hasLiftingProperty_iff (horn.{u} (n + 1) i).ι p).1 this

private theorem fibration_pre_of_mono {A B Y : SSet.{u}} (i : A ⟶ B) [Mono i] [Y.KanComplex] :
    Fibration ((MonoidalClosed.pre i).app Y) := by
  let : ModelCategory SSet.{u} := kanQuillenModelCategory.{u}
  have hfibY : fibrations SSet.{u} (terminal.from Y) := mem_fibrations _
  let : (ihom A).IsRightAdjoint := (ihom.adjunction A).isRightAdjoint
  let : (ihom B).IsRightAdjoint := (ihom.adjunction B).isRightAdjoint
  let Q := Functor.PullbackObjObj.ofIsTerminal (MonoidalClosed.internalHom : SSet.{u}ᵒᵖ ⥤ _)
    i (terminal.from Y) terminalIsTerminal
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro U V j hj
  let P := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i j
  apply (internalHomAdjunction₂.hasLiftingProperty_iff P Q).1
  have hi : Cofibration i := (SSet.modelCategoryQuillen.cofibration_iff i).2 inferInstance
  simp only [SSet.modelCategoryQuillen.J, iSup_iff] at hj
  obtain ⟨n, ⟨k⟩⟩ := hj
  have hj_cof : Cofibration (horn.{u} (n + 1) k).ι :=
    (SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance
  have hj_we : WeakEquivalence (horn.{u} (n + 1) k).ι :=
    (HomotopicalAlgebra.weakEquivalence_iff _).2
      (simplicialGeometricWeakEquivalences_of_anodyneExtensions
        (SSet.anodyneExtensions.horn_ι k))
  have hP := (kanQuillen_cartesian_pushoutProduct P hi hj_cof).2 (Or.inr hj_we)
  exact (trivialCofibrations_rlp (C := SSet.{u}) ▸ hfibY) _ hP

private theorem rlp_pre_of_weakEquivalence {A B Y : SSet.{u}} (i : A ⟶ B)
    [Mono i] (hw : simplicialGeometricWeakEquivalences i) [Y.KanComplex] :
    (monomorphisms SSet.{u}).rlp ((MonoidalClosed.pre i).app Y) := by
  let : ModelCategory SSet.{u} := kanQuillenModelCategory.{u}
  let : (ihom A).IsRightAdjoint := (ihom.adjunction A).isRightAdjoint
  let : (ihom B).IsRightAdjoint := (ihom.adjunction B).isRightAdjoint
  let Q := Functor.PullbackObjObj.ofIsTerminal (MonoidalClosed.internalHom : SSet.{u}ᵒᵖ ⥤ _)
    i (terminal.from Y) terminalIsTerminal
  intro U V j hj
  let P := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i j
  apply (internalHomAdjunction₂.hasLiftingProperty_iff P Q).1
  have hi : Cofibration i := (SSet.modelCategoryQuillen.cofibration_iff i).2 inferInstance
  have hj' : Cofibration j := (SSet.modelCategoryQuillen.cofibration_iff j).2 hj
  have hwi : WeakEquivalence i := (HomotopicalAlgebra.weakEquivalence_iff i).2 hw
  have hP := (kanQuillen_cartesian_pushoutProduct P hi hj').2 (Or.inl hwi)
  exact (show fibrations SSet.{u} (terminal.from Y) from mem_fibrations _)
    |> fun h ↦ (trivialCofibrations_rlp (C := SSet.{u}) ▸ h) _ hP

private theorem geometric_hasTwoOutOfThree :
    simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

private theorem geometric_of_rlp_monomorphisms {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : (monomorphisms SSet.{u}).rlp f) :
    simplicialGeometricWeakEquivalences f :=
  simplicialGeometricWeakEquivalences_of_trivialKanFibrations
    (trivialKanFibrations_eq_rlp_monomorphisms.symm ▸ hf)

private theorem rlp_monomorphisms_of_fibration_of_geometric {X Y : SSet.{u}} {f : X ⟶ Y}
    [Fibration f] (hw : simplicialGeometricWeakEquivalences f) :
    (monomorphisms SSet.{u}).rlp f := by
  let : ModelCategory SSet.{u} := kanQuillenModelCategory.{u}
  have htriv : trivialFibrations SSet.{u} f :=
    (mem_trivialFibrations_iff f).2
      ⟨inferInstance, (HomotopicalAlgebra.weakEquivalence_iff f).2 hw⟩
  rw [← cofibrations_rlp] at htriv
  intro U V j hj
  exact htriv j ((cofibration_iff j).1 ((SSet.modelCategoryQuillen.cofibration_iff j).2 hj))

private theorem isIso_functorDiagonal_point (X : SSet.{u}) :
    IsIso (functorDiagonal pt X) := by
  let inv : (ihom pt).obj X ⟶ X :=
    lift (stdSimplex.isTerminalObj₀.from ((ihom pt).obj X)) (𝟙 ((ihom pt).obj X)) ≫
      (ihom.ev pt).app X
  refine ⟨inv, ?_, ?_⟩
  · have h1 : functorDiagonal pt X ≫
        lift (stdSimplex.isTerminalObj₀.from ((ihom pt).obj X)) (𝟙 ((ihom pt).obj X)) =
        lift (stdSimplex.isTerminalObj₀.from X) (𝟙 X) ≫ (pt ◁ functorDiagonal pt X) := by
      apply CartesianMonoidalCategory.hom_ext
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp
    calc
      functorDiagonal pt X ≫ inv
          = (functorDiagonal pt X ≫
              lift (stdSimplex.isTerminalObj₀.from ((ihom pt).obj X)) (𝟙 ((ihom pt).obj X))) ≫
              (ihom.ev pt).app X := (Category.assoc _ _ _).symm
      _ = lift (stdSimplex.isTerminalObj₀.from X) (𝟙 X) ≫
            (pt ◁ functorDiagonal pt X) ≫ (ihom.ev pt).app X := by
          rw [h1, Category.assoc]
      _ = lift (stdSimplex.isTerminalObj₀.from X) (𝟙 X) ≫ uncurry (functorDiagonal pt X) := rfl
      _ = lift (stdSimplex.isTerminalObj₀.from X) (𝟙 X) ≫ snd pt X := by
          rw [uncurry_functorDiagonal]
      _ = 𝟙 X := CartesianMonoidalCategory.lift_snd _ _
  · apply uncurry_injective
    have h2 : snd pt ((ihom pt).obj X) ≫
        lift (stdSimplex.isTerminalObj₀.from ((ihom pt).obj X)) (𝟙 ((ihom pt).obj X)) =
        𝟙 (pt ⊗ (ihom pt).obj X) := by
      apply CartesianMonoidalCategory.hom_ext
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp
    rw [uncurry_natural_left, uncurry_functorDiagonal, CartesianMonoidalCategory.whiskerLeft_snd,
      uncurry_id_eq_ev]
    change snd pt ((ihom pt).obj X) ≫
      lift (stdSimplex.isTerminalObj₀.from ((ihom pt).obj X)) (𝟙 ((ihom pt).obj X)) ≫
      (ihom.ev pt).app X = (ihom.ev pt).app X
    rw [← Category.assoc, h2, Category.id_comp]

private theorem geometric_functorDiagonal_stdSimplex (n : ℕ) (X : SSet.{u}) [X.KanComplex] :
    simplicialGeometricWeakEquivalences (functorDiagonal (Δ[n] : SSet.{u}) X) := by
  let W := simplicialGeometricWeakEquivalences.{u}
  let : W.HasTwoOutOfThreeProperty := geometric_hasTwoOutOfThree
  let v₀ : pt ⟶ (Δ[n] : SSet.{u}) := SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin (n + 1)))
  have : Mono v₀ := stdSimplex.isTerminalObj₀.mono_from _
  have hv₀ : W v₀ := by
    have hcomp : v₀ ≫ stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u}) = 𝟙 pt :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    have hterm : W (stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u})) :=
      isWeaklyContractible_stdSimplex ⦋n⦌
    exact W.of_postcomp v₀ (stdSimplex.isTerminalObj₀.from _) hterm (hcomp.symm ▸ W.id_mem pt)
  have hpre : W ((MonoidalClosed.pre v₀).app X) :=
    geometric_of_rlp_monomorphisms (rlp_pre_of_weakEquivalence v₀ hv₀)
  have : IsIso (functorDiagonal pt X) := isIso_functorDiagonal_point X
  have hfac : functorDiagonal (Δ[n] : SSet.{u}) X ≫ (MonoidalClosed.pre v₀).app X =
      functorDiagonal pt X := functorDiagonal_comp_pre v₀
  exact W.of_postcomp (functorDiagonal (Δ[n] : SSet.{u}) X) ((MonoidalClosed.pre v₀).app X) hpre
    (hfac.symm ▸ W.of_isIso _)

/-- Forward implication of HTT Lemma 5.5.6.17: if `X` is `(n - 2)`-truncated, then
`pre (boundary n).ι : X^{Δ^n} ⟶ X^{∂Δ^n}` is a trivial Kan fibration, and therefore
`functorDiagonal ∂Δ[n] X` is a geometric weak equivalence. -/
private theorem geometric_functorDiagonal_boundary_of_isHomotopyTruncated
    {X : SSet.{u}} [X.KanComplex] (n : ℕ)
    (hX : IsHomotopyTruncated ((n : ℤ) - 2) X) :
    simplicialGeometricWeakEquivalences (functorDiagonal (∂Δ[n] : SSet.{u}) X) := by
  let : (ihom (∂Δ[n] : SSet.{u})).IsRightAdjoint := (ihom.adjunction _).isRightAdjoint
  let : (ihom (Δ[n] : SSet.{u})).IsRightAdjoint := (ihom.adjunction _).isRightAdjoint
  have hbdry : ∀ q : ℕ, n ≤ q → HasLiftingProperty (boundary q).ι (terminal.from X) := by
    intro q hq
    refine ⟨fun {a _} _ ↦ ?_⟩
    obtain ⟨b, hb⟩ := hX.exists_simplex_extension q (by omega) a
    exact CommSq.HasLift.mk' ⟨b, hb, terminal.hom_ext _ _⟩
  have hrlp_bdry (m : ℕ) :
      HasLiftingProperty (boundary m).ι ((MonoidalClosed.pre (boundary n).ι).app X) := by
    let Q := Functor.PullbackObjObj.ofIsTerminal (MonoidalClosed.internalHom : SSet.{u}ᵒᵖ ⥤ _)
      (boundary n).ι (terminal.from X) terminalIsTerminal
    let P := Subcomplex.unionProd.pushoutObjObj (boundary n) (boundary m)
    apply (internalHomAdjunction₂.hasLiftingProperty_iff P Q).1
    rw [Subcomplex.unionProd.pushoutObjObj_ι]
    have hsurj : ∀ q : ℕ, q < n → ∀ x : ((Δ[n] : SSet.{u}) ⊗ (Δ[m] : SSet.{u})) _⦋q⦌,
        x ∈ (Subcomplex.range ((boundary n).unionProd (boundary m)).ι).obj (op ⦋q⦌) := by
      intro q hq x
      have hnot : ¬ Function.Surjective x.1.down.toOrderHom := by
        intro hsurj
        have hcard := Fintype.card_le_of_surjective _ hsurj
        simp only [Fintype.card_fin] at hcard
        omega
      obtain ⟨j, hj⟩ : ∃ j : Fin (n + 1), j ∉ Set.range x.1.down.toOrderHom := by
        by_contra hall
        push Not at hall
        exact hnot hall
      have hx1 : x.1 ∈ (boundary.{u} n).obj (op ⦋q⦌) := by
        rw [SSet.boundary_eq_iSup, Subfunctor.iSup_obj]
        refine Set.mem_iUnion.2 ⟨j, ?_⟩
        rw [stdSimplex.mem_face_iff]
        intro a
        simp only [Finset.mem_compl, Finset.mem_singleton]
        exact fun ha ↦ hj ⟨a, ha⟩
      exact ⟨⟨x, Or.inr ⟨hx1, trivial⟩⟩, rfl⟩
    exact hasLiftingProperty_of_mono_of_forall_boundary (terminal.from X) n hbdry
      ((boundary n).unionProd (boundary m)).ι hsurj
  have hrlp : (monomorphisms SSet.{u}).rlp ((MonoidalClosed.pre (boundary n).ι).app X) := by
    intro U V j hj
    exact hasLiftingProperty_of_mono_of_forall_boundary _ 0 (fun m _ ↦ hrlp_bdry m) j
      (fun k hk ↦ (Nat.not_lt_zero k hk).elim)
  have hpre : simplicialGeometricWeakEquivalences ((MonoidalClosed.pre (boundary n).ι).app X) :=
    geometric_of_rlp_monomorphisms hrlp
  have hstd : simplicialGeometricWeakEquivalences (functorDiagonal (Δ[n] : SSet.{u}) X) :=
    geometric_functorDiagonal_stdSimplex n X
  rw [← functorDiagonal_comp_pre (boundary n).ι]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _ hstd hpre

private theorem rlp_arrowEndpoint_zero (Z : SSet.{u}) [Z.KanComplex] :
    (monomorphisms SSet.{u}).rlp (arrowEndpoint Z 0) := by
  let i : pt ⟶ (Δ[1] : SSet.{u}) := stdSimplex.δ (1 : Fin 2)
  have hi_w : simplicialGeometricWeakEquivalences i := by
    let W := simplicialGeometricWeakEquivalences.{u}
    let : W.HasTwoOutOfThreeProperty := geometric_hasTwoOutOfThree
    have hcomp : i ≫ stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) = 𝟙 pt :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    exact W.of_postcomp i _ (isWeaklyContractible_stdSimplex ⦋1⦌) (hcomp.symm ▸ W.id_mem pt)
  have hpre : (monomorphisms SSet.{u}).rlp ((MonoidalClosed.pre i).app Z) :=
    rlp_pre_of_weakEquivalence i hi_w
  have : IsIso (functorDiagonal pt Z) := isIso_functorDiagonal_point Z
  have hfac : arrowEndpoint Z 0 ≫ functorDiagonal pt Z = (MonoidalClosed.pre i).app Z := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_functorDiagonal, uncurry_pre,
      CartesianMonoidalCategory.whiskerLeft_snd, arrowEndpoint, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, leftCylinderEndpoint, CartesianMonoidalCategory.lift_fst,
        CartesianMonoidalCategory.whiskerRight_fst, SSet.comp_const]
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
      apply stdSimplex.ext; intro j
      change (0 : Fin 2) =
        (SimplexCategory.δ (1 : Fin 2)).toOrderHom ((stdSimplex.objEquiv x.1).toOrderHom j)
      have hz : (stdSimplex.objEquiv x.1).toOrderHom j = 0 := Fin.eq_zero _
      rw [hz]; rfl
    · simp [leftCylinderEndpoint]
  have hinv : arrowEndpoint Z 0 = (MonoidalClosed.pre i).app Z ≫ inv (functorDiagonal pt Z) := by
    rw [← hfac, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  rw [hinv]
  exact (monomorphisms SSet.{u}).rlp.comp_mem _ _ hpre
    ((monomorphisms SSet.{u}).rlp.of_isIso _)

private abbrev pathsFrom {Z : SSet.{u}} (x : Z _⦋0⦌) : SSet.{u} :=
  pullback (arrowEndpoint Z 0) (SSet.const x : pt ⟶ Z)

private abbrev pathsFromTarget {Z : SSet.{u}} (x : Z _⦋0⦌) : pathsFrom x ⟶ Z :=
  pullback.fst (arrowEndpoint Z 0) (SSet.const x : pt ⟶ Z) ≫ arrowEndpoint Z 1

private abbrev constPathVertex {Z : SSet.{u}} (x : Z _⦋0⦌) : pt ⟶ pathsFrom x :=
  pullback.lift (SSet.const x ≫ functorDiagonal (Δ[1] : SSet.{u}) Z) (𝟙 pt) (by
    rw [Category.assoc, Category.id_comp]
    have h0 : functorDiagonal (Δ[1] : SSet.{u}) Z ≫ arrowEndpoint Z 0 = 𝟙 Z := by
      rw [functorDiagonal, curry_arrowEndpoint]
      simp [leftCylinderEndpoint]
    rw [h0, Category.comp_id])

private theorem constPathVertex_target {Z : SSet.{u}} (x : Z _⦋0⦌) :
    constPathVertex x ≫ pathsFromTarget x = SSet.const x := by
  rw [pathsFromTarget, ← Category.assoc, pullback.lift_fst, Category.assoc]
  have h1 : functorDiagonal (Δ[1] : SSet.{u}) Z ≫ arrowEndpoint Z 1 = 𝟙 Z := by
    rw [functorDiagonal, curry_arrowEndpoint]
    simp [leftCylinderEndpoint]
  rw [h1, Category.comp_id]

private theorem pathsFrom_isPullback {Z : SSet.{u}} (x : Z _⦋0⦌) :
    IsPullback (pullback.fst (arrowEndpoint Z 0) (SSet.const x : pt ⟶ Z))
      (pathsFromTarget x) (arrowEndpoints Z) (lift (SSet.const x) (𝟙 Z)) := by
  let u : pt ⟶ Z := SSet.const x
  let a := pullback.fst (arrowEndpoint Z 0) u
  let b := pullback.snd (arrowEndpoint Z 0) u
  have hw : a ≫ arrowEndpoints Z = pathsFromTarget x ≫ lift (SSet.const x) (𝟙 Z) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [arrowEndpoints, Category.assoc, CartesianMonoidalCategory.lift_fst,
        SSet.comp_const]
      exact (pullback.condition : a ≫ arrowEndpoint Z 0 = b ≫ u).trans (SSet.comp_const _ _)
    · simp only [arrowEndpoints, pathsFromTarget, Category.assoc, CartesianMonoidalCategory.lift_snd,
        Category.comp_id]
      rfl
  apply IsPullback.mk' hw
  · intro T l r h _
    apply pullback.hom_ext h
    exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · intro T l r h
    have hc : l ≫ arrowEndpoint Z 0 = stdSimplex.isTerminalObj₀.from T ≫ u := by
      have h' := congrArg (· ≫ fst Z Z) h
      simp only [arrowEndpoints, Category.assoc, CartesianMonoidalCategory.lift_fst,
        SSet.comp_const] at h'
      exact h'.trans (SSet.comp_const _ _).symm
    let m := pullback.lift l (stdSimplex.isTerminalObj₀.from T) hc
    refine ⟨m, pullback.lift_fst .., ?_⟩
    change m ≫ a ≫ arrowEndpoint Z 1 = r
    rw [← Category.assoc, pullback.lift_fst]
    have h' := congrArg (· ≫ snd Z Z) h
    simpa only [arrowEndpoints, Category.assoc, CartesianMonoidalCategory.lift_snd,
      Category.comp_id] using h'

private theorem fibration_pathsFromTarget {Z : SSet.{u}} [Z.KanComplex] (x : Z _⦋0⦌) :
    Fibration (pathsFromTarget x) := by
  let : Fibration (arrowEndpoints Z) := fibration_arrowEndpoints Z
  exact kanFibration_of_pullback (pathsFrom_isPullback x)

private theorem rlp_pathsFrom_snd {Z : SSet.{u}} [Z.KanComplex] (x : Z _⦋0⦌) :
    (monomorphisms SSet.{u}).rlp
      (pullback.snd (arrowEndpoint Z 0) (SSet.const x : pt ⟶ Z)) :=
  (monomorphisms SSet.{u}).rlp.of_isPullback (IsPullback.of_hasPullback _ _)
    (rlp_arrowEndpoint_zero Z)

private theorem geometric_constPathVertex {Z : SSet.{u}} [Z.KanComplex] (x : Z _⦋0⦌) :
    simplicialGeometricWeakEquivalences (constPathVertex x) := by
  let W := simplicialGeometricWeakEquivalences.{u}
  let : W.HasTwoOutOfThreeProperty := geometric_hasTwoOutOfThree
  have hsnd : W (pullback.snd (arrowEndpoint Z 0) (SSet.const x : pt ⟶ Z)) :=
    geometric_of_rlp_monomorphisms (rlp_pathsFrom_snd x)
  have hcomp : constPathVertex x ≫ pullback.snd (arrowEndpoint Z 0) (SSet.const x : pt ⟶ Z) =
      𝟙 pt := pullback.lift_snd _ _ _
  exact W.of_postcomp (constPathVertex x)
    (pullback.snd (arrowEndpoint Z 0) (SSet.const x : pt ⟶ Z)) hsnd (hcomp.symm ▸ W.id_mem pt)

private def pathsFromTargetFiberIso {Z : SSet.{u}} (x y : Z _⦋0⦌) :
    pullback (pathsFromTarget x) (SSet.const y : pt ⟶ Z) ≅ cylinderMappingFiber x y := by
  have hp := (IsPullback.of_hasPullback (pathsFromTarget x) (SSet.const y : pt ⟶ Z)).paste_horiz
    (pathsFrom_isPullback x)
  have he : (SSet.const y : pt ⟶ Z) ≫ lift (SSet.const x) (𝟙 Z) = SSet.const (x, y) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, SSet.comp_const]
      rfl
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.comp_id]
      rfl
  rw [he] at hp
  exact hp.isoPullback

/-- Pullback of a geometric weak equivalence along a Kan fibration is a geometric weak
equivalence (right properness of the Kan–Quillen model structure). -/
private theorem geometric_of_isPullback_rightProper {P A B S : SSet.{u}}
    {a : P ⟶ A} {b : P ⟶ B} {p : A ⟶ S} {q : B ⟶ S}
    (sq : IsPullback a b p q) [Fibration p] (hq : simplicialGeometricWeakEquivalences q) :
    simplicialGeometricWeakEquivalences a := by
  let : ModelCategory SSet.{u} := kanQuillenModelCategory.{u}
  have hq' : WeakEquivalence q := (HomotopicalAlgebra.weakEquivalence_iff q).2 hq
  have ha : WeakEquivalence a :=
    (isRightProper_iff SSet.{u}).1 KanModelStructure.rightProper sq.flip inferInstance hq'
  exact (HomotopicalAlgebra.weakEquivalence_iff a).1 ha

/-- Right-proper fiberwise equivalence: a geometric weak equivalence between Kan fibrations
over a Kan complex induces a geometric weak equivalence on every strict vertex fiber. -/
private theorem geometric_vertexFiber_of_kanFibrations {P Q X : SSet.{u}} [X.KanComplex]
    {p : P ⟶ X} {q : Q ⟶ X} [Fibration p] [Fibration q]
    (φ : P ⟶ Q) (hφ : φ ≫ q = p) (hφw : simplicialGeometricWeakEquivalences φ) (y : X _⦋0⦌) :
    simplicialGeometricWeakEquivalences
      (pullback.lift (pullback.fst p (SSet.const y : pt ⟶ X) ≫ φ)
        (pullback.snd p (SSet.const y : pt ⟶ X))
        (by rw [Category.assoc, hφ, pullback.condition])) := by
  let W := simplicialGeometricWeakEquivalences.{u}
  let : W.HasTwoOutOfThreeProperty := geometric_hasTwoOutOfThree
  let py := pathsFromTarget y
  let : Fibration py := fibration_pathsFromTarget y
  have hcy : W (constPathVertex y) := geometric_constPathVertex y
  let Py := pullback p py
  let Qy := pullback q py
  let : Fibration (pullback.snd p py) := kanFibration_of_pullback (IsPullback.of_hasPullback p py)
  let : Fibration (pullback.snd q py) := kanFibration_of_pullback (IsPullback.of_hasPullback q py)
  let : Fibration (pullback.fst q py) :=
    kanFibration_of_pullback (IsPullback.of_hasPullback q py).flip
  let φy : Py ⟶ Qy := pullback.lift (pullback.fst p py ≫ φ) (pullback.snd p py)
    (by rw [Category.assoc, hφ, pullback.condition])
  have hsqφ : IsPullback (pullback.fst p py) φy φ (pullback.fst q py) := by
    have htot : IsPullback (pullback.fst p py) (φy ≫ pullback.snd q py) (φ ≫ q) py := by
      rw [pullback.lift_snd, hφ]
      exact IsPullback.of_hasPullback p py
    exact IsPullback.of_bot htot (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback q py)
  have hφy : W φy := geometric_of_isPullback_rightProper hsqφ.flip hφw
  let ιP : pullback p (SSet.const y : pt ⟶ X) ⟶ Py :=
    pullback.lift (pullback.fst p _) (pullback.snd p _ ≫ constPathVertex y)
      (by rw [Category.assoc, constPathVertex_target, pullback.condition])
  let ιQ : pullback q (SSet.const y : pt ⟶ X) ⟶ Qy :=
    pullback.lift (pullback.fst q _) (pullback.snd q _ ≫ constPathVertex y)
      (by rw [Category.assoc, constPathVertex_target, pullback.condition])
  have hιP_pb : IsPullback ιP (pullback.snd p _) (pullback.snd p py) (constPathVertex y) := by
    have htot : IsPullback (ιP ≫ pullback.fst p py) (pullback.snd p _) p (constPathVertex y ≫ py) := by
      rw [pullback.lift_fst, constPathVertex_target]
      exact IsPullback.of_hasPullback p (SSet.const y : pt ⟶ X)
    exact IsPullback.of_right htot (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback p py)
  have hιQ_pb : IsPullback ιQ (pullback.snd q _) (pullback.snd q py) (constPathVertex y) := by
    have htot : IsPullback (ιQ ≫ pullback.fst q py) (pullback.snd q _) q (constPathVertex y ≫ py) := by
      rw [pullback.lift_fst, constPathVertex_target]
      exact IsPullback.of_hasPullback q (SSet.const y : pt ⟶ X)
    exact IsPullback.of_right htot (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback q py)
  have hιP : W ιP := geometric_of_isPullback_rightProper hιP_pb hcy
  have hιQ : W ιQ := geometric_of_isPullback_rightProper hιQ_pb hcy
  let fibφ := pullback.lift (pullback.fst p (SSet.const y : pt ⟶ X) ≫ φ)
    (pullback.snd p (SSet.const y : pt ⟶ X))
    (by rw [Category.assoc, hφ, pullback.condition])
  have hcomm : fibφ ≫ ιQ = ιP ≫ φy := by
    apply pullback.hom_ext
    · simp only [Category.assoc, fibφ, ιQ, ιP, φy, pullback.lift_fst, pullback.lift_fst_assoc]
    · simp only [Category.assoc, fibφ, ιQ, ιP, φy, pullback.lift_snd, pullback.lift_snd_assoc]
  exact W.of_postcomp fibφ ιQ hιQ (hcomm.symm ▸ W.comp_mem _ _ hιP hφy)

/-- Applying `ihom (-) X` turns a pushout square in `SSet` into a pullback square. -/
private theorem isPullback_pre_of_isPushout {A B C D X : SSet.{u}}
    {f : A ⟶ B} {g : A ⟶ C} {inl : B ⟶ D} {inr : C ⟶ D}
    (hpo : IsPushout f g inl inr) :
    IsPullback ((MonoidalClosed.pre inl).app X) ((MonoidalClosed.pre inr).app X)
      ((MonoidalClosed.pre f).app X) ((MonoidalClosed.pre g).app X) := by
  have huncurry_pre {U V T : SSet.{u}} (m : U ⟶ V) (u : T ⟶ (ihom V).obj X) :
      uncurry (u ≫ (MonoidalClosed.pre m).app X) = (m ▷ T) ≫ uncurry u := by
    rw [uncurry_natural_left, uncurry_pre, ← Category.assoc, whisker_exchange, Category.assoc]
    rfl
  have hw : (MonoidalClosed.pre inl).app X ≫ (MonoidalClosed.pre f).app X =
      (MonoidalClosed.pre inr).app X ≫ (MonoidalClosed.pre g).app X := by
    apply uncurry_injective
    rw [huncurry_pre, huncurry_pre, uncurry_pre, uncurry_pre,
      ← Category.assoc, ← Category.assoc, ← comp_whiskerRight, ← comp_whiskerRight, hpo.w]
  apply IsPullback.mk' hw
  · intro T u v hu hv
    apply uncurry_injective
    have hpoT := hpo.map (tensorRight T)
    apply hpoT.hom_ext
    · have h1 := congrArg MonoidalClosed.uncurry hu
      rw [huncurry_pre, huncurry_pre] at h1
      exact h1
    · have h2 := congrArg MonoidalClosed.uncurry hv
      rw [huncurry_pre, huncurry_pre] at h2
      exact h2
  · intro T h k hhk
    have hpoT := hpo.map (tensorRight T)
    have hcompat : (f ▷ T) ≫ uncurry h = (g ▷ T) ≫ uncurry k := by
      have h1 := congrArg MonoidalClosed.uncurry hhk
      rw [huncurry_pre, huncurry_pre] at h1
      exact h1
    refine ⟨curry (hpoT.desc (uncurry h) (uncurry k) hcompat), ?_, ?_⟩
    · apply uncurry_injective
      rw [huncurry_pre, uncurry_curry]
      exact hpoT.inl_desc _ _ _
    · apply uncurry_injective
      rw [huncurry_pre, uncurry_curry]
      exact hpoT.inr_desc _ _ _

/-- Inductive reverse implication of HTT Lemma 5.5.6.17: if `functorDiagonal ∂Δ[n] X` is a
geometric weak equivalence, then `X` is `(n - 2)`-truncated. -/
private theorem isHomotopyTruncated_of_geometric_functorDiagonal_boundary (n : ℕ) :
    ∀ {X : SSet.{u}} [X.KanComplex],
      simplicialGeometricWeakEquivalences (functorDiagonal (∂Δ[n] : SSet.{u}) X) →
      IsHomotopyTruncated ((n : ℤ) - 2) X := by
  induction n with
  | zero =>
    intro X _ hδ
    have h0 : IsInitial (∂Δ[0] : SSet.{u}) := by
      rw [SSet.boundary_zero]
      exact Subcomplex.isInitialBot
    have hTerm : IsTerminal ((ihom (∂Δ[0] : SSet.{u})).obj X) :=
      IsTerminal.ofUniqueHom (fun Z ↦ curry ((h0.isInitialObj (tensorRight Z)).to X))
        (fun Z f ↦ by
          apply uncurry_injective
          exact (h0.isInitialObj (tensorRight Z)).hom_ext _ _)
    have hIso : ((ihom (∂Δ[0] : SSet.{u})).obj X) ≅ pt :=
      hTerm.uniqueUpToIso stdSimplex.isTerminalObj₀
    have hcomp : functorDiagonal (∂Δ[0] : SSet.{u}) X ≫ hIso.hom =
        stdSimplex.isTerminalObj₀.from X := stdSimplex.isTerminalObj₀.hom_ext _ _
    have hw : simplicialGeometricWeakEquivalences (stdSimplex.isTerminalObj₀.from X) := by
      rw [← hcomp]
      exact simplicialGeometricWeakEquivalences.comp_mem _ _ hδ
        (simplicialGeometricWeakEquivalences.of_isIso hIso.hom)
    change IsHomotopyTruncated (-2) X
    rw [IsHomotopyTruncated, ite_eq_left (le_refl (-2 : ℤ))]
    exact hw
  | succ r hInd =>
    intro X _ hδ
    let W := simplicialGeometricWeakEquivalences.{u}
    let : W.HasTwoOutOfThreeProperty := geometric_hasTwoOutOfThree
    have hge : (-1 : ℤ) ≤ (((r + 1 : ℕ) : ℤ) - 2) := by omega
    rw [kan_isHomotopyTruncated_iff_pathComplexes hge]
    intro x y
    have hdeg : (((r + 1 : ℕ) : ℤ) - 2 - 1) = (r : ℤ) - 2 := by omega
    rw [hdeg]
    let : (cylinderMappingFiber x y).KanComplex := cylinderMappingFiber_kanComplex x y
    apply hInd
    -- Step A: `pre (boundary.ι 0) : X^{∂Δ[r+1]} ⟶ X^{Δ[r]}` is a trivial Kan fibration.
    let d0 : (Δ[r] : SSet.{u}) ⟶ ∂Δ[r + 1] := SSet.boundary.ι (0 : Fin (r + 2))
    have : Mono d0 := by
      have : Mono (d0 ≫ (boundary (r + 1)).ι) := by
        rw [SSet.boundary.ι_ι]
        infer_instance
      exact mono_of_mono d0 (boundary (r + 1)).ι
    let : Fibration ((MonoidalClosed.pre d0).app X) := fibration_pre_of_mono d0
    have hpre_d0_we : W ((MonoidalClosed.pre d0).app X) := by
      have hstd : W (functorDiagonal (Δ[r] : SSet.{u}) X) :=
        geometric_functorDiagonal_stdSimplex r X
      have hfac : functorDiagonal (∂Δ[r + 1] : SSet.{u}) X ≫ (MonoidalClosed.pre d0).app X =
          functorDiagonal (Δ[r] : SSet.{u}) X := functorDiagonal_comp_pre d0
      exact W.of_precomp (functorDiagonal (∂Δ[r + 1] : SSet.{u}) X)
        ((MonoidalClosed.pre d0).app X) hδ (hfac.symm ▸ hstd)
    have hpre_d0_rlp : (monomorphisms SSet.{u}).rlp ((MonoidalClosed.pre d0).app X) :=
      rlp_monomorphisms_of_fibration_of_geometric hpre_d0_we
    -- Pullback of `pre d0` over `δ_{Δ[r]}(x)` is weakly contractible.
    let vxΔ : pt ⟶ (ihom (Δ[r] : SSet.{u})).obj X :=
      SSet.const x ≫ functorDiagonal (Δ[r] : SSet.{u}) X
    let Fx := pullback ((MonoidalClosed.pre d0).app X) vxΔ
    have hFx_rlp : (monomorphisms SSet.{u}).rlp (pullback.snd ((MonoidalClosed.pre d0).app X) vxΔ) :=
      (monomorphisms SSet.{u}).rlp.of_isPullback (IsPullback.of_hasPullback _ _) hpre_d0_rlp
    have hFx_we : W (stdSimplex.isTerminalObj₀.from Fx) := by
      rw [stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from Fx)
        (pullback.snd ((MonoidalClosed.pre d0).app X) vxΔ)]
      exact geometric_of_rlp_monomorphisms hFx_rlp
    -- Step B: By `prefixPointJoinBoundary_isPushout r`, `Fx` is also the fiber of
    -- `q : X^{Δ[0] ⋆ ∂Δ[r]} ⟶ X^{∂Δ[r]}` over `δ_{∂Δ[r]}(x)`.
    let Jr : SSet.{u} := simplicialJoin pt (∂Δ[r] : SSet.{u})
    let inrJ : (∂Δ[r] : SSet.{u}) ⟶ Jr := simplicialJoinInr pt (∂Δ[r] : SSet.{u})
    let toBdy : Jr ⟶ ∂Δ[r + 1] := prefixPointJoinBoundaryToBoundary r
    let q : (ihom Jr).obj X ⟶ (ihom (∂Δ[r] : SSet.{u})).obj X := (MonoidalClosed.pre inrJ).app X
    have hpo_pb : IsPullback ((MonoidalClosed.pre toBdy).app X) ((MonoidalClosed.pre d0).app X)
        q ((MonoidalClosed.pre (boundary r).ι).app X) :=
      isPullback_pre_of_isPushout (prefixPointJoinBoundary_isPushout r)
    have hFx_pb_q : IsPullback
        (pullback.fst ((MonoidalClosed.pre d0).app X) vxΔ ≫ (MonoidalClosed.pre toBdy).app X)
        (pullback.snd ((MonoidalClosed.pre d0).app X) vxΔ)
        q (SSet.const x ≫ functorDiagonal (∂Δ[r] : SSet.{u}) X) := by
      have hp := (IsPullback.of_hasPullback ((MonoidalClosed.pre d0).app X) vxΔ).flip.paste_vert
        hpo_pb.flip
      have hvx : vxΔ ≫ (MonoidalClosed.pre (boundary r).ι).app X =
          SSet.const x ≫ functorDiagonal (∂Δ[r] : SSet.{u}) X := by
        dsimp only [vxΔ]
        rw [Category.assoc, functorDiagonal_comp_pre]
      rw [hvx] at hp
      exact hp.flip
    have : Mono inrJ := by
      have hwJ : inrJ ≫ toBdy = (boundary r).ι ≫ d0 := (prefixPointJoinBoundary_isPushout r).w
      have : Mono (inrJ ≫ toBdy ≫ (boundary (r + 1)).ι) := by
        rw [← Category.assoc, hwJ, Category.assoc, SSet.boundary.ι_ι]
        infer_instance
      exact mono_of_mono inrJ (toBdy ≫ (boundary (r + 1)).ι)
    let : Fibration q := fibration_pre_of_mono inrJ
    -- `functorDiagonal Jr X` is a geometric weak equivalence via `Jr ≅ Λ[r+1, 0] ↪ Δ[r+1]`.
    have hdiagJ_we : W (functorDiagonal Jr X) := by
      let eJ : Jr ≅ Λ[r + 1, 0] := prefixPointJoinBoundaryIso r
      have hhorn_we : W (horn.{u} (r + 1) 0).ι :=
        simplicialGeometricWeakEquivalences_of_anodyneExtensions
          (SSet.anodyneExtensions.horn_ι (0 : Fin (r + 2)))
      have hpre_horn : W ((MonoidalClosed.pre (horn.{u} (r + 1) 0).ι).app X) :=
        geometric_of_rlp_monomorphisms
          (rlp_pre_of_weakEquivalence (horn.{u} (r + 1) 0).ι hhorn_we)
      have hpre_eJ : IsIso ((MonoidalClosed.pre eJ.hom).app X) := by
        refine ⟨(MonoidalClosed.pre eJ.inv).app X, ?_, ?_⟩
        · apply uncurry_injective
          rw [uncurry_pre_app, uncurry_pre, ← Category.assoc, ← comp_whiskerRight,
            eJ.inv_hom_id, id_whiskerRight, Category.id_comp, uncurry_id_eq_ev]
        · apply uncurry_injective
          rw [uncurry_pre_app, uncurry_pre, ← Category.assoc, ← comp_whiskerRight,
            eJ.hom_inv_id, id_whiskerRight, Category.id_comp, uncurry_id_eq_ev]
      have hstd : W (functorDiagonal (Δ[r + 1] : SSet.{u}) X) :=
        geometric_functorDiagonal_stdSimplex (r + 1) X
      have hfac : functorDiagonal (Δ[r + 1] : SSet.{u}) X ≫
          (MonoidalClosed.pre (horn.{u} (r + 1) 0).ι).app X ≫
          (MonoidalClosed.pre eJ.hom).app X = functorDiagonal Jr X := by
        rw [← Category.assoc, functorDiagonal_comp_pre, functorDiagonal_comp_pre]
      rw [← hfac]
      exact W.comp_mem _ _ hstd (W.comp_mem _ _ hpre_horn (W.of_isIso _))
    -- Step C: Based path space `Px = pathsFrom x` and zigzag `Ex ⟶ Mx ⟵ Fx`.
    let Px := pathsFrom x
    let px : Px ⟶ X := pathsFromTarget x
    let : Fibration px := fibration_pathsFromTarget x
    let qx : (ihom (∂Δ[r] : SSet.{u})).obj Px ⟶ (ihom (∂Δ[r] : SSet.{u})).obj X :=
      (ihom (∂Δ[r] : SSet.{u})).map px
    let : Fibration qx := fibration_ihom_map px
    have hPx_rlp : (monomorphisms SSet.{u}).rlp
        (pullback.snd (arrowEndpoint X 0) (SSet.const x : pt ⟶ X)) :=
      rlp_pathsFrom_snd x
    have hihom_Px_rlp : (monomorphisms SSet.{u}).rlp
        ((ihom (∂Δ[r] : SSet.{u})).map
          (pullback.snd (arrowEndpoint X 0) (SSet.const x : pt ⟶ X))) := by
      intro U V j hj
      apply ((ihom.adjunction (∂Δ[r] : SSet.{u})).hasLiftingProperty_iff j _).1
      have hmono : Mono ((∂Δ[r] : SSet.{u}) ◁ j) := by
        have : Mono j := hj
        rw [NatTrans.mono_iff_mono_app]
        intro d
        rw [CategoryTheory.mono_iff_injective]
        intro a b hab
        have h1 : a.1 = b.1 := (Prod.mk.inj hab).1
        have h2 : j.app d a.2 = j.app d b.2 := (Prod.mk.inj hab).2
        exact Prod.ext h1 (((CategoryTheory.mono_iff_injective _).1
          ((NatTrans.mono_iff_mono_app j).1 inferInstance d)) h2)
      exact hPx_rlp _ hmono
    let cx : pt ⟶ (ihom (∂Δ[r] : SSet.{u})).obj Px :=
      constPathVertex x ≫ functorDiagonal (∂Δ[r] : SSet.{u}) Px
    have hcx_we : W cx := by
      have hterm_iso : IsTerminal ((ihom (∂Δ[r] : SSet.{u})).obj pt) :=
        IsTerminal.isTerminalObj (ihom (∂Δ[r] : SSet.{u})) _ stdSimplex.isTerminalObj₀
      let eTerm : ((ihom (∂Δ[r] : SSet.{u})).obj pt) ≅ pt :=
        hterm_iso.uniqueUpToIso stdSimplex.isTerminalObj₀
      have hproj_we : W
          ((ihom (∂Δ[r] : SSet.{u})).map
            (pullback.snd (arrowEndpoint X 0) (SSet.const x : pt ⟶ X)) ≫ eTerm.hom) :=
        W.comp_mem _ _ (geometric_of_rlp_monomorphisms hihom_Px_rlp) (W.of_isIso eTerm.hom)
      have hcomp : cx ≫ ((ihom (∂Δ[r] : SSet.{u})).map
          (pullback.snd (arrowEndpoint X 0) (SSet.const x : pt ⟶ X)) ≫ eTerm.hom) = 𝟙 pt :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      exact W.of_postcomp cx _ hproj_we (hcomp.symm ▸ W.id_mem pt)
    have hcx_qx : cx ≫ qx = SSet.const x ≫ functorDiagonal (∂Δ[r] : SSet.{u}) X := by
      dsimp only [cx, qx]
      rw [Category.assoc, functorDiagonal_natural, ← Category.assoc, constPathVertex_target]
    let Ex := pullback qx (functorDiagonal (∂Δ[r] : SSet.{u}) X)
    let Mx := pullback qx q
    let : Fibration (pullback.fst qx q) :=
      kanFibration_of_pullback (IsPullback.of_hasPullback qx q).flip
    let : Fibration (pullback.snd qx q) :=
      kanFibration_of_pullback (IsPullback.of_hasPullback qx q)
    let α : Ex ⟶ Mx := pullback.lift (pullback.fst qx _)
      (pullback.snd qx _ ≫ functorDiagonal Jr X)
      (by rw [Category.assoc, functorDiagonal_comp_pre, pullback.condition])
    have hα_pb : IsPullback α (pullback.snd qx _) (pullback.snd qx q) (functorDiagonal Jr X) := by
      have htot : IsPullback (α ≫ pullback.fst qx q) (pullback.snd qx _) qx
          (functorDiagonal Jr X ≫ q) := by
        rw [pullback.lift_fst, functorDiagonal_comp_pre]
        exact IsPullback.of_hasPullback qx (functorDiagonal (∂Δ[r] : SSet.{u}) X)
      exact IsPullback.of_right htot (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback qx q)
    have hα_we : W α := geometric_of_isPullback_rightProper hα_pb hdiagJ_we
    let β : Fx ⟶ Mx := pullback.lift
      (pullback.snd ((MonoidalClosed.pre d0).app X) vxΔ ≫ cx)
      (pullback.fst ((MonoidalClosed.pre d0).app X) vxΔ ≫ (MonoidalClosed.pre toBdy).app X)
      (by rw [Category.assoc, hcx_qx, ← hFx_pb_q.w])
    have hβ_pb : IsPullback β (pullback.snd ((MonoidalClosed.pre d0).app X) vxΔ)
        (pullback.fst qx q) cx := by
      have htot : IsPullback (β ≫ pullback.snd qx q)
          (pullback.snd ((MonoidalClosed.pre d0).app X) vxΔ) q (cx ≫ qx) := by
        rw [pullback.lift_snd, hcx_qx]
        exact hFx_pb_q
      exact IsPullback.of_right htot (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback qx q).flip
    have hβ_we : W β := geometric_of_isPullback_rightProper hβ_pb hcx_we
    have hMx_we : W (stdSimplex.isTerminalObj₀.from Mx) := by
      have hcomp : β ≫ stdSimplex.isTerminalObj₀.from Mx = stdSimplex.isTerminalObj₀.from Fx :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      exact W.of_precomp β (stdSimplex.isTerminalObj₀.from Mx) hβ_we (hcomp.symm ▸ hFx_we)
    have hEx_we : W (stdSimplex.isTerminalObj₀.from Ex) := by
      have hcomp : α ≫ stdSimplex.isTerminalObj₀.from Mx = stdSimplex.isTerminalObj₀.from Ex :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [← hcomp]
      exact W.comp_mem _ _ hα_we hMx_we
    -- Step D: Compare `Px ⟶ X` and `Ex ⟶ X` via `φx : Px ⟶ Ex`, then take the fiber over `y`.
    let ex : Ex ⟶ X := pullback.snd qx (functorDiagonal (∂Δ[r] : SSet.{u}) X)
    let : Fibration ex := kanFibration_of_pullback (IsPullback.of_hasPullback qx _)
    let φx : Px ⟶ Ex := pullback.lift (functorDiagonal (∂Δ[r] : SSet.{u}) Px) px
      (functorDiagonal_natural px)
    have hφx_ex : φx ≫ ex = px := pullback.lift_snd _ _ _
    have hPx_we : W (stdSimplex.isTerminalObj₀.from Px) := by
      rw [stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from Px)
        (pullback.snd (arrowEndpoint X 0) (SSet.const x : pt ⟶ X))]
      exact geometric_of_rlp_monomorphisms hPx_rlp
    have hφx_we : W φx := by
      have hcomp : φx ≫ stdSimplex.isTerminalObj₀.from Ex = stdSimplex.isTerminalObj₀.from Px :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      exact W.of_postcomp φx (stdSimplex.isTerminalObj₀.from Ex) hEx_we (hcomp.symm ▸ hPx_we)
    have hfib_we := geometric_vertexFiber_of_kanFibrations φx hφx_ex hφx_we y
    -- Identify the vertex fiber over `y` with `functorDiagonal ∂Δ[r] (cylinderMappingFiber x y)`.
    let fibP := pullback px (SSet.const y : pt ⟶ X)
    let fibE := pullback ex (SSet.const y : pt ⟶ X)
    let eP : fibP ≅ cylinderMappingFiber x y := pathsFromTargetFiberIso x y
    let eTerm : (ihom (∂Δ[r] : SSet.{u})).obj pt ≅ pt :=
      (IsTerminal.isTerminalObj (ihom (∂Δ[r] : SSet.{u})) _ stdSimplex.isTerminalObj₀).uniqueUpToIso
        stdSimplex.isTerminalObj₀
    have hpb_ihom : IsPullback
        ((ihom (∂Δ[r] : SSet.{u})).map (pullback.fst px (SSet.const y : pt ⟶ X)))
        ((ihom (∂Δ[r] : SSet.{u})).map (pullback.snd px (SSet.const y : pt ⟶ X)) ≫ eTerm.hom)
        qx (SSet.const y ≫ functorDiagonal (∂Δ[r] : SSet.{u}) X) := by
      let : (ihom (∂Δ[r] : SSet.{u})).IsRightAdjoint := (ihom.adjunction _).isRightAdjoint
      have h1 := (IsPullback.of_hasPullback px (SSet.const y : pt ⟶ X)).map
        (ihom (∂Δ[r] : SSet.{u}))
      have h2 : eTerm.inv ≫ (ihom (∂Δ[r] : SSet.{u})).map (SSet.const y : pt ⟶ X) =
          SSet.const y ≫ functorDiagonal (∂Δ[r] : SSet.{u}) X := by
        have hpt : eTerm.inv = functorDiagonal (∂Δ[r] : SSet.{u}) pt := by
          apply (IsTerminal.isTerminalObj (ihom (∂Δ[r] : SSet.{u})) _
            stdSimplex.isTerminalObj₀).hom_ext
        rw [hpt, functorDiagonal_natural]
      exact h1.of_iso (Iso.refl _) (Iso.refl _) eTerm (Iso.refl _)
        (by simp) (by simp) (by simp [qx]) (by
          rw [Iso.refl_hom, Category.comp_id]
          exact (Iso.inv_comp_eq eTerm).1 h2)
    have hfibE_pb : IsPullback
        (pullback.fst ex (SSet.const y : pt ⟶ X) ≫ pullback.fst qx _)
        (pullback.snd ex (SSet.const y : pt ⟶ X))
        qx (SSet.const y ≫ functorDiagonal (∂Δ[r] : SSet.{u}) X) :=
      (IsPullback.of_hasPullback ex (SSet.const y : pt ⟶ X)).paste_horiz
        (IsPullback.of_hasPullback qx (functorDiagonal (∂Δ[r] : SSet.{u}) X))
    let eE : fibE ≅ (ihom (∂Δ[r] : SSet.{u})).obj fibP :=
      hfibE_pb.isoPullback ≪≫ hpb_ihom.isoPullback.symm
    let fibφ : fibP ⟶ fibE := pullback.lift (pullback.fst px (SSet.const y : pt ⟶ X) ≫ φx)
      (pullback.snd px (SSet.const y : pt ⟶ X))
      (by rw [Category.assoc, hφx_ex, pullback.condition])
    have hdiag_eq : fibφ ≫ eE.hom = functorDiagonal (∂Δ[r] : SSet.{u}) fibP := by
      apply hpb_ihom.hom_ext
      · calc
          fibφ ≫ eE.hom ≫ (ihom (∂Δ[r] : SSet.{u})).map (pullback.fst px (SSet.const y : pt ⟶ X))
              = fibφ ≫ pullback.fst ex (SSet.const y : pt ⟶ X) ≫ pullback.fst qx _ := by
                simp only [eE, Iso.trans_hom, Iso.symm_hom, Category.assoc,
                  IsPullback.isoPullback_inv_fst, IsPullback.isoPullback_hom_fst]
          _ = pullback.fst px (SSet.const y : pt ⟶ X) ≫ φx ≫ pullback.fst qx _ := by
                rw [← Category.assoc, pullback.lift_fst, Category.assoc]
          _ = pullback.fst px (SSet.const y : pt ⟶ X) ≫ functorDiagonal (∂Δ[r] : SSet.{u}) Px := by
                rw [pullback.lift_fst]
          _ = functorDiagonal (∂Δ[r] : SSet.{u}) fibP ≫
                (ihom (∂Δ[r] : SSet.{u})).map (pullback.fst px (SSet.const y : pt ⟶ X)) :=
                (functorDiagonal_natural _).symm
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    have hwe_fibP : W (functorDiagonal (∂Δ[r] : SSet.{u}) fibP) := by
      rw [← hdiag_eq]
      exact W.comp_mem _ _ hfib_we (W.of_isIso eE.hom)
    have hnat : functorDiagonal (∂Δ[r] : SSet.{u}) (cylinderMappingFiber x y) =
        eP.inv ≫ functorDiagonal (∂Δ[r] : SSet.{u}) fibP ≫ (ihom (∂Δ[r] : SSet.{u})).map eP.hom := by
      rw [functorDiagonal_natural, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    rw [hnat]
    exact W.comp_mem _ _ (W.of_isIso eP.inv)
      (W.comp_mem _ _ hwe_fibP (W.of_isIso ((ihom (∂Δ[r] : SSet.{u})).map eP.hom)))

/-- **HTT Lemma 5.5.6.17 (natural-number index, geometric weak equivalence form).**
For a Kan complex `X`, `(n - 2)`-truncation is equivalent to the constant-diagram
diagonal `X ⟶ X^{∂Δ^n}` being a geometric weak equivalence. -/
theorem isHomotopyTruncated_sub_two_iff_simplicialGeometricWeakEquivalences_functorDiagonal_boundary
    {X : SSet.{u}} [X.KanComplex] (n : ℕ) :
    IsHomotopyTruncated ((n : ℤ) - 2) X ↔
      simplicialGeometricWeakEquivalences (functorDiagonal (∂Δ[n] : SSet.{u}) X) :=
  ⟨geometric_functorDiagonal_boundary_of_isHomotopyTruncated n,
    isHomotopyTruncated_of_geometric_functorDiagonal_boundary n⟩

/-- **HTT Lemma 5.5.6.17 (geometric weak equivalence form).** For any Kan complex `X`
and integer `k ≥ -2`, `k`-truncation of `X` is equivalent to the constant-diagram
diagonal `X ⟶ X^{∂Δ^{k+2}}` being a geometric weak equivalence. -/
theorem isHomotopyTruncated_iff_simplicialGeometricWeakEquivalences_functorDiagonal_boundary
    {X : SSet.{u}} [X.KanComplex] {k : ℤ} (hk : -2 ≤ k) :
    IsHomotopyTruncated k X ↔
      simplicialGeometricWeakEquivalences (functorDiagonal (∂Δ[(k + 2).toNat] : SSet.{u}) X) := by
  have he : (((k + 2).toNat : ℤ) - 2) = k := by omega
  simpa only [he] using
    isHomotopyTruncated_sub_two_iff_simplicialGeometricWeakEquivalences_functorDiagonal_boundary
      (X := X) (k + 2).toNat

/-- **HTT Lemma 5.5.6.17 (natural-number index, homotopy equivalence form).**
For a Kan complex `X`, `(n - 2)`-truncation is equivalent to the constant-diagram
diagonal `X ⟶ X^{∂Δ^n}` having a simplicial homotopy inverse. -/
theorem isHomotopyTruncated_sub_two_iff_hasSimplicialHomotopyInverse_functorDiagonal_boundary
    {X : SSet.{u}} [X.KanComplex] (n : ℕ) :
    IsHomotopyTruncated ((n : ℤ) - 2) X ↔
      HasSimplicialHomotopyInverse (functorDiagonal (∂Δ[n] : SSet.{u}) X) := by
  let : ((ihom (∂Δ[n] : SSet.{u})).obj X).KanComplex := inferInstance
  exact (isHomotopyTruncated_sub_two_iff_simplicialGeometricWeakEquivalences_functorDiagonal_boundary n).trans
    ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).trans
      (isIso_toKanHomotopyCategory_map_iff_of_kan _))

/-- **HTT Lemma 5.5.6.17.** For any Kan complex `X` and integer `k ≥ -2`,
`k`-truncation of `X` is equivalent to the constant-diagram diagonal
`X ⟶ X^{∂Δ^{k+2}}` being a simplicial homotopy equivalence. -/
theorem isHomotopyTruncated_iff_hasSimplicialHomotopyInverse_functorDiagonal_boundary
    {X : SSet.{u}} [X.KanComplex] {k : ℤ} (hk : -2 ≤ k) :
    IsHomotopyTruncated k X ↔
      HasSimplicialHomotopyInverse (functorDiagonal (∂Δ[(k + 2).toNat] : SSet.{u}) X) := by
  have he : (((k + 2).toNat : ℤ) - 2) = k := by omega
  simpa only [he] using
    isHomotopyTruncated_sub_two_iff_hasSimplicialHomotopyInverse_functorDiagonal_boundary
      (X := X) (k + 2).toNat

end

end HigherToposTheory
