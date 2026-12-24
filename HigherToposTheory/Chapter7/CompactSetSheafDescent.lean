module

public import HigherToposTheory.Chapter4.OrdinaryNerveCocones
public import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
public import HigherToposTheory.Chapter4.PushoutPasting
public import Mathlib.Topology.Sets.Compacts
import HigherToposTheory.Chapter4.OrdinaryQuillenTheoremA
import HigherToposTheory.Chapter4.CofinalUndercategories
import HigherToposTheory.Chapter4.CofinalKanComplex
import HigherToposTheory.Chapter4.FiniteColimits
import HigherToposTheory.Chapter4.NecklaceCubes
import HigherToposTheory.Chapter4.FullInclusionKanExtension
import all HigherToposTheory.Chapter6.ZeroTopoiLocales
import all HigherToposTheory.Chapter4.PointwiseKanExtensionTransitivity
import all HigherToposTheory.Chapter4.OppositeLimitDiagrams
import Mathlib.Topology.Separation.Basic

/-!
# Descent on compact subsets lying in an open cover

[HTT Lemma 7.3.4.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=788).
We use finite compact shrinking to reduce the original right Kan tests to
the K-sheaf's binary union squares.
-/

public section

open CategoryTheory Limits Opposite SSet TopologicalSpace
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory.CompactSetSheafDescent

noncomputable section

open LeanFormalizations.Quasicategories
open HigherToposTheory.PointwiseKanExtension

section OrderCones

variable {A J : Type u} [PartialOrder A] [PartialOrder J]

private def orderCone (f : J ⥤ A) (x : A) (h : ∀ j, f.obj j ≤ x) :
    HigherToposTheory.simplicialJoin (nerve J) (Δ[0] : SSet.{u}) ⟶ nerve A :=
  (nervePosetJoinHomEquiv (nerve J) (Δ[0] : SSet.{u}) A).symm
    ⟨(nerveMap f, SSet.const (nerveVertex x)), by
      intro j k
      change f.obj (nerveEquiv j) ≤ x
      exact h _⟩

@[reassoc]
private theorem orderCone_inl (f : J ⥤ A) (x : A) (h : ∀ j, f.obj j ≤ x) :
    HigherToposTheory.simplicialJoinInl (nerve J) Δ[0] ≫ orderCone f x h = nerveMap f :=
  nervePosetJoinHomEquiv_symm_inl _

@[reassoc]
private theorem orderCone_inr (f : J ⥤ A) (x : A) (h : ∀ j, f.obj j ≤ x) :
    HigherToposTheory.simplicialJoinInr (nerve J) Δ[0] ≫ orderCone f x h = SSet.const (nerveVertex x) :=
  nervePosetJoinHomEquiv_symm_inr _

private theorem orderCone_restrict {I : Type u} [PartialOrder I] (i : I ⥤ J)
    (f : J ⥤ A) (x : A) (h : ∀ j, f.obj j ≤ x) :
    simplicialJoinBifunctor.map (nerveMap i ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ orderCone f x h =
      orderCone (i ⋙ f) x (fun t ↦ h (i.obj t)) := by
  apply nerve_poset_join_hom_ext
  · rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, orderCone_inl,
      orderCone_inl]
    rfl
  · rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp, orderCone_inr,
      orderCone_inr]

private theorem orderCone_eq_const (f : J ⥤ A) (x : A) (h : ∀ j, f.obj j ≤ x)
    (he : ∀ j, f.obj j = x) :
    orderCone f x h = SSet.const (nerveVertex x) := by
  apply nerve_poset_join_hom_ext
  · rw [orderCone_inl, SSet.comp_const]
    apply nerve_poset_hom_ext
    intro z
    apply nerveEquiv.injective
    exact he _
  · rw [orderCone_inr, SSet.comp_const]

private abbrev subtypeInclusion (P : A → Prop) : Subtype P ⥤ A :=
  (show Monotone (Subtype.val : Subtype P → A) from fun _ _ h ↦ h).functor

private abbrev lower (P : A → Prop) (a : A) := {x : A // P x ∧ x ≤ a}

private def lowerCone (P : A → Prop) (a : A) :
    HigherToposTheory.simplicialJoin (nerve (lower P a)) (Δ[0] : SSet.{u}) ⟶ nerve A :=
  orderCone (subtypeInclusion _) a (fun x ↦ x.property.2)

private theorem lowerCone_of_mem (P : A → Prop) (a : A) (ha : P a)
    {D : SSet.{u}} [D.Quasicategory] (F : nerve A ⟶ D) :
    IsColimitDiagram (lowerCone P a ≫ F) := by
  let p : lower P a := ⟨a, ha, le_rfl⟩
  let I := ULift.{u} (Fin 1)
  let j : I ⥤ lower P a := (Functor.const I).obj p
  have hj (b : lower P a) : IsWeaklyContractible (nerve (StructuredArrow b j)) := by
    let q : StructuredArrow b j :=
      StructuredArrow.mk (Y := ⟨0⟩) (homOfLE (show b.val ≤ a from b.property.2))
    have hq : Limits.IsTerminal q :=
      Limits.IsTerminal.ofUniqueHom (fun t ↦ StructuredArrow.homMk
        (homOfLE (show t.right ≤ q.right from (Subsingleton.elim _ _).le))
        (Subsingleton.elim _ _)) (fun _ _ ↦ StructuredArrow.hom_ext _ _ (Subsingleton.elim _ _))
    exact isWeaklyContractible_nerve_of_isTerminal hq
  apply (isColimitDiagram_restrict_iff ((isCofinal_nerveMap_iff j).2 hj) _).2
  rw [lowerCone, ← Category.assoc, orderCone_restrict,
    orderCone_eq_const _ _ _ (fun _ ↦ rfl), SSet.const_comp]
  refine isColimitDiagram_const_of_isWeaklyContractible (K := nerve I) ?_ _
  exact isWeaklyContractible_nerve_of_isTerminal (c := (⟨0⟩ : I))
    (Limits.IsTerminal.ofUniqueHom (fun a ↦ homOfLE (Subsingleton.elim a _).le)
      (fun _ _ ↦ Subsingleton.elim _ _))

end OrderCones

section SieveConeComparison

variable {A : Type u} [PartialOrder A]

private def ofPredicate (P : A → Prop) : ObjectProperty (nerve A).HomotopyCategory :=
  fun x ↦ P (nerveEquiv (SSet.HomotopyCategory.objEquiv x))

private abbrev overLink (P : A → Prop) (a : A) :=
  commaLink (ofPredicate P) (nerveVertex a)

private abbrev overLinkIncl (P : A → Prop) (a : A) : overLink P a ⟶ nerve A :=
  linkProjection (fullSubcategory (nerve A) (ofPredicate P)).ι (SSet.yonedaEquiv.symm (nerveVertex a)) ≫
    (fullSubcategory (nerve A) (ofPredicate P)).ι

private theorem lowerCone_inl (P : A → Prop) (a : A) :
    simplicialJoinInl (nerve (lower P a)) Δ[0] ≫ lowerCone P a =
      nerveMap (subtypeInclusion (fun x ↦ P x ∧ x ≤ a)) :=
  orderCone_inl (subtypeInclusion (fun x ↦ P x ∧ x ≤ a)) a (fun x ↦ x.property.2)

private def overLinkLowerMap (P : A → Prop) (a : A) : nerve (lower P a) ⟶ overLink P a := by
  let q : nerve (lower P a) ⟶ nerve A := nerveMap (subtypeInclusion (fun x ↦ P x ∧ x ≤ a))
  let hq := range_le_fullSubcategory_of_vertices (ofPredicate P) q (fun x ↦
    (nerveEquiv x).property.1)
  let r := Subcomplex.lift q hq
  let σ : Δ[0] ⟶ nerve A := SSet.yonedaEquiv.symm (nerveVertex a)
  have hR : simplicialJoinInr (nerve (lower P a)) Δ[0] ≫ lowerCone P a = σ := by
    rw [lowerCone, orderCone_inr]
    exact (SSet.yonedaEquiv_symm_zero _).symm
  let l := (simplicialOvercategoryHomEquiv σ _).symm ⟨lowerCone P a, hR⟩
  have hl : l ≫ simplicialOvercategoryProjection σ = q := by
    calc
      _ = simplicialJoinInl (nerve (lower P a)) Δ[0] ≫
          (simplicialOvercategoryHomEquiv σ _ l).val :=
        simplicialOvercategoryProjection_homEquiv σ l
      _ = q := by
        unfold l
        rw [Equiv.apply_symm_apply]
        exact lowerCone_inl P a
  exact pullback.lift l r (hl.trans (Subcomplex.lift_ι q hq).symm)

@[reassoc]
private theorem overLinkLowerMap_incl (P : A → Prop) (a : A) :
    overLinkLowerMap P a ≫ overLinkIncl P a = nerveMap (subtypeInclusion _) := by
  rw [overLinkLowerMap, ← Category.assoc, pullback.lift_snd, Subcomplex.lift_ι]

private theorem overLinkLowerMap_cone (P : A → Prop) (a : A) :
    simplicialJoinBifunctor.map (overLinkLowerMap P a ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      inducedCommaCone (ofPredicate P) (𝟙 (nerve A)) (nerveVertex a) = lowerCone P a := by
  rw [inducedCommaCone, Category.comp_id, linkEvaluation_on_probe, overLinkLowerMap,
    pullback.lift_fst, Equiv.apply_symm_apply]

private def overLinkLowerInverse (P : A → Prop) (a : A) : overLink P a ⟶ nerve (lower P a) := by
  refine (nervePosetHomEquiv _ _).symm ⟨fun y ↦ ⟨posetNerveEval (overLinkIncl P a) y, ?_, ?_⟩, ?_⟩
  · exact (mem_fullSubcategory_obj_zero _ _).1 ((pullback.snd
      (simplicialOvercategoryProjection (SSet.yonedaEquiv.symm (nerveVertex a)))
      (fullSubcategory (nerve A) (ofPredicate P)).ι).app (op ⦋0⦌) y).property
  · let i := (fullSubcategory (nerve A) (ofPredicate P)).ι
    let σ : (Δ[0] : SSet.{u}) ⟶ nerve A := SSet.yonedaEquiv.symm (nerveVertex a)
    have h := (nervePosetJoinHomEquiv _ _ A (linkEvaluation i σ)).2 y
      (SSet.stdSimplex.obj₀Equiv.symm 0)
    change posetNerveEval (simplicialJoinInl _ _ ≫ linkEvaluation i σ) y ≤
      posetNerveEval (simplicialJoinInr _ _ ≫ linkEvaluation i σ) _ at h
    rw [linkEvaluation_inl, linkEvaluation_inr] at h
    change _ ≤ posetNerveEval (SSet.yonedaEquiv.symm (nerveVertex a)) _ at h
    rw [SSet.yonedaEquiv_symm_zero] at h
    exact h
  · intro e
    exact (nervePosetHomEquiv _ _ (overLinkIncl P a)).2 e

@[reassoc]
private theorem overLinkLowerInverse_incl (P : A → Prop) (a : A) :
    overLinkLowerInverse P a ≫ nerveMap (subtypeInclusion _) = overLinkIncl P a := by
  apply nerve_poset_hom_ext
  intro z
  apply nerveEquiv.injective
  change (posetNerveEval (overLinkLowerInverse P a) z).val = _
  unfold overLinkLowerInverse
  rw [← nervePosetHomEquiv_apply_val, Equiv.apply_symm_apply]
  rfl

private def overLinkLowerIso (P : A → Prop) (a : A) : nerve (lower P a) ≅ overLink P a where
  hom := overLinkLowerMap P a
  inv := overLinkLowerInverse P a
  hom_inv_id := by
    have he : overLinkLowerMap P a ≫ overLinkLowerInverse P a ≫ nerveMap (subtypeInclusion _) =
        nerveMap (subtypeInclusion _) := by
      rw [overLinkLowerInverse_incl, overLinkLowerMap_incl]
    apply nerve_poset_hom_ext
    intro z
    apply nerveEquiv.injective
    apply Subtype.ext
    exact congrArg (fun (f : nerve (lower P a) ⟶ nerve A) ↦ nerveEquiv (f.app (op ⦋0⦌) z)) he
  inv_hom_id := by
    apply pullback.hom_ext
    · apply (simplicialOvercategoryHomEquiv _ _).injective
      apply Subtype.ext
      rw [← linkEvaluation_on_probe, ← linkEvaluation_on_probe]
      have he : (𝟙 (overLink P a) ×ₘ 𝟙 (Δ[0] : SSet.{u})) = 𝟙 _ := (CategoryTheory.prod_id _ _).symm
      rw [he, CategoryTheory.Functor.map_id, Category.id_comp]
      apply nerve_poset_join_hom_ext
      · rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, linkEvaluation_inl,
]
        change (overLinkLowerInverse P a ≫ overLinkLowerMap P a) ≫ overLinkIncl P a = _
        rw [Category.assoc, overLinkLowerMap_incl, overLinkLowerInverse_incl]
      · rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp, linkEvaluation_inr]
    · apply (cancel_mono (fullSubcategory (nerve A) (ofPredicate P)).ι).1
      change (overLinkLowerInverse P a ≫ overLinkLowerMap P a) ≫ overLinkIncl P a = _
      rw [Category.assoc, overLinkLowerMap_incl, overLinkLowerInverse_incl, Category.id_comp]

private theorem isColimit_inducedCommaCone_iff (P : A → Prop) (a : A)
    {D : SSet.{u}} [D.Quasicategory] (F : nerve A ⟶ D) :
    IsColimitDiagram (inducedCommaCone (ofPredicate P) F (nerveVertex a)) ↔
      IsColimitDiagram (lowerCone P a ≫ F) := by
  let e := overLinkLowerIso P a
  have h : simplicialJoinBifunctor.map (e.hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      inducedCommaCone (ofPredicate P) F (nerveVertex a) = lowerCone P a ≫ F := by
    change _ ≫ (linkEvaluation _ _ ≫ F) = _
    rw [← Category.assoc]
    exact congrArg (· ≫ F) (overLinkLowerMap_cone P a)
  rw [← h]
  exact isColimitDiagram_iff_of_iso e (inducedCommaCone (ofPredicate P) F (nerveVertex a))

end SieveConeComparison

section MiddleSieve

variable {A : Type u} [PartialOrder A]

private theorem sieveInclusion_isRightFibration (P : A → Prop)
    (hP : ∀ ⦃a b⦄, a ≤ b → P b → P a) :
    HigherToposTheory.IsRightFibration (fullSubcategory (nerve A) (ofPredicate P)).ι := by
  rw [isRightFibration_iff_rightFibrations]
  rintro _ _ _ @⟨n, i, hi⟩
  constructor
  intro f b sq
  let j : (Δ[n + 1] : SSet.{u}) _⦋0⦌ :=
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n+1⦌ (Fin.last (n + 1)))
  have hj : j ∈ (SSet.horn.{u} (n + 1) i).obj (op ⦋0⦌) := by
    apply (SSet.mem_horn_iff_notMem_range j i).2
    refine ⟨0, ne_of_lt hi, ?_⟩
    rintro ⟨k, hk⟩
    change Fin.last (n + 1) = 0 at hk
    have hh := congrArg Fin.val hk
    simp at hh
  let z : (SSet.horn.{u} (n + 1) i : SSet.{u}) _⦋0⦌ := ⟨j, hj⟩
  have he := congrArg (fun (g : (SSet.horn.{u} (n + 1) i : SSet.{u}) ⟶ nerve A) ↦
      g.app (op ⦋0⦌) z) sq.w
  change (f.app (op ⦋0⦌) z).val = b.app (op ⦋0⦌) j at he
  have hbP : P (posetNerveEval b j) := by
    change ofPredicate P (SSet.HomotopyCategory.mk (b.app (op ⦋0⦌) j))
    rw [← he]
    exact (mem_fullSubcategory_obj_zero _ _).1 (f.app (op ⦋0⦌) z).property
  have hmem : Subcomplex.range b ≤ fullSubcategory (nerve A) (ofPredicate P) := by
    apply range_le_fullSubcategory_of_vertices
    intro z'
    change P (posetNerveEval b z')
    apply hP _ hbP
    let x := (SSet.yonedaEquiv b : ComposableArrows A (n + 1))
    have hv (t : (Δ[n + 1] : SSet.{u}) _⦋0⦌) : posetNerveEval b t = x.obj (t 0) := by
      have h := SSet.yonedaEquiv.symm_apply_apply b
      change nerveEquiv (b.app (op ⦋0⦌) t) = _
      rw [← h]
      rfl
    rw [hv z', hv j]
    exact leOfHom (x.map (homOfLE (show z' 0 ≤ Fin.last (n + 1) from Fin.le_last _)))
  let l := Subcomplex.lift b hmem
  refine ⟨⟨{ l := l, fac_left := ?_, fac_right := Subcomplex.lift_ι _ _ }⟩⟩
  apply (cancel_mono (fullSubcategory (nerve A) (ofPredicate P)).ι).1
  rw [Category.assoc, Subcomplex.lift_ι]
  exact sq.w.symm

private theorem absoluteToRelative {K D : SSet.{u}}
    (p : HigherToposTheory.simplicialJoin K Δ[0] ⟶ D) :
    PointwiseKanExtension.IsRelativeColimitDiagram (terminal.from D) p ↔ IsColimitDiagram p := by
  rw [PointwiseKanExtension.isRelativeColimitDiagram_iff_rlp, ← isRelativeColimitDiagram_iff_shared,
    isRelativeColimitDiagram_terminal_iff]

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
private theorem lowerCone_colimit_iff_of_middle (S T : A → Prop) (hST : ∀ a, S a → T a)
    (hT : ∀ ⦃x y⦄, x ≤ y → T y → T x) {D : SSet.{u}} [D.Quasicategory]
    (F : nerve A ⟶ D) (h : ∀ a, T a → IsColimitDiagram (lowerCone S a ≫ F)) (a : A) :
    IsColimitDiagram (lowerCone T a ≫ F) ↔ IsColimitDiagram (lowerCone S a ≫ F) := by
  let B := nerve A
  let P₀ := ofPredicate S
  let P₁ := ofPredicate T
  let B₁ : SSet.{u} := fullSubcategory B P₁
  let i : B₁ ⟶ B := (fullSubcategory B P₁).ι
  let p := terminal.from D
  let : B.Quasicategory := inferInstance
  let : (⊤_ SSet.{u}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.id_mem _⟩
  let : InnerFibration p := (quasicategory_iff_innerFibration D).1 inferInstance
  let Q := P₀.inverseImage (SSet.mapHomotopyCategory i)
  let F₀ : (fullSubcategory B₁ Q : SSet.{u}) ⟶ D := (fullSubcategory B₁ Q).ι ≫ i ≫ F
  have hr : HigherToposTheory.IsRightFibration i := sieveInclusion_isRightFibration T hT
  have hMiddle : IsPointwiseRelativeLeftKanExtension Q F₀ p
      (i ≫ terminal.from B) (i ≫ F) := by
    refine ⟨rfl, terminal.hom_ext _ _, fun z ↦ ?_⟩
    apply isRelativeColimitDiagram_commaProjection i hr P₀ F p z
    let a' := nerveEquiv (i.app (op ⦋0⦌) z)
    have hz : nerveVertex a' = i.app (op ⦋0⦌) z := Equiv.symm_apply_apply _ _
    have hTz : T a' := (mem_fullSubcategory_obj_zero _ _).1 z.property
    rw [← hz]
    exact (absoluteToRelative _).2 ((isColimit_inducedCommaCone_iff S a' F).2 (h a' hTz))
  have hProps : P₀ ≤ P₁ := fun x hx ↦ hST _ hx
  exact (isColimit_inducedCommaCone_iff T a F).symm.trans
    ((absoluteToRelative _).symm.trans
    ((isRelativeColimitDiagram_inducedCommaCone_iff_of_middleExtension hProps F p hMiddle (nerveVertex a)).trans
    ((absoluteToRelative _).trans (isColimit_inducedCommaCone_iff S a F))))

end MiddleSieve

variable (X : Type v) [TopologicalSpace X]

/-- The original poset of compact subsets, raised to the diagram universe. -/
abbrev CompactIndex := ULift.{u} (Compacts X)

/-- A compact subset is subordinate to the cover if it lies in one original open. -/
@[expose]
def Subordinate {I : Type*} (W : I → Opens X) (K : CompactIndex.{u,v} X) : Prop :=
  ∃ i, (K.down : Set X) ⊆ (W i : Set X)

/-- The compact neighborhoods of a fixed compact subset, with the original order. -/
abbrev CompactNeighborhoods (K : CompactIndex.{u,v} X) :=
  {L : CompactIndex.{u,v} X // ∃ W : Opens X, (K.down : Set X) ⊆ (W : Set X) ∧
    (W : Set X) ⊆ (L.down : Set X)}

private def neighborhoodCocone (K : CompactIndex.{u,v} X) :
    Cocone (subtypeInclusion (fun L : CompactIndex.{u,v} X ↦
        ∃ W : Opens X, (K.down : Set X) ⊆ (W : Set X) ∧ (W : Set X) ⊆ (L.down : Set X))).op where
  pt := op K
  ι :=
    { app L := (homOfLE (show K ≤ L.unop.val from
        let ⟨_, hK, hL⟩ := L.unop.property
        hK.trans hL)).op
      naturality _ _ _ := Subsingleton.elim _ _ }

/-- The actual neighborhood cocone on the opposite compact poset. -/
def neighborhoodCone (K : CompactIndex.{u,v} X) :
    HigherToposTheory.simplicialJoin (nerve (CompactNeighborhoods X K)ᵒᵖ)
      (Δ[0] : SSet.{max u v}) ⟶ (nerve (CompactIndex.{u,v} X)).op :=
  nerveCoconeDiagram (neighborhoodCocone X K) ≫ (nerveOpIso (CompactIndex.{u,v} X)).hom

/-- The covariant diagram in the opposite value category corresponding to the presheaf. -/
def oppositeValues {D : SSet.{max u v}} (F : (nerve (CompactIndex.{u,v} X)).op ⟶ D) :
    nerve (CompactIndex.{u,v} X) ⟶ D.op :=
  (opFunctorCompOpFunctorIso.app (nerve (CompactIndex.{u,v} X))).inv ≫ SSet.opFunctor.map F

private def spanValue {A : Type u} [Lattice A] (a b : A) (j : SpanPoset.{u}) : A :=
  if j.down.val.1 = 1 then a else if j.down.val.2 = 1 then b else a ⊓ b

private theorem spanValue_monotone {A : Type u} [Lattice A] (a b : A) :
    Monotone (spanValue a b) := by
  intro i j h
  have h₁ : i.down.val.1 ≤ j.down.val.1 := h.1
  have h₂ : i.down.val.2 ≤ j.down.val.2 := h.2
  by_cases hi : i.down.val.1 = 1
  · have hj : j.down.val.1 = 1 := le_antisymm (Fin.le_last _) (by simpa only [hi] using h₁)
    simp [spanValue, hi, hj]
  · by_cases hi' : i.down.val.2 = 1
    · have hj' : j.down.val.2 = 1 := le_antisymm (Fin.le_last _) (by simpa only [hi'] using h₂)
      have hj : j.down.val.1 ≠ 1 := fun hj ↦ j.down.property (Prod.ext hj hj')
      simp [spanValue, hi, hi', hj, hj']
    · unfold spanValue
      rw [ite_eq_right hi, ite_eq_right hi']
      split
      · exact inf_le_left
      · split
        · exact inf_le_right
        · exact le_rfl

private theorem spanValue_le_sup {A : Type u} [Lattice A] (a b : A) (j : SpanPoset.{u}) :
    spanValue a b j ≤ a ⊔ b := by
  unfold spanValue
  split
  · exact le_sup_left
  · split
    · exact le_sup_right
    · exact inf_le_left.trans le_sup_left

section BinaryCover

variable {A : Type u} [Lattice A]

private abbrev span00 : SpanPoset.{u} := ⟨⟨(0, 0), by decide⟩⟩
private abbrev span10 : SpanPoset.{u} := ⟨⟨(1, 0), by decide⟩⟩
private abbrev span01 : SpanPoset.{u} := ⟨⟨(0, 1), by decide⟩⟩

private theorem span_cases (j : SpanPoset.{u}) : j = span00 ∨ j = span10 ∨ j = span01 := by
  have casesFin (t : Fin 2) : t = 0 ∨ t = 1 := by fin_cases t <;> decide
  rcases casesFin j.down.val.1 with h₁ | h₁ <;> rcases casesFin j.down.val.2 with h₂ | h₂
  · exact Or.inl (ULift.ext (Subtype.ext (Prod.ext h₁ h₂)))
  · exact Or.inr (Or.inr (ULift.ext (Subtype.ext (Prod.ext h₁ h₂))))
  · exact Or.inr (Or.inl (ULift.ext (Subtype.ext (Prod.ext h₁ h₂))))
  · exact False.elim (j.down.property (Prod.ext h₁ h₂))

private abbrev BinaryCover (a b : A) (x : A) : Prop := x ≤ a ∨ x ≤ b

private theorem spanValue_in (a b : A) (j : SpanPoset.{u}) : BinaryCover a b (spanValue a b j) := by
  rcases span_cases j with rfl | rfl | rfl
  · exact Or.inl inf_le_left
  · exact Or.inl le_rfl
  · exact Or.inr le_rfl

private def spanLower (a b : A) : SpanPoset.{u} ⥤ lower (BinaryCover a b) (a ⊔ b) :=
  (show Monotone (fun j : SpanPoset.{u} ↦
    (⟨spanValue a b j, spanValue_in a b j, spanValue_le_sup a b j⟩ :
      lower (BinaryCover a b) (a ⊔ b))) from spanValue_monotone a b).functor

private theorem spanLower_isCofinal (a b : A) : IsCofinal (nerveMap (spanLower a b)) := by
  apply (isCofinal_nerveMap_iff _).2
  intro z
  have hz : ∃ j : SpanPoset.{u}, z.val ≤ spanValue a b j ∧
      ∀ k : SpanPoset.{u}, z.val ≤ spanValue a b k → j ≤ k := by
    by_cases ha : z.val ≤ a
    · by_cases hb : z.val ≤ b
      · refine ⟨span00, le_inf ha hb, fun k _ ↦ ?_⟩
        exact ⟨Fin.zero_le _, Fin.zero_le _⟩
      · refine ⟨span10, ha, fun k hk ↦ ?_⟩
        rcases span_cases k with rfl | rfl | rfl
        · exact False.elim (hb (hk.trans (show a ⊓ b ≤ b from inf_le_right)))
        · exact le_rfl
        · exact False.elim (hb hk)
    · have hb := z.property.1.resolve_left ha
      refine ⟨span01, hb, fun k hk ↦ ?_⟩
      rcases span_cases k with rfl | rfl | rfl
      · exact False.elim (ha (hk.trans (show a ⊓ b ≤ a from inf_le_left)))
      · exact False.elim (ha hk)
      · exact le_rfl
  obtain ⟨j, hj, hjk⟩ := hz
  let t : StructuredArrow z (spanLower a b) := StructuredArrow.mk (Y := j) (homOfLE hj)
  have ht : Limits.IsInitial t :=
    Limits.IsInitial.ofUniqueHom (fun q ↦ StructuredArrow.homMk
      (homOfLE (hjk q.right (show z.val ≤ spanValue a b q.right from
        (show z ≤ (spanLower a b).obj q.right from leOfHom q.hom))))
      (Subsingleton.elim _ _)) (fun _ _ ↦ StructuredArrow.hom_ext _ _ (Subsingleton.elim _ _))
  exact isWeaklyContractible_nerve_of_isInitial ht

private theorem binaryColimit (a b : A) {D : SSet.{u}} [D.Quasicategory]
    (F : nerve A ⟶ D)
    (h : IsColimitDiagram (orderCone (spanValue_monotone a b).functor (a ⊔ b)
      (spanValue_le_sup a b) ≫ F)) :
    IsColimitDiagram (lowerCone (BinaryCover a b) (a ⊔ b) ≫ F) := by
  let i := spanLower a b
  apply (isColimitDiagram_restrict_iff (spanLower_isCofinal a b) _).2
  have he : i ⋙ subtypeInclusion (fun x ↦ BinaryCover a b x ∧ x ≤ a ⊔ b) =
      (spanValue_monotone a b).functor :=
    CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
  rw [← Category.assoc, lowerCone, orderCone_restrict]
  have hcone (f g : SpanPoset.{u} ⥤ A) (hfg : f = g) (hf : ∀ j, f.obj j ≤ a ⊔ b)
      (hg : ∀ j, g.obj j ≤ a ⊔ b) : orderCone f (a ⊔ b) hf = orderCone g (a ⊔ b) hg := by
    subst g
    rfl
  rw [hcone _ _ he _ (spanValue_le_sup a b)]
  exact h

end BinaryCover

variable [T2Space X]

/-- The original span of compact intersection and components, with union as its cone point. -/
def unionSpanCone (A B : CompactIndex.{u,v} X) :
    HigherToposTheory.simplicialJoin (nerve SpanPoset.{max u v}) Δ[0] ⟶
      nerve (CompactIndex.{u,v} X) :=
  orderCone (spanValue_monotone A B).functor (A ⊔ B) (spanValue_le_sup A B)

/-- The original left cone from the union to the two compact subsets and their intersection. -/
def unionCospanCone (A B : CompactIndex.{u,v} X) :
    HigherToposTheory.simplicialJoin (Δ[0] : SSet.{max u v})
      (nerve SpanPoset.{max u v}).op ⟶ (nerve (CompactIndex.{u,v} X)).op :=
  (opUnderJoin0Iso _).inv ≫ SSet.opFunctor.map (unionSpanCone X A B)

omit [T2Space X] in
private theorem oppositeValues_op {D : SSet.{max u v}}
    (F : (nerve (CompactIndex.{u,v} X)).op ⟶ D) :
    SSet.opFunctor.map (oppositeValues X F) ≫ (opFunctorCompOpFunctorIso.app D).hom = F := by
  rw [oppositeValues, CategoryTheory.Functor.map_comp, Category.assoc]
  change _ ≫ (SSet.opFunctor ⋙ SSet.opFunctor).map F ≫ opFunctorCompOpFunctorIso.hom.app D = _
  rw [opFunctorCompOpFunctorIso.hom.naturality, CategoryTheory.Functor.id_map]
  change (opFunctorCompOpFunctorIso.app _).inv ≫ (opFunctorCompOpFunctorIso.app _).hom ≫ F = F
  exact (opFunctorCompOpFunctorIso.app ((nerve (CompactIndex.{u,v} X)).op)).inv_hom_id_assoc F

/-- The pullback condition on the original union square is the colimit condition
on its reversed span in the opposite category. -/
theorem isLimitDiagram_unionCospanCone_iff {D : SSet.{max u v}}
    (F : (nerve (CompactIndex.{u,v} X)).op ⟶ D) (A B : CompactIndex.{u,v} X) :
    IsLimitDiagram (unionCospanCone X A B ≫ F) ↔
      IsColimitDiagram (unionSpanCone X A B ≫ oppositeValues X F) := by
  let q := (opUnderJoin0Iso _).inv ≫
    SSet.opFunctor.map (unionSpanCone X A B ≫ oppositeValues X F)
  have hq : q ≫ (opFunctorCompOpFunctorIso.app D).hom = unionCospanCone X A B ≫ F := by
    simp only [q, unionCospanCone, CategoryTheory.Functor.map_comp, Category.assoc,
      oppositeValues_op]
  rw [← hq, isLimitDiagram_postcomp_iso_iff]
  exact (isColimitDiagram_iff_isLimitDiagram_op _).symm

/-- The three K-sheaf conditions from HTT Definition 7.3.4.1. -/
structure IsCompactSetSheaf {D : SSet.{max u v}} (F : (nerve (CompactIndex.{u,v} X)).op ⟶ D) : Prop where
  empty_final : IsFinal D (F.app (op ⦋0⦌)
    (SSet.opObjEquiv.symm (nerveVertex (⊥ : CompactIndex.{u,v} X))))
  union_pullback : ∀ A B, IsLimitDiagram (unionCospanCone X A B ≫ F)
  neighborhood_colimit : ∀ K, IsColimitDiagram (neighborhoodCone X K ≫ F)

private theorem lowerCone_colimit_congr {A : Type u} [PartialOrder A] (P Q : A → Prop) (a : A)
    (h : ∀ x, x ≤ a → (P x ↔ Q x)) {D : SSet.{u}} [D.Quasicategory] (F : nerve A ⟶ D) :
    IsColimitDiagram (lowerCone P a ≫ F) ↔ IsColimitDiagram (lowerCone Q a ≫ F) := by
  let e : lower P a ≃o lower Q a :=
    { toFun := fun x ↦ ⟨x.val, (h x.val x.property.2).1 x.property.1, x.property.2⟩
      invFun := fun x ↦ ⟨x.val, (h x.val x.property.2).2 x.property.1, x.property.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  let E := NecklaceCubes.nerveIsoOfOrderIso e
  have he : simplicialJoinBifunctor.map (E.hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      lowerCone Q a = lowerCone P a := by
    apply nerve_poset_join_hom_ext
    · rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, lowerCone, lowerCone,
        orderCone_inl, orderCone_inl]
      rfl
    · rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp, lowerCone, lowerCone,
        orderCone_inr, orderCone_inr]
  rw [← he, Category.assoc]
  exact (isColimitDiagram_iff_of_iso E (lowerCone Q a ≫ F)).symm

private def isInitial_nerve_of_isEmpty (A : Type u) [Preorder A] [IsEmpty A] :
    Limits.IsInitial (nerve A) :=
  Limits.IsInitial.ofUniqueHom
    (fun _ ↦
      { app := fun _ ↦ TypeCat.ofHom fun x ↦ isEmptyElim (x.obj 0)
        naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ isEmptyElim (x.obj 0) })
    (fun _ _ ↦ SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ isEmptyElim (x.obj 0))

private theorem lowerCone_at_bot {A : Type u} [PartialOrder A] [OrderBot A] (P : A → Prop)
    {D : SSet.{u}} [D.Quasicategory] (F : nerve A ⟶ D)
    (h : IsInitial D (F.app (op ⦋0⦌) (nerveVertex (⊥ : A)))) :
    IsColimitDiagram (lowerCone P ⊥ ≫ F) := by
  by_cases hP : P ⊥
  · exact lowerCone_of_mem P ⊥ hP F
  · let : IsEmpty (lower P (⊥ : A)) :=
      ⟨fun a ↦ hP ((le_bot_iff.mp a.property.2) ▸ a.property.1)⟩
    apply (isColimitDiagram_iff_isInitial_of_isInitial (isInitial_nerve_of_isEmpty _) _).2
    rw [← Category.assoc, lowerCone, orderCone_inr, SSet.yonedaEquiv_comp,
      ← SSet.yonedaEquiv_symm_zero, Equiv.apply_symm_apply]
    exact h

private theorem lowerCone_of_binaryCover {A : Type u} [DistribLattice A]
    (P : A → Prop) (hP : ∀ ⦃x y⦄, x ≤ y → P y → P x) {a b : A}
    (ha : P a) (hb : P b) {D : SSet.{u}} [D.Quasicategory] (F : nerve A ⟶ D)
    (hF : ∀ x y, IsColimitDiagram (orderCone (spanValue_monotone x y).functor (x ⊔ y)
      (spanValue_le_sup x y) ≫ F)) :
    IsColimitDiagram (lowerCone P (a ⊔ b) ≫ F) := by
  let T := fun x ↦ P x ∧ x ≤ a ⊔ b
  apply (lowerCone_colimit_congr P T (a ⊔ b) (fun x hx ↦ ⟨fun h ↦ ⟨h, hx⟩, And.left⟩) F).2
  have hST (x : A) : BinaryCover a b x → T x := by
    rintro (h | h)
    · exact ⟨hP h ha, h.trans le_sup_left⟩
    · exact ⟨hP h hb, h.trans le_sup_right⟩
  have hT : ∀ ⦃x y⦄, x ≤ y → T y → T x :=
    fun {_ _} h ht ↦ ⟨hP h ht.1, h.trans ht.2⟩
  refine (lowerCone_colimit_iff_of_middle (BinaryCover a b) T hST hT F
    (fun z hz ↦ ?_) (a ⊔ b)).2 (binaryColimit a b F (hF a b))
  have he : (a ⊓ z) ⊔ (b ⊓ z) = z := by
    rw [← inf_sup_right, inf_eq_right.mpr hz.2]
  apply (lowerCone_colimit_congr (BinaryCover a b) (BinaryCover (a ⊓ z) (b ⊓ z)) z
    (fun x hx ↦ ?_) F).2
  · have hh (w : A) (hw : (a ⊓ z) ⊔ (b ⊓ z) = w) :
        IsColimitDiagram (lowerCone (BinaryCover (a ⊓ z) (b ⊓ z)) w ≫ F) := by
      rw [← hw]
      exact binaryColimit _ _ F (hF _ _)
    exact hh z he
  · exact or_congr
      ⟨fun h ↦ le_inf h hx, fun h ↦ h.trans inf_le_left⟩
      ⟨fun h ↦ le_inf h hx, fun h ↦ h.trans inf_le_left⟩

omit [T2Space X] in
private theorem subordinate_downward {I : Type*} (W : I → Opens X)
    {a b : CompactIndex.{u,v} X} (hab : a ≤ b) :
    Subordinate X W b → Subordinate X W a :=
  fun ⟨i, hi⟩ ↦ ⟨i, (show (a.down : Set X) ⊆ b.down from hab).trans hi⟩

private theorem lowerCone_of_finiteOpenCover {I : Type*} (W : I → Opens X)
    {D : SSet.{max u v}} [D.Quasicategory]
    (F : (nerve (CompactIndex.{u,v} X)).op ⟶ D) (hF : IsCompactSetSheaf X F)
    (t : Finset I) (K : CompactIndex.{u,v} X)
    (hK : (K.down : Set X) ⊆ ⋃ i ∈ t, (W i : Set X)) :
    IsColimitDiagram (lowerCone (Subordinate X W) K ≫ oppositeValues X F) := by
  classical
  let : D.op.Quasicategory := HigherToposTheory.quasicategory_op
  induction t using Finset.induction generalizing K with
  | empty =>
    have h0 : K = ⊥ := by
      apply le_bot_iff.mp
      change (K.down : Set X) ⊆ ∅
      simpa using hK
    subst K
    exact lowerCone_at_bot _ _ ((isFinal_iff_isInitial_op _).1 hF.empty_final)
  | insert i s hi ih =>
    rw [Finset.set_biUnion_insert] at hK
    obtain ⟨A, B, hAc, hBc, hAW, hBW, hAB⟩ := K.down.isCompact.binary_compact_cover
      (W i).isOpen (isOpen_biUnion (fun j _ ↦ (W j).isOpen)) hK
    let a : CompactIndex.{u,v} X := ⟨⟨A, hAc⟩⟩
    let b : CompactIndex.{u,v} X := ⟨⟨B, hBc⟩⟩
    have he : K = a ⊔ b := ULift.ext (Compacts.ext hAB)
    let P := Subordinate X W
    let T := fun L : CompactIndex.{u,v} X ↦ P L ∨ L ≤ b
    have hT : ∀ ⦃x y⦄, x ≤ y → T y → T x :=
      fun {_ _} h hT ↦ hT.imp (subordinate_downward X W h) (h.trans ·)
    apply (lowerCone_colimit_iff_of_middle P T (fun _ ↦ Or.inl) hT (oppositeValues X F)
      (fun L hL ↦ ?_) K).1
    · rw [he]
      exact lowerCone_of_binaryCover T hT (Or.inl ⟨i, hAW⟩) (Or.inr le_rfl)
        (oppositeValues X F) (fun a b ↦
          (isLimitDiagram_unionCospanCone_iff X F a b).1 (hF.union_pullback a b))
    · rcases hL with hL | hL
      · exact lowerCone_of_mem P L hL _
      · exact ih L ((show (L.down : Set X) ⊆ B from hL).trans hBW)


/-- The full subcategory of the original opposite compact poset cut out by the open family. -/
def coverObjects {I : Type*} (W : I → Opens X) :
    ObjectProperty (nerve (CompactIndex.{u,v} X)).op.HomotopyCategory :=
  oppositeObjectProperty (ofPredicate (Subordinate X W))

omit [T2Space X] in
/-- An original compact vertex lies in the cover subcategory exactly when it
lies in one member of the open family. -/
@[simp]
theorem coverObjects_mk {I : Type*} (W : I → Opens X) (K : CompactIndex.{u,v} X) :
    coverObjects X W (SSet.HomotopyCategory.mk (SSet.opObjEquiv.symm (nerveVertex K))) ↔
      Subordinate X W K := by
  rw [coverObjects, oppositeObjectProperty_mk]
  exact Iff.of_eq (congrArg (Subordinate X W) (nerveEquiv.apply_symm_apply K))

private theorem ofPredicate_doubleOpposite {A : Type u} [PartialOrder A] (P : A → Prop) :
    oppositeObjectProperty (oppositeObjectProperty (ofPredicate P)) =
      (ofPredicate P).inverseImage
        (SSet.mapHomotopyCategory (opFunctorCompOpFunctorIso.app (nerve A)).hom) := by
  ext z
  obtain ⟨z, rfl⟩ := (SSet.HomotopyCategory.objEquiv (X := (nerve A).op.op)).symm.surjective z
  obtain ⟨y, rfl⟩ := SSet.opObjEquiv.symm.surjective z
  obtain ⟨x, rfl⟩ := SSet.opObjEquiv.symm.surjective y
  change oppositeObjectProperty (oppositeObjectProperty (ofPredicate P))
      (SSet.HomotopyCategory.mk (SSet.opObjEquiv.symm (SSet.opObjEquiv.symm x))) ↔ _
  rw [oppositeObjectProperty_mk, oppositeObjectProperty_mk]
  rfl

set_option maxHeartbeats 1100000 in
set_option backward.isDefEq.respectTransparency false in
/-- HTT Lemma 7.3.4.8. A K-sheaf is the pointwise right Kan extension of
its literal restriction to compact sets lying in one member of the open cover.
The argument needs only Hausdorffness and the given K-sheaf conditions. -/
theorem isPointwiseRightKanExtension_of_openCover {I : Type*} (W : I → Opens X)
    (hW : (⋃ i, (W i : Set X)) = Set.univ) {D : SSet.{max u v}} [D.Quasicategory]
    (F : (nerve (CompactIndex.{u,v} X)).op ⟶ D) (hF : IsCompactSetSheaf X F) :
    IsPointwiseRelativeRightKanExtension (coverObjects X W)
      ((fullSubcategory _ (coverObjects X W)).ι ≫ F) (terminal.from D)
      (terminal.from _) F := by
  let N := nerve (CompactIndex.{u,v} X)
  let P := ofPredicate (Subordinate X W)
  let e := opFunctorCompOpFunctorIso.app N
  let p := terminal.from D
  let pOp := SSet.opFunctor.map p
  let : D.op.Quasicategory := HigherToposTheory.quasicategory_op
  let : (⊤_ SSet.{max u v}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.id_mem _⟩
  let : InnerFibration p := (quasicategory_iff_innerFibration D).1 inferInstance
  have hTerm := (terminalIsTerminal (C := SSet.{max u v})).isTerminalObj SSet.opEquivalence.functor
  let : (SSet.opFunctor.obj (⊤_ SSet.{max u v})).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) hTerm).2 ⟨innerFibrations.id_mem _⟩
  let : InnerFibration pOp := (SSet.innerFibration_iff _).2
    ((innerFibrations_iff_op_innerFibrations p).1 (SSet.mem_innerFibrations p))
  have hr : HigherToposTheory.IsRightFibration e.hom :=
    (isRightFibration_iff_rightFibrations _).2 (MorphismProperty.rlp_of_isIso _ _)
  have hcomp : e.hom ≫ oppositeValues X F = SSet.opFunctor.map F := by
    rw [oppositeValues, e.hom_inv_id_assoc]
  refine ⟨rfl, terminal.hom_ext _ _, fun y ↦ ?_⟩
  apply (isRelativeLimitDiagram_iff_oppositeRightCommaCone (coverObjects X W) p _).2
  rw [oppositeRightCommaCone_induced, coverObjects, ofPredicate_doubleOpposite, ← hcomp]
  apply isRelativeColimitDiagram_commaProjection e.hom hr P (oppositeValues X F) pOp
  rw [PointwiseKanExtension.isRelativeColimitDiagram_iff_rlp,
    ← isRelativeColimitDiagram_iff_shared,
    isRelativeColimitDiagram_iff_isColimitDiagram_of_isTerminal hTerm]
  let K := nerveEquiv (e.hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm y))
  have hK : nerveVertex K = e.hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm y) :=
    nerveEquiv.symm_apply_apply _
  rw [← hK]
  apply (isColimit_inducedCommaCone_iff (Subordinate X W) K (oppositeValues X F)).2
  have he : (K.down : Set X) ⊆ ⋃ i, (W i : Set X) := by
    rw [hW]
    exact Set.subset_univ _
  obtain ⟨t, ht⟩ := K.down.isCompact.elim_finite_subcover (fun i ↦ (W i : Set X))
    (fun i ↦ (W i).isOpen) he
  exact lowerCone_of_finiteOpenCover X W F hF t K ht

end

end HigherToposTheory.CompactSetSheafDescent
